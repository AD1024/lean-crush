import Lean
import Crush.Translation.Attr

/-!
# Automatic unfolding: `@[crush_unfold]` and `@[crush_defeq]`

`crush_unfold` supplies equation lemmas and `crush_defeq` supplies a single unfold
equation, corresponding to explicit `u[...]` and `d[...]` hints. Automatic collection
follows only marked definitions reachable from query constants, preventing unrelated
recursive equations from entering SMT. Attribute scope and erasure are preserved;
unavailable automatic bodies are reported and skipped.
-/

open Lean Meta

namespace Crush

/-- How a marked definition contributes its equations. -/
inductive UnfoldKind where
  /-- Full equation-lemma set (`u[f]`-style). -/
  | unfold
  /-- Single unfold equation `f.eq_def` (`d[f]`-style). -/
  | defeq
  deriving Inhabited, BEq

/-- Definitions marked for automatic unfolding, with their kind. Local and scoped
attributes follow Lean's section and namespace scopes. -/
initialize crushUnfoldExt :
    SimpleScopedEnvExtension (Name × UnfoldKind) (Std.HashMap Name UnfoldKind) ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun m (n, k) => m.insert n k
  }

/-- Attribute erasure changes only the current scope, like erasing a simp lemma. -/
private def eraseUnfoldAttribute (declName : Name) (kind : UnfoldKind)
    (attributeName : String) : CoreM Unit := do
  unless (crushUnfoldExt.getState (← getEnv)).get? declName == some kind do
    throwError "cannot erase [{attributeName}] from `{declName}`: the attribute is not active"
  modifyEnv fun env => crushUnfoldExt.modifyState env (·.erase declName)

/-- The equation-lemma names for a single constant under a given kind. Shared by the
attribute machinery and the `u[…]`/`d[…]` hint parser so both resolve identically.

`unfold` prefers the per-clause equation set and falls back to the unfold equation (so
non-recursive `def`s are covered); `defeq` always uses the unfold equation. Returns
`#[]` if the constant genuinely has no equations (rather than erroring — the caller
decides whether that is a problem). -/
def eqnLemmasFor (n : Name) (kind : UnfoldKind) : MetaM (Array Name) := do
  match kind with
  | .unfold =>
    match ← getEqnsFor? n with
    | some eqns => return eqns
    | none =>
      match ← getUnfoldEqnFor? n (nonRec := true) with
      | some eqn => return #[eqn]
      | none => return #[]
  | .defeq =>
    match ← getUnfoldEqnFor? n (nonRec := true) with
    | some eqn => return #[eqn]
    | none => return #[]

/-- The attribute parser names match the public names so both adding and erasing
attributes use the same spelling. -/
syntax (name := crush_unfold) "crush_unfold" : attr
syntax (name := crush_defeq) "crush_defeq" : attr

/-- `@[crush_unfold]` — fold a definition's full equation-lemma set into every `crush`
query (like `u[f]`). Two separate attributes share one extension; each checks at
attribute time that the target actually has equations, so a misuse (on an `axiom`,
`opaque`, or structure) is a declaration-time error rather than a silent no-op. -/
initialize registerBuiltinAttribute {
  name := `crush_unfold
  descr := "Fold this definition's equation lemmas into every `crush` query (like `u[f]`)."
  applicationTime := .afterCompilation
  add := fun declName _stx attrKind => do
    let hasEqns ← MetaM.run' do
      return (← getEqnsFor? declName).isSome
        || (← getUnfoldEqnFor? declName (nonRec := true)).isSome
    unless hasEqns do
      throwError "@[crush_unfold] expects a definition with equational lemmas, but \
                  `{declName}` has none (is it an `axiom`, `opaque`, or structure?)."
    crushUnfoldExt.add (declName, .unfold) attrKind
  erase := fun declName => eraseUnfoldAttribute declName .unfold "crush_unfold"
}

/-- `@[crush_defeq]` — fold a definition's single unfold equation (`f.eq_def`) into
every `crush` query (like `d[f]`). -/
initialize registerBuiltinAttribute {
  name := `crush_defeq
  descr := "Fold this definition's unfold equation into every `crush` query (like `d[f]`)."
  applicationTime := .afterCompilation
  add := fun declName _stx attrKind => do
    let hasEqn ← MetaM.run' do
      return (← getUnfoldEqnFor? declName (nonRec := true)).isSome
    unless hasEqn do
      throwError "@[crush_defeq] expects a definition with an unfold equation, but \
                  `{declName}` has none."
    crushUnfoldExt.add (declName, .defeq) attrKind
  erase := fun declName => eraseUnfoldAttribute declName .defeq "crush_defeq"
}

/-- All equation-lemma names contributed by marked definitions **relevant** to `seeds`
— the constants appearing in the goal and hypotheses. Relevance is transitive through
the marked set: if a marked `f` is reachable and one of its equations mentions a marked
`g`, then `g`'s equations are included too, since unfolding `f` exposes `g`.

The traversal follows the constants of the equation lemmas' types, not of the
definition body: a well-founded definition's body mentions only its `_unary` worker,
which hides the callees that its equations expose.

This keeps a query from being flooded with quantified equations for definitions it
never touches, which is what turns auto-unfold from a convenience into a source of
solver instantiation loops. -/
def relevantAutoUnfoldLemmas (seeds : Array Name) (excluded : Std.HashSet Name := {}) :
    MetaM (Array Name) := do
  let env ← getEnv
  let marked := crushUnfoldExt.getState env
  if marked.isEmpty then return #[]
  -- Transitive closure over marked constants reachable from the seeds. A constant
  -- excluded with `-name` is neither unfolded nor followed.
  let mut frontier := seeds
  let mut seen : Std.HashSet Name := excluded
  let mut names : Array Name := #[]
  while !frontier.isEmpty do
    let n := frontier.back!
    frontier := frontier.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some kind := marked.get? n | continue
    let eqns ← eqnLemmasFor n kind
    if eqns.isEmpty then
      logWarning m!"crush: skipping automatic unfolding of `{n}` because it has no equations"
      continue
    for eqn in eqns do
      if excluded.contains eqn then continue
      names := names.push eqn
      -- Follow the equation: constants it exposes may be marked too.
      let some eqnInfo := (← getEnv).find? eqn | continue
      for c in eqnInfo.type.getUsedConstants do
        unless seen.contains c do frontier := frontier.push c
  return names

/-- Rewrite equations for directly relevant predicates marked `@[reducible]`.

Unlike `@[crush_unfold]`, these equations are intended only for proof-producing
preprocessing, not as quantified SMT facts. The standard `@[reducible]` annotation
already asks Lean automation to look through a definition; honoring that signal here
is particularly useful for lightweight predicate wrappers.

Recursive predicates contribute their per-constructor equations rather than a
general unfold equation. `simp only` can therefore reduce `p []` or `p (x :: xs)`
without expanding a symbolic `p xs`, and no recursive universal axiom reaches SMT.
Users can still opt into that stronger quantified fallback with
`@[crush_unfold]`. -/
def relevantReducibleRewriteLemmas (seeds : Array Name) (excluded : Std.HashSet Name := {}) :
    MetaM (Array Name) := do
  let env ← getEnv
  let mut frontier := seeds
  let mut seen : Std.HashSet Name := excluded
  let mut names : Array Name := #[]
  while !frontier.isEmpty do
    let n := frontier.back!
    frontier := frontier.pop
    if seen.contains n then continue
    seen := seen.insert n
    unless ← Lean.isReducible n do continue
    let some ci := env.find? n | continue
    -- Recognize predicates from their final Sort 0 without opening binders.
    let rec returnsProp : Expr → Bool
      | .forallE _ _ body _ => returnsProp body
      | .sort .zero => true
      | _ => false
    unless returnsProp ci.type do continue
    let eqns := (← eqnLemmasFor n .unfold).filter (!excluded.contains ·)
    if eqns.isEmpty then continue
    names := names ++ eqns
    -- Follow relevant predicate wrappers through equation types. A recursive
    -- body may reference an unrealized worker, while equations are the rules used here.
    for eqn in eqns do
      let some eqnInfo := (← getEnv).find? eqn | continue
      for c in eqnInfo.type.getUsedConstants do
        unless seen.contains c do frontier := frontier.push c
  return names

/-- Equations of unmarked definitions declared in the current file and reachable from
`seeds`, so a specification predicate such as `isPrime` is interpreted rather than left
as an uninterpreted symbol.

Library definitions are left alone: their meaning reaches the query through lowerings,
hints, and `@[crush_unfold]`. Monadic programs, instances, internal and very large
definitions are skipped, and relevance is transitive through the equations, as for
`@[crush_unfold]`. -/
def relevantLocalUnfoldLemmas (seeds : Array Name) (excluded : Std.HashSet Name := {}) :
    MetaM (Array Name) := do
  let env ← getEnv
  let marked := crushUnfoldExt.getState env
  let mut frontier := seeds
  let mut seen : Std.HashSet Name := excluded
  let mut names : Array Name := #[]
  while !frontier.isEmpty do
    let n := frontier.back!
    frontier := frontier.pop
    if seen.contains n then continue
    seen := seen.insert n
    unless (← getEnv).getModuleIdxFor? n |>.isNone do continue
    if n.isInternalDetail || marked.contains n then continue
    -- A definition with its own lowering is translated by it, not by its equations.
    if hasLoweringsForInEnv (← getEnv) n ||
        (crushResultLoweringExt.getState (← getEnv)).contains n then continue
    let some (.defnInfo info) := (← getEnv).find? n | continue
    if (← isInstance n) || info.hints.isAbbrev && (← Lean.isReducible n) then continue
    if (← getReducibilityStatus n) == .irreducible then continue
    -- A definition built on an admitted axiom is not unfolded behind the user's back.
    let bodyConstants := info.value.getUsedConstants
    if bodyConstants.contains ``sorryAx || bodyConstants.contains `Crush.crushSorry then
      continue
    let eqns := (← eqnLemmasFor n .unfold).filter (!excluded.contains ·)
    if eqns.isEmpty then continue
    let mut usable := true
    for eqn in eqns do
      let some eqnInfo := (← getEnv).find? eqn | usable := false; break
      let used := eqnInfo.type.getUsedConstants
      -- Monadic code and huge bodies would swamp the query.
      if used.contains ``Bind.bind || used.contains ``Pure.pure ||
          eqnInfo.type.approxDepth.toNat > 64 then
        usable := false; break
    unless usable do continue
    names := names ++ eqns
    for eqn in eqns do
      let some eqnInfo := (← getEnv).find? eqn | continue
      for c in eqnInfo.type.getUsedConstants do
        unless seen.contains c do frontier := frontier.push c
  return names

/-- Core library facts for operations that have no SMT lowering, keyed by the operation.
Each entry is a structural equation that the query needs to say anything about the
operation: without them, `List.length` or `Array.extract` is an uninterpreted symbol. -/
def libraryTheory : List (Name × List Name) := [
  (``List.length, [``List.length_nil, ``List.length_cons]),
  (``List.toArray, [``List.size_toArray]),
  (``List.replicate, [``List.length_replicate]),
  (``List.range, [``List.length_range]),
  (``List.sum, [``List.sum_nil, ``List.sum_cons]),
  (``List.find?, [``List.find?_nil, ``List.find?_cons]),
  (``List.erase, [``List.erase_nil, ``List.erase_cons]),
  (``List.append, [``List.nil_append, ``List.cons_append, ``List.length_append]),
  (``Array.extract, [``Array.size_extract, ``Array.extract_zero, ``Array.size_eq_zero_iff]),
  (``Array.filter, [``Array.filter_empty, ``Array.filter_push, ``Array.size_eq_zero_iff]),
  (``Array.sum, [``Array.sum_empty, ``Array.sum_push, ``Array.size_eq_zero_iff]),
  (``Array.append, [``Array.size_append, ``Array.empty_append, ``Array.append_empty]),
  (``Array.replicate, [``Array.size_replicate]),
  (``Array.map, [``Array.size_map, ``Array.map_empty]),
  (``Array.flatten, [``Array.flatten_empty]),
  (``Array.toList, [``Array.length_toList, ``Array.toList_empty])]

/-- The library facts of `libraryTheory` for the operations reachable from `seeds`,
transitively through the facts' statements: `List.size_toArray` brings in
`List.length`. `++` is keyed by its instance, since `HAppend.hAppend` alone does not say
which append it is. -/
def relevantLibraryLemmas (seeds : Array Name) (excluded : Std.HashSet Name := {}) :
    MetaM (Array Name) := do
  let env ← getEnv
  let mut seen : Std.HashSet Name := {}
  let mut names : Array Name := #[]
  let mut frontier := seeds
  while !frontier.isEmpty do
    let op := frontier.back!
    frontier := frontier.pop
    if seen.contains op then continue
    seen := seen.insert op
    if op == ``List.instAppend then frontier := frontier.push ``List.append
    if op == ``Array.instAppend then frontier := frontier.push ``Array.append
    let some lemmas := libraryTheory.lookup op | continue
    for lemma in lemmas do
      if !env.contains lemma || excluded.contains lemma || names.contains lemma then continue
      names := names.push lemma
      let some info := env.find? lemma | continue
      for c in info.type.getUsedConstants do
        unless seen.contains c do frontier := frontier.push c
  return names

end Crush
