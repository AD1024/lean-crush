import Lean

/-!
# Propositional skeletons

Boolean rewrites and clausal steps are tautologies over their atoms, but the atoms can be
large (quantifiers, array reads, nested `ite`). `crush_prop_skeleton` replaces each maximal
non-connective subterm with a `Prop` variable, proves the skeleton, and instantiates it back,
so the proof cost depends only on the propositional structure.
-/

namespace Crush.Replay
open Lean Meta Elab Tactic

/-- Skeletons with more atoms are left to the general tactics. -/
private def maxSkeletonAtoms : Nat := 16

/-- Connectives visited before a skeleton counts as too large. Formulas share subterms,
and the walk visits a shared one once per occurrence, so this bounds a walk that could
otherwise be exponential in the formula's size. -/
private def maxSkeletonConnectives : Nat := 100000

private structure Skeleton where
  atoms : Array Expr := #[]
  /-- `Decidable` instances of `ite` conditions, with the index of their condition atom. -/
  instances : Array (Expr × Nat) := #[]
  connectives : Nat := 0

/-- The operands of a propositional connective, or `none` if `e` is an atom. -/
private def connectiveArgs? (e : Expr) : Option (Array Expr) :=
  match e with
  | .forallE _ domain body _ =>
    -- Implications only; the domain is checked to be a proposition by the caller.
    if body.hasLooseBVars then none else some #[domain, body]
  | _ =>
    match e.getAppFnArgs with
    | (``Not, #[a]) => some #[a]
    | (``And, #[a, b]) | (``Or, #[a, b]) | (``Iff, #[a, b]) => some #[a, b]
    | (``Eq, #[type, a, b]) => if type.isProp then some #[a, b] else none
    | (``ite, #[type, _, _, a, b]) => if type.isProp then some #[a, b] else none
    | (``True, #[]) | (``False, #[]) => some #[]
    | _ => none

/-- The propositional operands of `e`, each with the depth it is explored to, or `none` if
`e` is an atom at `depth`. Negations and continued `∨`/`∧` chains are free, so depth 1
exposes a clause's literals. -/
private def operands? (depth : Nat) (e : Expr) : MetaM (Option (Array (Expr × Nat))) := do
  if let (``Not, #[a]) := e.getAppFnArgs then return some #[(a, depth)]
  if depth == 0 then return none
  if let .forallE _ domain _ _ := e then
    unless ← isProp domain do return none
  let some args := connectiveArgs? e | return none
  let chain (head : Name) (b : Expr) : Nat :=
    if b.consumeMData.isAppOfArity head 2 then depth else depth - 1
  if let .forallE _ domain body _ := e then
    -- An implication chain `A → B → C` is free in its conclusion, like `∨` and `∧`.
    let continues := match body.consumeMData with
      | .forallE _ _ inner _ => !inner.hasLooseBVars
      | _ => false
    return some #[(domain, depth - 1), (body, if continues then depth else depth - 1)]
  match e.getAppFnArgs with
  | (``Or, #[a, b]) => return some #[(a, depth - 1), (b, chain ``Or b)]
  | (``And, #[a, b]) => return some #[(a, depth - 1), (b, chain ``And b)]
  | _ => return some (args.map (·, depth - 1))

/-- Collect the atoms of `e` explored to `depth`. -/
private partial def collect (depth : Nat) (e : Expr) : StateT Skeleton MetaM Unit := do
  -- Past either limit the skeleton is rejected anyway.
  let s ← get
  if s.atoms.size > maxSkeletonAtoms || s.connectives > maxSkeletonConnectives then return
  let e := e.consumeMData
  match ← operands? depth e with
  | some operands =>
    modify fun s => { s with connectives := s.connectives + 1 }
    if let (``ite, #[_, condition, inst, _, _]) := e.getAppFnArgs then
      let index ← addAtom condition.consumeMData
      unless (← get).instances.any (·.1 == inst) do
        modify fun s => { s with instances := s.instances.push (inst, index) }
    operands.forM fun (operand, depth) => collect depth operand
  | none => discard <| addAtom e
where
  addAtom (e : Expr) : StateT Skeleton MetaM Nat := do
    if let some index := (← get).atoms.findIdx? (· == e) then return index
    modify fun s => { s with atoms := s.atoms.push e }
    return (← get).atoms.size - 1

/-- Rebuild `e`, explored to `depth`, with atoms and `ite` instances replaced by variables. -/
private partial def replace (atoms : Array Expr) (atomVars : Array Expr)
    (instances : Array Expr) (instanceVars : Array Expr) (depth : Nat) (e : Expr) :
    MetaM Expr := do
  let e := e.consumeMData
  let atom (e : Expr) : Expr := match atoms.findIdx? (· == e) with
    | some index => atomVars[index]!
    | none => e
  let some operands ← operands? depth e | return atom e
  let replace (operand : Expr × Nat) :=
    replace atoms atomVars instances instanceVars operand.2 operand.1
  if let .forallE name _ _ info := e then
    return .forallE name (← replace operands[0]!) (← replace operands[1]!) info
  if let (``ite, #[type, condition, inst, _, _]) := e.getAppFnArgs then
    let inst := match instances.findIdx? (· == inst) with
      | some index => instanceVars[index]!
      | none => inst
    return mkAppN e.getAppFn #[type, atom condition.consumeMData, inst,
      ← replace operands[0]!, ← replace operands[1]!]
  let mut args := e.getAppArgs
  let mut next := 0
  for i in [:args.size] do
    if ← isProp args[i]! then
      args := args.set! i (← replace operands[next]!)
      next := next + 1
  return mkAppN e.getAppFn args

private def withInstanceVars {α} (types : Array Expr) (k : Array Expr → MetaM α) : MetaM α :=
  go 0 #[]
where
  go (index : Nat) (vars : Array Expr) : MetaM α := do
    if h : index < types.size then
      withLocalDecl `inst .instImplicit types[index] fun var => go (index + 1) (vars.push var)
    else k vars

/-- Split `H₁ → … → Hₖ → T` into its `k` hypotheses and `T`. -/
private def splitArrows (e : Expr) : Nat → Array Expr → Array Expr × Expr
  | k + 1, hyps =>
    match e.consumeMData with
    | .forallE _ domain body _ => splitArrows body k (hyps.push domain)
    | _ => (hyps, e)
  | 0, hyps => (hyps, e)

/-- Prove `goal`, of type `H₁ → … → Hₖ → T`, from the skeletons of each `Hᵢ` and `T`
explored to `depth`. -/
private def proveSkeletonAt (goal : MVarId) (target : Expr) (pieces : Array Expr)
    (skeleton : Skeleton) (depth : Nat) (decide : TSyntax `tactic) : TacticM Bool :=
    goal.withContext do
  let atomDecls := skeleton.atoms.mapIdx fun index _ =>
    ((`p).appendIndexAfter index, fun _ => pure (mkSort Level.zero))
  let statement ← withLocalDeclsD atomDecls fun atomVars => do
    let instanceTypes := skeleton.instances.map fun (_, index) =>
      mkApp (mkConst ``Decidable) atomVars[index]!
    withInstanceVars instanceTypes fun instanceVars => do
      let pieces ← pieces.mapM
        (replace skeleton.atoms atomVars (skeleton.instances.map (·.1)) instanceVars depth)
      let body := pieces.pop.foldr (fun hyp body => mkForall `h .default hyp body) pieces.back!
      mkForallFVars (atomVars ++ instanceVars) body
  let proof ← withLCtx {} {} do mkFreshExprMVar statement
  let goals ← Tactic.run proof.mvarId! <|
    Tactic.withoutRecover (evalTactic (← `(tactic| (intros; $decide))))
  unless goals.isEmpty do return false
  let proof := mkAppN (← instantiateMVars proof)
    (skeleton.atoms ++ skeleton.instances.map (·.1))
  unless ← isDefEq (← inferType proof) target do return false
  goal.assign proof
  return true

/-- Skeleton depths tried in order: shallow skeletons keep large but equal subformulas
whole, as in resolution, `trans`, or `eq_resolve`; full depth exposes every connective. -/
private def skeletonDepths : List Nat := [1, 2, 3, 1024]

private def proveBySkeletonCore (goal : MVarId) (decide : TSyntax `tactic) : TacticM Bool := do
  let hyps ← goal.withContext do
    (← getLCtx).foldlM (init := #[]) fun hyps decl => do
      if decl.isImplementationDetail || decl.isLet then return hyps
      if ← isProp decl.type then return hyps.push decl.fvarId else return hyps
  let (_, goal) ← goal.revert hyps (preserveOrder := true)
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let (hypTypes, conclusion) := splitArrows target hyps.size #[]
    let pieces := hypTypes.push conclusion
    let mut previous : Array Expr := #[]
    for depth in skeletonDepths do
      let (_, skeleton) ← (pieces.forM (collect depth)).run {}
      if skeleton.atoms.size > maxSkeletonAtoms ||
          skeleton.connectives > maxSkeletonConnectives then return false
      if skeleton.connectives == 0 || skeleton.atoms == previous then continue
      previous := skeleton.atoms
      let saved ← saveState
      if ← (try proveSkeletonAt goal target pieces skeleton depth decide
          catch _ => pure false) then
        return true
      saved.restore
    return false

/-- Introduce the target's leading quantifiers (binders that are not implications). -/
private partial def introQuantifiers (goal : MVarId) : MetaM MVarId := goal.withContext do
  match (← whnfR (← goal.getType)) with
  | .forallE _ domain body _ =>
    if body.hasLooseBVars || !(← isProp domain) then
      introQuantifiers (← goal.intro1P).2
    else return goal
  | _ => return goal

/-- Specialize universally closed hypotheses to the goal's locals of the same names. Closed
rewrite conclusions bind their free variables by name, so after the target's quantifiers
are introduced, premises over the same variables become quantifier-free. -/
private def instantiateClosures (goal : MVarId) : MetaM MVarId := goal.withContext do
  let mut goal := goal
  for decl in ← getLCtx do
    if decl.isImplementationDetail || decl.isLet then continue
    unless ← isProp decl.type do continue
    let mut type ← instantiateMVars decl.type
    let mut args := #[]
    let mut ok := true
    while true do
      let .forallE name domain body _ := type | break
      if !body.hasLooseBVars && (← isProp domain) then break
      let some bound := (← getLCtx).findFromUserName? name | ok := false; break
      unless ← isDefEq bound.type domain do ok := false; break
      args := args.push bound.toExpr
      type := body.instantiate1 bound.toExpr
    if !ok || args.isEmpty then continue
    let next ← goal.assert decl.userName type (mkAppN decl.toExpr args)
    let (_, next) ← next.intro1P
    goal := (← observing? (next.clear decl.fvarId)).getD next
  return goal

/-- Close `goal` from its propositional skeleton, with propositional hypotheses reverted
into the goal; if that fails, retry under the target's leading quantifiers. Returns
`false` when the skeleton is trivial, too large, or not a tautology. -/
def proveBySkeleton (goal : MVarId) (decide : TSyntax `tactic) : TacticM Bool := do
  let saved ← saveState
  if ← (try proveBySkeletonCore goal decide catch _ => pure false) then return true
  saved.restore
  let opened ← introQuantifiers goal
  if opened == goal then return false
  proveBySkeletonCore (← instantiateClosures opened) decide

/-- The default decision procedure for skeletons. -/
def skeletonDecide : TacticM (TSyntax `tactic) :=
  `(tactic| first | (simp_all; done) | grind (splits := 64))

/-- Prove the main goal as a propositional tautology over its atoms. -/
elab "crush_prop_skeleton" : tactic => do
  unless ← proveBySkeleton (← getMainGoal) (← skeletonDecide) do
    throwError "crush_prop_skeleton: not a propositional tautology over its atoms"
  replaceMainGoal []

end Crush.Replay
