import VersoManual
import Crush

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true

#doc (Manual) "Extending lean-crush" =>
%%%
tag := "extending"
%%%

Translation extensions supply SMT encodings; reconstruction extensions recover
Lean proofs. A new encoding may need its own inverse for certificate replay.

# Choosing an Extension Point
%%%
tag := "extending-choose"
%%%

## When SMT Lacks Semantics

An unsupported Lean application is normally translated as an uninterpreted
symbol.
SMT can still use equality congruence, but it cannot reason from the
implementation or algebraic properties of that symbol.

Choose the least powerful mechanism that represents the missing semantics:

1. Use `u[f]`, `d[f]`, `@[crush_unfold]`, or `@[crush_defeq]` when Lean's own
   equations are finite and solver-friendly.
2. Use `crush_map` when a Lean constant is exactly an existing SMT operator, or
   `crush_map_sort` when a monomorphic Lean type is exactly an existing nullary
   SMT sort.
3. Use `register_lowering term` when one stable application head needs a
   pattern-based encoding, or `@[crush_lower f]` for a full handler.
4. Use `register_lowering result-type` when applications have unstable heads
   but a stable result-family head. Use `@[crush_lower_result T]` for a full
   handler, including dependent function results.
5. Use `@[crush_translate]` only when dispatch spans several heads or
   intentionally overrides head-indexed and built-in translation.
6. Use `register_lowering sort` for a parameterized sort, or
   `@[crush_translate_sort]` for a full sort handler.

Equation support is the safest starting point because Lean already proves the
equations and reconstruction can reuse them.
A lowering produces a smaller, theory-aware SMT term, but the author is
responsible for showing that the encoding has exactly the Lean operation's
semantics.

## When Reconstruction Lacks a Proof

First confirm that SMT returns `unsat`.
Then choose according to the reconstruction algorithm:

* Use `with [...]` for proof terms needed by one call.
* Use `using` for a goal-specific Lean tactic needed by one call.
* Use `@[crush_reconstruct]` for reusable lemmas used by core-directed
  reconstruction.
* Use `register_crush_replay term` to decode a custom SMT term appearing in a
  cvc5 Alethe certificate.
* Use `register_crush_replay rule` to prove a custom or unsupported Alethe
  inference from its replayed premises.

The first three mechanisms operate on the original Lean goal and unsat core.
The last two operate on individual certificate terms and steps.
An Alethe-only run does not consult `@[crush_reconstruct]`, while core-only
reconstruction does not consult replay registrations.

# Equation-Based Support
%%%
tag := "extending-equations"
%%%

{ref "using-crush-definitions"}[Exposing Definitions] covers `u[f]`, `d[f]`,
and their persistent attributes. They are the simplest extension when Lean's
defining equations expose enough semantics. Attributes can also be local:

```lean
attribute [local crush_unfold] List.length

example (xs : List Int) : xs.length = 0 ↔ xs = [] := by
  crush
```

Recursive equations may introduce quantifier loops; a direct theory lowering
can avoid them when the Lean operation has an exact SMT counterpart.

# Direct Symbol Mappings
%%%
tag := "extending-mappings"
%%%

`crush_map` recursively translates the arguments and applies an existing SMT
symbol:

```lean
def addInt (x y : Int) : Int := x + y

crush_map addInt => "+"

example (x y : Int) : addInt x y = y + x := by
  crush
```

This command is appropriate only when every elaborated application of the Lean
constant has the same SMT meaning.
It provides no argument-shape or typeclass-instance guard.
Use `register_lowering term` for structural argument and type checks, or a full
`@[crush_lower]` handler for overloaded operations and dynamic guards.

`crush_map_sort` maps a Lean type constructor to an existing nullary SMT sort.
The Lean type and SMT sort must represent the same values.
It gives a `.full` encoding, which crush refuses for an alias whose normal form
already uses that sort, such as an alias of `Int` mapped to `Int`; a sort
handler returning `.sameAs` shares the normal form's encoding instead.
For example, a one-field structure over `Int` is representation-isomorphic to
SMT `Int`; its projection and operation can then use identity and arithmetic
lowerings:

```lean
open Crush

structure MappedInt where
  value : Int

namespace MappedInt

def next (x : MappedInt) : MappedInt :=
  ⟨x.value + 1⟩

end MappedInt

crush_map_sort MappedInt => "Int"

register_lowering term <<
  (MappedInt.value (term x)) => (smt| $x)
>>

register_lowering term <<
  (MappedInt.next (term x)) => (smt| (+ $x 1))
>>

example (x : MappedInt) :
    (MappedInt.next x).value = x.value + 1 := by
  crush
```

`crush_map_sort` and `crush_map` solve different problems.
The former chooses the representation of values of a Lean type; the latter
chooses the operation applied to already translated values.
After mapping a custom type to `Int`, its constructors, projections, and
operations still need compatible term lowerings as the example demonstrates.

Both commands resolve the Lean constant where they are written, so the current
namespace and `open` declarations apply, and an unknown name is an error.
The target is emitted verbatim and is not declared.
These commands are therefore appropriate only for solver theory symbols or
sorts already declared elsewhere.
Use a full handler when a fresh declaration is required.

# Pattern-Based Lowerings
%%%
tag := "extending-patterns"
%%%

`register_lowering` pairs a structural Lean expression pattern with an SMT
quotation or a Lean metaprogram. Like replay registrations, each rule is
enclosed in `<< ... >>`:

```lean
open Crush

def loweringAddThree (x : Int) : Int := x + 3

register_lowering term <<
  (loweringAddThree (term x)) => (smt| (+ $x 3))
>>

example (x : Int) : loweringAddThree x = x + 3 := by crush
```

`(smt| ...)` constructs a structured SMT term from symbols, applications,
numerals, Booleans, and strings. `$x` splices an existing `SMT.Term`.
When an `SMT.SSort` is expected, the same quotation constructs a sort and its
splices must be sorts. The final SMT script is sort-checked before solving.
The checker accepts SMT-LIB's n-ary forms, so a lowering may emit
`(+ $x $y $z)`: `+`, `*`, `-`, and `str.++` associate to the left, `=>` to the
right, and `=` and the integer comparisons are chainable.

There are three registration kinds:

* `register_lowering term` matches the translated Lean expression and registers
  a `crush_lower` handler indexed by the pattern's head constant.
* `register_lowering result-type` matches the expression's inferred type and
  registers a `crush_lower_result` handler indexed by the type-family head.
  The right-hand side still produces an SMT term for the original expression.
* `register_lowering sort` matches the Lean type being translated and registers
  a `crush_translate_sort` handler. Its right-hand side produces an SMT sort,
  which is a `.full` encoding, or a `SortEncoding`.

At the root, use a constant such as `Int` or an application such as
`(loweringAddThree (term x))`. Within an application:

* `_` ignores an argument.
* `x` binds the original `Lean.Expr` to `x`.
* `(term x)` calls `ctx.emitTerm` on the captured expression and binds the
  resulting `Crush.SMT.Term` to `x`.
* `(sort α)` checks that the captured expression is a type, calls `ctx.emitSort`,
  and binds the resulting `Crush.SMT.SSort` to `α`.
* `(Constant ...)` matches a nested constant application. Use `(Int)` to match
  the constant `Int` as an argument; a bare argument `Int` would capture it.
* `(term x : Int)` additionally matches the captured expression's inferred
  type. A parameterized type pattern such as `(Family α)` can capture its
  arguments too.

Patterns match exact elaborated application spines, including implicit type
and instance arguments. They do not unfold definitions or compare by
definitional equality. The optional type pattern follows the same structural
rules, with a bare constant interpreted as a nullary type. Captures must have
distinct names. A pattern looks through a variable standing for a shared `let`
value only where it matches a nested application, so other captures keep the
variable and its sharing.
All pattern checks finish before any capture is recursively translated.

The right-hand side can return a pure `SMT.Term`, a `TranslateM SMT.Term`, or a
`TranslateM (Option SMT.Term)` to explicitly decline with `none`. Sort rules
accept the corresponding forms with `SMT.SSort`. Helpers and `do` blocks have
access to the captured values. All three kinds (`term`, `result-type`, and
`sort`) support an optional `with ctx` before `<<` to explicitly bind the
original `TranslationCtx`, exposing its head, arguments, recursive translation
callbacks, and declaration callback. Use it when the RHS refers to the context;
automatic `(term x)` and `(sort α)` captures do not require it. The binder can
have any name distinct from the pattern captures; no context name is introduced
implicitly:

```lean
def loweringAddFour (x : Int) : Int := x + 4

def loweringAddFourTemplate (x : SMT.Term) : SMT.Term :=
  (smt| (+ $x 4))

register_lowering term high with ctx <<
  (loweringAddFour x) => do
    let x ← ctx.emitTerm x
    return loweringAddFourTemplate x
>>

example (x : Int) : loweringAddFour x = x + 4 := by crush
```

An optional numeric priority or `high`/`low` comes after the registration kind,
before any `with` binder. Each command registers one pattern; use multiple
commands for alternatives. Generated handlers use the existing attribute
registries and their ordering, including
the precedence of general `crush_translate` handlers. Constants and helper
names are resolved when the command is elaborated, and registrations persist
across imports.

The fence reserves `>>` inside the right-hand side. Put code that needs that
operator in a named helper. These rules provide concise handler definitions;
they do not prove that the encoding preserves the Lean operation's semantics.

# Targeted Lowerings
%%%
tag := "extending-targeted"
%%%

`@[crush_lower target]` registers a handler only for applications whose head is
`target`.
The handler receives the original Lean arguments and recursive `emitTerm` and
`emitSort` callbacks.
The head and arguments are syntactic and are not weak-head-normalized before
dispatch; use the available `MetaM` operations when a handler needs reduction.
An argument may be a variable standing for a shared `let` value; `ctx.openLet`
replaces it by its value and keeps the variables inside. A handler that declines
is retried with the values substituted, and a subterm it translates that is still
a `let` value translates as that variable.
It returns `some term` when it recognizes an application and `none` to defer:

```lean
open Crush

def clampNonnegative (x : Int) : Int :=
  if x < 0 then 0 else x

@[crush_lower clampNonnegative high]
def lowerClampNonnegative : LoweringHandler := fun ctx => do
  let #[x] := ctx.args | return none
  let sx ← ctx.emitTerm x
  return some (smt| (ite (< $sx 0) 0 $sx))

example (x : Int) (hx : 0 ≤ x) :
    clampNonnegative x = x := by
  crush
```

Multiple handlers may target the same declaration.
As shown by `lowerClampNonnegative`, a numeric priority or `high`/`low` controls
their order in the same style as `simp`.

Unrelated heads never invoke a targeted handler. Use `ctx.declare` when its
encoding needs fresh SMT declarations.

A handler must decline any shape it cannot encode exactly.
In particular, lowerings for overloaded operations should verify argument types
and call `ctx.hasExpectedInstance` with the exact dictionary whose semantics they
implement before assigning a standard typeclass operation its SMT meaning.
`ctx.hasCanonicalInstance` is deprecated: it recognizes only the fixed built-in
operator dictionaries and returns `false` for other operators. Custom lowerings
must use `ctx.hasExpectedInstance` with a `mkConst` expression naming their own
dictionary declaration. Comparing against ambient typeclass synthesis is unsafe:
a higher-priority instance can change the operation's meaning.
`ctx.hasInstanceHead` is available for dependent dictionaries whose proof
parameters make full definitional equality impractical.

# Dependent Result Lowerings
%%%
tag := "extending-result"
%%%

`@[crush_lower_result T]` dispatches on a term's result-family head instead of
its application head.
It first checks the immediate head of the inferred type.
If that type is syntactically a dependent function, it opens the binders and
checks the codomain head.
Named aliases remain separate dispatch keys, so register the alias too when
callers may retain it in the inferred type.
This is useful for generated declarations and lambdas whose head is unstable,
but whose result family is known.
The handler still receives the original term's `ctx.fn` and `ctx.args`; peeled
binders are used only to select the handler.

For a named operation such as `MappedInt.next`, head dispatch is more precise.
Result dispatch is useful for generated functions and dependent results.

The term representation must agree with a sort handler.
Here every `IndexedInt index` is representation-isomorphic to SMT `Int`,
even though the result type depends on the input:

```lean
open Crush

structure IndexedInt (index : Int) where
  value : Int

def indexedInt (index : Int) : IndexedInt index :=
  ⟨index⟩

register_lowering sort << (IndexedInt _) => (smt| Int) >>

register_lowering result-type with ctx <<
  (IndexedInt (term index)) => do
    unless ctx.fn.isConstOf ``indexedInt &&
        ctx.args.size == 1 do
      return none
    return some index
>>

register_lowering term <<
  (IndexedInt.value _ (term value)) => (smt| $value)
>>

example (index : Int) :
    (indexedInt index).value = index := by
  crush
```

The result pattern captures the index from the inferred type. The metaprogram
then accepts only the named constructor function `indexedInt`: an arbitrary
value of `IndexedInt index` need not contain `index`. The pattern syntax matches
the complete inferred type; use the attribute API when a handler needs to open
dependent function binders or reduce the type before matching.

The built-in `Decidable` encoding uses result dispatch.
`Decidable p` and dependent functions ending in it are represented by an
axiomatized singleton SMT sort, matching Lean's proof-irrelevant subsingleton.
Concretely, the lowering emits the equivalent of:

```
(declare-sort Decision 0)
(declare-fun decision () Decision)
(assert (forall ((d Decision)) (= d decision)))
```

Observing the value with `decide p` lowers to `p`; consequently,
`DecidableEq` is observed as SMT equality without encoding the implementation
of a particular decision procedure.
The built-in handler is registered for both `Decidable` and the named
`DecidableEq` alias.

# Declaring SMT Symbols
%%%
tag := "extending-general"
%%%

`ctx.declare` emits declarations once per key and returns the allocated symbol.
This handler gives an opaque Lean function an equally opaque SMT function:

```lean
open Crush

opaque externalToken : Int → Int

@[crush_lower externalToken]
def translateExternalToken :
    LoweringHandler := fun ctx => do
  let .const ``externalToken _ := ctx.fn
    | return none
  let #[x] := ctx.args | return none
  let intSort : SMT.SSort :=
    .app (.symb "Int") #[]
  let fn ← ctx.declare "docs.externalToken"
    "external_token" fun name => do
      return #[.declFun name #[intSort] intSort]
  let sx ← ctx.emitTerm x
  return some (.app (.symb fn) #[sx])

example (x y : Int) (h : x = y) :
    externalToken x = externalToken y := by
  crush
```

# Parameterized Sort Handlers
%%%
tag := "extending-sorts"
%%%

`@[crush_translate_sort]` is the sort-level counterpart to
`@[crush_translate]`.
It can inspect type arguments and look up their sorts with `ctx.emitSort`.
Use `crush_map_sort` when a monomorphic Lean type always maps to one existing
nullary SMT sort.
Use a sort handler when the target sort depends on Lean type arguments, needs
guards, or requires declarations.

A sort handler returns the encoding it chooses, a `SortEncoding`:

* `.sameAs T` encodes the type exactly as `T`: the same sort and the same
  validity predicate, so the values of the two types correspond one to one.
  An alias can delegate to its definition this way, and a one-field wrapper
  to its field.
* `.full s` declares that every value of the SMT sort `s` stands for a value of
  the type, as `crush_map_sort` does. A sort built from a type with a validity
  predicate is not full: `(Array Int Int)` has arrays that no map with `Nat`
  values gives. `Crush.needsWFGuard T` tells whether `T` has such a predicate.
* `.totalMap key value lookup` declares that `m ↦ lookup m` matches the values
  of the type one to one with the functions `key → value`. crush encodes the
  type as `(Array ⟦key⟧ ⟦value⟧)`, where `select a k` reads `lookup m k`, and
  adds the validity predicate itself.

`ctx.emitSort` only looks a sort up, so the result decides the encoding.
A type that a sort handler claims gets none of its built-in encoding: no
selectors, constructors, or validity predicate of its own.

Lean passes values between definitionally equal types, including types that
differ only in an argument such as `Key LeftTag` and `Key RightTag` when both tags
unfold to `Unit`. Operations read values in the encoding of the type they expect.
crush therefore refuses an encoding that gives a sort used by a definitionally
equal type a different meaning: `.full Int` for an alias of `Nat`, because
built-in operations would read its values as natural numbers, or the same new
sort for two aliases of `Nat`. `define-sort` synonyms are expanded first. Two
written forms of one type that should share an encoding can return `.sameAs`
the same type.

A total Lean map is exactly the model provided by SMT Array theory.
The sort rule encodes `TotalMap key value` with `.totalMap`, and term handlers
map lookup and update to `select` and `store`.
When keys or values need a guard, as `Nat` does, a valid array holds a valid
value at every Lean key and one fixed padding value at every other key, so
each map has exactly one array.
Two encodings of definitionally equal types share a sort only when their keys,
values and lookups agree.

In a sort rule, `(smt| ...)` constructs an `SMT.SSort` and `$key` splices a
sort. This also works in helpers with an expected `SMT.SSort` type, including
indexed sorts such as `(smt| (_ BitVec 8))`. Without an expected sort type,
quotations continue to construct `SMT.Term` values.

```lean
open Crush

structure TotalMap (κ ν : Type) where
  fn : κ → ν

namespace TotalMap

def get {κ ν : Type}
    (m : TotalMap κ ν) (k : κ) : ν :=
  m.fn k

def set {κ ν : Type} [DecidableEq κ]
    (m : TotalMap κ ν)
    (k : κ) (v : ν) : TotalMap κ ν :=
  ⟨fun k' => if k' = k then v else m.fn k'⟩

end TotalMap

def totalMapLookup (key value : Lean.Expr) : Lean.Expr :=
  Lean.mkApp2 (Lean.mkConst ``TotalMap.get) key value

register_lowering sort <<
  (TotalMap key value) =>
    let lookup := totalMapLookup key value
    SortEncoding.totalMap key value lookup
>>

-- Whether `TotalMap key value` uses this encoding.
def totalMapEncoded (key value : Lean.Expr) :
    TranslateM Bool := do
  let map :=
    Lean.mkApp2 (Lean.mkConst ``TotalMap) key value
  let lookup := totalMapLookup key value
  return (← totalMapEncoding? map lookup).isSome

@[crush_lower TotalMap.get]
def translateTotalMapGet :
    TranslationHandler := fun ctx => do
  let #[keyTy, valueTy, map, key] := ctx.args
    | return none
  unless ← totalMapEncoded keyTy valueTy do
    return none
  let smap ← ctx.emitTerm map
  let skey ← ctx.emitTerm key
  return some (smt| (select $smap $skey))

@[crush_lower TotalMap.set]
def translateTotalMapSet :
    TranslationHandler := fun ctx => do
  let #[keyTy, valueTy, _, map, key, value] := ctx.args
    | return none
  unless ← totalMapEncoded keyTy valueTy do
    return none
  let smap ← ctx.emitTerm map
  let skey ← ctx.emitTerm key
  let svalue ← ctx.emitTerm value
  return some (smt| (store $smap $skey $svalue))

example (m : TotalMap Int Int) (k value : Int) :
    TotalMap.get (TotalMap.set m k value) k = value := by
  crush

example (m : TotalMap Nat Int) (k j : Nat) (value : Int)
    (h : k ≠ j) :
    TotalMap.get (TotalMap.set m k value) j =
      TotalMap.get m j := by
  crush
```

Operation lowerings must agree with the selected representation.
`totalMapEncoding? ty lookup` confirms that `ty` uses a total-map encoding with
that lookup and returns its key and value sorts, key guard and padding value.
Given valid inputs, a lowering must build a valid array: a valid value at every
Lean key and the padding value at every other key. `select`, and `store` at a
Lean key with a valid value, meet this. A constant array meets it only when
every SMT key stands for a Lean key or the constant is the padding value.
A map whose value type contains the map itself, such as a tree whose children
are a `TotalMap Nat Tree`, makes that datatype opaque.

# Extending Finite Arrays
%%%
tag := "extending-arrays"
%%%

Downstream Array operations can reuse lean-crush's canonical finite-array
representation through `withFiniteArray`.
The callback receives a let-bound Array value, its logical length, its SMT array
data, and a constructor helper:

```lean
open Crush

def overwriteFirst {α : Type}
    (xs : Array α) (value : α) : Array α :=
  xs.setIfInBounds 0 value

@[crush_lower overwriteFirst]
def lowerOverwriteFirst : LoweringHandler := fun ctx => do
  let #[elem, xs, value] := ctx.args | return none
  let svalue ← ctx.emitTerm value
  withFiniteArray ctx elem xs fun view => do
    let data := (smt| (store $(view.data) 0 $svalue))
    let updated := view.mkValue view.length data
    return (smt| (ite (> $(view.length) 0)
      $updated $(view.value)))

example (xs : Array Int) (value : Int) (_h : 0 < xs.size) :
    (overwriteFirst xs value)[0]! = value := by
  crush
```

`withFiniteArray` returns `none` if a custom sort handler selected another
representation.
It also inserts an SMT `let`, preventing repeated selectors from duplicating a
nested update term.

# Soundness Checklist
%%%
tag := "extending-soundness"
%%%

Before registering a lowering:

* Match the complete elaborated argument spine, including type and instance
  arguments.
* Check overloaded instances rather than assuming they are canonical.
* Recurse through `ctx.emitTerm` and `ctx.emitSort`.
* Verify operand sorts and return `none` for unsupported types or
  representations.
* Use `ctx.declare` for fresh SMT symbols.
* Preserve Lean's behavior at boundary cases such as division by zero and
  out-of-bounds indexing.
* Add a negative regression demonstrating that the encoding cannot prove an
  arbitrary result.

Under `crush.trust "reconstruct"`, Lean checks the final proof, but an incorrect
lowering still causes confusing failures.
Under the default trust policy, translation correctness is part of the trusted
translation boundary, including custom term and sort handlers. Registration
does not supply a kernel-checked proof that a lowering preserves Lean semantics.

# Extending Checked Reconstruction
%%%
tag := "extending-reconstruction"
%%%

When SMT returns `unsat` but core reconstruction needs a domain theorem,
register it with `@[crush_reconstruct]`:

```lean
inductive Phase where
  | initial
  | next (previous : Phase)

def Advances (source target : Phase) : Prop :=
  target = .next source

@[crush_reconstruct]
theorem advancesNext (phase : Phase) :
    Advances phase (.next phase) :=
  rfl

set_option crush.trust "reconstruct" in
example (phase : Phase) :
    Advances phase (.next phase) := by
  crush d[Advances]
```

Registered theorems participate in bounded backward proof search.
The search uses a structural index to match their conclusion against the current
reconstruction goal,
solves their premises with the core-restricted Lean finishers, and checks the
resulting term with Lean's kernel.
It is datatype-independent, so downstream libraries can register bridge lemmas
for their own inductive types and relations without adding those rules wholesale
to `grind`.

This attribute does not send a theorem to SMT.
If the solver also needs the fact, pass it to `crush [...]`, expose equations
with `@[crush_unfold]`, or define a lowering as described above.

Use a local attribute when the theorem should affect only one section:

```lean
theorem initialAdvances :
    Advances .initial (.next .initial) :=
  rfl

attribute [local crush_reconstruct] initialAdvances
```

Unlike `with [advancesNext phase]`, the registered theorem is matched lazily
against reconstruction goals and can be applied at different arguments.
Unlike `using`, it supplies a declarative rule rather than a complete tactic
script.

# Extending Alethe Replay
%%%
tag := "extending-alethe"
%%%

Alethe replay has two extension layers:

1. certificate terms are decoded back into Lean expressions;
2. certificate inference rules are proved from their replayed premises.

The `register_crush_replay term` and `register_crush_replay rule` commands
extend these layers without requiring Lean metaprogramming.
Trust mode does not replay a certificate. Alethe reconstruction must decode
every relevant certificate term and construct a proof for every inference;
core reconstruction does not use these registrations.

A term registration is an inverse translation: use it when a custom lowering
introduces an SMT operator that may appear in the certificate.
A rule registration is a proof procedure: use it when terms already decode but
one named Alethe inference is unsupported.
Adding one does not substitute for the other.

## Replay DSL Syntax

The command forms are shown below. Square brackets denote optional syntax,
braces denote repetition, and quoted tokens are literal. `lean-term` and
`tactic-sequence` are ordinary Lean syntax; `priority` is `low`, `high`, or a
natural number.

```
term-registration ::=
  "register_crush_replay" "term" [priority] "<<"
    term-pattern {"|" term-pattern}
    "=>" lean-term ">>"

rule-registration ::=
  "register_crush_replay" "rule" [priority] "<<"
    rule-pattern {"|" rule-pattern}
    ["if" lean-term]
    "=>" "by" tactic-sequence ">>"

term-pattern ::=
    "(" symbol {expr-pattern} ")"
  | "(" "(" "_" symbol {sexp-pattern} ")" {expr-pattern} ")"

rule-pattern ::= "(" symbol {sexp-pattern} ")"
symbol       ::= identifier | string-literal
```

An ordinary term pattern matches an SMT operator whose arguments have already
been decoded to Lean expressions.
The `(_ operator indices...)` form additionally matches an indexed SMT
identifier, while a rule pattern matches an Alethe rule name and its raw
`:args`.
Decoded argument patterns (`expr-pattern`) are `_`, `..`, `(term x)`, or
`(term x : T)`. Raw patterns (`sexp-pattern`) also support literal matches,
nested lists, and the metadata captures described below.
`..` is permitted only as the final pattern in an argument list.
Every capture name must occur once per alternative, and all `|` alternatives
must bind the same names.
Only rule registrations accept an `if` condition, and only their right-hand
side is a tactic script.
The outer `<< ... >>` fence reserves `>>` as its closing delimiter, and `=>`
separates a rule condition from its tactic. Define a named Lean value when a
condition itself would otherwise need either token.

## Define an Inverse Term

The following lowering emits `((_ divisible 3) value)`.
The inverse registration also accepts `(divisible 3 value)`, the normalized
form that cvc5 may use in a certificate:

```lean
open Lean Meta
open Crush Crush.Alethe Crush.SMT

def MultipleOfThree (value : Int) : Prop :=
  value % 3 = 0

@[crush_lower MultipleOfThree]
def lowerMultipleOfThree : LoweringHandler := fun ctx => do
  let #[value] := ctx.args | return none
  return some
    (.app (.indexed "divisible" #[.inr 3])
      #[← ctx.emitTerm value])

register_crush_replay term <<
  ((_ divisible (int divisor)) (term value : Int)) |
  (divisible (term divisor : Int) (term value : Int)) =>
    value % divisor = 0
>>
```

The raw pattern language provides:

* `_` for one ignored item and a final `..` for the remaining items;
* bare symbols, numerals, and strings for exact matches;
* `(sexp x)` for a raw `Sexp`;
* `(term x)` for a decoded Lean expression;
* `(term x : T)` for a decoded expression whose Lean type is definitionally
  equal to `T`;
* `(nat x)`, `(int x)`, `(string x)`, and `(atom x)` for parsed raw values;
* `(sort x)` for a decoded SMT sort and `(prop x)` for a decoded proposition.

Unlike lowering patterns, a bare symbol here is an exact match, not an
expression capture. Type annotations are Lean types checked by definitional
equality, rather than the structural type patterns used by `register_lowering`.

`nat` and `int` parse certificate metadata directly.
They are not abbreviations for typed `term` captures.
For example, `(nat width)` parses a raw decimal width as a Lean `Nat`, whereas
`(term width : Nat)` asks the certificate term decoder to reconstruct a
Nat-valued SMT term.

Built-in term decoding runs before custom registrations.
Use `register_crush_replay term high`, `low`, or a numeric priority when
multiple custom registrations can match the same operator.
The right-hand side is type-checked, but Crush cannot infer whether it is the
intended inverse of a custom lowering.
An inaccurate inverse causes source-assumption bridging or later replay steps
to fail; it is never accepted in place of a kernel-checked proof.

### Parametric Type Guards

A replay type guard can use a hole to accept any bitwidth:

```lean
def replayBitwiseAnd {n : Nat}
    (x y : BitVec n) : BitVec n := x &&& y

register_crush_replay term <<
  (docs_bvand (term x : BitVec _) (term y : BitVec _)) =>
    replayBitwiseAnd x y
>>
```

The two holes are independent; RHS elaboration enforces equal widths through
the helper's type. `BitVec n` does not introduce a new capture named `n`: that
name must already be in scope, for example from an earlier `(nat n)` index
capture. A polymorphic helper makes the inferred width available in its body.

## Register an Inference Rule

A rule pattern matches the Alethe rule name followed by its raw `:args`:

```lean
register_crush_replay rule low <<
  (docs_arith_commute
    (term left : Int) (term right : Int)) |
  (docs_arith_swap (term left : Int) (term right : Int)) =>
    by omega
>>
```

The right-hand side is an ordinary Lean tactic script.
Its goal is the decoded conclusion of that certificate step.
The tactic first receives the step's replayed premises and pattern captures.
If needed, it retries with the enclosing subproof's facts. Unrelated hypotheses
from the user's theorem remain unavailable. Failure delegates to the next
registration.

The synthetic rule `assume` validates a decoded SMT assumption against its
source Lean fact. A `subproof` rule can normalize the implication produced when
an anchor discharges its local assumptions. Both use the same registration API.

Alternatives and captures follow the same rules as term registrations.
Use `register_crush_replay rule high`, `low`, or a numeric priority to control
dispatch.
Exact-rule handlers run before wildcard low-level handlers.

Append `if condition` when matching the certificate syntax alone is not enough.
The condition is a metaprogrammed dispatch guard, not a Lean proposition:

```lean
structure ReplayStringBindingIs where
  name : Name
  expected : String

instance : ReplayCondition ReplayStringBindingIs where
  check condition ctx := do
    let captured := ctx.binding? condition.name
    let some (.lit (.strVal value)) := captured
      | return false
    return value == condition.expected

def docsEnabledReplay : ReplayStringBindingIs where
  name := `mode
  expected := "enabled"

register_crush_replay rule low <<
  (docs_conditional_rule (atom mode) ..)
    if docsEnabledReplay =>
    by exact True.intro
>>
```

`ReplayCondition α` defines `check : α → ReplayRuleContext → MetaM Bool`.
The guard runs after the pattern has matched, so it can inspect the target,
premises, raw arguments, and named captures through `ctx.binding?`.
It runs without retaining metavariable-state changes.
Returning `false` delegates to the next registration; an exception reports a
broken condition.
When a registration has several `|` alternatives, the condition applies to all
of them.
A callback of type `ReplayConditionHandler` can be used directly through the
built-in instance.

Every proof returned by a rule registration is checked against the step target
with `Lean.Kernel.check`.
Declarations generated while the tactic runs are checked recursively as well.
A failed check is an error, not a replay miss.

## Low-Level Handlers

Use attributes when matching requires arbitrary metaprogramming:

```lean
@[crush_replay "docs.zero"]
def replayDocsZero : ReplayTermHandler := fun ctx => do
  let #[] := ctx.indices | return none
  let #[] := ctx.args | return none
  return some (Lean.toExpr (0 : Int))

@[crush_replay_rule "docs_rule" low]
def replayDocsRule : ReplayRuleHandler := fun ctx => do
  unless ctx.args.isEmpty do return none
  ctx.runTacticWithScopeFallback (← `(tactic| grind))
```

A `ReplayTermContext` exposes `head`, raw `indices`, and recursively decoded
`args`.
A `ReplayRuleContext` additionally exposes the step target, clause literals,
replayed premises, raw rule arguments, term/sort decoders, and enclosing
subproof facts.
Returning `none` delegates to the next handler.
`runTactic` uses only ordinary premises; `runTacticWithScopeFallback` retries
with enclosing subproof facts when the certificate rule requires them.

Prefer the `register_crush_replay` pattern DSL for a fixed certificate shape.
Use `@[crush_replay]` or `@[crush_replay_rule]` only when matching requires
recursive inspection, dynamic operator selection, or custom metavariable
control.

## Test Term Decoding

A solver may simplify away a custom operator. For deterministic decoding tests,
construct a `TermCtx` with its symbol map and registered decoders, then call
`Crush.Alethe.toExpr?` on each accepted spelling. Executable examples are in
[Test/AletheExtension.lean](https://github.com/AD1024/lean-crush/blob/main/Test/AletheExtension.lean).
Pair these checks with a live certificate test:

## Require Alethe in an Integration Test

Run a symbolic theorem with cvc5 and Alethe-only reconstruction.
Using `"auto"` here is insufficient because core-directed reconstruction could
hide a broken replay registration:

```lean
section

set_option crush.backend "cvc5"
set_option crush.trust "reconstruct"
set_option crush.reconstruct "alethe"
set_option crush.timeout 10

theorem customDivisibilityReplay (x : Int)
    (hx : MultipleOfThree x) :
    ¬x % 3 ≠ 0 := by
  crush

#print axioms customDivisibilityReplay

end
```

The theorem must elaborate without `Crush.crushSorry` in the `#print axioms`
output.
Use symbolic operands and a property that depends on the custom operator;
the solver may simplify away operators on closed inputs. The Alethe-only policy
above disables Lean's early proof shortcut, so a successful test must replay a
certificate.

The complete executable tests, including alternatives, priorities, context
isolation, compatibility, and kernel rejection, are in
[Test/AletheExtension.lean](https://github.com/AD1024/lean-crush/blob/main/Test/AletheExtension.lean).

## Diagnose Replay Failures

Use the {ref "troubleshooting-reconstruction"}[reconstruction diagnostics] to
distinguish missing certificates, term decoding, rule replay, and invalid proof
terms. The built-in handlers in
[ArithmeticRules.lean](https://github.com/AD1024/lean-crush/blob/main/Crush/Solver/Alethe/ArithmeticRules.lean)
and [ReplayRules.lean](https://github.com/AD1024/lean-crush/blob/main/Crush/Solver/Alethe/ReplayRules.lean)
use the same extension interface.
