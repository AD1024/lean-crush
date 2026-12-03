import Lean

/-!
# SMT-LIB 2.6 Abstract Syntax

Sorts, terms, attributes, and commands form the target IR shared by translation,
printing, and solver-output handling. Named annotations preserve unsat-core provenance.
The IR includes native higher-order lambdas as well as first-order forms;
defunctionalization removes function syntax before emission when that mode is selected.
`SSort` avoids Lean's `Sort` keyword, and the separate checker validates sort consistency.
-/

open Lean

namespace Crush.SMT

/-- An SMT identifier: a plain symbol or an indexed identifier `(_ s i₀ i₁ …)`. -/
inductive Ident where
  | symb    : String → Ident
  | indexed : String → Array (String ⊕ Nat) → Ident
  deriving BEq, Inhabited, Repr

/-- An SMT sort: a bound variable (only inside `define-sort`) or an applied sort
constructor `(S s₀ … sₙ)`. Nullary constructors render as bare symbols. -/
inductive SSort where
  | bvar : Nat → SSort
  | app  : Ident → Array SSort → SSort
  deriving BEq, Inhabited, Repr

/-- Literal constants. `TODO(reals/floats)` tracked in the implementation plan. -/
inductive Literal where
  | str    : String → Literal
  | num    : Nat → Literal
  | bitvec : (width : Nat) → (value : Nat) → Literal
  | bool   : Bool → Literal
  deriving BEq, Inhabited, Repr

mutual
  /-- SMT terms. De Bruijn indices are used for `forall`/`exists`/`let`-bound
  variables (`bvar`). Free symbols are `app`s with an empty argument array. -/
  inductive Term where
    | lit     : Literal → Term
    | bvar    : Nat → Term
    | app     : Ident → Array Term → Term
    | letE    : Array (String × Term) → Term → Term
    | forallE : Array (String × SSort) → Term → Term
    | existsE : Array (String × SSort) → Term → Term
    /-- A higher-order `lambda` term. Only legal for HO-capable backends under a
        `HO_`-prefixed logic (see `Crush/Translation/HOEncoding.lean`); the
        `defunctionalize` mode never produces one. -/
    | lam     : Array (String × SSort) → Term → Term
    | annot   : Term → Array Attr → Term
    deriving Inhabited, Repr

  /-- SMT-LIB `:keyword value` attributes (used for `:named`, patterns, etc.). -/
  inductive Attr where
    | named   : String → Attr
    | pattern : Array Term → Attr
    | keyword : String → Option String → Attr
    deriving Inhabited, Repr
end

/-- A datatype constructor declaration with its selectors. -/
structure CtorDecl where
  name     : String
  /-- `(selectorName, selectorSort)` pairs. -/
  selDecls : Array (String × SSort)
  deriving Inhabited, Repr

/-- A (possibly parametric) datatype body. -/
structure DatatypeDecl where
  params : Array String := #[]
  ctors  : Array CtorDecl
  deriving Inhabited, Repr

/-- One function in an SMT-LIB `define-funs-rec` command. -/
structure FunDef where
  name    : String
  args    : Array (String × SSort)
  resSort : SSort
  body    : Term
  deriving Inhabited, Repr

/-- Top-level SMT-LIB commands we can emit. -/
inductive Command where
  | setLogic   : String → Command
  | setOption  : String → String → Command
  | declSort   : (name : String) → (arity : Nat) → Command
  | defSort    : (name : String) → (params : Array String) → (body : SSort) → Command
  | declFun    : (name : String) → (argSorts : Array SSort) → (resSort : SSort) → Command
  | defFun     : (rec_ : Bool) → (name : String) → (args : Array (String × SSort)) →
                   (resSort : SSort) → (body : Term) → Command
  | defFunsRec : Array FunDef → Command
  | declDatatypes : Array (String × Nat × DatatypeDecl) → Command
  | assert     : Term → Command
  | checkSat   : Command
  | getModel   : Command
  | getProof   : Command
  | getUnsatCore : Command
  | echo       : String → Command
  | exit       : Command
  deriving Inhabited, Repr

/-- Convenience: apply a symbol by name. -/
def Term.symbApp (s : String) (args : Array Term) : Term := .app (.symb s) args

/-- Convenience: a nullary symbol reference. -/
def Term.const (s : String) : Term := .app (.symb s) #[]

/-- Whether `t` mentions the symbol `name`, including in patterns. -/
partial def Term.mentions (name : String) : Term → Bool
  | .app (.symb s) args => s == name || args.any (Term.mentions name)
  | .app _ args => args.any (Term.mentions name)
  | .letE bindings body => bindings.any (·.2.mentions name) || body.mentions name
  | .forallE _ body | .existsE _ body | .lam _ body => body.mentions name
  | .annot t attrs => t.mentions name || attrs.any fun
      | .pattern ps => ps.any (Term.mentions name)
      | _ => false
  | .lit _ | .bvar _ => false

end Crush.SMT
