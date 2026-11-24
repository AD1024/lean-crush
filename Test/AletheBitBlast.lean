import Crush

/-!
Checked replay of cvc5's bit-blasted addition, multiplication and equality. The steps
below are cvc5 1.3.4 certificate steps with their `:named` subterms expanded.
-/

open Lean Meta Elab Tactic Crush Crush.Alethe

namespace AletheBitBlast

/-- Decode `clause` over `x y : BitVec w` (or `type`) and run the registered handlers for
`rule`. Returns whether a proof of the decoded step came back. -/
def replayStep (w : Nat) (rule clause : String) (type? : Option Expr := none) :
    TacticM Bool := do
  let some (term, _) := SMT.parseSexp clause | throwError "unparsable test step"
  let type := type?.getD (mkApp (mkConst ``BitVec) (mkNatLit w))
  withLocalDeclD `x type fun x => withLocalDeclD `y type fun y => do
    let symbols : Std.HashMap String Expr := ((∅ : Std.HashMap String Expr).insert "x_0" x).insert "y_1" y
    let ctx : TermCtx := { symbols, named := {} }
    let some target ← toExpr? ctx 64 term | throwError "undecodable test step"
    let registry ← getReplayRuleHandlers
    let some proof ← runReplayRuleHandlers registry {
        stepId := "test"
        rule
        target
        targetLiterals := #[target]
        premises := #[]
        args := #[]
        decodeTerm := fun _ => pure none
        decodeSort := fun _ => pure none
        toProp := pure }
      | return false
    unless ← isDefEq (← inferType proof) target do
      throwError "the replayed proof does not prove the step"
    return true

def addStep : String := r#"
(= (bvadd (@bbterm ((_ @bit_of 0) x_0) ((_ @bit_of 1) x_0) ((_ @bit_of 2) x_0) ((_ @bit_of 3)
x_0)) (@bbterm ((_ @bit_of 0) y_1) ((_ @bit_of 1) y_1) ((_ @bit_of 2) y_1) ((_ @bit_of 3) y_1)))
(@bbterm (xor (xor ((_ @bit_of 0) x_0) ((_ @bit_of 0) y_1)) false) (xor (xor ((_ @bit_of 1) x_0)
((_ @bit_of 1) y_1)) (or (and ((_ @bit_of 0) x_0) ((_ @bit_of 0) y_1)) (and (xor ((_ @bit_of 0)
x_0) ((_ @bit_of 0) y_1)) false))) (xor (xor ((_ @bit_of 2) x_0) ((_ @bit_of 2) y_1)) (or (and
((_ @bit_of 1) x_0) ((_ @bit_of 1) y_1)) (and (xor ((_ @bit_of 1) x_0) ((_ @bit_of 1) y_1)) (or
(and ((_ @bit_of 0) x_0) ((_ @bit_of 0) y_1)) (and (xor ((_ @bit_of 0) x_0) ((_ @bit_of 0) y_1))
false))))) (xor (xor ((_ @bit_of 3) x_0) ((_ @bit_of 3) y_1)) (or (and ((_ @bit_of 2) x_0) ((_
@bit_of 2) y_1)) (and (xor ((_ @bit_of 2) x_0) ((_ @bit_of 2) y_1)) (or (and ((_ @bit_of 1) x_0)
((_ @bit_of 1) y_1)) (and (xor ((_ @bit_of 1) x_0) ((_ @bit_of 1) y_1)) (or (and ((_ @bit_of 0)
x_0) ((_ @bit_of 0) y_1)) (and (xor ((_ @bit_of 0) x_0) ((_ @bit_of 0) y_1)) false)))))))))
"#

def mulStep : String := r#"
(= (bvmul (@bbterm ((_ @bit_of 0) x_0) ((_ @bit_of 1) x_0) ((_ @bit_of 2) x_0)) (@bbterm ((_
@bit_of 0) y_1) ((_ @bit_of 1) y_1) ((_ @bit_of 2) y_1))) (@bbterm (and ((_ @bit_of 0) y_1) ((_
@bit_of 0) x_0)) (xor (xor (and ((_ @bit_of 0) y_1) ((_ @bit_of 1) x_0)) (and ((_ @bit_of 1)
y_1) ((_ @bit_of 0) x_0))) false) (xor (xor (xor (xor (and ((_ @bit_of 0) y_1) ((_ @bit_of 2)
x_0)) (and ((_ @bit_of 1) y_1) ((_ @bit_of 1) x_0))) (or (and (and ((_ @bit_of 0) y_1) ((_
@bit_of 1) x_0)) (and ((_ @bit_of 1) y_1) ((_ @bit_of 0) x_0))) (and (xor (and ((_ @bit_of 0)
y_1) ((_ @bit_of 1) x_0)) (and ((_ @bit_of 1) y_1) ((_ @bit_of 0) x_0))) false))) (and ((_
@bit_of 2) y_1) ((_ @bit_of 0) x_0))) false)))
"#

/-- Operands decoded as bit lists with constant bits (`x &&& 1`, `y &&& 1`). -/
def maskedMulStep : String := r#"
(= (bvmul (@bbterm ((_ @bit_of 0) x_0) false false) (@bbterm ((_ @bit_of 0) y_1) false false))
(@bbterm (and ((_ @bit_of 0) y_1) ((_ @bit_of 0) x_0)) (xor (xor (and ((_ @bit_of 0) y_1) false)
(and false ((_ @bit_of 0) x_0))) false) (xor (xor (xor (xor (and ((_ @bit_of 0) y_1) false) (and
false false)) (or (and (and ((_ @bit_of 0) y_1) false) (and false ((_ @bit_of 0) x_0))) (and
(xor (and ((_ @bit_of 0) y_1) false) (and false ((_ @bit_of 0) x_0))) false))) (and false ((_
@bit_of 0) x_0))) false)))
"#

/-- Bit 0 with carry-in `true`: false, so the step must decline. -/
def wrongAddStep : String := r#"
(= (bvadd (@bbterm ((_ @bit_of 0) x_0) ((_ @bit_of 1) x_0) ((_ @bit_of 2) x_0) ((_ @bit_of 3)
x_0)) (@bbterm ((_ @bit_of 0) y_1) ((_ @bit_of 1) y_1) ((_ @bit_of 2) y_1) ((_ @bit_of 3) y_1)))
(@bbterm (xor (xor ((_ @bit_of 0) x_0) ((_ @bit_of 0) y_1)) true) (xor (xor ((_ @bit_of 1) x_0)
((_ @bit_of 1) y_1)) (or (and ((_ @bit_of 0) x_0) ((_ @bit_of 0) y_1)) (and (xor ((_ @bit_of 0)
x_0) ((_ @bit_of 0) y_1)) false))) (xor (xor ((_ @bit_of 2) x_0) ((_ @bit_of 2) y_1)) (or (and
((_ @bit_of 1) x_0) ((_ @bit_of 1) y_1)) (and (xor ((_ @bit_of 1) x_0) ((_ @bit_of 1) y_1)) (or
(and ((_ @bit_of 0) x_0) ((_ @bit_of 0) y_1)) (and (xor ((_ @bit_of 0) x_0) ((_ @bit_of 0) y_1))
false))))) (xor (xor ((_ @bit_of 3) x_0) ((_ @bit_of 3) y_1)) (or (and ((_ @bit_of 2) x_0) ((_
@bit_of 2) y_1)) (and (xor ((_ @bit_of 2) x_0) ((_ @bit_of 2) y_1)) (or (and ((_ @bit_of 1) x_0)
((_ @bit_of 1) y_1)) (and (xor ((_ @bit_of 1) x_0) ((_ @bit_of 1) y_1)) (or (and ((_ @bit_of 0)
x_0) ((_ @bit_of 0) y_1)) (and (xor ((_ @bit_of 0) x_0) ((_ @bit_of 0) y_1)) false)))))))))
"#

/-- An adder's output compared with a constant. -/
def sumEqStep : String := r#"
(= (= (@bbterm (xor (xor ((_ @bit_of 0) x_0) ((_ @bit_of 0) y_1)) false) (xor (xor ((_ @bit_of
1) x_0) ((_ @bit_of 1) y_1)) (or (and ((_ @bit_of 0) x_0) ((_ @bit_of 0) y_1)) (and (xor ((_
@bit_of 0) x_0) ((_ @bit_of 0) y_1)) false))) (xor (xor ((_ @bit_of 2) x_0) ((_ @bit_of 2) y_1))
(or (and ((_ @bit_of 1) x_0) ((_ @bit_of 1) y_1)) (and (xor ((_ @bit_of 1) x_0) ((_ @bit_of 1)
y_1)) (or (and ((_ @bit_of 0) x_0) ((_ @bit_of 0) y_1)) (and (xor ((_ @bit_of 0) x_0) ((_
@bit_of 0) y_1)) false))))) (xor (xor ((_ @bit_of 3) x_0) ((_ @bit_of 3) y_1)) (or (and ((_
@bit_of 2) x_0) ((_ @bit_of 2) y_1)) (and (xor ((_ @bit_of 2) x_0) ((_ @bit_of 2) y_1)) (or (and
((_ @bit_of 1) x_0) ((_ @bit_of 1) y_1)) (and (xor ((_ @bit_of 1) x_0) ((_ @bit_of 1) y_1)) (or
(and ((_ @bit_of 0) x_0) ((_ @bit_of 0) y_1)) (and (xor ((_ @bit_of 0) x_0) ((_ @bit_of 0) y_1))
false)))))))) (@bbterm false false false false)) (and (= (xor (xor ((_ @bit_of 0) x_0) ((_
@bit_of 0) y_1)) false) false) (= (xor (xor ((_ @bit_of 1) x_0) ((_ @bit_of 1) y_1)) (or (and
((_ @bit_of 0) x_0) ((_ @bit_of 0) y_1)) (and (xor ((_ @bit_of 0) x_0) ((_ @bit_of 0) y_1))
false))) false) (= (xor (xor ((_ @bit_of 2) x_0) ((_ @bit_of 2) y_1)) (or (and ((_ @bit_of 1)
x_0) ((_ @bit_of 1) y_1)) (and (xor ((_ @bit_of 1) x_0) ((_ @bit_of 1) y_1)) (or (and ((_
@bit_of 0) x_0) ((_ @bit_of 0) y_1)) (and (xor ((_ @bit_of 0) x_0) ((_ @bit_of 0) y_1))
false))))) false) (= (xor (xor ((_ @bit_of 3) x_0) ((_ @bit_of 3) y_1)) (or (and ((_ @bit_of 2)
x_0) ((_ @bit_of 2) y_1)) (and (xor ((_ @bit_of 2) x_0) ((_ @bit_of 2) y_1)) (or (and ((_
@bit_of 1) x_0) ((_ @bit_of 1) y_1)) (and (xor ((_ @bit_of 1) x_0) ((_ @bit_of 1) y_1)) (or (and
((_ @bit_of 0) x_0) ((_ @bit_of 0) y_1)) (and (xor ((_ @bit_of 0) x_0) ((_ @bit_of 0) y_1))
false))))))) false)))
"#

/-- A constant compared with a bit list. -/
def constEqStep : String := r#"
(= (= (@bbterm true false false false) (@bbterm ((_ @bit_of 0) x_0) false false false)) (and (=
true ((_ @bit_of 0) x_0)) (= false false) (= false false) (= false false)))
"#

/-- `constEqStep` with its first bit equation negated: false, so it must decline. -/
def wrongEqStep : String := r#"
(= (= (@bbterm true false false false) (@bbterm ((_ @bit_of 0) x_0) false false false)) (and (=
false ((_ @bit_of 0) x_0)) (= false false) (= false false) (= false false)))
"#

/-- Bit equations over bits of the compound operand `x &&& y`. -/
def andEqStep : String := r#"
(= (= (bvand x_0 y_1) y_1) (and (= ((_ @bit_of 0) (bvand x_0 y_1)) ((_ @bit_of 0) y_1)) (= ((_
@bit_of 1) (bvand x_0 y_1)) ((_ @bit_of 1) y_1)) (= ((_ @bit_of 2) (bvand x_0 y_1)) ((_ @bit_of
2) y_1)) (= ((_ @bit_of 3) (bvand x_0 y_1)) ((_ @bit_of 3) y_1))))
"#

/-- An adder over bits of the compound operand `x &&& y`. -/
def andAddStep : String := r#"
(= (bvadd (bvand x_0 y_1) y_1) (@bbterm (xor (xor ((_ @bit_of 0) (bvand x_0 y_1)) ((_ @bit_of 0)
y_1)) false) (xor (xor ((_ @bit_of 1) (bvand x_0 y_1)) ((_ @bit_of 1) y_1)) (or (and ((_ @bit_of
0) (bvand x_0 y_1)) ((_ @bit_of 0) y_1)) (and (xor ((_ @bit_of 0) (bvand x_0 y_1)) ((_ @bit_of 0)
y_1)) false))) (xor (xor ((_ @bit_of 2) (bvand x_0 y_1)) ((_ @bit_of 2) y_1)) (or (and ((_
@bit_of 1) (bvand x_0 y_1)) ((_ @bit_of 1) y_1)) (and (xor ((_ @bit_of 1) (bvand x_0 y_1)) ((_
@bit_of 1) y_1)) (or (and ((_ @bit_of 0) (bvand x_0 y_1)) ((_ @bit_of 0) y_1)) (and (xor ((_
@bit_of 0) (bvand x_0 y_1)) ((_ @bit_of 0) y_1)) false)))))))
"#

/-- Bit equations of `x = y` over symbols. -/
def symbolEqStep : String := r#"
(= (= x_0 y_1) (and (= ((_ @bit_of 0) x_0) ((_ @bit_of 0) y_1)) (= ((_ @bit_of 1) x_0) ((_
@bit_of 1) y_1))))
"#

abbrev Word := BitVec 2

-- An alias of `BitVec 2` replays like `BitVec 2`.
example : True := by
  run_tac do
    unless ← replayStep 2 "bv_bitblast_step_bvequal" symbolEqStep do
      throwError "the symbol equality step was not replayed"
    unless ← replayStep 2 "bv_bitblast_step_bvequal" symbolEqStep (some (mkConst ``Word)) do
      throwError "the equality step over an alias was not replayed"
  trivial

-- Bit projection is linear in the DAG: a 64-deep shared `v &&& v` and a 4096-bit list.
example : True := by
  run_tac do
    let w := mkNatLit 8
    withLocalDeclD `x (mkApp (mkConst ``BitVec) w) fun x => do
      let mut v := x
      for _ in [:64] do
        v := mkApp3 (mkConst ``BitVec.and) w v v
      discard <| (BitBlastRules.bitOf w v 0).run' {}
    let n := 4096
    let bits := (List.range n).map fun i => mkConst (if i % 3 == 0 then ``true else ``false)
    let list ← mkListLit (mkConst ``Bool) bits
    let vec := mkApp (mkConst ``BitVec.ofBoolListLE) list
    let wide := mkNatLit n
    let run : BitBlastRules.ReifyM Unit := do
      for k in [:n] do
        discard <| BitBlastRules.bitOf wide vec k
    run.run' {}
  trivial

example : True := by
  run_tac do
    unless ← replayStep 4 "bv_bitblast_step_bvequal" andEqStep do
      throwError "the compound-operand equality step was not replayed"
    unless ← replayStep 3 "bv_bitblast_step_bvadd" andAddStep do
      throwError "the compound-operand addition step was not replayed"
    unless ← replayStep 4 "bv_bitblast_step_bvequal" sumEqStep do
      throwError "the sum equality step was not replayed"
    unless ← replayStep 4 "bv_bitblast_step_bvequal" constEqStep do
      throwError "the constant equality step was not replayed"
    if ← replayStep 4 "bv_bitblast_step_bvequal" wrongEqStep then
      throwError "a wrong equality step was replayed"
    unless ← replayStep 4 "bv_bitblast_step_bvadd" addStep do
      throwError "the addition step was not replayed"
    unless ← replayStep 3 "bv_bitblast_step_bvmult" mulStep do
      throwError "the multiplication step was not replayed"
    unless ← replayStep 3 "bv_bitblast_step_bvmult" maskedMulStep do
      throwError "the masked multiplication step was not replayed"
    if ← replayStep 4 "bv_bitblast_step_bvadd" wrongAddStep then
      throwError "a wrong addition step was replayed"
  trivial

/-- Bits of a 3-bit product, as in a `bvmult` step. -/
def productBits : Array String := #[
  "(and ((_ @bit_of 0) y_1) ((_ @bit_of 0) x_0))",
  "(xor (xor (and ((_ @bit_of 0) y_1) ((_ @bit_of 1) x_0)) (and ((_ @bit_of 1) y_1) \
    ((_ @bit_of 0) x_0))) false)",
  "(or (and ((_ @bit_of 0) y_1) ((_ @bit_of 2) x_0)) (xor ((_ @bit_of 1) y_1) \
    ((_ @bit_of 1) x_0)))"]

def bbterm (bits : List Nat) : String :=
  s!"(@bbterm {" ".intercalate (bits.map (productBits[·]!))})"

-- `extract` and `concat` steps replay bit by bit; a concat in the wrong order does not.
example : True := by
  run_tac do
    let full := bbterm [0, 1, 2]
    unless ← replayStep 3 "bv_bitblast_step_extract"
        s!"(= ((_ extract 0 0) {full}) {bbterm [0]})" do
      throwError "the low extract step was not replayed"
    unless ← replayStep 3 "bv_bitblast_step_extract"
        s!"(= ((_ extract 2 1) {full}) {bbterm [1, 2]})" do
      throwError "the high extract step was not replayed"
    unless ← replayStep 3 "bv_bitblast_step_concat"
        s!"(= (concat {bbterm [1, 2]} {bbterm [0]}) {full})" do
      throwError "the concat step was not replayed"
    if ← replayStep 3 "bv_bitblast_step_concat"
        s!"(= (concat {bbterm [0]} {bbterm [1, 2]}) {full})" then
      throwError "a concat step in the wrong order was replayed"
  trivial

/-- The carry into bit `i + 1` of `x + y`, as cvc5 bit-blasts it. -/
def carry : Nat → String
  | 0 => "(and ((_ @bit_of 0) y_1) ((_ @bit_of 0) x_0))"
  | i + 1 =>
    s!"(or (and ((_ @bit_of {i + 1}) y_1) ((_ @bit_of {i + 1}) x_0)) (and (xor ((_ @bit_of \
      {i + 1}) y_1) ((_ @bit_of {i + 1}) x_0)) {carry i}))"

/-- Replay an xor tautology step `(cl xorLit lits…)` over a `Bool` bit `p` and a 31-deep
carry `q`, as in a 32-bit sum's certificate, refuting the step's literals with
assumptions. -/
def replayXorStep (rule : String) (literals : String → String → String → Array String) :
    TacticM Unit := do
  let p := "(xor ((_ @bit_of 31) y_1) ((_ @bit_of 31) x_0))"
  let q := carry 30
  let xor := s!"(xor {p} {q})"
  let literals := literals xor p q
  let negate (l : String) : String :=
    if l.startsWith "(not " then ((l.drop 5).dropEnd 1).toString else s!"(not {l})"
  let refuting := literals.map negate
  let assumes := String.intercalate " " <| (refuting.mapIdx fun i l => s!"(assume a{i} {l})").toList
  let premises := String.intercalate " " <| (refuting.mapIdx fun i _ => s!"a{i}").toList
  let certificate := s!"unsat ({assumes} \
    (step t0 (cl {" ".intercalate literals.toList}) :rule {rule}) \
    (step t1 (cl) :rule resolution :premises (t0 {premises})))"
  let type := mkApp (mkConst ``BitVec) (mkNatLit 32)
  withLocalDeclD `x type fun x => withLocalDeclD `y type fun y => do
    let symbols : Std.HashMap String Expr := ((∅ : Std.HashMap String Expr).insert "x_0" x).insert "y_1" y
    let decode (term : String) : TacticM Expr := do
      let some (sexp, _) := SMT.parseSexp term | throwError "unparsable test term"
      let some e ← toExpr? { symbols, named := {} } 64 sexp | throwError "undecodable test term"
      if (← inferType e).isConstOf ``Bool then mkEq e (mkConst ``true) else pure e
    let types ← refuting.mapM decode
    let rec withHyps (i : Nat) (hyps : Std.HashMap String Expr) : TacticM Unit := do
      if h : i < types.size then
        withLocalDeclD `h types[i] fun hi => withHyps (i + 1) (hyps.insert s!"a{i}" hi)
      else
        let some proof := parseProof certificate | throwError "unparsable certificate"
        match ← replay proof (SMT.parseSexps certificate) hyps symbols with
        | .ok _ => pure ()
        | .error e => throwError "the {rule} certificate did not replay: {e.kind.label} {e.detail}"
    termination_by types.size - i
    withHyps 0 {}

-- A `:named` chain 100 deep decodes in full (a 64-bit carry chain nests about 64 deep):
-- each level is defined by reference to the previous one.
example : True := by
  run_tac do
    let bit := "((_ @bit_of 0) x_0)"
    let mut defs := #[s!"(! (and {bit} {bit}) :named @c0)"]
    let mut plain := #[s!"(and {bit} {bit})"]
    for i in [1:100] do
      defs := defs.push s!"(! (and @c{i - 1} {bit}) :named @c{i})"
      plain := plain.push s!"(and {plain[i - 1]!} {bit})"
    let certificate := s!"unsat ((assume a0 (and {" ".intercalate defs.toList})) \
      (assume a1 (not @c99)) (step t0 (cl @c99) :rule and :premises (a0) :args (99)) \
      (step t1 (cl) :rule resolution :premises (t0 a1)))"
    let type := mkApp (mkConst ``BitVec) (mkNatLit 1)
    withLocalDeclD `x type fun x => do
      let symbols : Std.HashMap String Expr := (∅ : Std.HashMap String Expr).insert "x_0" x
      let decode (term : String) : TacticM Expr := do
        let some (sexp, _) := SMT.parseSexp term | throwError "unparsable test term"
        let some e ← toExpr? { symbols, named := {} } 200 sexp | throwError "undecodable term"
        return e
      let conjunction ← decode s!"(and {" ".intercalate plain.toList})"
      let last ← decode plain[99]!
      withLocalDeclD `h0 conjunction fun h0 => withLocalDeclD `h1 (mkNot last) fun h1 => do
        let some proof := parseProof certificate | throwError "unparsable certificate"
        let assumptions := ((∅ : Std.HashMap String Expr).insert "a0" h0).insert "a1" h1
        match ← replay proof (SMT.parseSexps certificate) assumptions symbols with
        | .ok _ => pure ()
        | .error e => throwError "the deep chain did not replay: {e.kind.label} {e.detail}"
  trivial

-- Each xor tautology replays as a `Prop` xor when an operand is a deep carry.
example : True := by
  run_tac do
    replayXorStep "xor_pos1" fun xor p q => #[s!"(not {xor})", p, q]
    replayXorStep "xor_pos2" fun xor p q => #[s!"(not {xor})", s!"(not {p})", s!"(not {q})"]
    replayXorStep "xor_neg1" fun xor p q => #[xor, p, s!"(not {q})"]
    replayXorStep "xor_neg2" fun xor p q => #[xor, s!"(not {p})", q]
  trivial

/-- Bit `i` of an 8-bit `(bvnot v)` step's operand: 31 connectives over bit `i` of `x` and
`y`, 64 nodes. The negated bits on the right have 65 nodes each. -/
def wideBit (i : Nat) : String := Id.run do
  let mut term := s!"(not ((_ @bit_of {i}) x_0))"
  for j in [:31] do
    term := s!"({#["or", "xor", "and"][j % 3]!} {term} ((_ @bit_of {i}) y_1))"
  return term

-- Both sides of a `bvnot` step with large bits decode as whole-vector operations, and the
-- certificate replays.
example : True := by
  run_tac do
    let bits := (List.range 8).map wideBit
    let vector := s!"(@bbterm {" ".intercalate bits})"
    let negated := s!"(@bbterm {" ".intercalate (bits.map (s!"(not {·})"))})"
    let clause := s!"(= (bvnot {vector}) {negated})"
    let type := mkApp (mkConst ``BitVec) (mkNatLit 8)
    withLocalDeclD `x type fun x => withLocalDeclD `y type fun y => do
      let symbols : Std.HashMap String Expr := ((∅ : Std.HashMap String Expr).insert "x_0" x).insert "y_1" y
      let some (term, _) := SMT.parseSexp clause | throwError "unparsable test step"
      let some step ← toExpr? { symbols, named := {} } 64 term | throwError "undecodable test step"
      unless (step.getArg! 2).isAppOf ``BitVec.not do
        throwError "the negated bits did not decode as `BitVec.not`: {step.getArg! 2}"
      withLocalDeclD `h (mkNot step) fun h => do
        let certificate := s!"unsat ((assume a0 (not {clause})) (step t0 (cl {clause}) \
          :rule bv_bitblast_step_bvnot) (step t1 (cl) :rule resolution :premises (t0 a0)))"
        let some proof := parseProof certificate | throwError "unparsable certificate"
        let assumptions := (∅ : Std.HashMap String Expr).insert "a0" h
        match ← replay proof (SMT.parseSexps certificate) assumptions symbols with
        | .ok _ => pure ()
        | .error e => throwError "the bvnot certificate did not replay: {e.kind.label} {e.detail}"
  trivial

end AletheBitBlast
