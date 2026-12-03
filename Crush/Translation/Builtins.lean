import Lean
import Crush.Translation.Attr

/-!
# User-facing translation sugar

`crush_map` and `crush_map_sort` register simple symbol mappings through the same
extension paths as handwritten term and sort handlers, before built-in translation.
They emit no declarations: the mapped symbol must already be known to the solver.
Use a full handler and its `declare` callback to introduce an uninterpreted symbol.
Library operation lowerings live in `DefaultLowerings`; structural forms remain in
`Translate`. General handlers may override either path.
-/

open Lean Elab Meta Command

namespace Crush.Builtins

open Crush SMT

/-- The constant that `c` names where the command is written, so the current namespace
and `open`s apply as for any reference. An unknown name is an error. -/
private def resolveMapped (c : Lean.Ident) : CommandElabM Name :=
  liftCoreM <| realizeGlobalConstNoOverloadWithInfo c

/-- Sugar: map a fully-applied Lean constant to a first-order SMT symbol,
translating each argument recursively. Generates a `TranslationHandler`. -/
syntax (name := crushMap) "crush_map " ident " => " str : command

elab_rules : command
  | `(command| crush_map $c:ident => $sym:str) => do
    let target ← resolveMapped c
    let handlerName := mkIdentFrom c (c.getId.str "crushHandler")
    elabCommand (← `(@[crush_translate]
      def $handlerName : Crush.TranslationHandler := fun ctx => do
        let .const n _ := ctx.fn | return none
        if n == $(quote target) then
          let args ← ctx.args.mapM ctx.emitTerm
          return some (SMT.Term.app (.symb $sym) args)
        else
          return none))

/-- Sugar: map a Lean type constant to a nullary SMT sort symbol. -/
syntax (name := crushMapSort) "crush_map_sort " ident " => " str : command

elab_rules : command
  | `(command| crush_map_sort $c:ident => $sym:str) => do
    let target ← resolveMapped c
    let handlerName := mkIdentFrom c (c.getId.str "crushSortHandler")
    elabCommand (← `(@[crush_translate_sort]
      def $handlerName : Crush.SortHandler := fun ctx => do
        let .const n _ := ctx.fn | return none
        if n == $(quote target) then
          return some (.full (SMT.SSort.app (.symb $sym) #[]))
        else
          return none))

end Crush.Builtins
