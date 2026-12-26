import GaussAuxExact
import Mathlib.NumberTheory.LegendreSymbol.GaussEisensteinLemmas
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxRecDepth 16384
set_option maxHeartbeats 128000000
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ZMod.gauss_lemma_aux
  let name := `Peanlib.GaussAuxExact.gauss_lemma_aux
  let some (.thmInfo raw):=env.find? source | throwError "original theorem missing"
  let some (.thmInfo proof):=env.find? name | throwError "saved proof missing"
  let .ok true:=Kernel.isDefEq env {} raw.type proof.type | throwError "exact original type mismatch"
  let .ok _:=Kernel.check env {} (Expr.letE `checked raw.type (mkConst name) (.bvar 0) false) | throwError "typed let rejected"
  let mut queue := #[name]
  let mut seen : Std.HashSet Name := {}
  while queue.size>0 do
    let n:=queue.back!
    queue:=queue.pop
    if seen.contains n then continue
    seen:=seen.insert n
    if n==source then throwError "original source theorem used transitively"
    if let some decl:=env.find? n then
      queue:=queue++decl.type.getUsedConstants
      if let some value:=decl.value? (allowOpaque := true) then queue:=queue++value.getUsedConstants
  for n in #[`GaussAuxLinked.paProof,`QRGaussLinked.paProof,`Peanlib.GaussAuxLinks.fullDerivation,`Peanlib.GaussAuxLinks.exportedNegative,`Peanlib.QuadraticLinks.exportedNegative,
      `Peanlib.QuadraticLinks.fullDerivation,`Replay.paProof,`QuadraticCutProductLinked.paProof,`QuadraticCutCountLinked.paProof,`QuadraticInvariantLinked.paProof,
      `QuadraticSquareLinked.paProof,`QuadraticNonsquareLinked.paProof,`QuadraticEulerLinked.paProof,`QuadraticWilsonLinked.paProof] do
    unless seen.contains n do throwError "missing PA provenance {n}"
  unless (← collectAxioms name).isEmpty do throwError "nonzero saved proof axiom dependency"
  let mut deps:Array Name:=#[]
  for n in raw.type.getUsedConstants do for a in ← collectAxioms n do unless deps.contains a do deps:=deps.push a
  IO.println ((toJson (deps.map Name.toString)).compress)
#print axioms Peanlib.GaussAuxExact.gauss_lemma_aux
