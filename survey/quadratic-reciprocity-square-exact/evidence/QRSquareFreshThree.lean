import QRSquareExact
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three
  let proof := `Peanlib.QRSquareExact.exists_sq_eq_prime_iff_of_mod_four_eq_three
  let other := `ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one
  let landmark := `legendreSym.quadratic_reciprocity
  let some (.thmInfo raw):=env.find? source | throwError "source missing"
  let some (.thmInfo clean):=env.find? proof | throwError "native proof missing"
  let .ok true:=Kernel.isDefEq env {} raw.type clean.type | throwError "original type mismatch"
  let .ok _:=Kernel.check env {} (Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false) | throwError "raw assignment failed"
  let mut queue:=#[proof]
  let mut seen:Std.HashSet Name:={}
  while queue.size>0 do
    let n:=queue.back!;queue:=queue.pop
    if seen.contains n then continue
    seen:=seen.insert n
    if n==source || n==other || n==landmark then throwError "original source-proof dependency"
    if let some decl:=env.find? n then
      queue:=queue++decl.type.getUsedConstants
      if let some value:=decl.value? (allowOpaque := true) then queue:=queue++value.getUsedConstants
  for n in #[`Peanlib.QRSquareLinks.exportedNegative,`Peanlib.QRSquareLinks.fullDerivation,`QRSquareCorollariesLinked.paProof,`Peanlib.QRLinks.fullDerivation,
    `QRGaussLinked.paProof,`QREisensteinLinked.paProof,`QRFloorClosedLinked.paProof,`QRTerminalLinked.paProof,
    `Peanlib.QuadraticLinks.fullDerivation,`Replay.paProof,`QuadraticCutProductLinked.paProof,`QuadraticCutCountLinked.paProof,`QuadraticInvariantLinked.paProof,
    `QuadraticSquareLinked.paProof,`QuadraticNonsquareLinked.paProof,`QuadraticEulerLinked.paProof,`QuadraticWilsonLinked.paProof] do
    unless seen.contains n do throwError "missing checked PA provenance {n}"
  unless (← collectAxioms proof).isEmpty do throwError "saved proof axioms"
  let mut deps:Array Name:=#[]
  for n in raw.type.getUsedConstants do for a in ← collectAxioms n do unless deps.contains a do deps:=deps.push a
  IO.println ((toJson (deps.map Name.toString)).compress)
#print axioms Peanlib.QRSquareExact.exists_sq_eq_prime_iff_of_mod_four_eq_three
