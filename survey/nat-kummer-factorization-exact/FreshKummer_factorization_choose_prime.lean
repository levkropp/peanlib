import ExactKummer
import Lean.Util.CollectAxioms
open Lean Elab Command
partial def dependency (env : Environment) (target : Name) (seen : NameSet) (queue : List Name) : Bool :=
  match queue with
  | [] => false
  | n :: ns =>
    if n == target then true
    else if seen.contains n then dependency env target seen ns
    else
      match env.find? n |>.bind (fun i => i.value? true) with
      | some v => dependency env target (seen.insert n) (v.getUsedConstants.toList ++ ns)
      | none => dependency env target (seen.insert n) ns
set_option maxHeartbeats 64000000 in
run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Nat.factorization_choose'
  let dst := `Peanlib.KummerExact.factorization_choose'
  let some (.thmInfo raw) := env.find? src | throwError "missing source"
  let some (.thmInfo clean) := env.find? dst | throwError "missing exact"
  unless dependency env `KummerCarryReplay.arithmetic {} clean.value.getUsedConstants.toList do throwError "actual PA arithmetic interpretation absent"
  unless dependency env `KummerCarryReplay.verified {} clean.value.getUsedConstants.toList do throwError "actual PA checked proof absent"
  for needed in [`ValMulPAReplay.exportedNegative,`ValDivPAReplay.exportedNegative,`ValOnePAReplay.exportedNegative,
      `KummerValReplay.exportedNegative,`KummerChoose.Checked.nat_choose_mul_factorial_mul_factorial.exportedNegative,
      `KummerChoose.Checked.nat_choose_pos.exportedNegative,`KummerChoose.Checked.nat_factorial_ne_zero.exportedNegative] do
    unless dependency env needed {} clean.value.getUsedConstants.toList do throwError "required PA component absent"
  for forbidden in [`Nat.factorization_choose,`Nat.factorization_choose',`Nat.multiplicity_choose_aux] do
    if dependency env forbidden {} clean.value.getUsedConstants.toList then throwError "original source theorem used transitively"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel source type mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type (mkConst dst) (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.KummerExact.factorization_choose'
