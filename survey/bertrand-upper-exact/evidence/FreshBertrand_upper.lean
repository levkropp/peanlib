import BertrandUpperExact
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
  let src := `centralBinom_le_of_no_bertrand_prime
  let dst := `Peanlib.BertrandUpperExact.centralBinom_le_of_no_bertrand_prime
  let some (.thmInfo raw) := env.find? src | throwError "missing source"
  let some (.thmInfo clean) := env.find? dst | throwError "missing exact"
  unless dependency env `BertrandUpperFormal.exportedNegative {} clean.value.getUsedConstants.toList do throwError "complete PA graph export absent"
  unless dependency env `BertrandUpperFormal.fullDerivation {} clean.value.getUsedConstants.toList do throwError "complete PA checked proof absent"
  for forbidden in [`Nat.exists_prime_lt_and_le_two_mul,`Nat.exists_prime_lt_and_le_two_mul_eventually,`Nat.bertrand,`bertrand_main_inequality,`centralBinom_factorization_small,`centralBinom_le_of_no_bertrand_prime] do
    if dependency env forbidden {} clean.value.getUsedConstants.toList then throwError "original source theorem used transitively"
  if dependency env src {} clean.value.getUsedConstants.toList then throwError "source theorem used transitively"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel source type mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type (mkConst dst) (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.BertrandUpperExact.centralBinom_le_of_no_bertrand_prime
