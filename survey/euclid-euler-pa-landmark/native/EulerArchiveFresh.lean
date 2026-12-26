import EulerNativeExact
import Archive.Wiedijk100Theorems.PerfectNumbers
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
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
run_cmd liftTermElabM do
  let env ← getEnv
  let names := ["eq_two_pow_mul_prime_mersenne_of_even_perfect", "perfect_two_pow_mul_mersenne_of_prime", "even_two_pow_mul_mersenne_of_prime", "ne_zero_of_prime_mersenne", "even_and_perfect_iff"]
  let archiveNames := names ++ ["sigma_two_pow_eq_mersenne_succ","eq_two_pow_mul_odd"]
  for name in names do
    let src := Name.str `Theorems100.Nat name
    let dst := Name.str `Peanlib.EuclidEuler name
    let some (.thmInfo raw) := env.find? src | throwError "missing source {src}"
    let some (.thmInfo clean) := env.find? dst | throwError "missing native theorem {dst}"
    if name != "ne_zero_of_prime_mersenne" then
      unless dependency env `Replay.exportedNegative {} clean.value.getUsedConstants.toList do throwError "actual PA dependency absent {dst}"
    for sourceName in archiveNames do
      if dependency env (Name.str `Theorems100.Nat sourceName) {} clean.value.getUsedConstants.toList then throwError "Archive source theorem used transitively {dst}"
    unless (← collectAxioms dst).isEmpty do throwError "saved proof axioms {dst}"
    let mut rawDeps : Array String := #[]
    for c in raw.type.getUsedConstants do
      for ax in ← collectAxioms c do
        unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
    let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel source type mismatch {src}"
    let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type (mkConst dst) (.bvar 0) false) | throwError "fresh source typed assignment rejected {src}"
    IO.println s!"{src} source_type_axioms={(toJson rawDeps).compress}; saved proof axiom-free; opaque source exclusion passed"
#print axioms Peanlib.EuclidEuler.eq_two_pow_mul_prime_mersenne_of_even_perfect
#print axioms Peanlib.EuclidEuler.perfect_two_pow_mul_mersenne_of_prime
#print axioms Peanlib.EuclidEuler.even_two_pow_mul_mersenne_of_prime
#print axioms Peanlib.EuclidEuler.ne_zero_of_prime_mersenne
#print axioms Peanlib.EuclidEuler.even_and_perfect_iff
