import ExactPadicKummer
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
  let src := `padicValNat_choose'
  let dst := `Peanlib.PadicKummerExact.padicValNat_choose'
  let some (.thmInfo raw) := env.find? src | throwError "missing source"
  let some (.thmInfo clean) := env.find? dst | throwError "missing exact"
  unless dependency env `KummerFullReplay.exportedNegative {} clean.value.getUsedConstants.toList do throwError "full PA graph export absent"
  unless dependency env `KummerFullReplay.verified {} clean.value.getUsedConstants.toList do throwError "full PA graph checked proof absent"
  if dependency env `Peanlib.KummerExact.valChoose {} clean.value.getUsedConstants.toList then throwError "host-only composition used instead of full PA graph"
  for forbidden in [`padicValNat_choose,`padicValNat_choose',`Nat.factorization_choose,`Nat.factorization_choose',`Nat.multiplicity_choose_aux] do
    if dependency env forbidden {} clean.value.getUsedConstants.toList then throwError "original source theorem used transitively"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel source type mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type (mkConst dst) (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.PadicKummerExact.padicValNat_choose'
