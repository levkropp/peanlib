import MultiplicityBridge
import Lean.Util.CollectAxioms
open Lean Elab Command
namespace Peanlib.PadicMultiplicityBridge
def cleanMultiplicity (p n : Nat) : Nat :=
  if p=1 then 1 else if n=0 then 1 else Peanlib.ValuationView.padicValNat p n
abbrev NormalizedCandidate : Prop := ∀ {p n : Nat}, p≠1 → n≠0 →
  Peanlib.ValuationView.padicValNat p n = cleanMultiplicity p n
theorem normalizedCandidate : NormalizedCandidate := by
  intro p n hp hn
  unfold cleanMultiplicity
  rw [if_neg hp,if_neg hn]
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `padicValNat_def' | throwError "raw original missing"
  let some (.thmInfo clean) := env.find? `Peanlib.PadicMultiplicityBridge.normalizedCandidate | throwError "clean proof missing"
  match Kernel.isDefEq env {} raw.type clean.type with
  | .ok false => IO.println "Strict full-original kernel conversion rejects normalized computable multiplicity replacement."
  | .ok true => throwError "Unexpected strict conversion succeeds: inspect exact gate"
  | .error _ => throwError "Kernel conversion errored; no exact claim"
  let deps ← collectAxioms `Peanlib.PadicMultiplicityBridge.normalizedCandidate
  unless deps.isEmpty do throwError "clean normalized proof unexpectedly has axioms"
  IO.println "The alternative computation proof itself is zero-axiom; its raw native multiplicity type is not kernel-definitional equal."
end Peanlib.PadicMultiplicityBridge
#print axioms Peanlib.PadicMultiplicityBridge.normalizedCandidate
#print axioms multiplicity

