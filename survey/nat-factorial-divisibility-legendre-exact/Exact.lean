import ExactLegendre
import PadicDvdExact
import Mathlib.Data.Nat.Multiplicity
namespace Peanlib.FactorialDvdExact
open Peanlib.LegendreExact
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
open Lean Elab Command in
run_cmd liftTermElabM do
  let t ← Elab.Term.elabType (← `(∀ {p:Nat} [hp:Fact (cleanPrime p)] {x r:Nat}, x≠0→(Nat.pow p r ∣ x ↔ r≤cleanVal p x)))
  let t ← instantiateMVars t
  addDecl (.thmDecl {name := `Peanlib.FactorialDvdExact.dvdUnified, levelParams := [],type := t,value := mkConst `PadicDvd.StructuralExtra.exact})
theorem facPositive (n:Nat) : 0<cleanFac n := by
  induction n with
  | zero => exact Nat.succ_pos 0
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih
theorem factorialDvd {p n r b:Nat} (hp:cleanPrime p) (hbn:DigitLenPA.Compare.floorLog p n<b) : Nat.pow p r ∣ cleanFac n ↔ r≤cleanIcoSum p n b := by
  have h := @dvdUnified p ⟨hp⟩ (cleanFac n) r (Nat.ne_of_gt (facPositive n))
  rw [@Peanlib.LegendreExact.padicValNat_factorial p n b ⟨hp⟩ hbn] at h
  exact h
end Peanlib.FactorialDvdExact
#print axioms Peanlib.FactorialDvdExact.factorialDvd
