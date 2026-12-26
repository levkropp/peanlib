import Native
namespace Peanlib.PowerChooseExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.PrimorialChooseView Peanlib.PowerChooseView
set_option maxHeartbeats 64000000
theorem dvdChooseIff {p n k:Nat} (hp:factorPrime p) : p∣chooseNat (Nat.pow p n) k ↔ k≠0 ∧ k≠Nat.pow p n := by
  apply Stable.take; intro deny; apply Peanlib.PowerChooseNative.laws
  intro app law
  exact deny ((nBiIff (nDvdIff _ _) (nAndIff Iff.rfl Iff.rfl)).mp (law p n (Nat.pow p n) k (chooseNat (Nat.pow p n) k) (primePAFromValue _ hp) (powWitness app p n) (chooseWitness app _ _)))
theorem dvdChoose {p n k:Nat} (hp:factorPrime p) (hk:k≠0) (hkp:k≠Nat.pow p n) : p∣chooseNat (Nat.pow p n) k := (dvdChooseIff hp).mpr ⟨hk,hkp⟩
end Peanlib.PowerChooseExact
#print axioms Peanlib.PowerChooseExact.dvdChooseIff
#print axioms Peanlib.PowerChooseExact.dvdChoose
