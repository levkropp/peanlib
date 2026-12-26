import Replay
import ValLcmView
import PowerView
namespace Peanlib.MaxPowExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.LcmValNative Peanlib.LcmPowerView
abbrev val := Peanlib.ValuationView.padicValNat
abbrev strip := Peanlib.ValuationView.divMaxPow
abbrev maxP := Peanlib.ValuationView.maxPowDvdDiv
abbrev J := Peanlib.ValuationView.nJoint
abbrev V := Peanlib.ValuationView.nVal
abbrev S := Peanlib.ValuationView.nStrip
theorem jointWitness (app:AppendLaw) (p n:Nat) : J p n (val p n) (strip n p) :=
  (Peanlib.ValuationView.nJointIff (powTotal app) p n (val p n) (strip n p)).mpr (Peanlib.ValuationView.wholeSpec p n)
theorem valWitness (app:AppendLaw) (p n:Nat) : V p n (val p n) :=
  (Peanlib.ValuationView.nValIff (powTotal app) p n (val p n)).mpr rfl
theorem stripWitness (app:AppendLaw) (n p:Nat) : S n p (strip n p) :=
  (Peanlib.ValuationView.nStripIff (powTotal app) n p (strip n p)).mpr rfl
theorem negDvdIff (p n:Nat) : (DvdGraphPA p n→False)↔¬p∣n := ⟨fun h hp=>h ((nDvdIff _ _).mpr hp),fun h hp=>h ((nDvdIff _ _).mp hp)⟩
theorem goFull (p n:Nat) (hp:1<p) (hn:n≠0) : strip n p * Nat.pow p (val p n)=n ∧ ¬p∣strip n p := by
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro app rest; apply rest; intro law other
  exact deny ((nAndIff Iff.rfl (negDvdIff _ _)).mp (law p n (val p n) (strip n p) (Nat.pow p (val p n)) ((nLtIff _ _).mpr hp) hn (jointWitness app p n) (powerWitness app p (val p n))))
theorem goSpec {n p:Nat} (hnp:1<p ∧ n≠0) :
    (Peanlib.ValuationView.maxPowDvdDiv.go n p hnp).2 * Nat.pow p (Peanlib.ValuationView.maxPowDvdDiv.go n p hnp).1=n ∧ ¬p∣(Peanlib.ValuationView.maxPowDvdDiv.go n p hnp).2 := by
  have h : maxP p n = Peanlib.ValuationView.maxPowDvdDiv.go n p hnp := by
    unfold maxP; rw [Peanlib.ValuationView.maxPowDvdDiv.eq_1,dif_pos hnp]
  rw [←h]
  exact goFull p n hnp.1 hnp.2
theorem powDvd : ∀ {p n:Nat}, Nat.pow p (val p n)∣n := by
  intro p n
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro app rest; apply rest; intro go rest; apply rest; intro law other
  exact deny ((nDvdIff _ _).mp (law p n (val p n) (strip n p) (Nat.pow p (val p n)) (jointWitness app p n) (powerWitness app p (val p n))))
theorem powDvdAlias : ∀ {p n:Nat}, Nat.pow p (val p n)∣n := @powDvd
theorem mulComponents {p n:Nat} (hp:1<p) (hn:n≠0) : val p (p*n)=val p n+1 ∧ strip (p*n) p=strip n p := by
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro app rest; apply rest; intro go rest; apply rest; intro pd rest; apply rest; intro law other
  apply law p n ((nLtIff _ _).mpr hp) hn
  intro v s
  exact deny ⟨v (val p (p*n)) (val p n) (valWitness app p (p*n)) (valWitness app p n),s (strip (p*n) p) (strip n p) (stripWitness app (p*n) p) (stripWitness app n p)⟩
theorem baseMul {p n:Nat} (hp:1<p) (hn:n≠0) : maxP p (p*n)=(val p n+1,strip n p) :=
  Prod.ext (mulComponents hp hn).1 (mulComponents hp hn).2
theorem sndValue (p n:Nat) : (maxP p n).2=strip n p := by
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro app rest; apply rest; intro go rest; apply rest; intro pd rest; apply rest; intro mul rest; apply rest; intro law other
  exact deny (law p n (maxP p n).2 (strip n p) (stripWitness app n p) (stripWitness app n p))
theorem leOfDvd : ∀ {p k n:Nat}, p≠1→n≠0→Nat.pow p k∣n→k≤val p n := by
  intro p k n hp hn hd
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro app rest; apply rest; intro go rest; apply rest; intro pd rest; apply rest; intro mul rest; apply rest; intro snd law
  have pd : ∀ x:Nat,PowPA p k x→DvdGraphPA x n := by
    intro x hx
    have ex := (Peanlib.LcmValCompare.nPowerIff (powTotal app) p k x).mp hx
    exact (nDvdIff _ _).mpr (ex.symm ▸ hd)
  exact deny ((nLeIff _ _).mp (law p n k hp hn pd (val p n) (valWitness app p n)))
end Peanlib.MaxPowExact
#print axioms Peanlib.MaxPowExact.goSpec
#print axioms Peanlib.MaxPowExact.powDvd
#print axioms Peanlib.MaxPowExact.powDvdAlias
#print axioms Peanlib.MaxPowExact.baseMul
#print axioms Peanlib.MaxPowExact.sndValue
#print axioms Peanlib.MaxPowExact.leOfDvd
