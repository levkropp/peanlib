import PrimeNthNative
import FinTableBase
import Mathlib.Data.Nat.Nth
namespace Peanlib.FiniteNthNative
open Peanlib.Compare
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384

abbrev Hit (a c i : Nat) := nCell a c i 1
abbrev CodePred (a c i : Nat) := a % cellMod c i = 1
def bitTest (a c i : Nat) : Bool := decide (CodePred a c i)
def cleanCount (a c n : Nat) : Nat := (List.range n).countP (bitTest a c)

theorem nativeCell (a b i : Nat) : nCell a b i (a % cellMod b i) := by
  have hp : 0 < cellMod b i := Nat.succ_pos _
  intro no
  apply no ((nltIff _ _).mpr (Nat.mod_lt a hp))
  intro deny
  apply deny (a / cellMod b i)
  have h := splitNat hp a
  exact h.symm.trans (congrArg (fun v=>v+a % cellMod b i) (Nat.mul_comm _ _))

theorem hitIff (a c i : Nat) : Hit a c i ↔ CodePred a c i :=
  ⟨fun h=>singleCell (nativeCell a c i) h,fun h=>Eq.mp (congrArg (nCell a c i) h) (nativeCell a c i)⟩

theorem bitTrue {a c i : Nat} (h : Hit a c i) : bitTest a c i=true := decide_eq_true ((hitIff a c i).mp h)
theorem bitFalse {a c i : Nat} (h : ¬Hit a c i) : ¬bitTest a c i=true :=
  fun e=>h ((hitIff a c i).mpr (of_decide_eq_true e))

abbrev B (a c k z : Nat) :=
  nEx fun u=>nEx fun w=>nPair (nCell u w 0 0)
    (nPair (∀ i x, nle i.succ k→nCell u w i x→nPair (Hit a c i→nCell u w i.succ x.succ)
          ((Hit a c i→False)→nCell u w i.succ x))
      (nCell u w k z))
abbrev CountTotal := ∀ a c n, nEx (B a c n)
theorem readCount {a c k z : Nat} (trace : B a c k z) : z=tally (bitTest a c) k := by
  apply Decidable.byContradiction; intro bad
  apply trace; intro u hu; apply hu; intro w row; apply row; intro first rest
  apply rest; intro advance last
  have index : ∀ i, i≤k → nCell u w i (tally (bitTest a c) i) := by
    intro i; induction i with
    | zero=>intro _; exact first
    | succ i ih =>
      intro hi
      have h := advance i _ ((nltIff i k).mpr hi) (ih (Nat.le_of_lt hi))
      rw [tally]; intro reject
      apply h; intro yes no
      by_cases hit : CodePred a c i
      · have hg := (hitIff a c i).mpr hit
        rw [if_pos (bitTrue hg)] at reject
        exact yes hg reject
      · have noHit : ¬Hit a c i := fun e=>hit ((hitIff a c i).mp e)
        rw [if_neg (bitFalse noHit)] at reject
        exact no noHit reject
  exact bad (singleCell last (index k (Nat.le_refl _)))

theorem cleanCountTally (a c n : Nat) : cleanCount a c n=tally (bitTest a c) n :=
  (countPFilter (bitTest a c) _).trans (tallyLength (bitTest a c) n [])

theorem countIff (total : CountTotal) (a c n z : Nat) : B a c n z ↔ z=cleanCount a c n :=
  ⟨fun h=>(readCount h).trans (cleanCountTally a c n).symm,
   fun e no=>total a c n fun x h=>
     let eq : x=z := (readCount h).trans ((cleanCountTally a c n).symm.trans e.symm)
     (eq ▸ h : B a c n z) no⟩

abbrev Cutoff (a c n p : Nat)  := ∀ q : Nat, nle q.succ p → ∀ v,B a c q.succ v→nle v n
abbrev Sel (a c n p : Nat) := nPair (B a c p.succ n.succ) (Cutoff a c n p)
abbrev Value (a c n p : Nat) := nPair (Hit a c p) (B a c p n)
abbrev Char := ∀ a c n p,nPair (Sel a c n p→Value a c n p) (Value a c n p→Sel a c n p)
abbrev Unique := ∀ a c n p q,Sel a c n p→Sel a c n q→p=q
abbrev Own := ∀ a c n k,Hit a c n→B a c n k→Sel a c k n
abbrev Lt := ∀ a c n k x,B a c n x→nle k.succ x→nEx fun p=>nPair (nle p.succ n) (Sel a c k p)
abbrev All := ∀ a c n,(∀ i,nle i n→Hit a c i)→Sel a c n n
abbrev Bundle := nPair Peanlib.FinTableBase.AppendLaw (nPair CountTotal (nPair Char (nPair Unique (nPair Own (nPair Lt All)))))

theorem append (laws : Bundle) : Peanlib.FinTableBase.AppendLaw :=
  fun a b n y no=>laws (fun ap _=>ap a b n y no)
theorem total (laws : Bundle) : CountTotal := fun a c n no=>laws (fun _ r=>r (fun t _=>t a c n no))
theorem charForward (laws : Bundle) {a c n p : Nat} (h : Sel a c n p) : Value a c n p :=
  fun no=>laws (fun _ r=>r (fun _ r=>r (fun ch _=>ch a c n p (fun f _=>f h no))))
theorem charReverse (laws : Bundle) {a c n p : Nat} (h : Value a c n p) : Sel a c n p :=
  fun no=>laws (fun _ r=>r (fun _ r=>r (fun ch _=>ch a c n p (fun _ g=>g h no))))
theorem unique (laws : Bundle) {a c n p q : Nat} (h : Sel a c n p) (g : Sel a c n q) : p=q := by
  apply Decidable.byContradiction; intro deny
  apply laws; intro _ r; apply r; intro _ r; apply r; intro _ r; apply r; intro u _
  exact deny (u a c n p q h g)
theorem own (laws : Bundle) : Own :=
  fun a c n k hit b no=>laws (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun o _=>o a c n k hit b no)))))
theorem ltLaw (laws : Bundle) : Lt :=
  fun a c n k x b l no=>laws (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun w _=>w a c n k x b l no))))))
theorem allLaw (laws : Bundle) : All :=
  fun a c n allHit no=>laws (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ h=>h a c n allHit no))))))

theorem selectHit (laws : Bundle) {a c n p : Nat} (h : Sel a c n p) : Hit a c p := fun no=>charForward laws h (fun h _=>h no)
theorem selectCount (laws : Bundle) {a c n p : Nat} (h : Sel a c n p) : B a c p n := fun no=>charForward laws h (fun _ b=>b no)

theorem tableHit {P : Nat→Prop} [DecidablePred P] {a c N : Nat}
    (tab : Peanlib.FinTableBase.Table a c N (fun i=>if P i then 1 else 0)) {i : Nat} (h : i<N) : Hit a c i↔P i := by
  have t := tab i ((nltIff _ _).mpr h)
  change Peanlib.FinTableBase.Cell a c i (if P i then 1 else 0) at t
  by_cases hp:P i
  · rw [if_pos hp] at t; exact ⟨fun _=>hp,fun _=>t⟩
  · rw [if_neg hp] at t
    exact ⟨fun a=>False.elim (Nat.noConfusion (singleCell t a)),fun h=>False.elim (hp h)⟩

end Peanlib.FiniteNthNative
#print axioms Peanlib.FiniteNthNative.countIff
#print axioms Peanlib.FiniteNthNative.unique
#print axioms Peanlib.FiniteNthNative.tableHit
#print axioms Peanlib.FiniteNthNative.own
#print axioms Peanlib.FiniteNthNative.ltLaw
#print axioms Peanlib.FiniteNthNative.allLaw
