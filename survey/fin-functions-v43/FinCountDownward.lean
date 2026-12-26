import FinCountClean
namespace Peanlib.FinCountDownward
open Peanlib.FinTableBase
open Peanlib.FinPredicate
open Peanlib.FinCountClean
abbrev Bits (a b n:Nat) := ∀ i, NLt i n → ¬Cell a b i 1 → Cell a b i 0
abbrev Down (a b n:Nat) := ∀ i j, NLt i n → NLe j i → Cell a b i 1 → Cell a b j 1
abbrev Threshold (a b k y:Nat) := ∀ i, NLt i k → NPair (Cell a b i 1→NLt i y) (NLt i y→Cell a b i 1)
abbrev DownLaw := ∀ a b c d n : Nat, Steps a b c d n→Cell c d 0 0→Bits a b n→Down a b n→
    ∀ k y, NLe k n→Cell c d k y→NPair (NLe y k) (Threshold a b k y)
abbrev Cert := NPair AppendLaw DownLaw
theorem append (cert : Cert) : AppendLaw := fun a b n y no=>cert (fun h _=>h a b n y no)
theorem law (cert : Cert) : DownLaw :=
  fun a b c d n st ini bits down k y hk hy no=>cert (fun _ h=>h a b c d n st ini bits down k y hk hy no)
theorem bitsCode {n a b : Nat} (p:Fin n→Prop) [DecidablePred p] (t:Table a b n (extendP p)) : Bits a b n := by
  intro i hi hn
  have hi' := (nLtIff i n).mp hi
  by_cases hp:p ⟨i,hi'⟩
  · exact False.elim (hn ((cellPredIff p t i hi').mpr hp))
  · have e1 : extendP p i=(if p ⟨i,hi'⟩ then 1 else 0) := dif_pos hi'
    exact Eq.mp (congrArg (Cell a b i) (e1.trans (if_neg hp))) (t i hi)
theorem downCode {n a b : Nat} (p:Fin n→Prop) [DecidablePred p] (t:Table a b n (extendP p))
    (hp:∀ i j:Fin n,j≤i→p i→p j) : Down a b n := by
  intro i j hi hj hx
  have hi' := (nLtIff i n).mp hi
  have hj' := (nLeIff j i).mp hj
  have hJn := Nat.lt_of_le_of_lt hj' hi'
  exact (cellPredIff p t j hJn).mpr (hp ⟨i,hi'⟩ ⟨j,hJn⟩ hj' ((cellPredIff p t i hi').mp hx))
theorem threshold (cert : Cert) {n:Nat} (p:Fin n→Prop) [DecidablePred p] (j:Fin n)
    (hp:∀ i j:Fin n,j≤i→p i→p j) : j.val<count p ↔ p j := by
  rw [countTally p]
  constructor
  · intro hj
    apply Decidable.byContradiction
    intro no
    apply tableExists (append cert) (extendP p) n
    intro a ha
    apply ha
    intro b t
    apply tableExists (append cert) (tally (extendP p)) (n+1)
    intro c hc
    apply hc
    intro d u
    apply law cert a b c d n (stepsCode (extendP p) t u) (u 0 ((nLtIff _ _).mpr (Nat.succ_pos n)))
      (bitsCode p t) (downCode p t hp) n _ ((nLeIff _ _).mpr (Nat.le_refl n))
      (u n ((nLtIff _ _).mpr (Nat.lt_succ_self n)))
    intro _ h
    apply h j.val ((nLtIff _ _).mpr j.isLt)
    intro _ hpos
    exact no ((cellPredIff p t j.val j.isLt).mp (hpos ((nLtIff _ _).mpr hj)))
  · intro hj
    apply Decidable.byContradiction
    intro no
    apply tableExists (append cert) (extendP p) n
    intro a ha
    apply ha
    intro b t
    apply tableExists (append cert) (tally (extendP p)) (n+1)
    intro c hc
    apply hc
    intro d u
    apply law cert a b c d n (stepsCode (extendP p) t u) (u 0 ((nLtIff _ _).mpr (Nat.succ_pos n)))
      (bitsCode p t) (downCode p t hp) n _ ((nLeIff _ _).mpr (Nat.le_refl n))
      (u n ((nLtIff _ _).mpr (Nat.lt_succ_self n)))
    intro _ h
    apply h j.val ((nLtIff _ _).mpr j.isLt)
    intro hneg _
    exact no ((nLtIff _ _).mp (hneg ((cellPredIff p t j.val j.isLt).mpr hj)))
end Peanlib.FinCountDownward
#print axioms Peanlib.FinCountDownward.append
#print axioms Peanlib.FinCountDownward.law
#print axioms Peanlib.FinCountDownward.bitsCode
#print axioms Peanlib.FinCountDownward.downCode
#print axioms Peanlib.FinCountDownward.threshold
