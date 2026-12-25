import FinCountClean
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
namespace Peanlib.FinSumClean
open Peanlib.FinCountClean
def sumFold (l:List Nat) : Nat := l.foldr Nat.add 0
def tailSum {n:Nat} (t:Fin n→Nat) (i:Nat) : Nat :=
  sumFold (((List.finRange n).filter (fun j=>decide (i≤j.val))).map t)
def extendTerm {n:Nat} (t:Fin n→Nat) (i j:Nat) : Nat :=
  if h:j<n then if i≤j then t ⟨j,h⟩ else 0 else 0
theorem sumStep {n:Nat} (t:Fin n→Nat) (i:Nat) (j:Fin n) (l:List (Fin n)) :
    sumFold (((j::l).filter (fun k=>decide (i≤k.val))).map t) =
      (if i≤j.val then t j else 0) + sumFold ((l.filter (fun k=>decide (i≤k.val))).map t) := by
  change sumFold ((match decide (i≤j.val) with | true=>j::l.filter (fun k=>decide (i≤k.val)) | false=>l.filter (fun k=>decide (i≤k.val))).map t)=_
  by_cases h:i≤j.val
  · have he := decide_eq_true h
    rw [he,if_pos h]
    rfl
  · have he := decide_eq_false h
    rw [he,if_neg h]
    exact (Nat.zero_add _).symm
theorem foldSum {n:Nat} (t:Fin n→Nat) (i k:Nat) (hk:k≤n) (l:List (Fin n)) :
    sumFold (((Fin.foldr.loop n List.cons k hk l).filter (fun j=>decide (i≤j.val))).map t) =
      tally (extendTerm t i) k + sumFold ((l.filter (fun j=>decide (i≤j.val))).map t) := by
  induction k generalizing l with
  | zero => exact (Nat.zero_add _).symm
  | succ k ih =>
    change sumFold (((Fin.foldr.loop n List.cons k (Nat.le_of_lt hk) (⟨k,hk⟩::l)).filter (fun j=>decide (i≤j.val))).map t)=_
    rw [ih (Nat.le_of_lt hk),sumStep]
    change tally (extendTerm t i) k + ((if i≤k then t ⟨k,hk⟩ else 0) + _) = (tally (extendTerm t i) k + extendTerm t i k)+_
    have e : extendTerm t i k=(if i≤k then t ⟨k,hk⟩ else 0) := dif_pos hk
    rw [e]
    exact (Nat.add_assoc _ _ _).symm
theorem tailTally {n:Nat} (t:Fin n→Nat) (i:Nat) : tailSum t i=tally (extendTerm t i) n :=
  (foldSum t i n (Nat.le_refl n) []).trans (Nat.add_zero _)
open Peanlib.FinTableBase
abbrev Relation (a b e f n p t:Nat) := ∀ i x y, NLt i n→Cell a b i x→Cell e f i y→
  NPair (i=p→x=y+t) (i≠p→x=y)
abbrev DeltaLaw := ∀ a b c d e f g h n p t:Nat, Steps a b c d n→Steps e f g h n→Cell c d 0 0→Cell g h 0 0→
  Relation a b e f n p t→∀ k y z, NLe k n→Cell g h k y→Cell c d k z→
  NPair (NLe k p→z=y) (NLt p k→z=y+t)
abbrev ZeroLaw := ∀ a b c d n:Nat, Steps a b c d n→Cell c d 0 0→(∀ i,NLt i n→Cell a b i 0)→
  ∀ k y, NLe k n→Cell c d k y→y=0
abbrev Cert := NPair AppendLaw (NPair DeltaLaw ZeroLaw)
theorem sumAppend (cert:Cert) : AppendLaw := fun a b n y no=>cert (fun law _=>law a b n y no)
theorem deltaLaw (cert:Cert) : DeltaLaw :=
  fun a b c d e f g h n p t s1 s2 ini1 ini2 rel k y z hk hy hz no => cert (fun _ both=>both (fun law _=>law a b c d e f g h n p t s1 s2 ini1 ini2 rel k y z hk hy hz no))
theorem zeroLaw (cert:Cert) : ZeroLaw :=
  fun a b c d n st ini z k y hk hy => Decidable.byContradiction fun no=>cert (fun _ both=>both (fun _ law=>no (law a b c d n st ini z k y hk hy)))
theorem relationCode {n:Nat} (t:Fin n→Nat) (i:Nat) (hi:i<n) {a b e f:Nat}
    (u:Table a b n (extendTerm t i)) (v:Table e f n (extendTerm t (i+1))) :
    Relation a b e f n i (t ⟨i,hi⟩) := by
  intro j x y hj hx hy no
  have hj' := (nLtIff j n).mp hj
  have ex := cellUnique hx (u j hj)
  have ey := cellUnique hy (v j hj)
  have ex' : extendTerm t i j=(if i≤j then t ⟨j,hj'⟩ else 0) := dif_pos hj'
  have ey' : extendTerm t (i+1) j=(if i+1≤j then t ⟨j,hj'⟩ else 0) := dif_pos hj'
  apply no
  · intro h
    subst j
    rw [if_pos (Nat.le_refl i)] at ex'
    rw [if_neg (Nat.not_succ_le_self i)] at ey'
    exact (ex.trans ex').trans ((Nat.zero_add _).symm.trans (congrArg (fun z=>z+t ⟨i,hi⟩) (ey.trans ey').symm))
  · intro h
    by_cases hb:i≤j
    · have hp : i+1≤j := Nat.lt_of_le_of_ne hb (fun he=>h he.symm)
      rw [if_pos hb] at ex'
      rw [if_pos hp] at ey'
      exact (ex.trans ex').trans (ey.trans ey').symm
    · have hn : ¬i+1≤j := fun he=>hb (Nat.le_trans (Nat.le_succ i) he)
      rw [if_neg hb] at ex'
      rw [if_neg hn] at ey'
      exact (ex.trans ex').trans (ey.trans ey').symm
theorem tallyRec (cert:Cert) {n:Nat} (t:Fin n→Nat) (i:Nat) (hi:i<n) :
    tally (extendTerm t i) n=t ⟨i,hi⟩+tally (extendTerm t (i+1)) n := by
  apply Decidable.byContradiction
  intro no
  let F := extendTerm t i
  let G := extendTerm t (i+1)
  apply tableExists (sumAppend cert) F n
  intro a ha
  apply ha
  intro b ta
  apply tableExists (sumAppend cert) (tally F) (n+1)
  intro c hc
  apply hc
  intro d tc
  apply tableExists (sumAppend cert) G n
  intro e he
  apply he
  intro f te
  apply tableExists (sumAppend cert) (tally G) (n+1)
  intro g hg
  apply hg
  intro h tg
  have ini1 : Cell c d 0 0 := tc 0 ((nLtIff _ _).mpr (Nat.succ_pos n))
  have ini2 : Cell g h 0 0 := tg 0 ((nLtIff _ _).mpr (Nat.succ_pos n))
  have hy := tg n ((nLtIff _ _).mpr (Nat.lt_succ_self n))
  have hz := tc n ((nLtIff _ _).mpr (Nat.lt_succ_self n))
  exact deltaLaw cert a b c d e f g h n i (t ⟨i,hi⟩) (stepsCode F ta tc) (stepsCode G te tg) ini1 ini2
    (relationCode t i hi ta te) n (tally G n) (tally F n) ((nLeIff _ _).mpr (Nat.le_refl n)) hy hz
    (fun _ marked => no ((marked ((nLtIff _ _).mpr hi)).trans (Nat.add_comm _ _)))
theorem tailRec (cert:Cert) {n:Nat} (t:Fin n→Nat) (i:Nat) (hi:i<n) :
    tailSum t i=t ⟨i,hi⟩+tailSum t (i+1) :=
  (tailTally t i).trans ((tallyRec cert t i hi).trans (congrArg (fun z=>t ⟨i,hi⟩+z) (tailTally t (i+1)).symm))
theorem tallyZero (cert:Cert) (F:Nat→Nat) (n:Nat) (hz:∀ i<n,F i=0) : tally F n=0 := by
  apply Decidable.byContradiction
  intro no
  apply tableExists (sumAppend cert) F n
  intro a ha
  apply ha
  intro b ta
  apply tableExists (sumAppend cert) (tally F) (n+1)
  intro c hc
  apply hc
  intro d tc
  have z : ∀ i, NLt i n→Cell a b i 0 :=
    fun i hi=>Eq.mp (congrArg (Cell a b i) (hz i ((nLtIff _ _).mp hi))) (ta i hi)
  exact no (zeroLaw cert a b c d n (stepsCode F ta tc) (tc 0 ((nLtIff _ _).mpr (Nat.succ_pos n))) z
    n (tally F n) ((nLeIff _ _).mpr (Nat.le_refl n)) (tc n ((nLtIff _ _).mpr (Nat.lt_succ_self n))))
theorem tailLast (cert:Cert) {n m:Nat} (t:Fin n→Nat) (i:Nat) (hi:i<n) (hm:m=i+1)
    (ht:∀ j:Fin n,m≤j.val→t j=0) : tailSum t i=t ⟨i,hi⟩ := by
  have z : ∀ j<n,extendTerm t (i+1) j=0 := by
    intro j hj
    have e : extendTerm t (i+1) j=(if i+1≤j then t ⟨j,hj⟩ else 0) := dif_pos hj
    by_cases h:i+1≤j
    · exact e.trans ((if_pos h).trans (ht ⟨j,hj⟩ (Eq.mpr (congrArg (fun z=>z≤j) hm) h)))
    · exact e.trans (if_neg h)
  have hz := (tailTally t (i+1)).trans (tallyZero cert (extendTerm t (i+1)) n z)
  exact (tailRec cert t i hi).trans ((congrArg (fun z=>t ⟨i,hi⟩+z) hz).trans (Nat.add_zero _))
end Peanlib.FinSumClean
#print axioms Peanlib.FinSumClean.tailSum
#print axioms Peanlib.FinSumClean.sumStep
#print axioms Peanlib.FinSumClean.foldSum
#print axioms Peanlib.FinSumClean.tailTally
#print axioms Peanlib.FinSumClean.sumAppend
#print axioms Peanlib.FinSumClean.deltaLaw
#print axioms Peanlib.FinSumClean.zeroLaw
#print axioms Peanlib.FinSumClean.relationCode
#print axioms Peanlib.FinSumClean.tallyRec
#print axioms Peanlib.FinSumClean.tailRec
#print axioms Peanlib.FinSumClean.tallyZero
#print axioms Peanlib.FinSumClean.tailLast
theorem sumRawTest {n m:Nat} (t:Fin n→Nat) (j:Fin m) : Fin.accumulate n m t j=Peanlib.FinSumClean.tailSum t j.val := rfl
