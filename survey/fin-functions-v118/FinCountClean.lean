import FinPredicateSupport
import Mathlib.Data.Fintype.Fin
namespace Peanlib.FinCountClean
open Peanlib.FinPredicate
def count {n:Nat} (p:Fin n→Prop) [DecidablePred p] : Nat :=
  ((List.finRange n).filter (fun i => decide (p i))).length
def tally (f:Nat→Nat) : Nat→Nat
  | 0 => 0
  | k+1 => tally f k + f k
theorem filterStep {α:Type} (p:α→Bool) (a:α) (l:List α) :
    ((a::l).filter p).length=(if p a=true then 1 else 0)+(l.filter p).length := by
  change (match p a with | true => a::l.filter p | false => l.filter p).length=_
  cases h:p a with
  | false => exact (Nat.zero_add _).symm
  | true => exact (Nat.one_add _).symm
theorem foldCount {n:Nat} (p:Fin n→Prop) [DecidablePred p] (k:Nat) (hk:k≤n) (l:List (Fin n)) :
    ((Fin.foldr.loop n List.cons k hk l).filter (fun i=>decide (p i))).length =
      tally (extendP p) k + (l.filter (fun i=>decide (p i))).length := by
  induction k generalizing l with
  | zero => exact (Nat.zero_add _).symm
  | succ k ih =>
    change ((Fin.foldr.loop n List.cons k (Nat.le_of_lt hk) (⟨k,hk⟩::l)).filter (fun i=>decide (p i))).length = _
    rw [ih (Nat.le_of_lt hk),filterStep]
    change tally (extendP p) k + ((if decide (p ⟨k,hk⟩)=true then 1 else 0) + (l.filter (fun i=>decide (p i))).length)
      = (tally (extendP p) k + extendP p k) + (l.filter (fun i=>decide (p i))).length
    have he : extendP p k=(if p ⟨k,hk⟩ then 1 else 0) := dif_pos hk
    rw [he]
    by_cases h:p ⟨k,hk⟩
    · rw [if_pos h,if_pos (decide_eq_true h)]
      exact (Nat.add_assoc _ _ _).symm
    · have hb : ¬decide (p ⟨k,hk⟩)=true := fun e=>h (of_decide_eq_true e)
      rw [if_neg h,if_neg hb]
      exact (Nat.add_assoc _ _ _).symm
theorem countTally {n:Nat} (p:Fin n→Prop) [DecidablePred p] : count p=tally (extendP p) n :=
  (foldCount p n (Nat.le_refl n) []).trans (Nat.add_zero _)
open Peanlib.FinTableBase
abbrev Steps (a b c d n : Nat) := ∀ i x y, NLt i n → Cell a b i x → Cell c d i y → Cell c d (i+1) (y+x)
abbrev Shifted (a b e f n : Nat) := ∀ i x, NLt i n → Cell e f i x → Cell a b (i+1) x
abbrev HeadLaw := ∀ a b c d e f g h n x : Nat,
  Steps a b c d (n+1) → Steps e f g h n → Cell c d 0 0 → Cell g h 0 0 → Cell a b 0 x →
  Shifted a b e f n → ∀ i y z, NLe i n → Cell g h i y → Cell c d (i+1) z → z=x+y
abbrev Cert := NPair AppendLaw HeadLaw
theorem countAppend (cert : Cert) : AppendLaw := fun a b n y no=>cert (fun h _=>h a b n y no)
theorem headLaw (cert : Cert) : HeadLaw :=
  fun a b c d e f g h n x sa st ca ct h0 sh i y z hi hy hz => Decidable.byContradiction fun no =>
    cert (fun _ law=>no (law a b c d e f g h n x sa st ca ct h0 sh i y z hi hy hz))
theorem stepsCode (f:Nat→Nat) {a b c d n:Nat} (t:Table a b n f) (u:Table c d (n+1) (tally f)) :
    Steps a b c d n := by
  intro i x y hi hx hy
  have hi' := (nLtIff _ _).mp hi
  have hib : NLt i (n+1) := (nLtIff _ _).mpr (Nat.lt_trans hi' (Nat.lt_succ_self n))
  have xeq := cellUnique hx (t i hi)
  have yeq := cellUnique hy (u i hib)
  have hnext := u (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ hi'))
  exact Eq.mpr (congrArg (Cell c d (i+1)) (congrArg₂ Nat.add yeq xeq)) hnext
theorem shiftCode {n : Nat} (p:Fin (n+1)→Prop) [DecidablePred p] {a b e f : Nat}
    (t:Table a b (n+1) (extendP p)) (u:Table e f n (extendP (fun i:Fin n=>p i.succ))) :
    Shifted a b e f n := by
  intro i x hi hx
  have hi' := (nLtIff i n).mp hi
  have e1 := cellUnique hx (u i hi)
  have e2l : extendP (fun j:Fin n=>p j.succ) i=(if p (⟨i,hi'⟩ : Fin n).succ then 1 else 0) := dif_pos hi'
  have e2r : extendP p (i+1)=(if p (⟨i,hi'⟩ : Fin n).succ then 1 else 0) := dif_pos (Nat.succ_lt_succ hi')
  have e2 := e2l.trans e2r.symm
  exact Eq.mpr (congrArg (Cell a b (i+1)) (e1.trans e2)) (t (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ hi')))
theorem tallyHead (cert : Cert) {n:Nat} (p:Fin (n+1)→Prop) [DecidablePred p] :
    tally (extendP p) (n+1)=extendP p 0+tally (extendP (fun i:Fin n=>p i.succ)) n := by
  apply Decidable.byContradiction
  intro no
  let f := extendP p
  let g := extendP (fun i:Fin n=>p i.succ)
  apply tableExists (countAppend cert) f (n+1)
  intro a ha
  apply ha
  intro b ta
  apply tableExists (countAppend cert) (tally f) (n+2)
  intro c hc
  apply hc
  intro d tc
  apply tableExists (countAppend cert) g n
  intro e he
  apply he
  intro f' te
  apply tableExists (countAppend cert) (tally g) (n+1)
  intro g' hg
  apply hg
  intro h tg
  have ca : Cell c d 0 0 := tc 0 ((nLtIff _ _).mpr (Nat.succ_pos _))
  have ct : Cell g' h 0 0 := tg 0 ((nLtIff _ _).mpr (Nat.succ_pos _))
  have h0 := ta 0 ((nLtIff _ _).mpr (Nat.succ_pos _))
  have hz := tc (n+1) ((nLtIff _ _).mpr (Nat.lt_succ_self _))
  have hy := tg n ((nLtIff _ _).mpr (Nat.lt_succ_self _))
  exact no (headLaw cert a b c d e f' g' h n (f 0) (stepsCode f ta tc) (stepsCode g te tg) ca ct h0
    (shiftCode p ta te) n (tally g n) (tally f (n+1)) ((nLeIff _ _).mpr (Nat.le_refl n)) hy hz)
theorem succCountPrime (cert : Cert) {n:Nat} (p:Fin (n+1)→Prop) [DecidablePred p] :
    count p=(if p (⟨0,Nat.succ_pos n⟩ : Fin (n+1)) then 1 else 0)+count (fun i:Fin n=>p i.succ) := by
  have h := tallyHead cert p
  rw [←countTally p,←countTally (fun i:Fin n=>p i.succ)] at h
  have h0 : extendP p 0=(if p (⟨0,Nat.succ_pos n⟩ : Fin (n+1)) then 1 else 0) := dif_pos (Nat.succ_pos n)
  exact h.trans (congrArg (fun z=>z+count (fun i:Fin n=>p i.succ)) h0)
theorem succCount (cert : Cert) {n:Nat} (p:Fin (n+1)→Prop) [DecidablePred p] :
    count p=if p (⟨0,Nat.succ_pos n⟩ : Fin (n+1)) then count (fun i:Fin n=>p i.succ)+1 else count (fun i:Fin n=>p i.succ) := by
  have h := succCountPrime cert p
  by_cases hp:p (⟨0,Nat.succ_pos n⟩ : Fin (n+1))
  · rw [if_pos hp] at h ⊢
    exact h.trans (Nat.add_comm _ _)
  · rw [if_neg hp] at h ⊢
    exact h.trans (Nat.zero_add _)
end Peanlib.FinCountClean
#print axioms Peanlib.FinCountClean.count
#print axioms Peanlib.FinCountClean.foldCount
#print axioms Peanlib.FinCountClean.countTally
#print axioms Peanlib.FinCountClean.countAppend
#print axioms Peanlib.FinCountClean.headLaw
#print axioms Peanlib.FinCountClean.stepsCode
#print axioms Peanlib.FinCountClean.shiftCode
#print axioms Peanlib.FinCountClean.tallyHead
#print axioms Peanlib.FinCountClean.succCountPrime
#print axioms Peanlib.FinCountClean.succCount
theorem countRawTest {n:Nat} (p:Fin n→Prop) [DecidablePred p] :
    Finset.card (Finset.univ.filter p)=Peanlib.FinCountClean.count p := rfl
