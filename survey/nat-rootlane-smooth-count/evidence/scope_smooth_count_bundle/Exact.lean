import Replay
import FilterView
namespace Peanlib.SmoothCountExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.SmoothFilterPilot
theorem divisorRangeUpperEq (a k : Nat) : (a+1)+k=a+(k+1) :=
  (Nat.add_assoc a 1 k).trans (congrArg (a+·) (Nat.add_comm 1 k))

theorem divisorRangeMem (a k x : Nat) : x∈List.range' a k ↔ a≤x ∧ x<a+k := by
  induction k generalizing a with
  | zero =>
    constructor
    · intro h; cases h
    · intro h; exact False.elim (Nat.not_lt_of_ge h.1 (Eq.mp (congrArg (Nat.lt x) (Nat.add_zero a)) h.2))
  | succ k ih =>
    change x∈a::List.range' (a+1) k ↔ a≤x ∧ x<a+(k+1)
    constructor
    · intro hm
      cases hm with
      | head => exact ⟨Nat.le_refl _,Nat.add_lt_add_left (Nat.zero_lt_succ k) x⟩
      | tail _ hm =>
        have h := (ih (a+1)).mp hm
        exact ⟨Nat.le_trans (Nat.le_succ a) h.1,Eq.mp (congrArg (Nat.lt x) (divisorRangeUpperEq a k)) h.2⟩
    · intro h
      by_cases e:x=a
      · exact Eq.mpr (congrArg (fun t=>t∈a::List.range' (a+1) k) e) (List.Mem.head _)
      · exact List.Mem.tail a ((ih (a+1)).mpr ⟨Nat.lt_of_le_of_ne h.1 (fun h=>e h.symm),
          Eq.mpr (congrArg (Nat.lt x) (divisorRangeUpperEq a k)) h.2⟩)

theorem divisorRangeSnoc (a k : Nat) : List.range' a (k+1)=List.range' a k++[a+k] := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    change a::List.range' (a+1) (k+1)=(a::List.range' (a+1) k)++[a+(k+1)]
    exact congrArg (List.cons a) ((ih (a+1)).trans (congrArg (fun t=>List.range' (a+1) k++[t]) (divisorRangeUpperEq a k)))

theorem pairAppendAssoc (l m n : List Nat) : (l++m)++n=l++(m++n) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons a) ih

theorem cleanRangeLoopAppend (k : Nat) (l : List Nat) :
    List.range.loop k l=List.range' 0 k++l := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    change List.range.loop k (k::l)=List.range' 0 (k+1)++l
    have e := divisorRangeSnoc 0 k
    have eq := e.trans (congrArg (fun t=>List.range' 0 k++[t]) (Nat.zero_add k))
    exact (ih (k::l)).trans ((pairAppendAssoc (List.range' 0 k) [k] l).symm.trans (congrArg (·++l) eq.symm))

theorem cleanAppendNilNat (l : List Nat) : l++[]=l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons a) ih

theorem cleanRangeRange' (k : Nat) : List.range k=List.range' 0 k :=
  (cleanRangeLoopAppend k []).trans (cleanAppendNilNat _)

theorem cleanRangeMem (k d : Nat) : d∈List.range k ↔ d<k := by
  rw [cleanRangeRange']
  constructor
  · intro h
    exact Eq.mp (congrArg (Nat.lt d) (Nat.zero_add k)) ((divisorRangeMem 0 k d).mp h).2
  · intro h
    exact (divisorRangeMem 0 k d).mpr ⟨Nat.zero_le _,Eq.mpr (congrArg (Nat.lt d) (Nat.zero_add k)) h⟩

theorem filterMember (f:Nat→Bool) (l:List Nat) (d:Nat) : d∈l.filter f ↔ d∈l ∧ f d=true := by
  induction l with
  | nil =>
    constructor
    · intro h; cases h
    · intro h; cases h.1
  | cons a l ih =>
    by_cases h : f a=true
    · rw [List.filter_cons_of_pos h]
      constructor
      · intro H
        cases H with
        | head => exact ⟨List.Mem.head _,h⟩
        | tail _ H => exact ⟨List.Mem.tail _ (ih.mp H).1,(ih.mp H).2⟩
      · intro H
        have hD := H.2
        cases H.1 with
        | head => exact List.Mem.head _
        | tail _ H => exact List.Mem.tail _ (ih.mpr ⟨H,hD⟩)
    · rw [List.filter_cons_of_neg h]
      constructor
      · intro H; exact ⟨List.Mem.tail _ (ih.mp H).1,(ih.mp H).2⟩
      · intro H
        have hd := H.2
        cases H.1 with
        | head => exact False.elim (h hd)
        | tail _ H => exact ih.mpr ⟨H,hd⟩

theorem rangeBound (N m : Nat) : m<N+1 ↔ m≤N := by
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro app rest; apply rest; intro rangeLaw partition
  exact deny ((nBiIff (nLtIff _ _) (nLeIff _ _)).mp (rangeLaw N m))
theorem memUpTo : ∀ {N k n:Nat}, n∈smoothList N k ↔ n≤N ∧ CleanSmooth k n := by
  intro N k n
  have localBound : n<N+1 ↔ n≤N := by
    apply Stable.take; intro deny; apply Replay.exportedNegative
    intro app rest; apply rest; intro rangeLaw partition
    exact deny ((nBiIff (nLtIff _ _) (nLeIff _ _)).mp (rangeLaw N n))
  constructor
  · intro h
    have H := (filterMember (fun m=>@decide _ (smoothDec k m)) (List.range (N+1)) n).mp h
    exact ⟨localBound.mp ((cleanRangeMem _ _).mp H.1),@of_decide_eq_true _ (smoothDec k n) H.2⟩
  · intro H
    exact (filterMember (fun m=>@decide _ (smoothDec k m)) (List.range (N+1)) n).mpr ⟨(cleanRangeMem _ _).mpr (localBound.mpr H.1),@decide_eq_true _ (smoothDec k n) H.2⟩

def sTest (k d:Nat) : Bool := @decide _ (smoothDec k d)
def rTest (k d:Nat) : Bool := @decide _ (roughDec k d)
def countOp (f:Nat→Bool) (x d:Nat) := if f d=true then x+1 else x
theorem foldCountEnd (f:Nat→Bool) (l:List Nat) (v:Nat) : foldScan (countOp f) l v l.length = v+(l.filter f).length := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih =>
    change foldScan (countOp f) (a::l) v (l.length+1)=v+((a::l).filter f).length
    rw [foldScanCons]; unfold countOp
    by_cases h:f a=true
    · rw [if_pos h, List.filter_cons_of_pos h]
      change foldScan (countOp f) l (v+1) l.length=v+((l.filter f).length+1)
      exact (ih (v+1)).trans (Nat.add_right_comm v 1 (l.filter f).length)
    · rw [if_neg h,List.filter_cons_of_neg h]
      exact ih v
theorem rangeLen (a n:Nat) : (List.range' a n).length=n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => exact congrArg (·+1) (ih (a+1))
theorem countStep (k d x y:Nat) (hd:d≠0) : countOp (sTest k) x d+countOp (rTest k) y d = x+y+1 := by
  unfold countOp
  cases h:smoothDec k d with
  | isTrue hs =>
    have et:sTest k d=true := @decide_eq_true _ (smoothDec k d) hs
    have ef:rTest k d=false := @decide_eq_false _ (roughDec k d) (fun H=>H.2 hs)
    rw [if_pos et,if_neg (fun h=>Bool.noConfusion (ef.symm.trans h))]
    exact Nat.add_right_comm x 1 y
  | isFalse hs =>
    have ef:sTest k d=false := @decide_eq_false _ (smoothDec k d) hs
    have et:rTest k d=true := @decide_eq_true _ (roughDec k d) ⟨hd,hs⟩
    rw [if_neg (fun h=>Bool.noConfusion (ef.symm.trans h)),if_pos et]
    exact (Nat.add_assoc x y 1).symm
theorem countPartition (N k:Nat) : (smoothList N k).length+(roughList N k).length=N := by
  let l := List.range' 1 N
  have hRange: List.range (N+1)=0::l := cleanRangeRange' _
  have sz:sTest k 0=false := @decide_eq_false _ (smoothDec k 0) (fun H=>H.1 rfl)
  have rz:rTest k 0=false := @decide_eq_false _ (roughDec k 0) (fun H=>H.1 rfl)
  change ((List.range (N+1)).filter (sTest k)).length+((List.range (N+1)).filter (rTest k)).length=N
  rw [hRange,List.filter_cons_of_neg (fun h=>Bool.noConfusion (sz.symm.trans h)),List.filter_cons_of_neg (fun h=>Bool.noConfusion (rz.symm.trans h))]
  let F := foldScan (countOp (sTest k)) l 0
  let G := foldScan (countOp (rTest k)) l 0
  apply Decidable.byContradiction; intro deny; apply Replay.exportedNegative
  intro app rest; apply rest; intro rangeLaw partition
  apply withTwoTables app l.length F G; intro a b c d tf tg
  have step : ∀ i x y u v, NLt i l.length → Cell a b i x → Cell c d i y → Cell a b (i+1) u → Cell c d (i+1) v → u+v=x+y+1 := by
    intro i x y u v hi cx cy cu cv
    have hi' := (nLtIff _ _).mp hi
    have h0 := (nLtIff i (l.length+1)).mpr (Nat.lt_succ_of_lt hi')
    have h1 := (nLtIff (i+1) (l.length+1)).mpr (Nat.succ_lt_succ hi')
    have ex := cellUnique cx (tf i h0)
    have ey := cellUnique cy (tg i h0)
    have eu := cellUnique cu (tf (i+1) h1)
    have ev := cellUnique cv (tg (i+1) h1)
    rw [ex,ey,eu,ev]
    change countOp (sTest k) (F i) (readNat l i)+countOp (rTest k) (G i) (readNat l i)=F i+G i+1
    have hpos := ((divisorRangeMem 1 N _).mp (readNatMem l i hi')).1
    exact countStep k _ _ _ (fun h=>Nat.not_succ_le_zero 0 (Eq.mp (congrArg (Nat.le 1) h) hpos))
  have h := partition a b c d l.length (F l.length) (G l.length) (firstCell tf) (firstCell tg) (lastCell tf) (lastCell tg) step
  have ef : F l.length=(l.filter (sTest k)).length := (foldCountEnd _ _ 0).trans (Nat.zero_add _)
  have eg : G l.length=(l.filter (rTest k)).length := (foldCountEnd _ _ 0).trans (Nat.zero_add _)
  exact deny ((congrArg₂ (·+·) ef.symm eg.symm).trans (h.trans (rangeLen 1 N)))
end Peanlib.SmoothCountExact
#print axioms Peanlib.SmoothCountExact.memUpTo
#print axioms Peanlib.SmoothCountExact.countPartition
