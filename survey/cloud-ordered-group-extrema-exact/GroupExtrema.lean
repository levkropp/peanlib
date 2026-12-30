import CompareTagExact
import Mathlib.Algebra.Order.Group.MinMax
namespace Peanlib.CloudGroupExtrema
open Peanlib.CompareTagExact
universe u v
set_option linter.unusedSectionVars false
variable {A:Type u} {B:Type v} [l:LinearOrder A]
local instance (priority:=3000) suppliedPartial : PartialOrder A := l.toPartialOrder
local instance (priority:=3000) suppliedPreorder : Preorder A := l.toPartialOrder.toPreorder
local instance (priority:=3000) suppliedLE : LE A := l.toPartialOrder.toPreorder.toLE
local instance (priority:=3000) suppliedLT : LT A := l.toPartialOrder.toPreorder.toLT
local instance (priority:=3000) suppliedDecLE : DecidableLE A := l.toDecidableLE
local instance (priority:=3000) suppliedDecLT : DecidableLT A := l.toDecidableLT
local instance (priority:=3000) suppliedMin : Min A := l.toMin
local instance (priority:=3000) suppliedMax : Max A := l.toMax
private theorem tri (a b:A) : a<b∨a=b∨b<a := by
  cases h:cmp a b with
  | lt=>exact Or.inl ((cmpLtIffCF a b).mp h)
  | eq=>exact Or.inr (Or.inl ((cmpEqIffCF a b).mp h))
  | gt=>exact Or.inr (Or.inr ((cmpGtIffCF a b).mp h))
private theorem totalPA (a b:A) : a≤b∨b≤a := by
  obtain h|h|h:=tri a b
  · exact Or.inl h.le
  · exact Or.inl (le_of_eq h)
  · exact Or.inr h.le
private theorem ltOrGE (a b:A) : a<b∨b≤a := by
  obtain h|h|h:=tri a b
  · exact Or.inl h
  · exact Or.inr (le_of_eq h.symm)
  · exact Or.inr h.le
private theorem leOrGT (a b:A) : a≤b∨b<a := by
  obtain h|h|h:=tri a b
  · exact Or.inl h.le
  · exact Or.inl (le_of_eq h)
  · exact Or.inr h
private theorem minL {a b:A} (h:a≤b) : min a b=a := by rw [l.min_def,if_pos h]
private theorem minR {a b:A} (h:b≤a) : min a b=b := by
  by_cases h':a≤b
  · exact (minL h').trans (le_antisymm h' h)
  · rw [l.min_def,if_neg h']
private theorem maxR {a b:A} (h:a≤b) : max a b=b := by rw [l.max_def,if_pos h]
private theorem maxL {a b:A} (h:b≤a) : max a b=a := by
  by_cases h':a≤b
  · exact (maxR h').trans (le_antisymm h h')
  · rw [l.max_def,if_neg h']
private theorem mapMin (g:A→A) (h:Monotone g) (a b:A) : min (g a) (g b)=g (min a b) := by
  obtain e|e:=totalPA a b
  · rw [minL e,minL (h e)]
  · rw [minR e,minR (h e)]
private theorem mapMax (g:A→A) (h:Monotone g) (a b:A) : max (g a) (g b)=g (max a b) := by
  obtain e|e:=totalPA a b
  · rw [maxR e,maxR (h e)]
  · rw [maxL e,maxL (h e)]
private theorem minLeL (a b:A) : min a b≤a := by
  obtain e|e:=totalPA a b
  · rw [minL e]
  · rw [minR e];exact e
private theorem minLeR (a b:A) : min a b≤b := by
  obtain e|e:=totalPA a b
  · rw [minL e];exact e
  · rw [minR e]
private theorem maxLe {a b c:A} (h:a≤c) (k:b≤c) : max a b≤c := by
  obtain e|e:=totalPA a b
  · rw [maxR e];exact k
  · rw [maxL e];exact h
private theorem leMaxL (a b:A) : a≤max a b := by
  obtain e|e:=totalPA a b
  · rw [maxR e];exact e
  · rw [maxL e]
private theorem leMaxR (a b:A) : b≤max a b := by
  obtain e|e:=totalPA a b
  · rw [maxR e]
  · rw [maxL e];exact e
private theorem mapAntiMax (f:A→A) (hf:Antitone f) (a b:A) : min (f a) (f b)=f (max a b) := by
  obtain e|e:=totalPA a b
  · rw [maxR e,minR (hf e)]
  · rw [maxL e,minL (hf e)]
private theorem mapAntiMin (f:A→A) (hf:Antitone f) (a b:A) : max (f a) (f b)=f (min a b) := by
  obtain e|e:=totalPA a b
  · rw [minL e,maxL (hf e)]
  · rw [minR e,maxR (hf e)]
theorem minInvLe {A:Type u} [Inv A] [l:LinearOrder A] {x y:A} : min x⁻¹ y⁻¹≤(max x y)⁻¹ := by
  obtain e|e:=totalPA x y
  · rw [maxR e];exact minLeR _ _
  · rw [maxL e];exact minLeL _ _
section Mul
local instance (priority:=4000) cleanInv {A:Type u} [Group A] : Inv A := (inferInstance:DivInvMonoid A).toInv
local instance (priority:=4000) cleanOne {A:Type u} [Group A] : One A := (inferInstance:MulOneClass A).toOne
local instance (priority:=3000) cleanInvOne {A:Type u} [Group A] : DivInvOneMonoid A where
  toDivInvMonoid := inferInstance
  inv_one := (mul_one ((1:A)⁻¹)).symm.trans (Group.inv_mul_cancel 1)
private theorem mulLeft {A:Type u} [Mul A] [LE A] [MulLeftMono A] (a:A) {b c:A} (h:b≤c) : a*b≤a*c := CovariantClass.elim (μ:=fun x y:A=>x*y) (r:=(·≤·)) a h
private theorem invOneLe {A:Type u} [Group A] [l:LinearOrder A] [MulLeftMono A] {a:A} (h:a≤1) : 1≤a⁻¹ := by
  have e:=mulLeft a⁻¹ h
  rwa [inv_mul_cancel,mul_one] at e
private theorem invLeOne {A:Type u} [Group A] [l:LinearOrder A] [MulLeftMono A] {a:A} (h:1≤a) : a⁻¹≤1 := by
  have e:=mulLeft a⁻¹ h
  rwa [inv_mul_cancel,mul_one] at e
theorem maxOneDivMaxInv {A:Type u} [Group A] [l:LinearOrder A] [MulLeftMono A] (a:A) : max a 1/max a⁻¹ 1=a := by
  obtain e|e:=totalPA a 1
  · rw [maxR e,maxL (invOneLe e),div_eq_mul_inv,inv_inv,one_mul]
  · rw [maxL e,maxR (invLeOne e),div_eq_mul_inv,inv_one,mul_one]
theorem maxInvOne {A:Type u} [Group A] [l:LinearOrder A] [MulLeftMono A] (a:A) : max a⁻¹ 1=a⁻¹*max a 1 := by
  obtain e|e:=totalPA a 1
  · rw [maxR e,maxL (invOneLe e),mul_one]
  · rw [maxL e,maxR (invLeOne e),inv_mul_cancel]
private theorem cgMulLeft {A:Type u} [CommGroup A] [l:LinearOrder A] [IsOrderedMonoid A] (a:A) {b c:A} (h:b≤c) : a*b≤a*c := IsOrderedMonoid.mul_le_mul_right b c h a
private theorem cgMulRight {A:Type u} [CommGroup A] [l:LinearOrder A] [IsOrderedMonoid A] (a:A) {b c:A} (h:b≤c) : b*a≤c*a := IsOrderedMonoid.mul_le_mul_left b c h a
private theorem cgInvAnti {A:Type u} [CommGroup A] [l:LinearOrder A] [IsOrderedMonoid A] : Antitone (Inv.inv:A→A) := by
  intro x y h
  have e:=cgMulLeft y⁻¹ h
  rw [inv_mul_cancel] at e
  have q:=cgMulRight x⁻¹ e
  rwa [mul_assoc,mul_inv_cancel,mul_one,one_mul] at q
theorem minInvInv {A:Type u} [CommGroup A] [l:LinearOrder A] [IsOrderedMonoid A] (a b:A) : min a⁻¹ b⁻¹=(max a b)⁻¹ := mapAntiMax Inv.inv cgInvAnti a b
theorem maxInvInv {A:Type u} [CommGroup A] [l:LinearOrder A] [IsOrderedMonoid A] (a b:A) : max a⁻¹ b⁻¹=(min a b)⁻¹ := mapAntiMin Inv.inv cgInvAnti a b
theorem minDivRight {A:Type u} [CommGroup A] [l:LinearOrder A] [IsOrderedMonoid A] (a b c:A) : min (a/c) (b/c)=min a b/c := by
  simp only [div_eq_mul_inv]
  exact mapMin (fun x=>x*c⁻¹) (fun _ _=>cgMulRight c⁻¹) a b
theorem maxDivRight {A:Type u} [CommGroup A] [l:LinearOrder A] [IsOrderedMonoid A] (a b c:A) : max (a/c) (b/c)=max a b/c := by
  simp only [div_eq_mul_inv]
  exact mapMax (fun x=>x*c⁻¹) (fun _ _=>cgMulRight c⁻¹) a b
theorem minDivLeft {A:Type u} [CommGroup A] [l:LinearOrder A] [IsOrderedMonoid A] (a b c:A) : min (a/b) (a/c)=a/max b c := by
  simp only [div_eq_mul_inv]
  exact mapAntiMax (fun x=>a*x⁻¹) (fun _ _ h=>cgMulLeft a (cgInvAnti h)) b c
theorem maxDivLeft {A:Type u} [CommGroup A] [l:LinearOrder A] [IsOrderedMonoid A] (a b c:A) : max (a/b) (a/c)=a/min b c := by
  simp only [div_eq_mul_inv]
  exact mapAntiMin (fun x=>a*x⁻¹) (fun _ _ h=>cgMulLeft a (cgInvAnti h)) b c
end Mul
section Add
local instance (priority:=4000) cleanNeg {A:Type u} [AddGroup A] : Neg A := (inferInstance:SubNegMonoid A).toNeg
local instance (priority:=4000) cleanZero {A:Type u} [AddGroup A] : Zero A := (inferInstance:AddMonoid A).toZero
local instance (priority:=3000) cleanNegZero {A:Type u} [AddGroup A] : SubNegZeroMonoid A where
  toSubNegMonoid := inferInstance
  neg_zero := (add_zero (-(0:A))).symm.trans (AddGroup.neg_add_cancel 0)
private theorem addLeft {A:Type u} [Add A] [LE A] [AddLeftMono A] (a:A) {b c:A} (h:b≤c) : a+b≤a+c := CovariantClass.elim (μ:=fun x y:A=>x+y) (r:=(·≤·)) a h
private theorem negZeroLe {A:Type u} [AddGroup A] [l:LinearOrder A] [AddLeftMono A] {a:A} (h:a≤0) : 0≤ -a := by
  have e:=addLeft (-a) h
  rwa [neg_add_cancel,add_zero] at e
private theorem negLeZero {A:Type u} [AddGroup A] [l:LinearOrder A] [AddLeftMono A] {a:A} (h:0≤a) : -a≤0 := by
  have e:=addLeft (-a) h
  rwa [neg_add_cancel,add_zero] at e
theorem maxZeroSubMaxNeg {A:Type u} [AddGroup A] [l:LinearOrder A] [AddLeftMono A] (a:A) : max a 0-max (-a) 0=a := by
  obtain e|e:=totalPA a 0
  · rw [maxR e,maxL (negZeroLe e),sub_eq_add_neg,neg_neg,zero_add]
  · rw [maxL e,maxR (negLeZero e),sub_eq_add_neg,neg_zero,add_zero]
theorem maxNegZero {A:Type u} [AddGroup A] [l:LinearOrder A] [AddLeftMono A] (a:A) : max (-a) 0= -a+max a 0 := by
  obtain e|e:=totalPA a 0
  · rw [maxR e,maxL (negZeroLe e),add_zero]
  · rw [maxL e,maxR (negLeZero e),neg_add_cancel]
private theorem cgAddLeft {A:Type u} [AddCommGroup A] [l:LinearOrder A] [IsOrderedAddMonoid A] (a:A) {b c:A} (h:b≤c) : a+b≤a+c := IsOrderedAddMonoid.add_le_add_right b c h a
private theorem cgAddRight {A:Type u} [AddCommGroup A] [l:LinearOrder A] [IsOrderedAddMonoid A] (a:A) {b c:A} (h:b≤c) : b+a≤c+a := IsOrderedAddMonoid.add_le_add_left b c h a
private theorem cgNegAnti {A:Type u} [AddCommGroup A] [l:LinearOrder A] [IsOrderedAddMonoid A] : Antitone (Neg.neg:A→A) := by
  intro x y h
  have e:=cgAddLeft (-y) h
  rw [neg_add_cancel] at e
  have q:=cgAddRight (-x) e
  rwa [add_assoc,add_neg_cancel,add_zero,zero_add] at q
theorem minNegNeg {A:Type u} [AddCommGroup A] [l:LinearOrder A] [IsOrderedAddMonoid A] (a b:A) : min (-a) (-b)= -(max a b) := mapAntiMax Neg.neg cgNegAnti a b
theorem maxNegNeg {A:Type u} [AddCommGroup A] [l:LinearOrder A] [IsOrderedAddMonoid A] (a b:A) : max (-a) (-b)= -(min a b) := mapAntiMin Neg.neg cgNegAnti a b
theorem minSubRight {A:Type u} [AddCommGroup A] [l:LinearOrder A] [IsOrderedAddMonoid A] (a b c:A) : min (a-c) (b-c)=min a b-c := by
  simp only [sub_eq_add_neg]
  exact mapMin (fun x=>x+(-c)) (fun _ _=>cgAddRight (-c)) a b
theorem maxSubRight {A:Type u} [AddCommGroup A] [l:LinearOrder A] [IsOrderedAddMonoid A] (a b c:A) : max (a-c) (b-c)=max a b-c := by
  simp only [sub_eq_add_neg]
  exact mapMax (fun x=>x+(-c)) (fun _ _=>cgAddRight (-c)) a b
theorem minSubLeft {A:Type u} [AddCommGroup A] [l:LinearOrder A] [IsOrderedAddMonoid A] (a b c:A) : min (a-b) (a-c)=a-max b c := by
  simp only [sub_eq_add_neg]
  exact mapAntiMax (fun x=>a+(-x)) (fun _ _ h=>cgAddLeft a (cgNegAnti h)) b c
theorem maxSubLeft {A:Type u} [AddCommGroup A] [l:LinearOrder A] [IsOrderedAddMonoid A] (a b c:A) : max (a-b) (a-c)=a-min b c := by
  simp only [sub_eq_add_neg]
  exact mapAntiMin (fun x=>a+(-x)) (fun _ _ h=>cgAddLeft a (cgNegAnti h)) b c
private theorem maxSubBound {A:Type u} [AddCommGroup A] [l:LinearOrder A] [IsOrderedAddMonoid A] (a b c d:A) : max a b-max c d≤max (a-c) (b-d) := by
  obtain e|e:=totalPA a b
  · rw [maxR e]
    have h:=cgAddLeft b (cgNegAnti (leMaxR c d))
    exact le_trans (show b-max c d≤b-d from (by simpa only [sub_eq_add_neg] using h)) (leMaxR (a-c) (b-d))
  · rw [maxL e]
    have h:=cgAddLeft a (cgNegAnti (leMaxL c d))
    exact le_trans (show a-max c d≤a-c from (by simpa only [sub_eq_add_neg] using h)) (leMaxL (a-c) (b-d))
theorem maxSubMax {A:Type u} [AddCommGroup A] [l:LinearOrder A] [IsOrderedAddMonoid A] (a b c d:A) : max a b-max c d≤max (a-c) (b-d) := maxSubBound a b c d
private theorem minSubBound {A:Type u} [AddCommGroup A] [l:LinearOrder A] [IsOrderedAddMonoid A] (a b c d:A) : min a b-min c d≤max (a-c) (b-d) := by
  obtain e|e:=totalPA c d
  · rw [minL e]
    have h:=cgAddRight (-c) (minLeL a b)
    exact le_trans (show min a b-c≤a-c from (by simpa only [sub_eq_add_neg] using h)) (leMaxL (a-c) (b-d))
  · rw [minR e]
    have h:=cgAddRight (-d) (minLeR a b)
    exact le_trans (show min a b-d≤b-d from (by simpa only [sub_eq_add_neg] using h)) (leMaxR (a-c) (b-d))
def absCF {A:Type u} [AddGroup A] [l:LinearOrder A] (x:A) : A := max x (-x)
private theorem negSubCF {A:Type u} [AddGroup A] (a b:A) : -(a-b)=b-a := by
  rw [sub_eq_add_neg,neg_add_rev,neg_neg,sub_eq_add_neg]
private theorem absRev {A:Type u} [AddGroup A] [l:LinearOrder A] (a b:A) : absCF (a-b)=absCF (b-a) := by
  unfold absCF
  rw [negSubCF a b,negSubCF b a]
  obtain e|e:=totalPA (a-b) (b-a)
  · rw [maxR e,maxL e]
  · rw [maxL e,maxR e]
private theorem maxMono {A:Type u} [l:LinearOrder A] {a b c d:A} (h:a≤c) (k:b≤d) : max a b≤max c d :=
  maxLe (le_trans h (leMaxL c d)) (le_trans k (leMaxR c d))
theorem absMaxSub {A:Type u} [AddCommGroup A] [l:LinearOrder A] [IsOrderedAddMonoid A] (a b c d:A) : absCF (max a b-max c d)≤max (absCF (a-c)) (absCF (b-d)) := by
  unfold absCF
  apply maxLe
  · exact le_trans (maxSubBound a b c d) (maxMono (leMaxL _ _) (leMaxL _ _))
  · rw [negSubCF]
    have h:=maxSubBound c d a b
    have e:=maxMono (leMaxL (c-a) (-(c-a))) (leMaxL (d-b) (-(d-b)))
    rw [←absCF,←absCF,←absRev a c,←absRev b d] at e
    exact le_trans h e
theorem absMinSub {A:Type u} [AddCommGroup A] [l:LinearOrder A] [IsOrderedAddMonoid A] (a b c d:A) : absCF (min a b-min c d)≤max (absCF (a-c)) (absCF (b-d)) := by
  unfold absCF
  apply maxLe
  · exact le_trans (minSubBound a b c d) (maxMono (leMaxL _ _) (leMaxL _ _))
  · rw [negSubCF]
    have h:=minSubBound c d a b
    have e:=maxMono (leMaxL (c-a) (-(c-a))) (leMaxL (d-b) (-(d-b)))
    rw [←absCF,←absCF,←absRev a c,←absRev b d] at e
    exact le_trans h e
private theorem absNonneg {A:Type u} [AddCommGroup A] [l:LinearOrder A] [IsOrderedAddMonoid A] (a:A) : 0≤absCF a := by
  obtain e|e:=totalPA 0 a
  · exact le_trans e (leMaxL _ _)
  · have h:=cgNegAnti e
    rw [neg_zero] at h
    exact le_trans h (leMaxR _ _)
theorem absMaxSubSame {A:Type u} [AddCommGroup A] [l:LinearOrder A] [IsOrderedAddMonoid A] (a b c:A) : absCF (max a c-max b c)≤absCF (a-b) := by
  have h:=absMaxSub a c b c
  rw [sub_self] at h
  have e : absCF (0:A)=0 := by unfold absCF;rw [neg_zero,maxR (le_refl (0:A))]
  rw [e,maxL (absNonneg (a-b))] at h
  exact h
end Add
end Peanlib.CloudGroupExtrema
