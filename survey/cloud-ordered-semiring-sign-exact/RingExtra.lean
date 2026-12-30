import RingSign
namespace Peanlib.CloudRingExtra
open Peanlib.CompareTagExact Peanlib.CloudRingSign
universe u
variable {A:Type u} [l:LinearOrder A]
local instance (priority:=3000) suppliedPartial : PartialOrder A := l.toPartialOrder
local instance (priority:=3000) suppliedPreorder : Preorder A := l.toPartialOrder.toPreorder
local instance (priority:=3000) suppliedLE : LE A := l.toPartialOrder.toPreorder.toLE
local instance (priority:=3000) suppliedLT : LT A := l.toPartialOrder.toPreorder.toLT
local instance (priority:=3000) suppliedDecLE : DecidableLE A := l.toDecidableLE
local instance (priority:=3000) suppliedDecLT : DecidableLT A := l.toDecidableLT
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
private theorem leOrGT (a b:A) : a≤b∨b<a := by
  obtain h|h|h:=tri a b
  · exact Or.inl h.le
  · exact Or.inl (le_of_eq h)
  · exact Or.inr h
private theorem ltOrGE (a b:A) : a<b∨b≤a := by
  obtain h|h|h:=tri a b
  · exact Or.inl h
  · exact Or.inr (le_of_eq h.symm)
  · exact Or.inr h.le
private theorem ltOfLeNe (a b:A) (h:a≤b) (e:a≠b) : a<b := by
  obtain q|q|q:=tri a b
  · exact q
  · exact False.elim (e q)
  · exact False.elim (not_le_of_gt q h)
private theorem antiWeak (f:A→A) (hf:StrictAnti f) {a b:A} (h:a≤b) : f b≤f a := by
  obtain e|e|e:=tri a b
  · exact (hf e).le
  · rw [e]
  · exact False.elim (not_le_of_gt e h)
private theorem antiLe (f:A→A) (hf:StrictAnti f) (a b:A) : f a≤f b↔b≤a := by
  constructor
  · intro h;obtain e|e:=leOrGT b a
    · exact e
    · exact False.elim (not_le_of_gt (hf e) h)
  · exact antiWeak f hf
private theorem antiLt (f:A→A) (hf:StrictAnti f) (a b:A) : f a<f b↔b<a := by
  constructor
  · intro h;obtain e|e:=ltOrGE b a
    · exact e
    · exact False.elim (not_le_of_gt h (antiWeak f hf e))
  · intro h; exact hf h
private theorem antiReflect (f:A→A) (hf:Antitone f) (a b:A) (h:f a<f b) : b<a := by
  obtain e|e:=ltOrGE b a
  · exact e
  · exact False.elim (not_le_of_gt h (hf e))
private theorem tagAnti (f:A→A) (hf:StrictAnti f) (a b:A) : cmp (f a) (f b)=cmp b a := by
  cases h:cmp b a with
  | lt=>exact (cmpLtIffCF _ _).mpr (hf ((cmpLtIffCF b a).mp h))
  | eq=>exact (cmpEqIffCF _ _).mpr (congrArg f ((cmpEqIffCF b a).mp h).symm)
  | gt=>exact (cmpGtIffCF _ _).mpr (hf ((cmpGtIffCF b a).mp h))
local instance (priority:=4000) cleanWeakLeft {A:Type u} [Semiring A] [l:LinearOrder A] [PosMulStrictMono A] : PosMulMono A where
  mul_le_mul_of_nonneg_left {a} ha {b c} h := by
    obtain e|e|e:=tri a 0
    · exact False.elim (not_le_of_gt e ha)
    · subst a;rw [zero_mul,zero_mul]
    · obtain q|q|q:=tri b c
      · exact (PosMulStrictMono.mul_lt_mul_of_pos_left e q).le
      · rw [q]
      · exact False.elim (not_le_of_gt q h)
local instance (priority:=4000) cleanWeakRight {A:Type u} [Semiring A] [l:LinearOrder A] [MulPosStrictMono A] : MulPosMono A where
  mul_le_mul_of_nonneg_right {c} hc {a b} h := by
    obtain e|e|e:=tri c 0
    · exact False.elim (not_le_of_gt e hc)
    · subst c;rw [mul_zero,mul_zero]
    · obtain q|q|q:=tri a b
      · exact (MulPosStrictMono.mul_lt_mul_of_pos_right e q).le
      · rw [q]
      · exact False.elim (not_le_of_gt q h)
local instance (priority:=4000) cleanAddRight {A:Type u} [Semiring A] [l:LinearOrder A] [AddLeftMono A] : AddRightMono A where
  elim x a b h := by
    change a+x≤b+x
    rw [add_comm a x,add_comm b x]
    exact CovariantClass.elim (μ:=fun x y:A=>x+y) (r:=(·≤·)) x h
local instance (priority:=4000) cleanAddRightStrict {A:Type u} [Semiring A] [l:LinearOrder A] [AddLeftStrictMono A] : AddRightStrictMono A where
  elim x a b h := by
    change a+x<b+x
    rw [add_comm a x,add_comm b x]
    exact CovariantClass.elim (μ:=fun x y:A=>x+y) (r:=(·<·)) x h
local instance (priority:=4000) cleanAddRightReflectLE {A:Type u} [Semiring A] [l:LinearOrder A] [AddLeftReflectLE A] : AddRightReflectLE A where
  le_of_add_le_add_right {x a b} h := by
    rw [add_comm a x,add_comm b x] at h
    exact AddLeftReflectLE.le_of_add_le_add_left h
local instance (priority:=4000) cleanAddRightReflectLT {A:Type u} [Semiring A] [l:LinearOrder A] [AddLeftReflectLT A] : AddRightReflectLT A where
  elim x {a b} h := by
    change a+x<b+x at h
    rw [add_comm a x,add_comm b x] at h
    exact ContravariantClass.elim (μ:=fun x y:A=>x+y) (r:=(·<·)) x h
theorem mulPosIffCF {A:Type u} [Semiring A] [l:LinearOrder A] {a b:A} [ExistsAddOfLE A] [PosMulStrictMono A] [MulPosStrictMono A] [AddLeftStrictMono A] [AddLeftReflectLT A] : 0<a*b↔(0<a∧0<b)∨(a<0∧b<0) := by
  constructor
  · intro h
    have ha:a≠0 := by intro e;rw [e,zero_mul] at h;exact lt_irrefl _ h
    have hb:b≠0 := by intro e;rw [e,mul_zero] at h;exact lt_irrefl _ h
    obtain q|q:=sameSign h.le
    · exact Or.inl ⟨ltOfLeNe _ _ q.1 (Ne.symm ha),ltOfLeNe _ _ q.2 (Ne.symm hb)⟩
    · exact Or.inr ⟨ltOfLeNe _ _ q.1 ha,ltOfLeNe _ _ q.2 hb⟩
  · intro h;exact h.elim (fun q=>mul_pos q.1 q.2) (fun q=>mul_pos_of_neg_of_neg q.1 q.2)
theorem mulNonnegIffCF {A:Type u} [Semiring A] [l:LinearOrder A] {a b:A} [ExistsAddOfLE A] [MulPosStrictMono A] [PosMulStrictMono A] [AddLeftReflectLE A] [AddLeftMono A] : 0≤a*b↔(0≤a∧0≤b)∨(a≤0∧b≤0) :=
  ⟨sameSign,fun h=>h.elim (fun q=>mul_nonneg q.1 q.2) (fun q=>mul_nonneg_of_nonpos_of_nonpos q.1 q.2)⟩
theorem mulNonnegThree {A:Type u} [Semiring A] [l:LinearOrder A] [ExistsAddOfLE A] [MulPosStrictMono A] [PosMulStrictMono A] [AddLeftMono A] [AddLeftReflectLE A] (a b c:A) : 0≤a*b∨0≤b*c∨0≤c*a := by
  obtain h|h:=totalPA 0 a
  · obtain j|j:=totalPA 0 b
    · exact Or.inl (mulNonnegIffCF.mpr (Or.inl ⟨h,j⟩))
    · obtain k|k:=totalPA 0 c
      · exact Or.inr (Or.inr (mulNonnegIffCF.mpr (Or.inl ⟨k,h⟩)))
      · exact Or.inr (Or.inl (mulNonnegIffCF.mpr (Or.inr ⟨j,k⟩)))
  · obtain j|j:=totalPA 0 b
    · obtain k|k:=totalPA 0 c
      · exact Or.inr (Or.inl (mulNonnegIffCF.mpr (Or.inl ⟨j,k⟩)))
      · exact Or.inr (Or.inr (mulNonnegIffCF.mpr (Or.inr ⟨k,h⟩)))
    · exact Or.inl (mulNonnegIffCF.mpr (Or.inr ⟨h,j⟩))
theorem mulNonnegImp {A:Type u} [Semiring A] [l:LinearOrder A] {a b:A} [ExistsAddOfLE A] [PosMulStrictMono A] [MulPosStrictMono A] [AddLeftMono A] [AddLeftReflectLE A] : 0≤a*b↔(0<a→0≤b)∧(0<b→0≤a) := by
  constructor
  · intro h;exact ⟨fun ha=>nonnegRight h ha,fun hb=>nonnegLeft h hb⟩
  · intro h;obtain e|e:=ltOrGE 0 a
    · exact mulNonnegIffCF.mpr (Or.inl ⟨e.le,h.1 e⟩)
    · obtain q|q:=ltOrGE 0 b
      · exact mulNonnegIffCF.mpr (Or.inl ⟨h.2 q,q.le⟩)
      · exact mulNonnegIffCF.mpr (Or.inr ⟨e,q⟩)
theorem mulLeNegL {A:Type u} [Semiring A] [l:LinearOrder A] [ExistsAddOfLE A] [PosMulStrictMono A] [AddRightMono A] [AddRightReflectLE A] {a b c:A} (h:c<0) : c*a≤c*b↔b≤a := antiLe (fun x=>c*x) (strictAnti_mul_left h) a b
theorem mulLeNegR {A:Type u} [Semiring A] [l:LinearOrder A] [ExistsAddOfLE A] [MulPosStrictMono A] [AddRightMono A] [AddRightReflectLE A] {a b c:A} (h:c<0) : a*c≤b*c↔b≤a := antiLe (fun x=>x*c) (strictAnti_mul_right h) a b
theorem mulLtNegL {A:Type u} [Semiring A] [l:LinearOrder A] [ExistsAddOfLE A] [PosMulStrictMono A] [AddRightStrictMono A] [AddRightReflectLT A] {a b c:A} (h:c<0) : c*a<c*b↔b<a := antiLt (fun x=>c*x) (strictAnti_mul_left h) a b
theorem mulLtNegR {A:Type u} [Semiring A] [l:LinearOrder A] [ExistsAddOfLE A] [MulPosStrictMono A] [AddRightStrictMono A] [AddRightReflectLT A] {a b c:A} (h:c<0) : a*c<b*c↔b<a := antiLt (fun x=>x*c) (strictAnti_mul_right h) a b
theorem ltOfMulNonposL {A:Type u} [Semiring A] [l:LinearOrder A] {a b c:A} [ExistsAddOfLE A] [PosMulMono A] [AddRightMono A] [AddRightReflectLE A] (h:c*a<c*b) (hc:c≤0) : b<a := antiReflect (fun x=>c*x) (antitone_mul_left hc) a b h
theorem ltOfMulNonposR {A:Type u} [Semiring A] [l:LinearOrder A] {a b c:A} [ExistsAddOfLE A] [MulPosMono A] [AddRightMono A] [AddRightReflectLE A] (h:a*c<b*c) (hc:c≤0) : b<a := antiReflect (fun x=>x*c) (antitone_mul_right hc) a b h
theorem cmpNegL {A:Type u} [Semiring A] [l:LinearOrder A] [ExistsAddOfLE A] [PosMulStrictMono A] [AddRightReflectLT A] [AddRightStrictMono A] {a:A} (ha:a<0) (b c:A) : cmp (a*b) (a*c)=cmp c b := tagAnti (fun x=>a*x) (strictAnti_mul_left ha) b c
theorem cmpNegR {A:Type u} [Semiring A] [l:LinearOrder A] [ExistsAddOfLE A] [MulPosStrictMono A] [AddRightReflectLT A] [AddRightStrictMono A] {a:A} (ha:a<0) (b c:A) : cmp (b*a) (c*a)=cmp c b := tagAnti (fun x=>x*a) (strictAnti_mul_right ha) b c
theorem sqPos {A:Type u} [Semiring A] [l:LinearOrder A] [ExistsAddOfLE A] [PosMulStrictMono A] [MulPosStrictMono A] [AddLeftStrictMono A] [AddLeftReflectLT A] {a:A} : 0<a*a↔a≠0 := by
  constructor
  · intro h e;rw [e,mul_zero] at h;exact lt_irrefl _ h
  · intro h;obtain e|e|e:=tri a 0
    · exact mul_pos_of_neg_of_neg e e
    · exact False.elim (h e)
    · exact mul_pos e e
theorem nonnegOfNonposL {A:Type u} [Semiring A] [l:LinearOrder A] [ExistsAddOfLE A] [MulPosStrictMono A] [AddRightMono A] [AddRightReflectLE A] {a b:A} (h:a*b≤0) (hb:b<0) : 0≤a := by
  obtain e|e:=leOrGT 0 a
  · exact e
  · exact False.elim (not_le_of_gt (mul_pos_of_neg_of_neg e hb) h)
theorem nonnegOfNonposR {A:Type u} [Semiring A] [l:LinearOrder A] [ExistsAddOfLE A] [MulPosStrictMono A] [AddRightMono A] [AddRightReflectLE A] {a b:A} (h:a*b≤0) (ha:a<0) : 0≤b := by
  obtain e|e:=leOrGT 0 b
  · exact e
  · exact False.elim (not_le_of_gt (mul_pos_of_neg_of_neg ha e) h)
theorem posOfMulNegL {A:Type u} [Semiring A] [l:LinearOrder A] [ExistsAddOfLE A] [MulPosMono A] [AddRightMono A] [AddRightReflectLE A] {a b:A} (h:a*b<0) (hb:b≤0) : 0<a := by
  obtain e|e:=ltOrGE 0 a
  · exact e
  · exact False.elim (not_le_of_gt h (mul_nonneg_of_nonpos_of_nonpos e hb))
theorem posOfMulNegR {A:Type u} [Semiring A] [l:LinearOrder A] [ExistsAddOfLE A] [MulPosMono A] [AddRightMono A] [AddRightReflectLE A] {a b:A} (h:a*b<0) (ha:a≤0) : 0<b := by
  obtain e|e:=ltOrGE 0 b
  · exact e
  · exact False.elim (not_le_of_gt h (mul_nonneg_of_nonpos_of_nonpos ha e))
theorem negIffPos {A:Type u} [Semiring A] [l:LinearOrder A] {a b:A} [ExistsAddOfLE A] [PosMulMono A] [MulPosMono A] [AddRightMono A] [AddRightReflectLE A] (hab:a*b<0) : a<0↔0<b := by
  constructor
  · intro h;exact posOfMulNegR hab h.le
  · intro h;obtain e|e:=ltOrGE a 0
    · exact e
    · exact False.elim (not_le_of_gt hab (mul_nonneg e h.le))
theorem posIffNeg {A:Type u} [Semiring A] [l:LinearOrder A] {a b:A} [ExistsAddOfLE A] [PosMulMono A] [MulPosMono A] [AddRightMono A] [AddRightReflectLE A] (hab:a*b<0) : 0<a↔b<0 := by
  constructor
  · intro h;obtain e|e:=ltOrGE b 0
    · exact e
    · exact False.elim (not_le_of_gt hab (mul_nonneg h.le e))
  · intro h;exact posOfMulNegL hab h.le
end Peanlib.CloudRingExtra
