import CompareTagExact
import Mathlib.Algebra.Order.Group.PosPart
import Mathlib.Algebra.Order.Group.Abs
namespace Peanlib.CloudPositivePart
open Peanlib.CompareTagExact
universe u
set_option linter.unusedSectionVars false
variable {A : Type u} [l : LinearOrder A]
local instance (priority:=3000) cleanPartial : PartialOrder A := l.toPartialOrder
local instance (priority:=3000) cleanPre : Preorder A := l.toPartialOrder.toPreorder
local instance (priority:=3000) cleanLE : LE A := cleanPre.toLE
local instance (priority:=3000) cleanLT : LT A := cleanPre.toLT
local instance (priority:=3000) cleanDecLE : DecidableLE A := l.toDecidableLE
local instance (priority:=3000) cleanDecLT : DecidableLT A := l.toDecidableLT
local instance (priority:=3000) cleanMax : Max A := l.toMax
private theorem tri (a b:A) : a<b∨a=b∨b<a := by
  cases h:cmp a b with
  | lt=>exact .inl ((cmpLtIffCF a b).mp h)
  | eq=>exact .inr (.inl ((cmpEqIffCF a b).mp h))
  | gt=>exact .inr (.inr ((cmpGtIffCF a b).mp h))
private theorem totalPA (a b:A) : a≤b∨b≤a := by
  obtain h|h|h:=tri a b
  · exact .inl h.le
  · exact .inl (le_of_eq h)
  · exact .inr h.le
private theorem maxR {a b:A} (h:a≤b) : max a b=b := by rw [l.max_def,if_pos h]
private theorem maxL {a b:A} (h:b≤a) : max a b=a := by
  by_cases hp:a≤b
  · exact (maxR hp).trans (le_antisymm hp h).symm
  · rw [l.max_def,if_neg hp]
local instance (priority:=3000) cleanMin : Min A := l.toMin
private theorem minL {a b:A} (h:a≤b) : min a b=a := by rw [l.min_def,if_pos h]
private theorem minR {a b:A} (h:b≤a) : min a b=b := by
  by_cases q:a≤b
  · exact (minL q).trans (le_antisymm q h)
  · rw [l.min_def,if_neg q]
private theorem commMax (a b:A) : max a b=max b a := by
  obtain h|h:=totalPA a b
  · rw [maxR h,maxL h]
  · rw [maxL h,maxR h]
private theorem maxLt (a b c:A) : max a b<c↔a<c∧b<c := by
  obtain h|h:=totalPA a b
  · rw [maxR h]
    exact ⟨fun q=>⟨lt_of_le_of_lt h q,q⟩,And.right⟩
  · rw [maxL h]
    exact ⟨fun q=>⟨q,lt_of_le_of_lt h q⟩,And.left⟩
private theorem cutLE (a b:A) : max a b=if b≤a then a else b := by
  obtain h|h|h:=tri b a
  · rw [maxL h.le,if_pos h.le]
  · have e:=le_of_eq h;rw [maxL e,if_pos e]
  · rw [maxR h.le,if_neg (not_le_of_gt h)]
private theorem cutLT (a b:A) : max a b=if b<a then a else b := by
  obtain h|h|h:=tri b a
  · rw [maxL h.le,if_pos h]
  · subst b;rw [maxL (le_refl a),if_neg (lt_irrefl a)]
  · rw [maxR h.le,if_neg (lt_asymm h)]
private theorem bottomStrict (a b:A) : b<max a b↔b<a := by
  obtain h|h:=totalPA a b
  · rw [maxR h]
    exact ⟨fun q=>False.elim (lt_irrefl _ q),fun q=>False.elim (not_lt_of_ge h q)⟩
  · rw [maxL h]
private theorem bottomStrictEq {a b:A} (h:b<max a b) : max a b=a := maxL ((bottomStrict a b).mp h).le

section Mul
variable [g:Group A]
local instance (priority:=4000) cleanD : DivInvMonoid A := g.toDivInvMonoid
local instance (priority:=4000) cleanM : Monoid A := cleanD.toMonoid
local instance (priority:=4000) cleanOne : One A := cleanM.toMulOneClass.toOne
local instance (priority:=4000) cleanMul : Mul A := cleanM.toMulOneClass.toMul
local instance (priority:=4000) cleanInv : Inv A := cleanD.toInv
def plusM (a:A) : A := max a 1
def minusM (a:A) : A := max a⁻¹ 1
theorem mIte {a:A} : plusM a=if 1≤a then a else 1 := cutLE a 1
theorem mIteLt {a:A} : plusM a=if 1<a then a else 1 := cutLT a 1
theorem mPos {a:A} : 1<plusM a↔1<a := bottomStrict a 1
theorem mEq {a:A} (h:1<plusM a) : plusM a=a := bottomStrictEq h
theorem mLt {a b:A} : plusM a<b↔a<b∧1<b := maxLt a 1 b

private theorem mulLeft [MulLeftMono A] (a:A) {b c:A} (h:b≤c) : a*b≤a*c :=
  CovariantClass.elim (μ:=fun x y:A=>x*y) (r:=(·≤·)) a h
private theorem invOne : (1:A)⁻¹=1 := (mul_one ((1:A)⁻¹)).symm.trans (g.inv_mul_cancel 1)
private theorem invCut [MulLeftMono A] {a:A} : 1≤a⁻¹↔a≤1 := by
  constructor
  · intro h;have q:=mulLeft a h
    rw [mul_one,mul_inv_cancel] at q;exact q
  · intro h;have q:=mulLeft a⁻¹ h
    rw [inv_mul_cancel,mul_one] at q;exact q
private theorem invStrict [MulLeftMono A] {a:A} : 1<a⁻¹↔a<1 := by
  have eq : a⁻¹=1↔a=1 := by
    constructor
    · intro h;have q:=congrArg Inv.inv h;rw [inv_inv,invOne] at q;exact q
    · intro h;rw [h,invOne]
  constructor
  · intro h
    have q: a≤1 := invCut.mp h.le
    obtain r|r|r:=tri a 1
    · exact r
    · exact False.elim (h.ne ((eq.mpr r).symm))
    · exact False.elim (not_le_of_gt r q)
  · intro h
    have q:1≤a⁻¹ := invCut.mpr h.le
    obtain r|r|r:=tri (1:A) a⁻¹
    · exact r
    · exact False.elim (h.ne (eq.mp r.symm))
    · exact False.elim (not_le_of_gt r q)
theorem mNegIte {a:A} [MulLeftMono A] : minusM a=if a≤1 then a⁻¹ else 1 := by
  obtain h|h:=totalPA a 1
  · rw [minusM,maxL (invCut.mpr h),if_pos h]
  · obtain k|k|k:=tri a 1
    · exact False.elim (not_le_of_gt k h)
    · subst a;rw [minusM,invOne,maxR (le_refl _),if_pos (le_refl _)]
    · have n:¬1≤a⁻¹ := fun e=>not_le_of_gt k (invCut.mp e)
      have r:a⁻¹≤1 := (totalPA a⁻¹ 1).elim id (fun q=>False.elim (n q))
      rw [minusM,maxR r,if_neg (not_le_of_gt k)]
theorem mNegIteLt {a:A} [MulLeftMono A] : minusM a=if a<1 then a⁻¹ else 1 := by
  obtain k|k|k:=tri a 1
  · rw [mNegIte,if_pos k.le,if_pos k]
  · subst a;rw [mNegIte,if_pos (le_refl _),if_neg (lt_irrefl _),invOne]
  · rw [mNegIte,if_neg (not_le_of_gt k),if_neg (lt_asymm k)]
theorem mNegPos {a:A} [MulLeftMono A] : 1<minusM a↔a<1 :=
  (bottomStrict a⁻¹ 1).trans invStrict
private theorem mulRight [MulRightMono A] (a:A) {b c:A} (h:b≤c) : b*a≤c*a :=
  CovariantClass.elim (μ:=fun x y:A=>y*x) (r:=(·≤·)) a h
private theorem invCross [MulLeftMono A] [MulRightMono A] (a b:A) : a⁻¹≤b↔b⁻¹≤a := by
  constructor
  · intro h;have q:=mulRight a h
    rw [inv_mul_cancel] at q
    have r:=mulLeft b⁻¹ q
    rw [mul_one,←mul_assoc,inv_mul_cancel,one_mul] at r
    exact r
  · intro h;have q:=mulRight b h
    rw [inv_mul_cancel] at q
    have r:=mulLeft a⁻¹ q
    rw [mul_one,←mul_assoc,inv_mul_cancel,one_mul] at r
    exact r
private theorem invCrossStrict [MulLeftMono A] [MulRightMono A] (a b:A) : a⁻¹<b↔b⁻¹<a := by
  have eq : a⁻¹=b↔b⁻¹=a := by
    constructor
    · intro h;have q:=congrArg Inv.inv h;rw [inv_inv] at q;exact q.symm
    · intro h;have q:=congrArg Inv.inv h;rw [inv_inv] at q;exact q.symm
  constructor
  · intro h
    have q:= (invCross a b).mp h.le
    obtain r|r|r:=tri b⁻¹ a
    · exact r
    · exact False.elim (h.ne (eq.mpr r))
    · exact False.elim (not_le_of_gt r q)
  · intro h
    have q: a⁻¹≤b := (invCross a b).mpr h.le
    obtain r|r|r:=tri a⁻¹ b
    · exact r
    · exact False.elim (h.ne (eq.mp r))
    · exact False.elim (not_le_of_gt r q)
theorem mNegLt {a b:A} [MulLeftMono A] [MulRightMono A] : minusM a<b↔b⁻¹<a∧1<b := by
  constructor
  · intro h;have q:=(maxLt a⁻¹ 1 b).mp h;exact ⟨(invCrossStrict a b).mp q.1,q.2⟩
  · intro h;exact (maxLt a⁻¹ 1 b).mpr ⟨(invCrossStrict a b).mpr h.1,h.2⟩


def magM (a:A) : A := max a a⁻¹
theorem mAbsLt [MulLeftMono A] [MulRightMono A] {a b:A} : magM a<b↔b⁻¹<a∧a<b :=
  ⟨fun h=>let q:=(maxLt a a⁻¹ b).mp h;⟨(invCrossStrict a b).mp q.2,q.1⟩,
   fun h=>(maxLt a a⁻¹ b).mpr ⟨h.2,(invCrossStrict a b).mpr h.1⟩⟩
theorem mInvLt [MulLeftMono A] [MulRightMono A] {a b:A} (h:magM a<b) : b⁻¹<a := (mAbsLt.mp h).1
private theorem magMNeg [MulLeftMono A] {a:A} (h:a≤1) : magM a=a⁻¹ := maxR (le_trans h (invCut.mpr h))
theorem mMagAnti [MulLeftMono A] [MulRightMono A] {a b:A} (ha:a≤1) (hab:b≤a) : magM a≤magM b := by
  rw [magMNeg ha,magMNeg (le_trans hab ha)]
  have q:=invCross b⁻¹ a
  rw [inv_inv] at q
  exact q.mp hab
local instance (priority:=4000) cleanDiv : Div A := cleanD.toDiv
private theorem invPos [MulLeftMono A] {a:A} (h:1≤a) : a⁻¹≤1 := by
  have q:=mulLeft a⁻¹ h
  rw [mul_one,inv_mul_cancel] at q
  exact q
private theorem magMPos [MulLeftMono A] {a:A} (h:1≤a) : magM a=a := maxL (le_trans (invPos h) h)
private theorem divLE [MulRightMono A] {a b:A} (h:a≤b) : a/b≤1 := by
  have q:=mulRight b⁻¹ h
  rw [mul_inv_cancel] at q
  exact Eq.mpr (congrArg (fun x=>x≤1) (cleanD.div_eq_mul_inv a b)) q
private theorem divGE [MulRightMono A] {a b:A} (h:b≤a) : 1≤a/b := by
  have q:=mulRight b⁻¹ h
  rw [mul_inv_cancel] at q
  exact Eq.mpr (congrArg (fun x=>1≤x) (cleanD.div_eq_mul_inv a b)) q
private theorem divInvCF (a b:A) : (a/b)⁻¹=b/a := by
  rw [cleanD.div_eq_mul_inv,cleanD.div_eq_mul_inv,mul_inv_rev,inv_inv]
theorem mMaxMin [MulLeftMono A] [MulRightMono A] (a b:A) : max a b/min a b=magM (a/b) := by
  obtain h|h:=totalPA a b
  · rw [maxR h,minL h,magMNeg (divLE h),divInvCF]
  · rw [maxL h,minR h,magMPos (divGE h)]
private theorem magMInv (a:A) : magM a⁻¹=magM a := by
  unfold magM
  rw [inv_inv,commMax]
theorem mMaxMinRev [MulLeftMono A] [MulRightMono A] (a b:A) : max a b/min a b=magM (b/a) := by
  have h:=mMaxMin a b
  rw [←magMInv (a/b),divInvCF] at h
  exact h

end Mul

section Add
variable [g:AddGroup A]
local instance (priority:=4000) cleanDAdd : SubNegMonoid A := g.toSubNegMonoid
local instance (priority:=4000) cleanMAdd : AddMonoid A := cleanDAdd.toAddMonoid
local instance (priority:=4000) cleanZero : Zero A := cleanMAdd.toAddZeroClass.toZero
local instance (priority:=4000) cleanAdd : Add A := cleanMAdd.toAddZeroClass.toAdd
local instance (priority:=4000) cleanNeg : Neg A := cleanDAdd.toNeg
def plusA (a:A) : A := max a 0
def minusA (a:A) : A := max (-a) 0
theorem aIte {a:A} : plusA a=if 0≤a then a else 0 := cutLE a 0
theorem aIteLt {a:A} : plusA a=if 0<a then a else 0 := cutLT a 0
theorem aPos {a:A} : 0<plusA a↔0<a := bottomStrict a 0
theorem aEq {a:A} (h:0<plusA a) : plusA a=a := bottomStrictEq h
theorem aLt {a b:A} : plusA a<b↔a<b∧0<b := maxLt a 0 b

private theorem addLeft [AddLeftMono A] (a:A) {b c:A} (h:b≤c) : a+b≤a+c :=
  CovariantClass.elim (μ:=fun x y:A=>x+y) (r:=(·≤·)) a h
private theorem negZero : (-(0:A))=0 := (add_zero ((-(0:A)))).symm.trans (g.neg_add_cancel 0)
private theorem negCut [AddLeftMono A] {a:A} : 0≤(-a)↔a≤0 := by
  constructor
  · intro h;have q:=addLeft a h
    rw [add_zero,add_neg_cancel] at q;exact q
  · intro h;have q:=addLeft (-a) h
    rw [neg_add_cancel,add_zero] at q;exact q
private theorem negStrict [AddLeftMono A] {a:A} : 0<(-a)↔a<0 := by
  have eq : (-a)=0↔a=0 := by
    constructor
    · intro h;have q:=congrArg Neg.neg h;rw [neg_neg,negZero] at q;exact q
    · intro h;rw [h,negZero]
  constructor
  · intro h
    have q: a≤0 := negCut.mp h.le
    obtain r|r|r:=tri a 0
    · exact r
    · exact False.elim (h.ne ((eq.mpr r).symm))
    · exact False.elim (not_le_of_gt r q)
  · intro h
    have q:0≤(-a) := negCut.mpr h.le
    obtain r|r|r:=tri (0:A) (-a)
    · exact r
    · exact False.elim (h.ne (eq.mp r.symm))
    · exact False.elim (not_le_of_gt r q)
theorem aNegIte {a:A} [AddLeftMono A] : minusA a=if a≤0 then (-a) else 0 := by
  obtain h|h:=totalPA a 0
  · rw [minusA,maxL (negCut.mpr h),if_pos h]
  · obtain k|k|k:=tri a 0
    · exact False.elim (not_le_of_gt k h)
    · subst a;rw [minusA,negZero,maxR (le_refl _),if_pos (le_refl _)]
    · have n:¬0≤(-a) := fun e=>not_le_of_gt k (negCut.mp e)
      have r:(-a)≤0 := (totalPA (-a) 0).elim id (fun q=>False.elim (n q))
      rw [minusA,maxR r,if_neg (not_le_of_gt k)]
theorem aNegIteLt {a:A} [AddLeftMono A] : minusA a=if a<0 then (-a) else 0 := by
  obtain k|k|k:=tri a 0
  · rw [aNegIte,if_pos k.le,if_pos k]
  · subst a;rw [aNegIte,if_pos (le_refl _),if_neg (lt_irrefl _),negZero]
  · rw [aNegIte,if_neg (not_le_of_gt k),if_neg (lt_asymm k)]
theorem aNegPos {a:A} [AddLeftMono A] : 0<minusA a↔a<0 :=
  (bottomStrict (-a) 0).trans negStrict
private theorem addRight [AddRightMono A] (a:A) {b c:A} (h:b≤c) : b+a≤c+a :=
  CovariantClass.elim (μ:=fun x y:A=>y+x) (r:=(·≤·)) a h
private theorem negCross [AddLeftMono A] [AddRightMono A] (a b:A) : (-a)≤b↔(-b)≤a := by
  constructor
  · intro h;have q:=addRight a h
    rw [neg_add_cancel] at q
    have r:=addLeft (-b) q
    rw [add_zero,←add_assoc,neg_add_cancel,zero_add] at r
    exact r
  · intro h;have q:=addRight b h
    rw [neg_add_cancel] at q
    have r:=addLeft (-a) q
    rw [add_zero,←add_assoc,neg_add_cancel,zero_add] at r
    exact r
private theorem negCrossStrict [AddLeftMono A] [AddRightMono A] (a b:A) : (-a)<b↔(-b)<a := by
  have eq : (-a)=b↔(-b)=a := by
    constructor
    · intro h;have q:=congrArg Neg.neg h;rw [neg_neg] at q;exact q.symm
    · intro h;have q:=congrArg Neg.neg h;rw [neg_neg] at q;exact q.symm
  constructor
  · intro h
    have q:= (negCross a b).mp h.le
    obtain r|r|r:=tri (-b) a
    · exact r
    · exact False.elim (h.ne (eq.mpr r))
    · exact False.elim (not_le_of_gt r q)
  · intro h
    have q: (-a)≤b := (negCross a b).mpr h.le
    obtain r|r|r:=tri (-a) b
    · exact r
    · exact False.elim (h.ne (eq.mp r))
    · exact False.elim (not_le_of_gt r q)
theorem aNegLt {a b:A} [AddLeftMono A] [AddRightMono A] : minusA a<b↔(-b)<a∧0<b := by
  constructor
  · intro h;have q:=(maxLt (-a) 0 b).mp h;exact ⟨(negCrossStrict a b).mp q.1,q.2⟩
  · intro h;exact (maxLt (-a) 0 b).mpr ⟨(negCrossStrict a b).mpr h.1,h.2⟩


def magA (a:A) : A := max a (-a)
theorem aAbsLt [AddLeftMono A] [AddRightMono A] {a b:A} : magA a<b↔(-b)<a∧a<b :=
  ⟨fun h=>let q:=(maxLt a (-a) b).mp h;⟨(negCrossStrict a b).mp q.2,q.1⟩,
   fun h=>(maxLt a (-a) b).mpr ⟨h.2,(negCrossStrict a b).mpr h.1⟩⟩
theorem aNegLtMag [AddLeftMono A] [AddRightMono A] {a b:A} (h:magA a<b) : (-b)<a := (aAbsLt.mp h).1
private theorem magANeg [AddLeftMono A] {a:A} (h:a≤0) : magA a=(-a) := maxR (le_trans h (negCut.mpr h))
theorem aMagAnti [AddLeftMono A] [AddRightMono A] {a b:A} (ha:a≤0) (hab:b≤a) : magA a≤magA b := by
  rw [magANeg ha,magANeg (le_trans hab ha)]
  have q:=negCross (-b) a
  rw [neg_neg] at q
  exact q.mp hab
local instance (priority:=4000) cleanSub : Sub A := cleanDAdd.toSub
private theorem negPos [AddLeftMono A] {a:A} (h:0≤a) : (-a)≤0 := by
  have q:=addLeft (-a) h
  rw [add_zero,neg_add_cancel] at q
  exact q
private theorem magAPos [AddLeftMono A] {a:A} (h:0≤a) : magA a=a := maxL (le_trans (negPos h) h)
private theorem subLE [AddRightMono A] {a b:A} (h:a≤b) : a-b≤0 := by
  have q:=addRight (-b) h
  rw [add_neg_cancel] at q
  exact Eq.mpr (congrArg (fun x=>x≤0) (cleanDAdd.sub_eq_add_neg a b)) q
private theorem subGE [AddRightMono A] {a b:A} (h:b≤a) : 0≤a-b := by
  have q:=addRight (-b) h
  rw [add_neg_cancel] at q
  exact Eq.mpr (congrArg (fun x=>0≤x) (cleanDAdd.sub_eq_add_neg a b)) q
private theorem negSubCF (a b:A) : -(a-b)=b-a := by
  rw [cleanDAdd.sub_eq_add_neg,cleanDAdd.sub_eq_add_neg,neg_add_rev,neg_neg]
theorem aMaxMin [AddLeftMono A] [AddRightMono A] (a b:A) : max a b-min a b=magA (a-b) := by
  obtain h|h:=totalPA a b
  · rw [maxR h,minL h,magANeg (subLE h),negSubCF]
  · rw [maxL h,minR h,magAPos (subGE h)]
private theorem magAInv (a:A) : magA (-a)=magA a := by
  unfold magA
  rw [neg_neg,commMax]
theorem aMaxMinRev [AddLeftMono A] [AddRightMono A] (a b:A) : max a b-min a b=magA (b-a) := by
  have h:=aMaxMin a b
  rw [←magAInv (a-b),negSubCF] at h
  exact h

end Add

section AbsMul
variable {A:Type u} [g:Group A] [l:LinearOrder A]
local instance (priority:=4000) cleanD2 : DivInvMonoid A := g.toDivInvMonoid
local instance (priority:=4000) cleanM2 : Monoid A := cleanD2.toMonoid
local instance (priority:=4000) cleanOne2 : One A := cleanM2.toMulOneClass.toOne
local instance (priority:=4000) cleanMul2 : Mul A := cleanM2.toMulOneClass.toMul
local instance (priority:=4000) cleanInv2 : Inv A := cleanD2.toInv
local instance (priority:=4000) cleanDiv2 : Div A := cleanD2.toDiv
theorem mAbsLtExact [MulLeftMono A] {a b:A} [MulRightMono A] :
  magM a<b↔b⁻¹<a∧a<b := mAbsLt
theorem mInvLtExact [MulLeftMono A] {a b:A} [MulRightMono A]
  (h:magM a<b) : b⁻¹<a := mInvLt h
theorem mMagAntiExact [MulLeftMono A] {a b:A} [MulRightMono A]
  (ha:a≤1) (hab:b≤a) : magM a≤magM b := mMagAnti ha hab
theorem mMaxMinExact [MulLeftMono A] [MulRightMono A] (a b:A) :
  max a b/min a b=magM (a/b) := mMaxMin a b
theorem mMaxMinRevExact [MulLeftMono A] [MulRightMono A] (a b:A) :
  max a b/min a b=magM (b/a) := mMaxMinRev a b
end AbsMul
section AbsAdd
variable {A:Type u} [g:AddGroup A] [l:LinearOrder A]
local instance (priority:=4000) cleanDAdd2 : SubNegMonoid A := g.toSubNegMonoid
local instance (priority:=4000) cleanMAdd2 : AddMonoid A := cleanDAdd2.toAddMonoid
local instance (priority:=4000) cleanZero2 : Zero A := cleanMAdd2.toAddZeroClass.toZero
local instance (priority:=4000) cleanAdd2 : Add A := cleanMAdd2.toAddZeroClass.toAdd
local instance (priority:=4000) cleanNeg2 : Neg A := cleanDAdd2.toNeg
local instance (priority:=4000) cleanSub2 : Sub A := cleanDAdd2.toSub
theorem aAbsLtExact [AddLeftMono A] {a b:A} [AddRightMono A] :
  magA a<b↔-b<a∧a<b := aAbsLt
theorem aNegLtMagExact [AddLeftMono A] {a b:A} [AddRightMono A]
  (h:magA a<b) : -b<a := aNegLtMag h
theorem aMagAntiExact [AddLeftMono A] {a b:A} [AddRightMono A]
  (ha:a≤0) (hab:b≤a) : magA a≤magA b := aMagAnti ha hab
theorem aMaxMinExact [AddLeftMono A] [AddRightMono A] (a b:A) :
  max a b-min a b=magA (a-b) := aMaxMin a b
theorem aMaxMinRevExact [AddLeftMono A] [AddRightMono A] (a b:A) :
  max a b-min a b=magA (b-a) := aMaxMinRev a b
end AbsAdd


section CommMul
variable {A:Type u} [g:CommGroup A] [l:LinearOrder A] [o:IsOrderedMonoid A]
local instance (priority:=4000) cleanGroup3 : Group A := g.toGroup
local instance (priority:=4000) cleanCM3 : CommMonoid A := g.toCommMonoid
local instance (priority:=4000) cleanD3 : DivInvMonoid A := cleanGroup3.toDivInvMonoid
local instance (priority:=4000) cleanM3 : Monoid A := cleanD3.toMonoid
local instance (priority:=4000) cleanOne3 : One A := cleanM3.toMulOneClass.toOne
local instance (priority:=4000) cleanMul3 : Mul A := cleanM3.toMulOneClass.toMul
local instance (priority:=4000) cleanInv3 : Inv A := cleanD3.toInv
local instance (priority:=4000) cleanDiv3 : Div A := cleanD3.toDiv
local instance (priority:=4000) cleanLeft3 : MulLeftMono A := ⟨fun a {b c} h=>o.mul_le_mul_right b c h a⟩
local instance (priority:=4000) cleanRight3 : MulRightMono A := ⟨fun a {b c} h=>o.mul_le_mul_left b c h a⟩
private theorem maxLeM (a b c:A) : max a b≤c↔a≤c∧b≤c := by
  obtain h|h:=totalPA a b
  · rw [maxR h]
    exact ⟨fun q=>⟨le_trans h q,q⟩,And.right⟩
  · rw [maxL h]
    exact ⟨fun q=>⟨q,le_trans h q⟩,And.left⟩
theorem mAbsLE {a b:A} : magM a≤b↔b⁻¹≤a∧a≤b :=
  ⟨fun h=>let q:=(maxLeM a a⁻¹ b).mp h;⟨(invCross a b).mp q.2,q.1⟩,
    fun h=>(maxLeM a a⁻¹ b).mpr ⟨h.2,(invCross a b).mpr h.1⟩⟩
theorem mAbsInvLE {a b:A} (h:magM a≤b) : b⁻¹≤a := (mAbsLE.mp h).1
theorem mAbsSelfLE {a b:A} (h:magM a≤b) : a≤b := (mAbsLE.mp h).2
theorem mMagDivLE {a b c:A} : magM (a/b)≤c↔a/b≤c∧b/a≤c := by
  unfold magM
  rw [divInvCF]
  exact maxLeM _ _ _
theorem mMagDivLT {a b c:A} : magM (a/b)<c↔a/b<c∧b/a<c := by
  unfold magM
  rw [divInvCF]
  exact maxLt _ _ _
theorem mMagCases (a:A) : magM a=a∧1≤a∨magM a=a⁻¹∧a<1 := by
  obtain h|h|h:=tri a 1
  · exact .inr ⟨magMNeg h.le,h⟩
  · exact .inl ⟨magMPos (le_of_eq h.symm),le_of_eq h.symm⟩
  · exact .inl ⟨magMPos h.le,h.le⟩
theorem mMagSelf {a:A} : magM a=a↔1≤a := by
  constructor
  · intro h
    obtain q|q:=mMagCases a
    · exact q.2
    · have e:a⁻¹=a:=q.1.symm.trans h
      have k:1<a⁻¹:=invStrict.mpr q.2
      rw [e] at k
      exact False.elim (lt_asymm q.2 k)
  · exact magMPos
theorem mMagInvSelf {a:A} : magM a=a⁻¹↔a≤1 := by
  constructor
  · intro h
    obtain q|q:=mMagCases a
    · have e:a=a⁻¹:=q.1.symm.trans h
      have k:a⁻¹≤1:=invPos q.2
      rw [←e] at k;exact k
    · exact q.2.le
  · exact magMNeg
theorem mMagEq {a b:A} (hb:1≤b) : magM a=b↔a=b∨a=b⁻¹ := by
  constructor
  · intro h
    obtain q|q:=mMagCases a
    · exact .inl (q.1.symm.trans h)
    · have e:=congrArg Inv.inv (q.1.symm.trans h)
      rw [inv_inv] at e;exact .inr e
  · intro h
    obtain h|h:=h
    · rw [h,magMPos hb]
    · rw [h,magMInv,magMPos hb]
theorem mPartsProduct (a:A) : max a 1*max a⁻¹ 1=magM a := by
  obtain h|h:=totalPA a 1
  · rw [maxR h,maxL (invCut.mpr h),one_mul,magMNeg h]
  · rw [maxL h,maxR (invPos h),mul_one,magMPos h]

private theorem divLEOneIff (a b:A) : a/b≤1↔a≤b := by
  constructor
  · intro h
    have q:=o.mul_le_mul_left _ _ h b
    rw [cleanD3.div_eq_mul_inv,mul_assoc,inv_mul_cancel,mul_one,one_mul] at q
    exact q
  · exact divLE
theorem mDivAbsLEOne {a b:A} : magM (a/b)≤1↔a=b := by
  constructor
  · intro h;have q:=mMagDivLE.mp h
    exact le_antisymm ((divLEOneIff a b).mp q.1) ((divLEOneIff b a).mp q.2)
  · intro h;subst b
    exact mMagDivLE.mpr ⟨divLE (le_refl a),divLE (le_refl a)⟩
theorem mDivAbsEq {a b:A} (h:magM (a/b)≤1) : a=b := mDivAbsLEOne.mp h
theorem mDivAbsPos {a b:A} : 1<magM (a/b)↔a≠b := by
  constructor
  · intro h e;exact not_le_of_gt h (mDivAbsLEOne.mpr e)
  · intro h
    obtain e|e|e:=tri 1 (magM (a/b))
    · exact e
    · exact False.elim (h (mDivAbsLEOne.mp (le_of_eq e.symm)))
    · exact False.elim (h (mDivAbsLEOne.mp e.le))
private theorem divRightMono (c:A) {a b:A} (h:a≤b) : a/c≤b/c := by
  rw [cleanD3.div_eq_mul_inv,cleanD3.div_eq_mul_inv]
  exact o.mul_le_mul_left _ _ h c⁻¹
private theorem invAnti {a b:A} (h:a≤b) : b⁻¹≤a⁻¹ := by
  have q:=invCross a⁻¹ b
  rw [inv_inv] at q
  exact q.mp h
private theorem divLeftAnti (c:A) {a b:A} (h:a≤b) : c/b≤c/a := by
  rw [cleanD3.div_eq_mul_inv,cleanD3.div_eq_mul_inv]
  exact o.mul_le_mul_right _ _ (invAnti h) c
private theorem divBoundSelf (a b:A) (hb:1≤b) : a/b≤a := by
  rw [cleanD3.div_eq_mul_inv]
  have h:=o.mul_le_mul_right _ _ (invPos hb) a
  rw [mul_one] at h
  exact h
theorem mMagBound {a b lb ub:A} (hal:lb≤a) (hau:a≤ub) (hbl:lb≤b) (hbu:b≤ub) : magM (a/b)≤ub/lb :=
  mMagDivLE.mpr ⟨le_trans (divRightMono b hau) (divLeftAnti ub hbl),le_trans (divRightMono a hbu) (divLeftAnti ub hal)⟩
theorem mMagNonnegBound {a b n:A} (ha:1≤a) (haN:a≤n) (hb:1≤b) (hbN:b≤n) : magM (a/b)≤n :=
  mMagDivLE.mpr ⟨le_trans (divBoundSelf a b hb) haN,le_trans (divBoundSelf b a ha) hbN⟩
theorem mMagNonnegStrict {a b n:A} (ha:1≤a) (haN:a<n) (hb:1≤b) (hbN:b<n) : magM (a/b)<n :=
  mMagDivLT.mpr ⟨lt_of_le_of_lt (divBoundSelf a b hb) haN,lt_of_le_of_lt (divBoundSelf b a ha) hbN⟩
private theorem maxGeL3 (a b:A) : a≤max a b := by
  obtain h|h:=totalPA a b
  · rw [maxR h];exact h
  · rw [maxL h]
private theorem maxGeR3 (a b:A) : b≤max a b := by
  obtain h|h:=totalPA a b
  · rw [maxR h]
  · rw [maxL h];exact h
theorem mMagDivMax {a b c:A} (hab:a≤b) (hbc:b≤c) (d:A) : magM (b/d)≤max (c/d) (d/a) := by
  obtain h|h:=totalPA d b
  · rw [magMPos (divGE h)]
    exact le_trans (divRightMono d hbc) (maxGeL3 _ _)
  · rw [magMNeg (divLE h),divInvCF]
    exact le_trans (divLeftAnti d hab) (maxGeR3 _ _)
theorem mMagLeMax {a b c:A} (hab:a≤b) (hbc:b≤c) : magM b≤max (magM a) (magM c) := by
  unfold magM
  apply (maxLeM _ _ _).mpr
  exact ⟨le_trans hbc (le_trans (maxGeL3 c c⁻¹) (maxGeR3 _ _)),
    le_trans (invAnti hab) (le_trans (maxGeR3 a a⁻¹) (maxGeL3 _ _))⟩


private theorem mulBoth {a b c d:A} (h:a≤b) (k:c≤d) : a*c≤b*d :=
  le_trans (o.mul_le_mul_left _ _ h c) (o.mul_le_mul_right _ _ k b)
private theorem magMulLE (a b:A) : magM (a*b)≤magM a*magM b := by
  unfold magM
  apply (maxLeM _ _ _).mpr
  constructor
  · exact mulBoth (maxGeL3 _ _) (maxGeL3 _ _)
  · rw [mul_inv_rev,mul_comm b⁻¹ a⁻¹]
    exact mulBoth (maxGeR3 _ _) (maxGeR3 _ _)
theorem mMagMulShift (a b:A) : magM a≤magM b*magM (b*a) := by
  have q:=magMulLE b⁻¹ (b*a)
  rw [magMInv,←mul_assoc,inv_mul_cancel,one_mul] at q
  exact q
theorem mMagDiv (a b:A) : magM (a/b)≤magM a*magM b := by
  rw [cleanD3.div_eq_mul_inv,←magMInv b]
  exact magMulLE a b⁻¹
private theorem divMulCancelCF (a b:A) : a/b*b=a := by
  rw [cleanD3.div_eq_mul_inv,mul_assoc,inv_mul_cancel,mul_one]
private theorem divMulDivCF (a b c:A) : a/b*(b/c)=a/c := by
  rw [cleanD3.div_eq_mul_inv b c,←mul_assoc,divMulCancelCF,cleanD3.div_eq_mul_inv]
private theorem divBoundFromMul {a b c:A} (h:a≤c*b) : a/b≤c := by
  have q:=o.mul_le_mul_left _ _ h b⁻¹
  rw [mul_assoc,mul_inv_cancel,mul_one] at q
  exact Eq.mpr (congrArg (fun x=>x≤c) (cleanD3.div_eq_mul_inv a b)) q
theorem mMagDivTriangle (a b c:A) : magM (a/c)≤magM (a/b)*magM (b/c) := by
  rw [←divMulDivCF a b c]
  exact magMulLE _ _
theorem mMagDivReverse (a b:A) : magM a/magM b≤magM (a/b) := by
  apply divBoundFromMul
  exact le_trans (le_of_eq (congrArg magM (divMulCancelCF a b).symm)) (magMulLE _ _)
theorem mMagMulReverse (a b:A) : magM a/magM b≤magM (a*b) := by
  have h:=mMagDivReverse a b⁻¹
  rw [magMInv,cleanD3.div_eq_mul_inv a b⁻¹,inv_inv] at h
  exact h
theorem mMagMagnitudeDiv (a b:A) : magM (magM a/magM b)≤magM (a/b) := by
  apply mMagDivLE.mpr
  constructor
  · exact mMagDivReverse a b
  · have q:=mMagDivReverse b a
    rw [←divInvCF a b,magMInv] at q
    exact q
theorem mMagMulThree (a b c:A) : magM (a*b*c)≤magM a*magM b*magM c :=
  le_trans (magMulLE (a*b) c) (o.mul_le_mul_left _ _ (magMulLE a b) (magM c))

end CommMul


section CommAdd
variable {A:Type u} [g:AddCommGroup A] [l:LinearOrder A] [o:IsOrderedAddMonoid A]
local instance (priority:=4000) cleanGroup3A : AddGroup A := g.toAddGroup
local instance (priority:=4000) cleanCM3A : AddCommMonoid A := g.toAddCommMonoid
local instance (priority:=4000) cleanD3A : SubNegMonoid A := cleanGroup3A.toSubNegMonoid
local instance (priority:=4000) cleanM3A : AddMonoid A := cleanD3A.toAddMonoid
local instance (priority:=4000) cleanZero3 : Zero A := cleanM3A.toAddZeroClass.toZero
local instance (priority:=4000) cleanAdd3 : Add A := cleanM3A.toAddZeroClass.toAdd
local instance (priority:=4000) cleanNeg3 : Neg A := cleanD3A.toNeg
local instance (priority:=4000) cleanSub3 : Sub A := cleanD3A.toSub
local instance (priority:=4000) cleanLeft3A : AddLeftMono A := ⟨fun a {b c} h=>o.add_le_add_right b c h a⟩
local instance (priority:=4000) cleanRight3A : AddRightMono A := ⟨fun a {b c} h=>o.add_le_add_left b c h a⟩
private theorem maxLeA (a b c:A) : max a b≤c↔a≤c∧b≤c := by
  obtain h|h:=totalPA a b
  · rw [maxR h]
    exact ⟨fun q=>⟨le_trans h q,q⟩,And.right⟩
  · rw [maxL h]
    exact ⟨fun q=>⟨q,le_trans h q⟩,And.left⟩
theorem aAbsLE {a b:A} : magA a≤b↔(-b)≤a∧a≤b :=
  ⟨fun h=>let q:=(maxLeA a (-a) b).mp h;⟨(negCross a b).mp q.2,q.1⟩,
    fun h=>(maxLeA a (-a) b).mpr ⟨h.2,(negCross a b).mpr h.1⟩⟩
theorem aAbsInvLE {a b:A} (h:magA a≤b) : (-b)≤a := (aAbsLE.mp h).1
theorem aAbsSelfLE {a b:A} (h:magA a≤b) : a≤b := (aAbsLE.mp h).2
theorem aMagDivLE {a b c:A} : magA (a-b)≤c↔a-b≤c∧b-a≤c := by
  unfold magA
  rw [negSubCF]
  exact maxLeA _ _ _
theorem aMagDivLT {a b c:A} : magA (a-b)<c↔a-b<c∧b-a<c := by
  unfold magA
  rw [negSubCF]
  exact maxLt _ _ _
theorem aMagCases (a:A) : magA a=a∧0≤a∨magA a=(-a)∧a<0 := by
  obtain h|h|h:=tri a 0
  · exact .inr ⟨magANeg h.le,h⟩
  · exact .inl ⟨magAPos (le_of_eq h.symm),le_of_eq h.symm⟩
  · exact .inl ⟨magAPos h.le,h.le⟩
theorem aMagSelf {a:A} : magA a=a↔0≤a := by
  constructor
  · intro h
    obtain q|q:=aMagCases a
    · exact q.2
    · have e:(-a)=a:=q.1.symm.trans h
      have k:0<(-a):=negStrict.mpr q.2
      rw [e] at k
      exact False.elim (lt_asymm q.2 k)
  · exact magAPos
theorem aMagInvSelf {a:A} : magA a=(-a)↔a≤0 := by
  constructor
  · intro h
    obtain q|q:=aMagCases a
    · have e:a=(-a):=q.1.symm.trans h
      have k:(-a)≤0:=negPos q.2
      rw [←e] at k;exact k
    · exact q.2.le
  · exact magANeg
theorem aMagEq {a b:A} (hb:0≤b) : magA a=b↔a=b∨a=(-b) := by
  constructor
  · intro h
    obtain q|q:=aMagCases a
    · exact .inl (q.1.symm.trans h)
    · have e:=congrArg Neg.neg (q.1.symm.trans h)
      rw [neg_neg] at e;exact .inr e
  · intro h
    obtain h|h:=h
    · rw [h,magAPos hb]
    · rw [h,magAInv,magAPos hb]
theorem aPartsSum (a:A) : max a 0+max (-a) 0=magA a := by
  obtain h|h:=totalPA a 0
  · rw [maxR h,maxL (negCut.mpr h),zero_add,magANeg h]
  · rw [maxL h,maxR (negPos h),add_zero,magAPos h]

private theorem subLEZeroIff (a b:A) : a-b≤0↔a≤b := by
  constructor
  · intro h
    have q:=o.add_le_add_left _ _ h b
    rw [cleanD3A.sub_eq_add_neg,add_assoc,neg_add_cancel,add_zero,zero_add] at q
    exact q
  · exact subLE
theorem aSubAbsLEOne {a b:A} : magA (a-b)≤0↔a=b := by
  constructor
  · intro h;have q:=aMagDivLE.mp h
    exact le_antisymm ((subLEZeroIff a b).mp q.1) ((subLEZeroIff b a).mp q.2)
  · intro h;subst b
    exact aMagDivLE.mpr ⟨subLE (le_refl a),subLE (le_refl a)⟩
theorem aSubAbsEq {a b:A} (h:magA (a-b)≤0) : a=b := aSubAbsLEOne.mp h
theorem aSubAbsPos {a b:A} : 0<magA (a-b)↔a≠b := by
  constructor
  · intro h e;exact not_le_of_gt h (aSubAbsLEOne.mpr e)
  · intro h
    obtain e|e|e:=tri 0 (magA (a-b))
    · exact e
    · exact False.elim (h (aSubAbsLEOne.mp (le_of_eq e.symm)))
    · exact False.elim (h (aSubAbsLEOne.mp e.le))
private theorem subRightMono (c:A) {a b:A} (h:a≤b) : a-c≤b-c := by
  rw [cleanD3A.sub_eq_add_neg,cleanD3A.sub_eq_add_neg]
  exact o.add_le_add_left _ _ h (-c)
private theorem negAnti {a b:A} (h:a≤b) : (-b)≤(-a) := by
  have q:=negCross (-a) b
  rw [neg_neg] at q
  exact q.mp h
private theorem subLeftAnti (c:A) {a b:A} (h:a≤b) : c-b≤c-a := by
  rw [cleanD3A.sub_eq_add_neg,cleanD3A.sub_eq_add_neg]
  exact o.add_le_add_right _ _ (negAnti h) c
private theorem subBoundSelf (a b:A) (hb:0≤b) : a-b≤a := by
  rw [cleanD3A.sub_eq_add_neg]
  have h:=o.add_le_add_right _ _ (negPos hb) a
  rw [add_zero] at h
  exact h
theorem aMagBound {a b lb ub:A} (hal:lb≤a) (hau:a≤ub) (hbl:lb≤b) (hbu:b≤ub) : magA (a-b)≤ub-lb :=
  aMagDivLE.mpr ⟨le_trans (subRightMono b hau) (subLeftAnti ub hbl),le_trans (subRightMono a hbu) (subLeftAnti ub hal)⟩
theorem aMagNonnegBound {a b n:A} (ha:0≤a) (haN:a≤n) (hb:0≤b) (hbN:b≤n) : magA (a-b)≤n :=
  aMagDivLE.mpr ⟨le_trans (subBoundSelf a b hb) haN,le_trans (subBoundSelf b a ha) hbN⟩
theorem aMagNonnegStrict {a b n:A} (ha:0≤a) (haN:a<n) (hb:0≤b) (hbN:b<n) : magA (a-b)<n :=
  aMagDivLT.mpr ⟨lt_of_le_of_lt (subBoundSelf a b hb) haN,lt_of_le_of_lt (subBoundSelf b a ha) hbN⟩
private theorem maxGeL3A (a b:A) : a≤max a b := by
  obtain h|h:=totalPA a b
  · rw [maxR h];exact h
  · rw [maxL h]
private theorem maxGeR3A (a b:A) : b≤max a b := by
  obtain h|h:=totalPA a b
  · rw [maxR h]
  · rw [maxL h];exact h
theorem aMagDivMax {a b c:A} (hab:a≤b) (hbc:b≤c) (d:A) : magA (b-d)≤max (c-d) (d-a) := by
  obtain h|h:=totalPA d b
  · rw [magAPos (subGE h)]
    exact le_trans (subRightMono d hbc) (maxGeL3A _ _)
  · rw [magANeg (subLE h),negSubCF]
    exact le_trans (subLeftAnti d hab) (maxGeR3A _ _)
theorem aMagLeMax {a b c:A} (hab:a≤b) (hbc:b≤c) : magA b≤max (magA a) (magA c) := by
  unfold magA
  apply (maxLeA _ _ _).mpr
  exact ⟨le_trans hbc (le_trans (maxGeL3A c (-c)) (maxGeR3A _ _)),
    le_trans (negAnti hab) (le_trans (maxGeR3A a (-a)) (maxGeL3A _ _))⟩


private theorem addBoth {a b c d:A} (h:a≤b) (k:c≤d) : a+c≤b+d :=
  le_trans (o.add_le_add_left _ _ h c) (o.add_le_add_right _ _ k b)
private theorem magAulLE (a b:A) : magA (a+b)≤magA a+magA b := by
  unfold magA
  apply (maxLeA _ _ _).mpr
  constructor
  · exact addBoth (maxGeL3A _ _) (maxGeL3A _ _)
  · rw [neg_add_rev,add_comm (-b) (-a)]
    exact addBoth (maxGeR3A _ _) (maxGeR3A _ _)
theorem aMagMulShift (a b:A) : magA a≤magA b+magA (b+a) := by
  have q:=magAulLE (-b) (b+a)
  rw [magAInv,←add_assoc,neg_add_cancel,zero_add] at q
  exact q
theorem aMagDiv (a b:A) : magA (a-b)≤magA a+magA b := by
  rw [cleanD3A.sub_eq_add_neg,←magAInv b]
  exact magAulLE a (-b)
private theorem subAddCancelCF (a b:A) : a-b+b=a := by
  rw [cleanD3A.sub_eq_add_neg,add_assoc,neg_add_cancel,add_zero]
private theorem subAddSubCF (a b c:A) : a-b+(b-c)=a-c := by
  rw [cleanD3A.sub_eq_add_neg b c,←add_assoc,subAddCancelCF,cleanD3A.sub_eq_add_neg]
private theorem subBoundFromAdd {a b c:A} (h:a≤c+b) : a-b≤c := by
  have q:=o.add_le_add_left _ _ h (-b)
  rw [add_assoc,add_neg_cancel,add_zero] at q
  exact Eq.mpr (congrArg (fun x=>x≤c) (cleanD3A.sub_eq_add_neg a b)) q
theorem aMagDivTriangle (a b c:A) : magA (a-c)≤magA (a-b)+magA (b-c) := by
  rw [←subAddSubCF a b c]
  exact magAulLE _ _
theorem aMagDivReverse (a b:A) : magA a-magA b≤magA (a-b) := by
  apply subBoundFromAdd
  exact le_trans (le_of_eq (congrArg magA (subAddCancelCF a b).symm)) (magAulLE _ _)
theorem aMagMulReverse (a b:A) : magA a-magA b≤magA (a+b) := by
  have h:=aMagDivReverse a (-b)
  rw [magAInv,cleanD3A.sub_eq_add_neg a (-b),neg_neg] at h
  exact h
theorem aMagMagnitudeDiv (a b:A) : magA (magA a-magA b)≤magA (a-b) := by
  apply aMagDivLE.mpr
  constructor
  · exact aMagDivReverse a b
  · have q:=aMagDivReverse b a
    rw [←negSubCF a b,magAInv] at q
    exact q
theorem aMagMulThree (a b c:A) : magA (a+b+c)≤magA a+magA b+magA c :=
  le_trans (magAulLE (a+b) c) (o.add_le_add_left _ _ (magAulLE a b) (magA c))

end CommAdd


section CommBareMul
variable {A:Type u} [g:CommGroup A] [l:LinearOrder A]
local instance (priority:=4000) cleanBareG : Group A := g.toGroup
local instance (priority:=4000) cleanBareD : DivInvMonoid A := cleanBareG.toDivInvMonoid
local instance (priority:=4000) cleanBareM : Monoid A := cleanBareD.toMonoid
local instance (priority:=4000) cleanBareOne : One A := cleanBareM.toMulOneClass.toOne
local instance (priority:=4000) cleanBareInv : Inv A := cleanBareD.toInv
private theorem minLeL (a b:A) : min a b≤a := by
  obtain h|h:=totalPA a b
  · rw [minL h]
  · rw [minR h];exact h
private theorem minLeR (a b:A) : min a b≤b := by
  obtain h|h:=totalPA a b
  · rw [minL h];exact h
  · rw [minR h]
private theorem maxGeL (a b:A) : a≤max a b := by
  obtain h|h:=totalPA a b
  · rw [maxR h];exact h
  · rw [maxL h]
private theorem maxGeR (a b:A) : b≤max a b := by
  obtain h|h:=totalPA a b
  · rw [maxR h]
  · rw [maxL h];exact h
theorem mMinMagMax {a b:A} : min (magM a) (magM b)≤magM (max a b) := by
  obtain h|h:=totalPA a b
  · rw [maxR h];exact minLeR _ _
  · rw [maxL h];exact minLeL _ _
theorem mMinMagMin {a b:A} : min (magM a) (magM b)≤magM (min a b) := by
  obtain h|h:=totalPA a b
  · rw [minL h];exact minLeL _ _
  · rw [minR h];exact minLeR _ _
theorem mMagMaxMax {a b:A} : magM (max a b)≤max (magM a) (magM b) := by
  obtain h|h:=totalPA a b
  · rw [maxR h];exact maxGeR _ _
  · rw [maxL h];exact maxGeL _ _
theorem mMagMinMax {a b:A} : magM (min a b)≤max (magM a) (magM b) := by
  obtain h|h:=totalPA a b
  · rw [minL h];exact maxGeL _ _
  · rw [minR h];exact maxGeR _ _
end CommBareMul


section CommBareAdd
variable {A:Type u} [g:AddCommGroup A] [l:LinearOrder A]
local instance (priority:=4000) cleanBareGA : AddGroup A := g.toAddGroup
local instance (priority:=4000) cleanBareDA : SubNegMonoid A := cleanBareGA.toSubNegMonoid
local instance (priority:=4000) cleanBareMA : AddMonoid A := cleanBareDA.toAddMonoid
local instance (priority:=4000) cleanBareZero : Zero A := cleanBareMA.toAddZeroClass.toZero
local instance (priority:=4000) cleanBareNeg : Neg A := cleanBareDA.toNeg
private theorem minLeLA (a b:A) : min a b≤a := by
  obtain h|h:=totalPA a b
  · rw [minL h]
  · rw [minR h];exact h
private theorem minLeRA (a b:A) : min a b≤b := by
  obtain h|h:=totalPA a b
  · rw [minL h];exact h
  · rw [minR h]
private theorem maxGeLA (a b:A) : a≤max a b := by
  obtain h|h:=totalPA a b
  · rw [maxR h];exact h
  · rw [maxL h]
private theorem maxGeRA (a b:A) : b≤max a b := by
  obtain h|h:=totalPA a b
  · rw [maxR h]
  · rw [maxL h];exact h
theorem aMinMagMax {a b:A} : min (magA a) (magA b)≤magA (max a b) := by
  obtain h|h:=totalPA a b
  · rw [maxR h];exact minLeRA _ _
  · rw [maxL h];exact minLeLA _ _
theorem aMinMagMin {a b:A} : min (magA a) (magA b)≤magA (min a b) := by
  obtain h|h:=totalPA a b
  · rw [minL h];exact minLeLA _ _
  · rw [minR h];exact minLeRA _ _
theorem aMagMaxMax {a b:A} : magA (max a b)≤max (magA a) (magA b) := by
  obtain h|h:=totalPA a b
  · rw [maxR h];exact maxGeRA _ _
  · rw [maxL h];exact maxGeLA _ _
theorem aMagMinMax {a b:A} : magA (min a b)≤max (magA a) (magA b) := by
  obtain h|h:=totalPA a b
  · rw [minL h];exact maxGeLA _ _
  · rw [minR h];exact maxGeRA _ _
end CommBareAdd

end Peanlib.CloudPositivePart
#print axioms Peanlib.CloudPositivePart.mIte
#print axioms Peanlib.CloudPositivePart.mIteLt
#print axioms Peanlib.CloudPositivePart.mPos
#print axioms Peanlib.CloudPositivePart.mEq
#print axioms Peanlib.CloudPositivePart.mLt
#print axioms Peanlib.CloudPositivePart.aIte
#print axioms Peanlib.CloudPositivePart.aIteLt
#print axioms Peanlib.CloudPositivePart.aPos
#print axioms Peanlib.CloudPositivePart.aEq
#print axioms Peanlib.CloudPositivePart.aLt

#print axioms Peanlib.CloudPositivePart.mNegIte
#print axioms Peanlib.CloudPositivePart.mNegIteLt
#print axioms Peanlib.CloudPositivePart.mNegPos
#print axioms Peanlib.CloudPositivePart.mNegLt
#print axioms Peanlib.CloudPositivePart.aNegIte
#print axioms Peanlib.CloudPositivePart.aNegIteLt
#print axioms Peanlib.CloudPositivePart.aNegPos
#print axioms Peanlib.CloudPositivePart.aNegLt
#print axioms Peanlib.CloudPositivePart.mAbsLt
#print axioms Peanlib.CloudPositivePart.mInvLt
#print axioms Peanlib.CloudPositivePart.mMagAnti
#print axioms Peanlib.CloudPositivePart.mMaxMin
#print axioms Peanlib.CloudPositivePart.mMaxMinRev
#print axioms Peanlib.CloudPositivePart.aAbsLt
#print axioms Peanlib.CloudPositivePart.aNegLtMag
#print axioms Peanlib.CloudPositivePart.aMagAnti
#print axioms Peanlib.CloudPositivePart.aMaxMin
#print axioms Peanlib.CloudPositivePart.aMaxMinRev
#print axioms Peanlib.CloudPositivePart.mAbsLtExact
#print axioms Peanlib.CloudPositivePart.mInvLtExact
#print axioms Peanlib.CloudPositivePart.mMagAntiExact
#print axioms Peanlib.CloudPositivePart.mMaxMinExact
#print axioms Peanlib.CloudPositivePart.mMaxMinRevExact
#print axioms Peanlib.CloudPositivePart.aAbsLtExact
#print axioms Peanlib.CloudPositivePart.aNegLtMagExact
#print axioms Peanlib.CloudPositivePart.aMagAntiExact
#print axioms Peanlib.CloudPositivePart.aMaxMinExact
#print axioms Peanlib.CloudPositivePart.aMaxMinRevExact
#print axioms Peanlib.CloudPositivePart.mAbsLE
#print axioms Peanlib.CloudPositivePart.mAbsInvLE
#print axioms Peanlib.CloudPositivePart.mAbsSelfLE
#print axioms Peanlib.CloudPositivePart.mMagDivLE
#print axioms Peanlib.CloudPositivePart.mMagDivLT
#print axioms Peanlib.CloudPositivePart.mMagCases
#print axioms Peanlib.CloudPositivePart.mMagSelf
#print axioms Peanlib.CloudPositivePart.mMagInvSelf
#print axioms Peanlib.CloudPositivePart.mMagEq
#print axioms Peanlib.CloudPositivePart.mPartsProduct
#print axioms Peanlib.CloudPositivePart.aAbsLE
#print axioms Peanlib.CloudPositivePart.aAbsInvLE
#print axioms Peanlib.CloudPositivePart.aAbsSelfLE
#print axioms Peanlib.CloudPositivePart.aMagDivLE
#print axioms Peanlib.CloudPositivePart.aMagDivLT
#print axioms Peanlib.CloudPositivePart.aMagCases
#print axioms Peanlib.CloudPositivePart.aMagSelf
#print axioms Peanlib.CloudPositivePart.aMagInvSelf
#print axioms Peanlib.CloudPositivePart.aMagEq
#print axioms Peanlib.CloudPositivePart.aPartsSum
#print axioms Peanlib.CloudPositivePart.mMinMagMax
#print axioms Peanlib.CloudPositivePart.mMinMagMin
#print axioms Peanlib.CloudPositivePart.mMagMaxMax
#print axioms Peanlib.CloudPositivePart.mMagMinMax
#print axioms Peanlib.CloudPositivePart.aMinMagMax
#print axioms Peanlib.CloudPositivePart.aMinMagMin
#print axioms Peanlib.CloudPositivePart.aMagMaxMax
#print axioms Peanlib.CloudPositivePart.aMagMinMax
#print axioms Peanlib.CloudPositivePart.mDivAbsLEOne
#print axioms Peanlib.CloudPositivePart.mDivAbsEq
#print axioms Peanlib.CloudPositivePart.mDivAbsPos
#print axioms Peanlib.CloudPositivePart.mMagBound
#print axioms Peanlib.CloudPositivePart.mMagNonnegBound
#print axioms Peanlib.CloudPositivePart.mMagNonnegStrict
#print axioms Peanlib.CloudPositivePart.mMagDivMax
#print axioms Peanlib.CloudPositivePart.mMagLeMax
#print axioms Peanlib.CloudPositivePart.aSubAbsLEOne
#print axioms Peanlib.CloudPositivePart.aSubAbsEq
#print axioms Peanlib.CloudPositivePart.aSubAbsPos
#print axioms Peanlib.CloudPositivePart.aMagBound
#print axioms Peanlib.CloudPositivePart.aMagNonnegBound
#print axioms Peanlib.CloudPositivePart.aMagNonnegStrict
#print axioms Peanlib.CloudPositivePart.aMagDivMax
#print axioms Peanlib.CloudPositivePart.aMagLeMax
#print axioms Peanlib.CloudPositivePart.mMagMulShift
#print axioms Peanlib.CloudPositivePart.mMagDiv
#print axioms Peanlib.CloudPositivePart.mMagDivTriangle
#print axioms Peanlib.CloudPositivePart.mMagDivReverse
#print axioms Peanlib.CloudPositivePart.mMagMulReverse
#print axioms Peanlib.CloudPositivePart.mMagMagnitudeDiv
#print axioms Peanlib.CloudPositivePart.mMagMulThree
#print axioms Peanlib.CloudPositivePart.aMagMulShift
#print axioms Peanlib.CloudPositivePart.aMagDiv
#print axioms Peanlib.CloudPositivePart.aMagDivTriangle
#print axioms Peanlib.CloudPositivePart.aMagDivReverse
#print axioms Peanlib.CloudPositivePart.aMagMulReverse
#print axioms Peanlib.CloudPositivePart.aMagMagnitudeDiv
#print axioms Peanlib.CloudPositivePart.aMagMulThree