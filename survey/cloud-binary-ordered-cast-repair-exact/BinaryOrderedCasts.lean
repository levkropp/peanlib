import BinaryGenericCastRepair
namespace Peanlib.CloudBinaryOrderedCasts
open Peanlib.BinaryGenericCast Peanlib.BinaryGenericCastRepair
open Peanlib.BinaryNat Peanlib.CheckedBinaryCast Peanlib.CheckedBinaryCompare
universe u
set_option linter.unusedSectionVars false
section Order
variable {R : Type u} [Semiring R] [PartialOrder R] [ord : IsStrictOrderedRing R]
private theorem zeroNeOne : (0 : R) ≠ 1 := by
  intro e
  obtain ⟨a,b,h⟩ := ord.toNontrivial.exists_pair_ne
  have z (x : R) : x = 0 := calc
    x = x * 1 := (mul_one x).symm
    _ = x * 0 := congrArg (fun t : R => x*t) e.symm
    _ = 0 := mul_zero x
  exact h ((z a).trans (z b).symm)
private theorem zeroLtOne : (0 : R) < 1 :=
  lt_of_le_of_ne ord.toZeroLEOneClass.zero_le_one zeroNeOne
private theorem plusLeftStrict {a b : R} (c : R) (h : a < b) : c+a < c+b := by
  have le := ord.toIsOrderedCancelAddMonoid.toIsOrderedAddMonoid.add_le_add_right a b (le_of_lt h) c
  refine lt_of_le_of_ne le ?_
  intro he
  have rev : c+b ≤ c+a := le_of_eq he.symm
  exact (not_le_of_gt h) (ord.toIsOrderedCancelAddMonoid.le_of_add_le_add_left c b a rev)
private theorem stepNat (n : Nat) : (n:R) < (n.succ:R) := by
  rw [Nat.cast_succ]
  have h := plusLeftStrict (R:=R) (n:R) zeroLtOne
  rw [add_zero] at h
  exact h
private theorem leNat {m n : Nat} (h : m ≤ n) : (m:R) ≤ (n:R) := by
  induction h with
  | refl => exact le_rfl
  | step k ih => exact le_trans ih (le_of_lt (stepNat _))
private theorem ltNat {m n : Nat} (h : m < n) : (m:R) < (n:R) :=
  lt_of_lt_of_le (stepNat m) (leNat h)
private theorem castLeNat {m n : Nat} : (m:R) ≤ (n:R) ↔ m ≤ n := by
  constructor
  · intro h
    cases Nat.lt_or_ge n m with
    | inl hn => exact False.elim ((not_le_of_gt (ltNat hn : (n:R)<m)) h)
    | inr hn => exact hn
  · exact leNat
private theorem castLtNat {m n : Nat} : (m:R) < (n:R) ↔ m < n := by
  constructor
  · intro h
    cases Nat.lt_or_ge m n with
    | inl hn => exact hn
    | inr hn => exact False.elim ((not_le_of_gt h) (leNat hn))
  · exact ltNat
private theorem castEqNat {m n : Nat} : (m:R) = (n:R) ↔ m=n := by
  constructor
  · intro h
    exact Nat.le_antisymm (castLeNat.mp (le_of_eq h)) (castLeNat.mp (le_of_eq h.symm))
  · exact congrArg (Nat.cast : Nat → R)
theorem posOneLe (n : PosNum) : (1:R) ≤ castPosNum n := by
  rw [← posCastNat,← Nat.cast_one]
  exact leNat (pPosCF C n)
theorem posPositive (n : PosNum) : (0:R) < castPosNum n :=
  lt_of_lt_of_le zeroLtOne (posOneLe n)
theorem posCastLt {m n : PosNum} : (castPosNum m:R)<castPosNum n ↔ pLt m n := by
  rw [← posCastNat m,← posCastNat n]
  exact castLtNat.trans (pLtCF C.g.cmp m n)
theorem numCastLt {m n : Num} : (castNum m:R)<castNum n ↔ nLt m n := by
  rw [← numCastNat m,← numCastNat n]
  exact castLtNat.trans (nLtCF C.g.cmp m n)
theorem numCastInj {m n : Num} : (castNum m:R)=castNum n ↔ m=n := by
  rw [← numCastNat m,← numCastNat n]
  exact castEqNat.trans (nEqNatCF C m n)
end Order
section Linear
variable {R : Type u} [Semiring R] [lin : LinearOrder R]
local instance cleanPartial : PartialOrder R := lin.toPartialOrder
variable [IsStrictOrderedRing R]
theorem posCastLe {m n : PosNum} : (castPosNum m:R)≤castPosNum n ↔ pLe m n := by
  rw [← posCastNat m,← posCastNat n]
  exact castLeNat.trans (pLeCF C.g.cmp m n)
theorem numCastLe {m n : Num} : (castNum m:R)≤castNum n ↔ nLe m n := by
  rw [← numCastNat m,← numCastNat n]
  exact castLeNat.trans (nLeCF C.g.cmp m n)
end Linear

section Signed
open Peanlib.CheckedBinaryGcd Peanlib.CheckedQuad.Difference
variable {R : Type u} [Ring R] [PartialOrder R] [ord : IsStrictOrderedRing R]
-- Direct clean projection avoids the derived subtraction-class construction.
local instance cleanNeg : Neg R := (inferInstance : AddGroupWithOne R).toAddGroup.toSubNegMonoid.toNeg
local instance cleanSub : Sub R := (inferInstance : AddGroupWithOne R).toAddGroup.toSubNegMonoid.toSub
private theorem crossAdd (x y t : R) : (x-y)+(y+t)=x+t := by
  rw [←add_assoc, sub_eq_add_neg, add_assoc x, neg_add_cancel, add_zero]
private theorem subCrossLt (a b c d : R) :
    a-b < c-d ↔ a+d < c+b := by
  have e1 : (b+d)+(a-b)=a+d := by
    rw [add_comm (b+d) (a-b),crossAdd]
  have e2 : (b+d)+(c-d)=c+b := by
    rw [add_comm (b+d) (c-d),add_comm b d,crossAdd]
  constructor
  · intro h
    have q:=plusLeftStrict (b+d) h
    rwa [e1,e2] at q
  · intro h
    have q : (b+d)+(a-b)<(b+d)+(c-d) := by rw [e1,e2]; exact h
    refine lt_of_le_of_ne (ord.toIsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ (le_of_lt q)) ?_
    intro e
    exact (ne_of_lt q) (congrArg (fun t:R => (b+d)+t) e)
private theorem subCrossLe (a b c d : R) :
    a-b ≤ c-d ↔ a+d ≤ c+b := by
  have e1 : (b+d)+(a-b)=a+d := by
    rw [add_comm (b+d) (a-b),crossAdd]
  have e2 : (b+d)+(c-d)=c+b := by
    rw [add_comm (b+d) (c-d),add_comm b d,crossAdd]
  constructor
  · intro h
    have q:=ord.toIsOrderedCancelAddMonoid.toIsOrderedAddMonoid.add_le_add_right _ _ h (b+d)
    rwa [e1,e2] at q
  · intro h
    have q : (b+d)+(a-b)≤(b+d)+(c-d) := by rw [e1,e2]; exact h
    exact ord.toIsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ q
private theorem zCastPair (a:ZNum) :
    (castZNum a:R)=(zP a:R)-(zN a:R) := by
  rw [← Peanlib.BinaryGenericCastRepair.zCastInt,zIntVal,as_sub,iSub,Int.cast_natCast,Int.cast_natCast]
theorem zCastLt {m n : ZNum} : (castZNum m:R)<castZNum n ↔ zLt m n := by
  rw [zCastPair m,zCastPair n]
  refine (subCrossLt _ _ _ _).trans ?_
  rw [←nAddCast,←nAddCast]
  rw [Nat.add_comm (zP n) (zN m)]
  exact castLtNat.trans ((zIntLt m n).symm.trans (zLtCF C.g.cmp m n))
private theorem zCastLePartial {m n : ZNum} : (castZNum m:R)≤castZNum n ↔ zLe m n := by
  rw [zCastPair m,zCastPair n]
  refine (subCrossLe _ _ _ _).trans ?_
  rw [←nAddCast,←nAddCast]
  rw [Nat.add_comm (zP n) (zN m)]
  exact castLeNat.trans ((zIntLe m n).symm.trans (zLeCF C.g.cmp m n))
theorem zCastInj {m n : ZNum} : (castZNum m:R)=castZNum n ↔ m=n := by
  constructor
  · intro h
    apply (zIntInjCF C.g m n).mp
    have hm := (zIntLe m n).mp ((zLeCF C.g.cmp m n).mpr (zCastLePartial.mp (le_of_eq h)))
    have hn := (zIntLe n m).mp ((zLeCF C.g.cmp n m).mpr (zCastLePartial.mp (le_of_eq h.symm)))
    rw [Nat.add_comm (zP n) (zN m),Nat.add_comm (zN n) (zP m)] at hn
    rw [zIntVal m,zIntVal n]
    exact (Peanlib.CheckedQuad.Difference.eq _ _ _ _).mpr (Nat.le_antisymm hm hn)
  · intro h
    exact congrArg _ h
end Signed
section SignedLinear
variable {R : Type u} [Ring R] [lin : LinearOrder R]
local instance cleanPartialSigned : PartialOrder R := lin.toPartialOrder
local instance cleanNegSigned : Neg R := (inferInstance : AddGroupWithOne R).toAddGroup.toSubNegMonoid.toNeg
variable [IsStrictOrderedRing R]
theorem zCastLe {m n : ZNum} : (castZNum m:R)≤castZNum n ↔ zLe m n :=
  zCastLePartial
end SignedLinear


section Subtraction
variable {R : Type u} [g : AddCommGroupWithOne R]
local instance cleanNegSub : Neg R := g.toAddGroupWithOne.toAddGroup.toSubNegMonoid.toNeg
local instance cleanSubSub : Sub R := g.toAddGroupWithOne.toAddGroup.toSubNegMonoid.toSub
local instance cleanZeroSub : Zero R := g.toAddGroupWithOne.toAddMonoidWithOne.toAddMonoid.toAddZeroClass.toZero
private theorem negativeCast (n : ZNum) :
    (castZNum (ZNum.zNeg n):R)=-(castZNum n:R) := by
  cases n with
  | zero =>
    have e := neg_add_cancel (0:R)
    rw [add_zero] at e
    exact e.symm
  | pos p => rfl
  | neg p =>
    let x : R := castPosNum p
    change x = -(-x)
    symm
    calc
      -(-x) = -(-x) + 0 := (add_zero _).symm
      _ = -(-x) + ((-x)+x) := congrArg (fun t:R => -(-x)+t) (neg_add_cancel x).symm
      _ = (-(-x)+(-x))+x := (add_assoc _ _ _).symm
      _ = 0+x := congrArg (fun t:R => t+x) (neg_add_cancel (-x))
      _ = x := zero_add x
theorem zCastSub (m n : ZNum) :
    (castZNum (ZNum.add m (ZNum.zNeg n)):R)=castZNum m-castZNum n := by
  rw [show ZNum.add m (ZNum.zNeg n)=m+ZNum.zNeg n from rfl, Peanlib.BinaryGenericCastRepair.zCastAdd,negativeCast,sub_eq_add_neg]
end Subtraction

end Peanlib.CloudBinaryOrderedCasts
#print axioms Peanlib.CloudBinaryOrderedCasts.posOneLe
#print axioms Peanlib.CloudBinaryOrderedCasts.posPositive
#print axioms Peanlib.CloudBinaryOrderedCasts.posCastLt
#print axioms Peanlib.CloudBinaryOrderedCasts.numCastLt
#print axioms Peanlib.CloudBinaryOrderedCasts.numCastInj
#print axioms Peanlib.CloudBinaryOrderedCasts.posCastLe
#print axioms Peanlib.CloudBinaryOrderedCasts.numCastLe

#print axioms Peanlib.CloudBinaryOrderedCasts.zCastLt
#print axioms Peanlib.CloudBinaryOrderedCasts.zCastLe
#print axioms Peanlib.CloudBinaryOrderedCasts.zCastInj

#print axioms Peanlib.CloudBinaryOrderedCasts.zCastSub
