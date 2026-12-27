import ZBasicStrictBridge
namespace Peanlib.CloudBinaryClassRecovery
open Peanlib.BinaryNat Peanlib.CheckedBinaryCompare Peanlib.CheckedBinaryGcd Peanlib.CheckedBinaryCast Peanlib.CheckedQuad.Difference
set_option warn.classDefReducibility false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
theorem zMulAssoc (a b c:ZNum) : ZNum.mul (ZNum.mul a b) c=ZNum.mul a (ZNum.mul b c) := by
 apply (zIntInjCF C.g _ _).mp
 rw [zMulCF C,zMulCF C,zMulCF C,zMulCF C]
 rw [zIntVal a,zIntVal b,zIntVal c]
 rw [←Peanlib.CheckedQuad.Difference.mul (zP a) (zN a) (zP b) (zN b)]
 rw [←Peanlib.CheckedQuad.Difference.mul (zP a*zP b+zN a*zN b) (zN a*zP b+zP a*zN b) (zP c) (zN c)]
 rw [←Peanlib.CheckedQuad.Difference.mul (zP b) (zN b) (zP c) (zN c)]
 rw [←Peanlib.CheckedQuad.Difference.mul (zP a) (zN a) (zP b*zP c+zN b*zN c) (zN b*zP c+zP b*zN c)]
 exact congrArg₂ value (Replay.arithmetic.2.2.2.2.2.2.2.1 (zP a) (zN a) (zP b) (zN b) (zP c) (zN c))
   (Replay.arithmetic.2.2.2.2.2.2.2.2.1 (zP a) (zN a) (zP b) (zN b) (zP c) (zN c))
theorem zMulComm (a b:ZNum) : ZNum.mul a b=ZNum.mul b a := by
 apply (zIntInjCF C.g _ _).mp
 rw [zMulCF C,zMulCF C]
 rw [zIntVal a,zIntVal b,←Peanlib.CheckedQuad.Difference.mul,←Peanlib.CheckedQuad.Difference.mul]
 exact congrArg₂ value (Replay.arithmetic.2.2.2.2.2.2.2.2.2.1 (zP a) (zN a) (zP b) (zN b))
   (Replay.arithmetic.2.2.2.2.2.2.2.2.2.2.1 (zP a) (zN a) (zP b) (zN b))
theorem zZeroMul (a:ZNum) : ZNum.mul .zero a=.zero := by
 cases a <;> rfl
theorem zOneMul (a:ZNum) : ZNum.mul (.pos .one) a=a := by
 apply (zIntInjCF C.g _ _).mp
 rw [zMulCF C]
 exact Int.one_mul _
theorem zLeftDistrib (a b c:ZNum) : ZNum.mul a (ZNum.add b c)=ZNum.add (ZNum.mul a b) (ZNum.mul a c) := by
 apply (zIntInjCF C.g _ _).mp
 rw [zMulCF C,zAddCF C,zAddCF C,zMulCF C,zMulCF C]
 rw [zIntVal a,zIntVal b,zIntVal c]
 rw [←Peanlib.CheckedQuad.Difference.add (zP b) (zN b) (zP c) (zN c)]
 rw [←Peanlib.CheckedQuad.Difference.mul (zP a) (zN a) (zP b+zP c) (zN b+zN c)]
 rw [←Peanlib.CheckedQuad.Difference.mul (zP a) (zN a) (zP b) (zN b),←Peanlib.CheckedQuad.Difference.mul (zP a) (zN a) (zP c) (zN c)]
 rw [←Peanlib.CheckedQuad.Difference.add]
 exact congrArg₂ value (Replay.arithmetic.2.2.2.2.2.2.2.2.2.2.2.1 (zP a) (zN a) (zP b) (zN b) (zP c) (zN c))
   (Replay.arithmetic.2.2.2.2.2.2.2.2.2.2.2.2 (zP a) (zN a) (zP b) (zN b) (zP c) (zN c))
def zSemiring : Semiring ZNum where
 __ := zAddCommMonoid
 mul := ZNum.mul
 one := .pos .one
 mul_assoc := zMulAssoc
 zero_mul := zZeroMul
 mul_zero a := (zMulComm _ _).trans (zZeroMul a)
 one_mul := zOneMul
 mul_one a := (zMulComm _ _).trans (zOneMul a)
 left_distrib := zLeftDistrib
 right_distrib a b c := (zMulComm _ _).trans ((zLeftDistrib c a b).trans (congrArg₂ ZNum.add (zMulComm c a) (zMulComm c b)))
 npow := @npowRec ZNum ⟨.pos .one⟩ ⟨ZNum.mul⟩
 natCast n := ofIntClean (Int.ofNat n)
 natCast_zero := rfl
 natCast_succ n := ofIntSuccCF C (Int.ofNat n)
theorem valueLt (p n q m:Nat) : value p n < value q m↔p+m < n+q := by
 change value p n+Int.ofNat 1 ≤ value q m ↔ _
 rw [←pos 1,←Peanlib.CheckedQuad.Difference.add]
 have h:=Peanlib.CheckedQuad.Difference.le (p+1) (n+0) q m
 rw [Nat.add_zero,Nat.add_right_comm p 1 m] at h
 exact h
theorem zMulLT (a b c:ZNum)(h:zLt a b)(hc:zLt .zero c) : zLt (ZNum.mul a c) (ZNum.mul b c) := by
 apply (zLtCF C.g.cmp _ _).mp
 rw [zMulCF C,zMulCF C,zIntVal a,zIntVal b]
 cases c with
 | zero => exact False.elim (Nat.lt_irrefl 0 ((zNatLt _ _).mpr hc))
 | neg p =>
   have hh:= (zIntLt .zero (.neg p)).mp ((zLtCF C.g.cmp _ _).mpr hc)
   change 0+pVal p < 0 at hh
   exact False.elim (Nat.not_lt_zero _ hh)
 | pos p =>
   rw [zPosVal,←Peanlib.CheckedQuad.Difference.scale,←Peanlib.CheckedQuad.Difference.scale]
   apply (valueLt _ _ _ _).mpr
   exact Replay.arithmetic.2.2.2.2.2.1 _ _ _ _ _ ((zIntLt _ _).mp ((zLtCF C.g.cmp _ _).mpr h)) (pPosCF C p)
theorem exactZStrict : @IsStrictOrderedRing ZNum zSemiring zOrder := by
 letI : Semiring ZNum := zSemiring
 letI : PartialOrder ZNum := zOrder
 refine {__ := exactZOrdered,__ := exactZNontrivial,__ := exactZZeroLEOne,le_of_add_le_add_left := ?_,le_of_add_le_add_right := ?_,mul_lt_mul_of_pos_left := ?_,mul_lt_mul_of_pos_right := ?_}
 · intro c a b h
   change zLe (ZNum.add c a) (ZNum.add c b) at h
   rw [zAddComm c a,zAddComm c b] at h
   exact zAddCancel a b c h
 · intro c a b h
   exact zAddCancel a b c h
 · intro c hc a b h
   change zLt (ZNum.mul c a) (ZNum.mul c b)
   rw [zMulComm c a,zMulComm c b]
   exact zMulLT a b c h hc
 · intro c hc a b h
   exact zMulLT a b c h hc


#print axioms zMulAssoc
#print axioms zMulComm
#print axioms zLeftDistrib
#print axioms zZeroMul
#print axioms zOneMul
#print axioms zSemiring
#print axioms zMulLT
#print axioms exactZStrict
end Peanlib.CloudBinaryClassRecovery
