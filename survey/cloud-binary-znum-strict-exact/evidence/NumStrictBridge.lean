import Arithmetic
import BinaryCastLink
import Mathlib.Data.Num.ZNum
namespace Peanlib.CloudBinaryClassRecovery
open Peanlib.BinaryNat Peanlib.CheckedBinaryDiv Peanlib.CheckedBinaryCompare Peanlib.CheckedBinaryGcd Peanlib.CheckedBinaryCast Peanlib.CheckedQuad.Difference
set_option warn.classDefReducibility false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
abbrev C := cert
theorem nAddAssoc (a b c:Num) : Num.add (Num.add a b) c=Num.add a (Num.add b c) := by
 apply (nEqNatCF C _ _).mp
 rw [nAddCF C,nAddCF C,nAddCF C,nAddCF C]
 exact Nat.add_assoc _ _ _
theorem nAddComm (a b:Num) : Num.add a b=Num.add b a := by
 apply (nEqNatCF C _ _).mp
 rw [nAddCF C,nAddCF C]
 exact Nat.add_comm _ _
theorem nZeroAdd (a:Num) : Num.add .zero a=a := by
 apply (nEqNatCF C _ _).mp
 rw [nAddCF C]
 exact Nat.zero_add _
theorem nAddZero (a:Num) : Num.add a .zero=a := (nAddComm _ _).trans (nZeroAdd a)
def nAddCommMonoid : AddCommMonoid Num where
 add := Num.add
 zero := .zero
 add_assoc := nAddAssoc
 add_comm := nAddComm
 zero_add := nZeroAdd
 add_zero := nAddZero
 nsmul := @nsmulRec Num ⟨.zero⟩ ⟨Num.add⟩
theorem nMulAssoc (a b c:Num) : Num.mul (Num.mul a b) c=Num.mul a (Num.mul b c) := by
 apply (nEqNatCF C _ _).mp
 rw [nMulCF C,nMulCF C,nMulCF C,nMulCF C]
 exact Peanlib.Compare.mulAssoc _ _ _
theorem nMulComm (a b:Num) : Num.mul a b=Num.mul b a := by
 apply (nEqNatCF C _ _).mp
 rw [nMulCF C,nMulCF C]
 exact Nat.mul_comm _ _
theorem nZeroMul (a:Num) : Num.mul .zero a=.zero := by
 apply (nEqNatCF C _ _).mp
 rw [nMulCF C]
 exact Nat.zero_mul _
theorem nOneMul (a:Num) : Num.mul (.pos .one) a=a := by
 apply (nEqNatCF C _ _).mp
 rw [nMulCF C]
 exact Nat.one_mul _
theorem nLeftDistrib (a b c:Num) : Num.mul a (Num.add b c)=Num.add (Num.mul a b) (Num.mul a c) := by
 apply (nEqNatCF C _ _).mp
 rw [nMulCF C,nAddCF C,nAddCF C,nMulCF C,nMulCF C]
 exact Nat.mul_add _ _ _
def nSemiring : Semiring Num where
 __ := nAddCommMonoid
 mul := Num.mul
 one := .pos .one
 mul_assoc := nMulAssoc
 zero_mul := nZeroMul
 mul_zero a := (nMulComm _ _).trans (nZeroMul a)
 one_mul := nOneMul
 mul_one a := (nMulComm _ _).trans (nOneMul a)
 left_distrib := nLeftDistrib
 right_distrib a b c := (nMulComm _ _).trans ((nLeftDistrib c a b).trans (congrArg₂ Num.add (nMulComm c a) (nMulComm c b)))
 npow := @npowRec Num ⟨.pos .one⟩ ⟨Num.mul⟩
 natCast := ofNatClean
 natCast_zero := rfl
 natCast_succ := ofNatSuccCF C
theorem nLeRefl (a:Num) : nLe a a := (nLeCF C.g.cmp _ _).mp (Nat.le_refl _)
theorem nLeTrans (a b c:Num)(h:nLe a b)(j:nLe b c) : nLe a c :=
 (nLeCF C.g.cmp _ _).mp (Nat.le_trans ((nLeCF C.g.cmp _ _).mpr h) ((nLeCF C.g.cmp _ _).mpr j))
theorem nLeAntisymm (a b:Num)(h:nLe a b)(j:nLe b a) : a=b :=
 (nEqNatCF C _ _).mp (Nat.le_antisymm ((nLeCF C.g.cmp _ _).mpr h) ((nLeCF C.g.cmp _ _).mpr j))
theorem nLtIff (a b:Num) : nLt a b ↔ nLe a b ∧ ¬nLe b a :=
 (nLtCF C.g.cmp _ _).symm.trans (Nat.lt_iff_le_and_not_ge.trans (and_congr (nLeCF C.g.cmp _ _) (not_congr (nLeCF C.g.cmp _ _))))
def nOrder : PartialOrder Num where
 le := nLe
 lt := nLt
 le_refl := nLeRefl
 le_trans := nLeTrans
 le_antisymm := nLeAntisymm
 lt_iff_le_not_ge := nLtIff
theorem nAddLE (a b c:Num)(h:nLe a b) : nLe (Num.add a c) (Num.add b c) := by
 apply (nLeCF C.g.cmp _ _).mp
 rw [nAddCF C,nAddCF C]
 exact Replay.arithmetic.1 _ _ _ ((nLeCF C.g.cmp _ _).mpr h)
theorem nAddCancel (a b c:Num)(h:nLe (Num.add a c) (Num.add b c)) : nLe a b := by
 have hh: nVal (Num.add a c) ≤ nVal (Num.add b c) := (nLeCF C.g.cmp _ _).mpr h
 rw [nAddCF C,nAddCF C] at hh
 exact (nLeCF C.g.cmp _ _).mp (Replay.arithmetic.2.1 _ _ _ hh)
theorem nMulLT (a b c:Num)(h:nLt a b)(hc:nLt .zero c) : nLt (Num.mul a c) (Num.mul b c) := by
 apply (nLtCF C.g.cmp _ _).mp
 rw [nMulCF C,nMulCF C]
 exact Replay.arithmetic.2.2.1 _ _ _ ((nLtCF C.g.cmp _ _).mpr h) ((nLtCF C.g.cmp _ _).mpr hc)
theorem paZeroOne : (0:Nat) < 1 := Replay.arithmetic.2.2.2.2.2.2.1
theorem exactNumOrdered : @IsOrderedCancelAddMonoid Num nAddCommMonoid nOrder.toPreorder := by
 letI : AddCommMonoid Num := nAddCommMonoid
 letI : Preorder Num := nOrder.toPreorder
 refine {add_le_add_left := ?_,add_le_add_right := ?_,le_of_add_le_add_left := ?_,le_of_add_le_add_right := ?_}
 · intro a b h c
   exact nAddLE a b c h
 · intro a b h c
   change nLe (Num.add c a) (Num.add c b)
   rw [nAddComm c a,nAddComm c b]
   exact nAddLE a b c h
 · intro c a b h
   change nLe (Num.add c a) (Num.add c b) at h
   rw [nAddComm c a,nAddComm c b] at h
   exact nAddCancel a b c h
 · intro c a b h
   exact nAddCancel a b c h
theorem exactNumStrict : @IsStrictOrderedRing Num nSemiring nOrder := by
 letI : Semiring Num := nSemiring
 letI : PartialOrder Num := nOrder
 refine {__ := exactNumOrdered,zero_le_one := ?_,exists_pair_ne := ?_,mul_lt_mul_of_pos_left := ?_,mul_lt_mul_of_pos_right := ?_}
 · exact (nLeCF C.g.cmp _ _).mp (Nat.le_of_lt paZeroOne)
 · exact ⟨.zero,.pos .one,fun h=>Nat.ne_of_lt paZeroOne (congrArg nVal h)⟩
 · intro c hc a b h
   change nLt (Num.mul c a) (Num.mul c b)
   rw [nMulComm c a,nMulComm c b]
   exact nMulLT a b c h hc
 · intro c hc a b h
   exact nMulLT a b c h hc
theorem exactZNontrivial : Nontrivial ZNum := ⟨⟨.zero,.pos .one,fun h=>Nat.ne_of_lt paZeroOne (congrArg Peanlib.CheckedBinaryCompare.zP h)⟩⟩
#print axioms nSemiring
#print axioms nOrder
#print axioms exactNumOrdered
#print axioms exactNumStrict
#print axioms exactZNontrivial
end Peanlib.CloudBinaryClassRecovery
