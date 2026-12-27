import NumStrictBridge
namespace Peanlib.CloudBinaryClassRecovery
open Peanlib.BinaryNat Peanlib.CheckedBinaryCompare Peanlib.CheckedBinaryGcd Peanlib.CheckedBinaryCast Peanlib.CheckedQuad.Difference
set_option warn.classDefReducibility false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
-- Signed binary coordinate order and semiring reconstruction.
theorem zAddAssoc (a b c:ZNum) : ZNum.add (ZNum.add a b) c=ZNum.add a (ZNum.add b c) := by
 apply (zIntInjCF C.g _ _).mp
 rw [zAddCF C,zAddCF C,zAddCF C,zAddCF C]
 rw [zIntVal a,zIntVal b,zIntVal c]
 rw [← Peanlib.CheckedQuad.Difference.add (zP a) (zN a) (zP b) (zN b),←Peanlib.CheckedQuad.Difference.add (zP a+zP b) (zN a+zN b) (zP c) (zN c)]
 rw [← Peanlib.CheckedQuad.Difference.add (zP b) (zN b) (zP c) (zN c),←Peanlib.CheckedQuad.Difference.add (zP a) (zN a) (zP b+zP c) (zN b+zN c)]
 exact congrArg₂ value (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _)
theorem zAddComm (a b:ZNum) : ZNum.add a b=ZNum.add b a := by
 apply (zIntInjCF C.g _ _).mp
 rw [zAddCF C,zAddCF C]
 rw [zIntVal a,zIntVal b,←Peanlib.CheckedQuad.Difference.add,←Peanlib.CheckedQuad.Difference.add]
 exact congrArg₂ value (Nat.add_comm _ _) (Nat.add_comm _ _)
theorem zZeroAdd (a:ZNum) : ZNum.add .zero a=a := by
 cases a <;> rfl
theorem zAddZero (a:ZNum) : ZNum.add a .zero=a := (zAddComm _ _).trans (zZeroAdd a)
def zAddCommMonoid : AddCommMonoid ZNum where
 add := ZNum.add
 zero := .zero
 add_assoc := zAddAssoc
 add_comm := zAddComm
 zero_add := zZeroAdd
 add_zero := zAddZero
 nsmul := @nsmulRec ZNum ⟨.zero⟩ ⟨ZNum.add⟩
theorem zNatLe (a b:ZNum) : zP a+zN b≤zN a+zP b ↔ zLe a b :=
 (zIntLe a b).symm.trans (zLeCF C.g.cmp a b)
theorem zNatLt (a b:ZNum) : zP a+zN b<zN a+zP b ↔ zLt a b :=
 (zIntLt a b).symm.trans (zLtCF C.g.cmp a b)
theorem zLeRefl (a:ZNum) : zLe a a :=
 (zNatLe _ _).mp (Nat.le_of_eq (Nat.add_comm _ _))
theorem zLeTrans (a b c:ZNum)(h:zLe a b)(j:zLe b c) : zLe a c := by
 have ha:=Replay.arithmetic.1 (zP a+zN b) (zN a+zP b) (zP b+zN c) ((zNatLe _ _).mpr h)
 have hb:=Replay.arithmetic.1 (zP b+zN c) (zN b+zP c) (zN a+zP b) ((zNatLe _ _).mpr j)
 have hb' : (zN a+zP b)+(zP b+zN c)≤(zN a+zP b)+(zN b+zP c) := by
  rw [Nat.add_comm (zN a+zP b) (zP b+zN c),Nat.add_comm (zN a+zP b) (zN b+zP c)]
  exact hb
 have hh:=Nat.le_trans ha hb' 
 have h' : (zP a+zN c)+(zP b+zN b)≤(zN a+zP c)+(zP b+zN b) := by
  conv at hh => lhs; simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  conv at hh => rhs; simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  conv_lhs=>simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  conv_rhs=>simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  exact hh
 exact (zNatLe _ _).mp (Replay.arithmetic.2.1 _ _ _ h')
theorem zLeAntisymm (a b:ZNum)(h:zLe a b)(j:zLe b a) : a=b := by
 have ha: zP a+zN b≤zN a+zP b := (zNatLe _ _).mpr h
 have hb: zN a+zP b≤zP a+zN b := by
  rw [Nat.add_comm (zN a),Nat.add_comm (zP a)]
  exact (zNatLe _ _).mpr j
 apply (zIntInjCF C.g _ _).mp
 rw [zIntVal a,zIntVal b]
 exact (Peanlib.CheckedQuad.Difference.eq _ _ _ _).mpr (Nat.le_antisymm ha hb)
theorem zLtIff (a b:ZNum) : zLt a b ↔ zLe a b ∧ ¬zLe b a := by
 have rev:zN a+zP b≤zP a+zN b ↔ zLe b a := by
  rw [Nat.add_comm (zN a),Nat.add_comm (zP a)]
  exact zNatLe _ _
 exact (zNatLt _ _).symm.trans (Nat.lt_iff_le_and_not_ge.trans (and_congr (zNatLe _ _) (not_congr rev)))
def zOrder : PartialOrder ZNum where
 le := zLe
 lt := zLt
 le_refl := zLeRefl
 le_trans := zLeTrans
 le_antisymm := zLeAntisymm
 lt_iff_le_not_ge := zLtIff
theorem zAddLE (a b c:ZNum)(h:zLe a b) : zLe (ZNum.add a c) (ZNum.add b c) := by
 apply (zLeCF C.g.cmp _ _).mp
 rw [zAddCF C,zAddCF C,zIntVal a,zIntVal b,zIntVal c,←Peanlib.CheckedQuad.Difference.add,←Peanlib.CheckedQuad.Difference.add]
 apply (Peanlib.CheckedQuad.Difference.le _ _ _ _).mpr
 exact Replay.arithmetic.2.2.2.1 _ _ _ _ _ _ ((zIntLe _ _).mp ((zLeCF C.g.cmp _ _).mpr h))
theorem zAddCancel (a b c:ZNum)(h:zLe (ZNum.add a c) (ZNum.add b c)) : zLe a b := by
 have hh := (zLeCF C.g.cmp _ _).mpr h
 rw [zAddCF C,zAddCF C,zIntVal a,zIntVal b,zIntVal c,←Peanlib.CheckedQuad.Difference.add,←Peanlib.CheckedQuad.Difference.add] at hh
 exact (zLeCF C.g.cmp _ _).mp ((zIntLe _ _).mpr (Replay.arithmetic.2.2.2.2.1 _ _ _ _ _ _ ((Peanlib.CheckedQuad.Difference.le _ _ _ _).mp hh)))
def zZero : Zero ZNum := ⟨.zero⟩
def zOne : One ZNum := ⟨.pos .one⟩
theorem exactZZeroLEOne : @ZeroLEOneClass ZNum zZero zOne zOrder.toLE := by
 apply @ZeroLEOneClass.mk ZNum zZero zOne zOrder.toLE
 apply (zLeCF C.g.cmp _ _).mp
 apply (zIntLe _ _).mpr
 exact Nat.le_of_lt paZeroOne
theorem exactZOrdered : @IsOrderedAddMonoid ZNum zAddCommMonoid zOrder.toPreorder := by
 letI : AddCommMonoid ZNum := zAddCommMonoid
 letI : Preorder ZNum := zOrder.toPreorder
 refine {add_le_add_left := ?_,add_le_add_right := ?_}
 · intro a b h c
   exact zAddLE a b c h
 · intro a b h c
   change zLe (ZNum.add c a) (ZNum.add c b)
   rw [zAddComm c a,zAddComm c b]
   exact zAddLE a b c h

#print axioms zAddAssoc
#print axioms zAddComm
#print axioms zZeroAdd
#print axioms zAddCommMonoid
#print axioms zLeRefl
#print axioms zLeTrans
#print axioms zLeAntisymm
#print axioms zLtIff
#print axioms zOrder
#print axioms zAddLE
#print axioms zAddCancel
#print axioms exactZZeroLEOne
#print axioms exactZOrdered
end Peanlib.CloudBinaryClassRecovery
