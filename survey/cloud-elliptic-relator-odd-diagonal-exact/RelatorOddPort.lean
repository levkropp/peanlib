import AtomMoreHost
namespace Peanlib.EDSAtomIndex
variable {R:Type u} [inst:CommRing R]
private theorem cancelMiddle (p q:R) : p-q+rneg p = rneg q := by
  rw [sub_eq_add_neg]
  change p+rneg q+rneg p = rneg q
  rw [add_comm p (rneg q),add_assoc,add_comm p (rneg p),rnegAdd,add_zero]
private theorem cancelFirst (p q:R) : rneg p-q+p = rneg q := by
  rw [sub_eq_add_neg]
  change rneg p+rneg q+p = rneg q
  rw [add_comm (rneg p) (rneg q),add_assoc,rnegAdd,add_zero]

theorem exactRelSame13 {W:Int→R} (odd:oddClean W) (a b c:Int) :
    atomRelCF W a b a c = W a * W 0 * atomCF W c b := by
  unfold atomRelCF
  rw [exactSame W a, ←exactNegAtom odd a b, ←exactNegAtom odd b c]
  rw [atomCleanMulNeg,atomCleanMulNeg,mul_comm (atomCF W a c) (atomCF W a b)]
  exact cancelMiddle _ _

theorem exactRelSame14 {W:Int→R} (odd:oddClean W) (a b c:Int) :
    atomRelCF W a b c a = W a * W 0 * atomCF W b c := by
  unfold atomRelCF
  rw [exactMulAtom odd a b c a, mul_comm (atomCF W b a) (atomCF W a c),sub_self,zero_add,exactSame W a]

theorem exactRelSame24 {W:Int→R} (odd:oddClean W) (a b c:Int) :
    atomRelCF W a b c b = W b * W 0 * atomCF W c a := by
  unfold atomRelCF
  rw [exactSame W b,←exactNegAtom odd b c,←exactNegAtom odd a c,atomCleanMulNeg,atomCleanMulNeg]
  rw [mul_comm (W b * W 0) (atomCF W a c)]
  exact cancelFirst _ _
#print axioms cancelMiddle
#print axioms cancelFirst
#print axioms exactRelSame13
#print axioms exactRelSame14
#print axioms exactRelSame24
end Peanlib.EDSAtomIndex
