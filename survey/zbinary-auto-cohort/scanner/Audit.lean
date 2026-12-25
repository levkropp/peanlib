import Mathlib.Data.Num.ZNum
#print axioms PosNum.pred'_to_nat
#print axioms PosNum.succ'_pred'
#print axioms PosNum.to_nat_to_int
#print axioms Num.to_nat_to_int
#print axioms ZNum.cast_bit0
#print axioms ZNum.cast_bit1
#print axioms ZNum.cast_bitm1
#print axioms ZNum.cast_add
#print axioms ZNum.cast_succ
#print axioms ZNum.cast_sub
#print axioms ZNum.mul_to_int
#print axioms ZNum.to_int_inj
#print axioms ZNum.cast_to_int
#print axioms Num.cast_toZNum
#print axioms Num.cast_toZNumNeg
#print axioms PosNum.cast_sub'
#print axioms PosNum.to_int_eq_succ_pred
theorem omegaAudit (x y : Nat) (h:x=y+1) : (-(x:Int))+1=-(y:Int) := by omega
#print axioms omegaAudit
