import QuadRingFromCore
namespace Peanlib.QuadClassRing
open Peanlib.ZsqrtdMulSupport
set_option warn.classDefReducibility false
set_option linter.style.haveILetI false
theorem qMulAssoc {d:Int}(a b c:Zsqrtd d):qMul (qMul a b) c=qMul a (qMul b c) := ext (q_mul_assoc_0 d a.re a.im b.re b.im c.re c.im) (q_mul_assoc_1 d a.re a.im b.re b.im c.re c.im)
theorem qMulComm {d:Int}(a b:Zsqrtd d):qMul a b=qMul b a := ext (q_mul_comm_0 d a.re a.im b.re b.im) (q_mul_comm_1 d a.re a.im b.re b.im)
theorem qMulZero {d:Int}(a:Zsqrtd d):qMul qZero a=qZero := ext (q_zero_mul_0 d a.re a.im) (q_zero_mul_1 d a.re a.im)
theorem qMulOne {d:Int}(a:Zsqrtd d):qMul qOne a=a := ext (q_one_mul_0 d a.re a.im) (q_one_mul_1 d a.re a.im)
theorem qDistrib {d:Int}(a b c:Zsqrtd d):qMul a (qAdd b c)=qAdd (qMul a b) (qMul a c) := ext (q_mul_distrib_0 d a.re a.im b.re b.im c.re c.im) (q_mul_distrib_1 d a.re a.im b.re b.im c.re c.im)
def qSemiring (d:Int):Semiring (Zsqrtd d) where
 __ := qAddCommMonoid d
 one := qOne
 mul := qMul
 npow := @npowRec (Zsqrtd d) ⟨qOne⟩ ⟨qMul⟩
 mul_assoc := qMulAssoc
 zero_mul := qMulZero
 mul_zero a := (qMulComm _ _).trans (qMulZero a)
 one_mul := qMulOne
 mul_one a := (qMulComm _ _).trans (qMulOne a)
 left_distrib := qDistrib
 right_distrib a b c := (qMulComm _ _).trans ((qDistrib c a b).trans (congrArg₂ qAdd (qMulComm c a) (qMulComm c b)))
 natCast := qOfNat
 natCast_zero := rfl
 natCast_succ _ := rfl
theorem qSubAddCancel {d:Int}(a b:Zsqrtd d):qAdd (qSub a b) b=a := ext (q_int_sub_add_cancel _ _) (q_int_sub_add_cancel _ _)
theorem qSubZeroEq {d:Int}{a b:Zsqrtd d}(h:qSub a b=qZero):a=b := by
 calc
  a = qAdd (qSub a b) b := (qSubAddCancel a b).symm
  _ = b := by rw [h,qZeroAdd]
theorem qMulSub {d:Int}(a b c:Zsqrtd d):qMul a (qSub b c)=qSub (qMul a b) (qMul a c) := ext (q_mul_sub_0 d a.re a.im b.re b.im c.re c.im) (q_mul_sub_1 d a.re a.im b.re b.im c.re c.im)
#print axioms qSemiring
#print axioms qSubZeroEq
#print axioms qMulSub
end Peanlib.QuadClassRing
