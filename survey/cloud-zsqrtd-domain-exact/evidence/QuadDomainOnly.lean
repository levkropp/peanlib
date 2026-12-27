import QuadRingNative
import DomainSupport
namespace Peanlib.QuadClassRing
set_option warn.classDefReducibility false
set_option linter.style.haveILetI false
theorem exactDomain {d:Nat}[Zsqrtd.Nonsquare d] : @IsDomain (Zsqrtd (Int.ofNat d)) (qSemiring (Int.ofNat d)) := by
 letI : Semiring (Zsqrtd (Int.ofNat d)) := qSemiring (Int.ofNat d)
 refine {__ := Peanlib.QuadScalarClasses.exactNontriv, mul_left_cancel_of_ne_zero := ?_,mul_right_cancel_of_ne_zero := ?_}
 · intro a ha b c eqm
   change qMul a b=qMul a c at eqm
   have z:qMul a (qSub b c)=qZero := by rw [qMulSub,eqm,qSubSelf]
   exact (Peanlib.ZsqrtdDomainExact.exactDomain z).elim (fun h=>False.elim (ha h)) qSubZeroEq
 · intro c hc a b eqm
   change qMul a c=qMul b c at eqm
   have z:qMul c (qSub a b)=qZero := by rw [qMulSub,qMulComm c a,qMulComm c b,eqm,qSubSelf]
   exact (Peanlib.ZsqrtdDomainExact.exactDomain z).elim (fun h=>False.elim (hc h)) qSubZeroEq
#print axioms exactDomain
end Peanlib.QuadClassRing
