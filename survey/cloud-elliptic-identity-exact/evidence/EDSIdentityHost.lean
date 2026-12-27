import EDSFactorPA
import QuadIntMulPA
namespace Peanlib.EDSIdentity
open Peanlib.QuadClassRing
set_option maxHeartbeats 0
abbrev xval (x s:Int):Int := Int.mul (Int.add x s) x
abbrev erTerm (p q r s:Int):Int := Int.mul (Int.mul (Int.mul (Int.add (Int.add p q) s) (Int.add p (Int.neg q))) (Int.add r s)) r
abbrev er (p q r s:Int):Int := Int.add (Int.add (erTerm p q r s) (Int.neg (erTerm p r q s))) (erTerm q r p s)
theorem termFactor(p q r s:Int): erTerm p q r s = Int.mul (Int.add (xval p s) (Int.neg (xval q s))) (xval r s) :=
 (q_int_mul_assoc _ _ _).trans (congrArg₂ Int.mul (eds_factor p q s) rfl)
theorem exactNet : ∀ p q r s:Int, er p q r s=0 := by
 intro p q r s
 exact (congrArg₂ Int.add (congrArg₂ Int.add (termFactor p q r s) (congrArg Int.neg (termFactor p r q s))) (termFactor q r p s)).trans (eds_tri_zero (xval p s) (xval q s) (xval r s))
theorem exactSequence : ∀ p q r:Int, er p q r 0=0 := fun p q r=>exactNet p q r 0
theorem exactDvdSequence : (∀ p q r:Int, er p q r 0=0) ∧ (∀ a b:Int,(∃ k:Int,b=Int.mul a k)→∃ k:Int,b=Int.mul a k) :=
 ⟨exactSequence,fun _ _ h=>h⟩
#print axioms termFactor
#print axioms exactNet
#print axioms exactSequence
#print axioms exactDvdSequence
end Peanlib.EDSIdentity
