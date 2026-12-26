import QuadSemantic
import Mathlib.NumberTheory.Zsqrtd.Basic
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuad
def qint (d n:Int) : Zsqrtd d := ⟨n,0⟩
def qnat (d:Int) (n:Nat) : Zsqrtd d := qint d (Int.ofNat n)
def qzero (d:Int) : Zsqrtd d := qint d 0
def qone (d:Int) : Zsqrtd d := qint d 1
def qsqrtd (d:Int) : Zsqrtd d := ⟨0,1⟩
def qadd {d:Int} (z w:Zsqrtd d) : Zsqrtd d := ⟨z.re+w.re,z.im+w.im⟩
def qneg {d:Int} (z:Zsqrtd d) : Zsqrtd d := ⟨-z.re,-z.im⟩
def qsub {d:Int} (z w:Zsqrtd d) : Zsqrtd d := qadd z (qneg w)
def qmul {d:Int} (z w:Zsqrtd d) : Zsqrtd d := ⟨z.re*w.re+d*z.im*w.im,z.re*w.im+z.im*w.re⟩
def qstar {d:Int} (z:Zsqrtd d) : Zsqrtd d := ⟨z.re,-z.im⟩
def qnorm {d:Int} (z:Zsqrtd d) : Int := z.re*z.re-d*z.im*z.im
end Peanlib.CheckedQuad
#print axioms Peanlib.CheckedQuad.Signed.eqv_iff
#print axioms Peanlib.CheckedQuad.Signed.decode_encode
#print axioms Peanlib.CheckedQuad.Signed.add_correct
#print axioms Peanlib.CheckedQuad.Signed.neg_correct
#print axioms Peanlib.CheckedQuad.Signed.mul_correct
#print axioms Peanlib.CheckedQuad.qint
#print axioms Peanlib.CheckedQuad.qmul
#print axioms Peanlib.CheckedQuad.qnorm
