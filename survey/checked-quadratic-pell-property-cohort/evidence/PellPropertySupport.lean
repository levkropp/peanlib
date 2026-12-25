import PellSupport
namespace Peanlib.CheckedPellProperty
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed Peanlib.CheckedPell
structure Cert : Prop where
  pR : ∀ d x y:Int, x*x+d*y*(-y)=x*x-d*(y*y)
  pI : ∀ d x y:Int, x*(-y)+y*x=0
  qR : ∀ d x y:Int, x*x+d*(-y)*y=x*x-d*(y*y)
  qI : ∀ d x y:Int, x*y+(-y)*x=0
  propX : ∀ d x y:Int, x*x-d*(y*y)=1 → x*x=1+d*(y*y)
  propY : ∀ d x y:Int, x*x-d*(y*y)=1 → d*(y*y)=x*x-1
  pow2 : ∀ n:Nat,(1*n)*n=n*n

theorem pow2CF (C:Cert) (x:Int) : Int.pow x 2=x*x := by
  cases x with
  | ofNat n => exact congrArg Int.ofNat (C.pow2 n)
  | negSucc n => exact congrArg Int.ofNat (C.pow2 n.succ)

theorem propCF (C:Cert) {d:Int} (a:Sol d) : sx a*sx a-d*(sy a*sy a)=1 := by
  have H := congrArg (fun z:Zsqrtd d=>z.re) a.property.2
  exact (C.pR d (sx a) (sy a)).symm.trans H

theorem propFull (C:Cert) {d:Int} (a:Sol d) : Int.pow (sx a) 2-d*Int.pow (sy a) 2=1 := by
  rw [pow2CF C (sx a),pow2CF C (sy a)]
  exact propCF C a

theorem propXFull (C:Cert) {d:Int} (a:Sol d) : Int.pow (sx a) 2=1+d*Int.pow (sy a) 2 := by
  rw [pow2CF C (sx a),pow2CF C (sy a)]
  exact C.propX d (sx a) (sy a) (propCF C a)

theorem propYFull (C:Cert) {d:Int} (a:Sol d) : d*Int.pow (sy a) 2=Int.pow (sx a) 2-1 := by
  rw [pow2CF C (sx a),pow2CF C (sy a)]
  exact C.propY d (sx a) (sy a) (propCF C a)

theorem unitaryFull (C:Cert) {d:Int} (a:Zsqrtd d) :
 Int.pow a.re 2-d*Int.pow a.im 2=1 ↔ qmul (qstar a) a=qone d ∧ qmul a (qstar a)=qone d := by
 rw [pow2CF C a.re,pow2CF C a.im]
 constructor
 · intro h
   constructor
   · exact congrArg₂ (fun x y:Int=>(⟨x,y⟩:Zsqrtd d)) ((C.qR d a.re a.im).trans h) (C.qI d a.re a.im)
   · exact congrArg₂ (fun x y:Int=>(⟨x,y⟩:Zsqrtd d)) ((C.pR d a.re a.im).trans h) (C.pI d a.re a.im)
 · intro h
   exact (C.pR d a.re a.im).symm.trans (congrArg (fun z:Zsqrtd d=>z.re) h.2)
end Peanlib.CheckedPellProperty
#print axioms Peanlib.CheckedPellProperty.pow2CF
#print axioms Peanlib.CheckedPellProperty.propFull
#print axioms Peanlib.CheckedPellProperty.propXFull
#print axioms Peanlib.CheckedPellProperty.propYFull
#print axioms Peanlib.CheckedPellProperty.unitaryFull
