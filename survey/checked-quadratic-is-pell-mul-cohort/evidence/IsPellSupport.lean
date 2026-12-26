import QuadSupport
import Mathlib.NumberTheory.PellMatiyasevic
namespace Peanlib.CheckedIsPell
open Peanlib.CheckedQuad

def isPellClean {d:Int} : Zsqrtd d→Prop
 | ⟨x,y⟩ => x*x-d*y*y=1

theorem normIff {d:Int} (b:Zsqrtd d) : isPellClean b ↔ qnorm b=1 := by cases b;exact Iff.rfl
structure Cert : Prop where
 pR : ∀ d x y:Int, x*x+d*y*(-y)=x*x-d*y*y
 pI : ∀ x y:Int, x*(-y)+y*x=0
 qR : ∀ d x y:Int, x*x+d*(-y)*y=x*x-d*y*y
 qI : ∀ x y:Int, x*y+(-y)*x=0
 sN : ∀ d x y:Int, x*x-d*(-y)*(-y)=x*x-d*y*y

theorem normProductCF (C:Cert) {d:Int} (b:Zsqrtd d) : isPellClean b ↔ qmul b (qstar b)=qone d := by
 constructor
 · intro h
   exact congrArg₂ (fun x y:Int=>(⟨x,y⟩:Zsqrtd d)) ((C.pR d b.re b.im).trans ((normIff b).mp h)) (C.pI b.re b.im)
 · intro h
   exact (normIff b).mpr ((C.pR d b.re b.im).symm.trans (congrArg (fun z:Zsqrtd d=>z.re) h))

theorem unitaryCF (C:Cert) {d:Int} (b:Zsqrtd d) : isPellClean b ↔ qmul (qstar b) b=qone d ∧ qmul b (qstar b)=qone d := by
 constructor
 · intro h
   exact ⟨congrArg₂ (fun x y:Int=>(⟨x,y⟩:Zsqrtd d)) ((C.qR d b.re b.im).trans ((normIff b).mp h)) (C.qI b.re b.im), (normProductCF C b).mp h⟩
 · intro h
   exact (normProductCF C b).mpr h.2

theorem starCF (C:Cert) {d:Int} (b:Zsqrtd d) : isPellClean b ↔ isPellClean (qstar b) := by
 constructor
 · intro h
   exact (normIff _).mpr ((C.sN d b.re b.im).trans ((normIff b).mp h))
 · intro h
   exact (normIff b).mpr ((C.sN d b.re b.im).symm.trans ((normIff _).mp h))
end Peanlib.CheckedIsPell
#print axioms Peanlib.CheckedIsPell.normProductCF
#print axioms Peanlib.CheckedIsPell.unitaryCF
#print axioms Peanlib.CheckedIsPell.starCF
