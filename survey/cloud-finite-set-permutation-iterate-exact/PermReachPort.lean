import ConjReach
import Mathlib.GroupTheory.Perm.Basic
namespace Peanlib.CloudPermReach
open Peanlib.CloudNatCastMapPrime Equiv Set Function
universe u
section General
variable {A:Type u} {g:A→A} {s:Set A}
theorem mapsIter (h:MapsTo g s s) (n:Nat) : MapsTo g^[n] s s := by
  refine propagate (fun k=>MapsTo g^[k] s s) ?_ ?_ n
  · intro x hx;exact hx
  · intro k ih x hx
    change g^[k+1] x ∈ s
    rw [Function.iterate_succ_apply]
    exact ih (h hx)
theorem surjIter (h:SurjOn g s s) (n:Nat) : SurjOn g^[n] s s := by
  refine propagate (fun k=>SurjOn g^[k] s s) ?_ ?_ n
  · intro y hy;exact ⟨y,hy,rfl⟩
  · intro k ih y hy
    obtain ⟨a,ha,ea⟩ := ih hy
    obtain ⟨b,hb,eb⟩ := h ha
    refine ⟨b,hb,?_⟩
    change g^[k+1] b = y
    rw [Function.iterate_succ_apply,eb,ea]
theorem injIter (h:InjOn g s) (hf:MapsTo g s s) (n:Nat) : InjOn g^[n] s := by
  refine propagate (fun k=>InjOn g^[k] s) ?_ ?_ n
  · intro x _ y _ e;exact e
  · intro k ih x hx y hy e
    change g^[k+1] x=g^[k+1] y at e
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply] at e
    exact h hx hy (ih (hf hx) (hf hy) e)
theorem bijIter (h:BijOn g s s) (n:Nat) : BijOn g^[n] s s :=
  ⟨mapsIter h.1 n,injIter h.2.1 h.1 n,surjIter h.2.2 n⟩
end General
variable {A:Type u} {f:Perm A} {s:Set A}
theorem mapsPow (h:MapsTo f.toFun s s) (n:Nat) : MapsTo (f.toFun^[n]) s s := mapsIter h n
theorem surjPow (h:SurjOn f.toFun s s) (n:Nat) : SurjOn (f.toFun^[n]) s s := surjIter h n
theorem bijPow (h:BijOn f.toFun s s) (n:Nat) : BijOn (f.toFun^[n]) s s := bijIter h n
private theorem bijInv (h:BijOn f.toFun s s) : BijOn f.invFun s s := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,e⟩ := h.2.2 hx
    have et : f.invFun x=y := by rw [←e]; exact f.left_inv y
    change f.invFun x ∈ s
    rw [et];exact hy
  · intro x _ y _ e
    exact (f.right_inv _).symm.trans ((congrArg f.toFun e).trans (f.right_inv _))
  · intro y hy
    refine ⟨f.toFun y,h.1 hy,?_⟩
    exact f.left_inv y
private def zIter (f:Perm A) (n:Int) : A→A :=
  match n with
  | .ofNat k => f.toFun^[k]
  | .negSucc k => f.invFun^[k+1]
theorem bijZPow (h:BijOn f.toFun s s) (n:Int) : BijOn (zIter f n) s s := by
  cases n with
  | ofNat k => exact bijPow h k
  | negSucc k => exact bijIter (bijInv h) (k+1)
end Peanlib.CloudPermReach
#print axioms Peanlib.CloudPermReach.mapsPow
#print axioms Peanlib.CloudPermReach.surjPow
#print axioms Peanlib.CloudPermReach.bijPow
#print axioms Peanlib.CloudPermReach.bijZPow

#print axioms Peanlib.CloudPermReach.mapsIter
#print axioms Peanlib.CloudPermReach.surjIter
#print axioms Peanlib.CloudPermReach.injIter
#print axioms Peanlib.CloudPermReach.bijIter
