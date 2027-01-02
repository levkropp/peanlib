import FiniteSumPort
import Mathlib.Data.Set.Finite.Basic
namespace Peanlib.CloudFiniteTaggedPreimage
open Peanlib.CloudFiniteSum
universe u v w
variable {A:Type u} {B:Type v}
private theorem transferFinite {X:Sort u} {Y:Sort v} (h:Finite X) (e:Y≃X) : Finite Y := by
  cases h with
  | @intro n f => exact ⟨⟨fun x=>f.toFun (e.toFun x),fun i=>e.invFun (f.invFun i),
    fun x=>(congrArg e.invFun (f.left_inv (e.toFun x))).trans (e.left_inv x),
    fun i=>(congrArg f.toFun (e.right_inv (f.invFun i))).trans (f.right_inv i)⟩⟩
private def splitTagged (s:A⊕B→Prop) :
    {x:A⊕B//s x} ≃ ({a:A//s (.inl a)} ⊕ {b:B//s (.inr b)}) where
  toFun x := match x with
    | ⟨.inl a,h⟩ => .inl ⟨a,h⟩
    | ⟨.inr b,h⟩ => .inr ⟨b,h⟩
  invFun x := match x with
    | .inl ⟨a,h⟩ => ⟨.inl a,h⟩
    | .inr ⟨b,h⟩ => ⟨.inr b,h⟩
  left_inv := by intro ⟨x,h⟩;cases x <;> rfl
  right_inv := by
    intro x
    cases x with
    | inl a=>cases a;rfl
    | inr b=>cases b;rfl
theorem finiteTagged {s:A⊕B→Prop} :
    Finite {a:A//s (.inl a)} ∧ Finite {b:B//s (.inr b)} ↔ Finite {x:A⊕B//s x} := by
  constructor
  · intro ⟨hl,hr⟩
    exact transferFinite (@finiteSum _ _ hl hr) (splitTagged s)
  · intro h
    have hs:=transferFinite h (splitTagged s).symm
    exact ⟨@finiteSumLeft _ _ hs,@finiteSumRight _ _ hs⟩
#print axioms finiteTagged
end Peanlib.CloudFiniteTaggedPreimage
