namespace Peanlib.EncodeReflect
open Peanlib.SumBasicExact Peanlib.ScopeOptionResidual
universe u v

@[instance_reducible] def equivEncodeCF {α:Type u} {β:Type v} [Encodable α] (e:β≃α) : Encodable β where
  encode := fun b=>Encodable.encode (e.toFun b)
  decode := fun n=>(Encodable.decode (α:=α) n).bind fun a=>some (e.invFun a)
  encodek := by intro b; rw [Encodable.encodek]; exact congrArg some (e.left_inv b)
theorem equivDecodePA (c:Cert) {α:Type u} {β:Type v} [Encodable α] (e:β≃α) (n:Nat) :
    @Encodable.decode β (equivEncodeCF e) n=(Encodable.decode (α:=α) n).map e.invFun := by
  rcases oCases c (Encodable.decode (α:=α) n) with he|⟨a,he⟩
  · change (Encodable.decode (α:=α) n).bind _ = _
    rw [he];rfl
  · change (Encodable.decode (α:=α) n).bind _ = _
    rw [he];rfl

@[instance_reducible] def equivDenCF (c:Cert) {α:Type u} {β:Type v} [Denumerable α] (e:β≃α) : Denumerable β where
  toEncodable := equivEncodeCF e
  decode_inv := by
    intro n
    obtain ⟨a,h,g⟩:=Denumerable.decode_inv (α:=α) n
    refine ⟨e.invFun a,?_,?_⟩
    · rw [equivDecodePA c,h];rfl
    · change Encodable.encode (e.toFun (e.invFun a))=n
      exact (congrArg Encodable.encode (e.right_inv a)).trans g

theorem equivOfNatPA (c:Cert) {α:Type u} {β:Type v} [Denumerable α] (e:β≃α) (n:Nat) :
    @reflectOfNatCF c β (equivDenCF c e) n=e.invFun (reflectOfNatCF c (α:=α) n) := by
  apply @reflectOfNatEqPA c β (equivDenCF c e)
  change @Encodable.decode β (equivEncodeCF e) n=some (e.invFun (reflectOfNatCF c (α:=α) n))
  rw [equivDecodePA c,reflectDenDecodePA c];rfl
end Peanlib.EncodeReflect
