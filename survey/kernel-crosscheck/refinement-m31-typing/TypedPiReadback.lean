import ScopedValue
open Lean4Lean CompactDependent
namespace TypedPiReadback

/-- Source Tag::PiTyped stores the native binder ExprID (metadata), actual
fresh local V (when used), body type V, and domain V. This narrow variant
requires a real binder ID; an unused NONE local is not yet admitted. -/
structure PiRow where
  expr : Nat
  binderId : Nat
  body : Nat
  domain : Nat
  inner : Nat

inductive Node where
  | ordinary (n:ScopedValue.Node)
  | piTyped (n:PiRow)

structure Row where
  ctx : Nat
  raw : Nat
  node : Node

def derive (t:ScopedValue.Tables) (p:List ScopedValue.View) (ctx raw:Nat) :
    Node→Option (RExpr×Option (Nat×Nat))
  | .ordinary n=>ScopedValue.deriveExpr t p ctx raw n
  | .piTyped n=>do
    let opened←t.contexts ctx
    let inner←t.contexts n.inner
    if n.binderId∉opened ∧ inner=opened++[n.binderId] then
      let A←ScopedValue.readVal p ctx n.domain
      let B←ScopedValue.readVal p n.inner n.body
      return (.pi A B,none)
    else none

def push (t:ScopedValue.Tables) (p:List ScopedValue.View) (r:Row) : Option (List ScopedValue.View) := do
  if (ScopedValue.lookup p r.ctx r.raw).isSome then none else
    let (e,s)←derive t p r.ctx r.raw r.node
    return ⟨r.ctx,r.raw,e,s⟩::p

def decode (t:ScopedValue.Tables) : List Row→List ScopedValue.View→Option (List ScopedValue.View)
  | [],p=>some p
  | r::rs,p=>do decode t rs (←push t p r)

theorem pi_exact (t:ScopedValue.Tables) (p:List ScopedValue.View) (ctx raw:Nat) (n:PiRow)
    (v:RExpr) (s:Option (Nat×Nat)) (h:derive t p ctx raw (.piTyped n)=some (v,s)) :
    ∃ opened A B,t.contexts ctx=some opened ∧ t.contexts n.inner=some (opened++[n.binderId]) ∧
      n.binderId∉opened ∧ ScopedValue.readVal p ctx n.domain=some A ∧
      ScopedValue.readVal p n.inner n.body=some B ∧ v=.pi A B ∧ s=none := by
  simp only [derive] at h
  cases hc:t.contexts ctx with
  | none=>simp [hc] at h
  | some opened=>
    cases hi:t.contexts n.inner with
    | none=>simp [hc,hi] at h
    | some inner=>
      by_cases he:n.binderId∉opened ∧ inner=opened++[n.binderId]
      · cases hd:ScopedValue.readVal p ctx n.domain with
        | none=>simp [hc,hi,he,hd] at h
        | some A=>
          cases hb:ScopedValue.readVal p n.inner n.body with
          | none=>simp [hc,hi,he,hd,hb] at h
          | some B=>
            simp [hc,hi,he,hd,hb] at h
            obtain ⟨h1,h2⟩:=h
            exact ⟨opened,A,B,rfl,by rw [he.2],he.1,rfl,rfl,h1.symm,h2.symm⟩
      · simp [hc,hi,he] at h

#print axioms pi_exact
end TypedPiReadback