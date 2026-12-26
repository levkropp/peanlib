import ClosureLink
open Lean4Lean CompactDependent ClosureMachine ClosureLink
namespace ClosureTrace

def boundClosure (o:Obs) (k:Key) (v:Nat) : Option {w:Checked o // w.key=k ∧ w.out=v} := do
  let w←checkClosure o k v
  if h:w.key=k ∧ w.out=v then some ⟨w,h⟩ else none

def boundBVar (o:Obs) (k:Key) (v:Nat) : Option {w:CheckedBVar o // w.key=k ∧ w.out=v} := do
  let w←checkBVar o k v
  if h:w.key=k ∧ w.out=v then some ⟨w,h⟩ else none

def boundInst (o:Obs) (k:InstKey) : Option {w:CheckedInst o // w.key=k} := do
  let w←checkInst o k
  if h:w.key=k then some ⟨w,h⟩ else none

structure Link (o:Obs) (c:Checked o) (i:CheckedInst o) where
  body : RExpr
  closureID : i.key.clo=c.out
  contextID : i.key.ctx=c.key.ctx
  bodyRead : bodyOf c.node c.view=some body
  semantic : erase i.view=(erase body).inst (erase i.arg)

/-- Never pair a merely equal-looking or hash-equal closure with an unrelated
body evaluation. Exact raw closure ID, same scope, actual readback body. -/
def link (o:Obs) (c:Checked o) (i:CheckedInst o) : Option (Link o c i) := do
  match hb:bodyOf c.node c.view with
  | none=>none
  | some b=>
    if h:i.key.clo=c.out ∧ i.key.ctx=c.key.ctx then
      return ⟨b,h.1,h.2,hb,instantiated_checked_closure o c i h.1 h.2 b hb⟩
    else none

/-- A conservative actual ordinary inst_cache hit may reuse a previously
proved result only if exact closure, argument, result and scope agree.
The scope requirement is stronger than the source cache key; no across-
context reuse theorem is assumed. -/
structure HitKey where
  clo : Nat
  arg : Nat
  out : Nat
  ctx : Nat
deriving DecidableEq

def missKey (w:CheckedInst o) : HitKey := ⟨w.key.clo,w.key.arg,w.key.out,w.key.ctx⟩

def cacheHit (o:Obs) (key:HitKey) (w:CheckedInst o) : Option {w':CheckedInst o // missKey w'=key} :=
  if h:missKey w=key then some ⟨w,h⟩ else none

theorem cacheHit_semantic (o:Obs) (key:HitKey) (w:CheckedInst o)
    (w':{w':CheckedInst o // missKey w'=key})
    (h:cacheHit o key w=some w') :
    erase w'.val.view=(((erase w'.val.body).instL w'.val.ls).subst (OpenSlots.total
      (EnvProjection.project (o.values key.ctx) w'.val.raw)).lift).inst (erase w'.val.arg) := by
  have hctx:w'.val.key.ctx=key.ctx := congrArg HitKey.ctx w'.property
  rw [←hctx]
  exact w'.val.semantic

#print axioms boundClosure
#print axioms boundBVar
#print axioms boundInst
#print axioms link
#print axioms cacheHit_semantic
end ClosureTrace