import ClosureMachine
import NativeEval
open Lean4Lean CompactDependent OpenSlots RawEnv EnvProjection ClosureMachine NativeEval
namespace ScopedValue

inductive Node where
  | sort (l:VLevel)
  | const (n:Name) (ls:List VLevel)
  | small (lo hi:Nat)
  | large (n:Nat)
  | fvar
  | app (head total:Nat) (prev:Option Nat) (own:List Nat)
  | closure (n:ClosureNode)

structure View where
  ctx : Nat
  raw : Nat
  expr : RExpr
  spine : Option (Nat×Nat)

structure Row where
  ctx : Nat
  raw : Nat
  node : Node

structure Tables where
  terms : Nat→Option RExpr
  subs : Nat→Option (List VLevel)
  envs : Nat→Option RawSlots
  contexts : Nat→Option (List Nat)

/-- Exact contextual raw value lookup, never raw ID alone. -/
def lookup : List View→Nat→Nat→Option View
  | [],_,_=>none
  | v::vs,c,r=>if v.ctx=c ∧ v.raw=r then some v else lookup vs c r

theorem lookup_exact (p:List View) (c r:Nat) (v:View) (h:lookup p c r=some v) :
    v∈p ∧ v.ctx=c ∧ v.raw=r := by
  induction p with
  | nil=>simp [lookup] at h
  | cons x xs ih=>
    by_cases he:x.ctx=c ∧ x.raw=r
    · simp [lookup,he] at h
      subst v
      exact ⟨by simp,he⟩
    · have h':lookup xs c r=some v := by simpa [lookup,he] using h
      obtain ⟨hm,hc,hr⟩:=ih h'
      exact ⟨by simp [hm],hc,hr⟩

def readVal (p:List View) (ctx id:Nat) : Option RExpr :=
  (lookup p ctx id).map View.expr

def operands (p:List View) (ctx:Nat) (xs:List Nat) : Option (List RExpr) :=
  xs.mapM fun i=>readVal p ctx i

/-- Actual raw scoped value rows independently reconstruct semantic expressions.
Ordinary Lam/Pi readback evaluates compact simultaneous substitution in
the captured environment; typed/replacement/let/projected/opaque nodes
are intentionally unavailable to this constructor model. -/
def deriveExpr (t:Tables) (p:List View) (ctx raw:Nat) : Node→Option (RExpr×Option (Nat×Nat))
  | .sort l=>some (.sort l,none)
  | .const n ls=>some (.const n ls,none)
  | .small lo hi=>if lo<2^32 ∧ hi<2^32 then some (.nat (unpackSmall (lo,hi)),none) else none
  | .large n=>if n≥2^64 then some (.nat n,none) else none
  | .fvar=>do
    let opened←t.contexts ctx
    if decide opened.Nodup then
      let v←fvarRead opened raw
      return (v,none)
    else none
  | .app head total prev own=>do
    if 0<total ∧ own.length=(total-1)%32+1 then
      let h←lookup p ctx head
      let xs←operands p ctx own
      match prev with
      | none=>if total≤32 then some (applyArgs h.expr xs,some (head,total)) else none
      | some j=>
        if total>32 then
          let q←lookup p ctx j
          match q.spine with
          | some (h',k)=>
            if head=h' ∧ k+own.length=total ∧ k%32=0 then
              some (applyArgs q.expr xs,some (head,total))
            else none
          | none=>none
        else none
    else none
  | .closure n=>do
    let term←t.terms n.expr
    let ls←t.subs n.sub
    let raw←t.envs n.env
    let v←substSlots (instL ls term) (project (readVal p ctx) raw)
    if shapeOK (readVal p ctx) n term v then some (v,none) else none

def append (t:Tables) (p:List View) (r:Row) : Option (List View) := do
  if (lookup p r.ctx r.raw).isSome then none else
    let (e,s)←deriveExpr t p r.ctx r.raw r.node
    return ⟨r.ctx,r.raw,e,s⟩::p

def decode (t:Tables) : List Row→List View→Option (List View)
  | [],p=>some p
  | r::rs,p=>do decode t rs (←append t p r)

theorem append_exact (t:Tables) (p q:List View) (r:Row) (h:append t p r=some q) :
    lookup p r.ctx r.raw=none ∧ ∃ e s,deriveExpr t p r.ctx r.raw r.node=some (e,s) ∧ q=⟨r.ctx,r.raw,e,s⟩::p := by
  unfold append at h
  cases hl:lookup p r.ctx r.raw with
  | some v=>simp [hl] at h
  | none=>
    simp only [hl] at h
    cases hd:deriveExpr t p r.ctx r.raw r.node with
    | none=>simp [hd] at h
    | some z=>
      rcases z with ⟨e,s⟩
      simp [hd] at h
      exact ⟨rfl,e,s,rfl,h.symm⟩

theorem closure_view_semantic (t:Tables) (p:List View) (ctx raw:Nat) (n:ClosureNode)
    (v:RExpr) (s:Option (Nat×Nat)) (h:deriveExpr t p ctx raw (.closure n)=some (v,s)) :
    ∃ term ls slots,t.terms n.expr=some term ∧ t.subs n.sub=some ls ∧
      t.envs n.env=some slots ∧ shapeOK (readVal p ctx) n term v=true ∧ s=none ∧
      erase v=((erase term).instL ls).subst (total (project (readVal p ctx) slots)) := by
  simp only [deriveExpr] at h
  cases ht:t.terms n.expr with
  | none=>simp [ht] at h
  | some term=>
    cases hs:t.subs n.sub with
    | none=>simp [ht,hs] at h
    | some ls=>
      cases he:t.envs n.env with
      | none=>simp [ht,hs,he] at h
      | some slots=>
        cases hv:substSlots (instL ls term) (project (readVal p ctx) slots) with
        | none=>simp [ht,hs,he,hv] at h
        | some value=>
          by_cases hshape:shapeOK (readVal p ctx) n term value=true
          · simp [ht,hs,he,hv,hshape] at h
            obtain ⟨h1,h2⟩:=h
            subst v; subst s
            refine ⟨term,ls,slots,rfl,rfl,rfl,hshape,rfl,?_⟩
            rw [←erase_instL]
            exact substSlots_sound _ _ _ _ (total_consistent _) hv
          · simp [ht,hs,he,hv,hshape] at h

#print axioms lookup_exact
#print axioms append_exact
#print axioms closure_view_semantic
end ScopedValue