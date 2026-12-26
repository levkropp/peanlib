import EvalRun
import ClosureTrace
import LevelBridge
open Lean4Lean CompactDependent RestrictedDependent
namespace NativeTyping
structure Context where
  locals : List Nat
  gamma : List VExpr
deriving DecidableEq
def Context.good (g:Context) : Bool := decide (g.locals.Nodup ∧ g.locals.length=g.gamma.length)
def extend (g:Context) (x:Nat) (A:VExpr) : Context := ⟨x::g.locals,A::g.gamma⟩
inductive Tag where | sort | const | nat | fvar | app | lam | pi | other
deriving DecidableEq
/-- E/C carrier is independently supplied, not a type from native untyped def_eq. -/
inductive Raw where
  | T (ctx v ty:Nat)
  | A (ctx arg actual domain:Nat)
  | E (ctx l r:Nat) (carrier:VExpr)
  | C (ctx l r:Nat) (carrier:VExpr)
  | AuxT (ctx v:Nat) (carrier:VExpr)
deriving DecidableEq
inductive Sem where
  | ty (g:Context) (e t:VExpr)
  | arg (g:Context) (e a d:VExpr)
  | eq (g:Context) (l r A:VExpr)
deriving DecidableEq
def Valid (env:VEnv) (U:Nat) : Sem→Prop
  | .ty g e t=>env.HasType U g.gamma e t
  | .arg g e a d=>env.HasType U g.gamma e a ∧ env.HasType U g.gamma e d
  | .eq g l r A=>env.IsDefEq U g.gamma l r A
structure Obs where
  env : VEnv
  U : Nat
  contexts : Nat→Option Context
  values : Nat→Nat→Option VExpr
  tags : Nat→Option Tag
  nats : Nat→Option Nat
  spines : Nat→Nat→Option (Nat×List Nat)
def readCtx (o:Obs) (i:Nat) : Option Context := do
  let g←o.contexts i
  if g.good then some g else none
def observe (o:Obs) : Raw→Option Sem
  | .T c v t=>do return .ty (←readCtx o c) (←o.values c v) (←o.values c t)
  | .A c a t d=>do return .arg (←readCtx o c) (←o.values c a) (←o.values c t) (←o.values c d)
  | .E c l r A | .C c l r A=>do return .eq (←readCtx o c) (←o.values c l) (←o.values c r) A
  | .AuxT c v A=>do return .ty (←readCtx o c) (←o.values c v) A
structure Checked (o:Obs) where
  raw : Raw
  sem : Sem
  exact : observe o raw=some sem
  proof : Valid o.env o.U sem
def emit (o:Obs) (raw:Raw) (s:Sem) (h:Valid o.env o.U s) : Option (Checked o) :=
  if hex:observe o raw=some s then some ⟨raw,s,hex,h⟩ else none
def take (o:Obs) (prior:Array (Checked o)) (i:Nat) (raw:Raw) (s:Sem) :
    Option (PLift (Valid o.env o.U s)) := do
  let p←prior[i]?
  if h:p.raw=raw ∧ p.sem=s then return ⟨h.2 ▸ p.proof⟩ else none
theorem take_exact (o:Obs) (prior:Array (Checked o)) (i:Nat) (raw:Raw) (s:Sem)
    (v:PLift (Valid o.env o.U s)) (h:take o prior i raw s=some v) :
    ∃ p,prior[i]?=some p ∧ p.raw=raw ∧ p.sem=s := by
  unfold take at h
  cases hp:prior[i]? with
  | none=>simp [hp] at h
  | some p=>
    by_cases hh:p.raw=raw ∧ p.sem=s
    · exact ⟨p,rfl,hh⟩
    · simp [hp,hh] at h

def tSort (o:Obs) (c v t:Nat) : Option (Checked o) := do
  if o.tags v=some .sort then
    match observe o (.T c v t) with
    | some (.ty g (.sort l) (.sort k))=>
      if h:l.WF o.U ∧ k=.succ l then
        emit o (.T c v t) (.ty g (.sort l) (.sort k)) (by rw [h.2]; exact .sortDF h.1 h.1 rfl)
      else none
    | _=>none
  else none
def tConst (o:Obs) (c v t:Nat) : Option (Checked o) := do
  if o.tags v=some .const then
    match observe o (.T c v t) with
    | some (.ty g (.const n ls) out)=>
      match hci:o.env.constants n with
      | none=>none
      | some ci=>
        if h:ls.length=ci.uvars ∧ levelsWF o.U ls=true ∧ out=ci.type.instL ls then
          emit o (.T c v t) (.ty g (.const n ls) out)
            (by rw [h.2.2]; exact constant_type_sound hci h.1 h.2.1)
        else none
    | _=>none
  else none

deriving instance DecidableEq for VConstant
def natReady (env:VEnv) : Prop :=
  env.constants `Nat=some ⟨0,.sort (.succ .zero)⟩ ∧
  env.constants `Nat.zero=some ⟨0,.const `Nat []⟩ ∧
  env.constants `Nat.succ=some ⟨0,.forallE (.const `Nat []) (.const `Nat [])⟩
instance (env:VEnv) : Decidable (natReady env) := by unfold natReady; infer_instance
theorem natTy (env:VEnv) (U:Nat) (g:Context) (n:Nat) (h:natReady env) :
    env.HasType U g.gamma (natSem n) (.const `Nat []) := by
  obtain ⟨_,hz,hs⟩:=h
  have h0:env.HasType U g.gamma (.const `Nat.zero []) (.const `Nat []) := .constDF hz (by simp) (by simp) rfl .nil
  have hS:env.HasType U g.gamma (.const `Nat.succ []) (.forallE (.const `Nat []) (.const `Nat [])) :=
    .constDF hs (by simp) (by simp) rfl .nil
  induction n with
  | zero=>exact h0
  | succ n ih=>exact .appDF hS ih
def tNat (o:Obs) (c v t:Nat) : Option (Checked o) := do
  if o.tags v=some .nat then
    let n←o.nats v
    let g←readCtx o c
    if h:natReady o.env then
      emit o (.T c v t) (.ty g (natSem n) (.const `Nat [])) (natTy o.env o.U g n h)
    else none
  else none
def tLocal (o:Obs) (c v t:Nat) : Option (Checked o) := do
  if o.tags v=some .fvar then
    match observe o (.T c v t) with
    | some (.ty g (.bvar i) out)=>
      if h:g.locals[i]?=some v ∧ lookupTy g.gamma i=some out then
        emit o (.T c v t) (.ty g (.bvar i) out) (.bvar (lookupTy_sound h.2))
      else none
    | _=>none
  else none

def tCache (o:Obs) (p:Array (Checked o)) (c v t i:Nat) : Option (Checked o) := do
  let s←observe o (.T c v t)
  let h←take o p i (.T c v t) s
  emit o (.T c v t) s h.down
def aIdent (o:Obs) (p:Array (Checked o)) (c a d tp:Nat) : Option (Checked o) := do
  match observe o (.A c a d d) with
  | some (.arg g e t dt)=>
    if h:t=dt then
      let x←take o p tp (.T c a d) (.ty g e t)
      emit o (.A c a d d) (.arg g e t dt) ⟨x.down,h ▸ x.down⟩
    else none
  | _=>none
def aConvert (o:Obs) (p:Array (Checked o)) (c a t d tp ep:Nat) (u:VLevel) : Option (Checked o) := do
  match observe o (.A c a t d) with
  | some (.arg g e actualTy dt)=>
    let x←take o p tp (.T c a t) (.ty g e actualTy)
    let y←take o p ep (.E c t d (.sort u)) (.eq g actualTy dt (.sort u))
    emit o (.A c a t d) (.arg g e actualTy dt) ⟨x.down,.defeqDF y.down x.down⟩
  | _=>none
/-- Independent semantic typing facts for native untyped equality premises.
AuxT is never a source frame. Exact raw value and context still bind to the
same observation; its carrier is independently inferred, not native output. -/
def auxType (o:Obs) (c v:Nat) (A:VExpr) : Option (Checked o) := do
  let g←readCtx o c
  let e←o.values c v
  if h:RestrictedDependent.infer o.env o.U g.gamma e=some A then
    emit o (.AuxT c v A) (.ty g e A) (RestrictedDependent.infer_sound h)
  else none

def auxExactType (o:Obs) (c v t:Nat) : Option (Checked o) := do
  let g←readCtx o c
  let e←o.values c v
  let A←o.values c t
  if h:RestrictedDependent.infer o.env o.U g.gamma e=some A then
    emit o (.T c v t) (.ty g e A) (RestrictedDependent.infer_sound h)
  else none

def takeTyped (o:Obs) (p:Array (Checked o)) (ix c v t:Nat) (g:Context) (e A:VExpr) :
    Option (PLift (o.env.HasType o.U g.gamma e A)) :=
  match take o p ix (.T c v t) (.ty g e A) with
  | some h=>some h
  | none=>take o p ix (.AuxT c v A) (.ty g e A)

#print axioms auxType
#print axioms auxExactType
def eIdentity (o:Obs) (p:Array (Checked o)) (c v t tp:Nat) (A:VExpr) : Option (Checked o) := do
  let g←readCtx o c
  let e←o.values c v
  let h←takeTyped o p tp c v t g e A
  emit o (.E c v v A) (.eq g e e A) h.down
def eCore (o:Obs) (p:Array (Checked o)) (c l r cp:Nat) (A:VExpr) : Option (Checked o) := do
  let g←readCtx o c
  let x←o.values c l
  let y←o.values c r
  let h←take o p cp (.C c l r A) (.eq g x y A)
  emit o (.E c l r A) (.eq g x y A) h.down
def eMemo (o:Obs) (p:Array (Checked o)) (c l r ix:Nat) (A:VExpr) (swap:Bool) : Option (Checked o) := do
  let g←readCtx o c
  let x←o.values c l
  let y←o.values c r
  if swap then
    let h←take o p ix (.E c r l A) (.eq g y x A)
    emit o (.E c l r A) (.eq g x y A) (.symm h.down)
  else
    let h←take o p ix (.E c l r A) (.eq g x y A)
    emit o (.E c l r A) (.eq g x y A) h.down

#print axioms take_exact
#print axioms tSort
#print axioms tConst
#print axioms natTy
#print axioms tNat
#print axioms tLocal
#print axioms tCache
#print axioms aIdent
#print axioms aConvert
#print axioms eIdentity
#print axioms eCore
#print axioms eMemo
end NativeTyping