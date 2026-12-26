import TypedFrames
open Lean4Lean CompactDependent RestrictedDependent NativeTyping
namespace DependentFrames

structure Typed (o:Obs) (g:Context) where
  expr : VExpr
  ty : VExpr
  proof : o.env.HasType o.U g.gamma expr ty

structure CastStep where
  actual : Nat
  expected : Nat
  ref : Nat
  rank : VLevel
deriving DecidableEq

/-- Native ensure_pi/ensure_sort cannot be credited merely because they
returned a shape. Exact typed conversion of the current type must be present
when its readback is different from the returned shape. -/
def castType (o:Obs) (p:Array (Checked o)) (c:Nat) (g:Context) (f:Typed o g)
    (st:Option CastStep) : Option (Typed o g) := do
  match st with
  | none=>return f
  | some s=>
    let out←o.values c s.expected
    let h←take o p s.ref (.E c s.actual s.expected (.sort s.rank)) (.eq g f.ty out (.sort s.rank))
    return ⟨f.expr,out,.defeqDF h.down f.proof⟩

structure AppStep where
  arg : Nat
  actual : Nat
  domain : Nat
  ref : Nat
  ensurePi : Option CastStep
deriving DecidableEq

def applyOne (o:Obs) (p:Array (Checked o)) (c:Nat) (g:Context) (f:Typed o g)
    (s:AppStep) : Option (Typed o g) := do
  let ft←castType o p c g f s.ensurePi
  match hf:ft.ty with
  | .forallE A B =>
    let a←o.values c s.arg
    let atype←o.values c s.actual
    let h←take o p s.ref (.A c s.arg s.actual s.domain) (.arg g a atype A)
    return ⟨.app ft.expr a,B.inst a,.appDF (hf ▸ ft.proof) h.down.2⟩
  | _=>none

def appWalk (o:Obs) (p:Array (Checked o)) (c:Nat) (g:Context) :
    Typed o g→List AppStep→Option (Typed o g)
  | f,[]=>some f
  | f,s::ss=>do appWalk o p c g (←applyOne o p c g f s) ss

/-- Ordinary dependent application: source raw head/spine order exactly
matches prior argument checks. The codomain is substituted at each step,
including a chain where the source does not materialize intermediate Pi values. -/
def tApp (o:Obs) (p:Array (Checked o)) (c v t h ht hp:Nat) (ss:List AppStep) : Option (Checked o) := do
  if o.tags v=some .app ∧ o.spines c v=some (h,ss.map AppStep.arg) ∧ ss≠[] then
    let g←readCtx o c
    let f←o.values c h
    let F←o.values c ht
    let pf←take o p hp (.T c h ht) (.ty g f F)
    let result←appWalk o p c g ⟨f,F,pf.down⟩ ss
    emit o (.T c v t) (.ty g result.expr result.ty) result.proof
  else none

structure BinderStep where
  child : Nat
  binderId : Nat
  domain : Nat
  domainTy : Nat
  domainRef : Nat
  ensureSort : Option CastStep
deriving DecidableEq
structure BodyRef where
  val : Nat
  ty : Nat
  ref : Nat
  ensureSort : Option CastStep
deriving DecidableEq

/-- Source open-local branch. Unread-binder optimization, unknown local scope,
and missing exact context extension all fail closed here. -/
def openScope (o:Obs) (g:Context) (A:VExpr) (s:BinderStep) : Bool :=
  decide (s.binderId∉g.locals ∧ o.tags s.binderId=some .fvar ∧
    readCtx o s.child=some (extend g s.binderId A) ∧ o.values s.child s.binderId=some (.bvar 0))

def readTyped (o:Obs) (p:Array (Checked o)) (c:Nat) (g:Context) (expr:VExpr)
    (v t ix:Nat) : Option (Typed o g) := do
  let ty←o.values c t
  let h←take o p ix (.T c v t) (.ty g expr ty)
  return ⟨expr,ty,h.down⟩

structure SortChecked (o:Obs) (g:Context) (e:VExpr) where
  level : VLevel
  proof : o.env.HasType o.U g.gamma e (.sort level)

def ensureSort (o:Obs) (p:Array (Checked o)) (c:Nat) (g:Context) (e:VExpr)
    (v t ix:Nat) (cast:Option CastStep) : Option (SortChecked o g e) := do
  let ty←o.values c t
  let h←take o p ix (.T c v t) (.ty g e ty)
  match cast with
  | none=>match ht:ty with
    | .sort l=>return ⟨l,ht ▸ h.down⟩
    | _=>none
  | some s=>
    let dest←o.values c s.expected
    let eq←take o p s.ref (.E c s.actual s.expected (.sort s.rank)) (.eq g ty dest (.sort s.rank))
    match hd:dest with
    | .sort l=>return ⟨l,hd ▸ VEnv.IsDefEq.defeqDF eq.down h.down⟩
    | _=>none

/-- Native lambda_type_in walks the entire chain with locals open, then
bind_pi closes them innermost first. This proves the chain directly without
inventing intermediate native T frames. Exact readback in the child context
must equal the source binder body in de Bruijn syntax. -/
def lamWalk (o:Obs) (p:Array (Checked o)) (leaf:BodyRef) :
    (c:Nat)→(g:Context)→(e:VExpr)→List BinderStep→Option (Typed o g)
  | c,g,e,[]=>readTyped o p c g e leaf.val leaf.ty leaf.ref
  | c,g,e,s::ss=>do
    match e with
    | .lam A b =>
      let d←ensureSort o p c g A s.domain s.domainTy s.domainRef s.ensureSort
      if openScope o g A s then
        let child←lamWalk o p leaf s.child (extend g s.binderId A) b ss
        return ⟨.lam A child.expr,.forallE A child.ty,.lamDF d.proof child.proof⟩
      else none
    | _=>none

/-- Precise source pi_type_in ordinary binder chain. Universe result is the
reverse imax fold of checked domain sorts and checked final body sort. -/
def piWalk (o:Obs) (p:Array (Checked o)) (leaf:BodyRef) :
    (c:Nat)→(g:Context)→(e:VExpr)→List BinderStep→Option (SortChecked o g e)
  | c,g,e,[]=>ensureSort o p c g e leaf.val leaf.ty leaf.ref leaf.ensureSort
  | c,g,e,s::ss=>do
    match he:e with
    | .forallE A b=>
      let d←ensureSort o p c g A s.domain s.domainTy s.domainRef s.ensureSort
      if openScope o g A s then
        let child←piWalk o p leaf s.child (extend g s.binderId A) b ss
        return ⟨.imax d.level child.level,by rw [he]; exact .forallEDF d.proof child.proof⟩
      else none
    | _=>none

def tLam (o:Obs) (p:Array (Checked o)) (c v t:Nat) (ss:List BinderStep) (leaf:BodyRef)
    (resultCast:Option CastStep) : Option (Checked o) := do
  if o.tags v=some .lam ∧ ss≠[] then
    let g←readCtx o c
    let e←o.values c v
    let result←lamWalk o p leaf c g e ss
    let final←castType o p c g result resultCast
    emit o (.T c v t) (.ty g final.expr final.ty) final.proof
  else none

def levelEq (a b:VLevel) : Bool := KernelLevels.levelEquiv (lower a) (lower b)
theorem levelEq_sound {a b:VLevel} (h:levelEq a b=true) : a ≈ b := by
  apply VLevel.equiv_def.mpr
  intro ns
  rw [←eval_lower a ns,←eval_lower b ns]
  exact KernelLevels.levelEquiv_right (vals ns) h

/-- Actual pi_type folds mk_imax_simp: the native resulting sort can be
structurally normalized but must independently pass semantic level equality. -/
def tPi (o:Obs) (p:Array (Checked o)) (c v t:Nat) (ss:List BinderStep) (leaf:BodyRef) : Option (Checked o) := do
  if o.tags v=some .pi ∧ ss≠[] then
    let g←readCtx o c
    let e←o.values c v
    let result←piWalk o p leaf c g e ss
    match o.values c t with
    | some (.sort k)=>
      if h:result.level.WF o.U ∧ k.WF o.U ∧ levelEq result.level k=true then
        emit o (.T c v t) (.ty g e (.sort k))
          (.defeqDF (.sortDF h.1 h.2.1 (levelEq_sound h.2.2)) result.proof)
      else none
    | _=>none
  else none

#print axioms castType
#print axioms applyOne
#print axioms appWalk
#print axioms tApp
#print axioms ensureSort
#print axioms lamWalk
#print axioms piWalk
#print axioms tLam
#print axioms levelEq_sound
#print axioms tPi
end DependentFrames