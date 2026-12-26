import EnvProjection
open Lean4Lean CompactDependent OpenSlots ClosureTrim RawEnv EnvProjection
namespace ClosureMachine

inductive Kind where | lam | pi
deriving DecidableEq

structure ClosureNode where
  kind : Kind
  expr : Nat
  env : Nat
  sub : Nat
  dom : Option Nat
deriving DecidableEq

structure Key where
  expr : Nat
  env : Nat
  sub : Nat
  ctx : Nat
deriving DecidableEq

/-- Actual raw observer: environment IDs read logical raw V slots; value views
are contextual, after mapping active runtime locals innermost-first. Closed
or unsupported values may have no readback. -/
structure Obs where
  terms : Nat→Option RExpr
  subs : Nat→Option (List VLevel)
  envs : Nat→Option RawSlots
  values : Nat→Nat→Option RExpr
  closures : Nat→Option ClosureNode

def shapeOK (readVal:Nat→Option RExpr) (n:ClosureNode) (term out:RExpr) : Bool :=
  match n.kind,term,out,n.dom with
  | .lam,.lam ..,.lam ..,none=>true
  | .pi,.pi ..,.pi a _,some d => decide (readVal d=some a)
  | _,_,_,_=>false

theorem pi_domain_exact (readVal:Nat→Option RExpr) (n:ClosureNode) (a b A B:RExpr)
    (kind:n.kind=Kind.pi) (hd:n.dom=some d)
    (h:shapeOK readVal n (.pi A B) (.pi a b)=true) : readVal d=some a := by
  simp [shapeOK,kind,hd] at h
  exact h

structure Checked (o:Obs) where
  key : Key
  out : Nat
  node : ClosureNode
  term : RExpr
  levels : List VLevel
  orig : RawSlots
  kept : RawSlots
  view : RExpr
  nodeRead : o.closures out=some node
  termRead : o.terms key.expr=some term
  subRead : o.subs key.sub=some levels
  envRead : o.envs key.env=some orig
  keptRead : o.envs node.env=some kept
  payload : node.expr=key.expr ∧ node.sub=key.sub
  exactTrim : rawAgree orig kept term=true
  requiredView : required (o.values key.ctx) orig term=true
  shape : shapeOK (o.values key.ctx) node term view=true
  semantic : erase view=((erase term).instL levels).subst (total (project (o.values key.ctx) orig))

/-- Actual ordinary Lam/Pi eval_miss closure return. Check copied ExprId and
Sub ID, exact kept environment raw reads, and Pi's cached domain. Source
open/binds flags alone give no semantic authority. -/
def checkClosure (o:Obs) (k:Key) (out:Nat) : Option (Checked o) := do
  match hn:o.closures out,ht:o.terms k.expr,hs:o.subs k.sub,he:o.envs k.env with
  | some node,some term,some ls,some orig =>
    match hk:o.envs node.env with
    | none=>none
    | some kept =>
      if hp:node.expr=k.expr ∧ node.sub=k.sub then
        if htrim:rawAgree orig kept term=true ∧ required (o.values k.ctx) orig term=true then
          match hv:substSlots (instL ls term) (project (o.values k.ctx) kept) with
          | none=>none
          | some v =>
            if hshape:shapeOK (o.values k.ctx) node term v=true then
              return ⟨k,out,node,term,ls,orig,kept,v,hn,ht,hs,he,hk,hp,htrim.1,htrim.2,hshape,by
                have h:=substSlots_sound (instL ls term) (project (o.values k.ctx) kept)
                  (total (project (o.values k.ctx) kept)) v (total_consistent _) hv
                rw [h,erase_instL]
                exact trim_universe_semantic _ _ _ _ (project_agree _ _ _ _ htrim.1 htrim.2)⟩
            else none
        else none
      else none
  | _,_,_,_=>none

/-- The source BVar read returns exactly one environment slot, and rejects
the unread sentinel regardless of native flags or memo state. -/
structure CheckedBVar (o:Obs) where
  key : Key
  out : Nat
  index : Nat
  raw : RawSlots
  view : RExpr
  termRead : o.terms key.expr=some (.bvar index)
  envRead : o.envs key.env=some raw
  exactRead : readRaw raw index=some out
  valueRead : o.values key.ctx out=some view
  semantic : erase view=(VExpr.bvar index).subst (total (project (o.values key.ctx) raw))

def checkBVar (o:Obs) (k:Key) (out:Nat) : Option (CheckedBVar o) := do
  match ht:o.terms k.expr,he:o.envs k.env,hv:o.values k.ctx out with
  | some (.bvar i),some raw,some v =>
    if hr:readRaw raw i=some out then
      return ⟨k,out,i,raw,v,ht,he,hr,hv,read_semantic _ _ _ (project_read_required _ _ _ _ _ hr hv)⟩
    else none
  | _,_,_=>none

def bodyOf (n:ClosureNode) : RExpr→Option RExpr
  | .lam _ b=>if n.kind=Kind.lam then some b else none
  | .pi _ b=>if n.kind=Kind.pi then some b else none
  | _=>none

structure InstKey where
  clo : Nat
  arg : Nat
  pushed : Nat
  out : Nat
  ctx : Nat
deriving DecidableEq

structure CheckedInst (o:Obs) where
  key : InstKey
  node : ClosureNode
  term : RExpr
  body : RExpr
  ls : List VLevel
  raw : RawSlots
  pushed : RawSlots
  arg : RExpr
  view : RExpr
  nodeRead : o.closures key.clo=some node
  termRead : o.terms node.expr=some term
  bodyRead : bodyOf node term=some body
  subRead : o.subs node.sub=some ls
  envRead : o.envs node.env=some raw
  pushedRead : o.envs key.pushed=some pushed
  exactPush : pushed=some key.arg::raw
  argRead : o.values key.ctx key.arg=some arg
  valueRead : o.values key.ctx key.out=some view
  semantic : erase view=(((erase body).instL ls).subst (total (project (o.values key.ctx) raw)).lift).inst (erase arg)

/-- Ordinary Lam/Pi inst_miss allocation and dependent body evaluation.
Raw logical push equality is exact; PiTyped/Expansion/replacement is not
admitted by this mode. Cache hits require a separate exact-key witness. -/
def checkInst (o:Obs) (k:InstKey) : Option (CheckedInst o) := do
  match hn:o.closures k.clo,hx:o.values k.ctx k.arg,hv:o.values k.ctx k.out,hp:o.envs k.pushed with
  | some n,some x,some v,some pushed=>
    match ht:o.terms n.expr,hs:o.subs n.sub,he:o.envs n.env with
    | some t,some ls,some raw=>
      match hb:bodyOf n t with
      | some body=>
        if hpush:pushed=some k.arg::raw then
          if heval:substSlots (instL ls body) (project (o.values k.ctx) pushed)=some v then
            return ⟨k,n,t,body,ls,raw,pushed,x,v,hn,ht,hb,hs,he,hp,hpush,hx,hv,by
              rw [hpush,project_push _ _ _ _ hx] at heval
              exact body_instantiation body ls (project (o.values k.ctx) raw) x v heval⟩
          else none
        else none
      | none=>none
    | _,_,_=>none
  | _,_,_,_=>none

theorem closure_typed (o:Obs) (w:Checked o) (env:VEnv) (U:Nat) (G:List VExpr)
    (ht:env.HasType U G (erase w.view) T) :
    env.HasType U G (((erase w.term).instL w.levels).subst (total (project (o.values w.key.ctx) w.orig))) T := by
  rw [←w.semantic]
  exact ht

theorem inst_typed (o:Obs) (w:CheckedInst o) (env:VEnv) (U:Nat) (G:List VExpr)
    (ht:env.HasType U G (erase w.view) T) :
    env.HasType U G ((((erase w.body).instL w.ls).subst (total (project (o.values w.key.ctx) w.raw)).lift).inst (erase w.arg)) T := by
  rw [←w.semantic]
  exact ht

#print axioms pi_domain_exact
#print axioms checkClosure
#print axioms checkBVar
#print axioms checkInst
#print axioms closure_typed
#print axioms inst_typed
end ClosureMachine