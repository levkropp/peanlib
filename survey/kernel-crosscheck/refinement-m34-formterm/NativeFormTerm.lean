import FormTermData
open Lean Lean4Lean CompactDependent TypedConversion TypedIota
namespace FormTermAuthority
def decls := NatIotaAuthority.decls ++ FormTermData.decls
def checked : SleanCheckedSig.CheckedSig := (SleanCheckedSig.build decls SleanCheckedSig.initial).getD SleanCheckedSig.initial
theorem built : (SleanCheckedSig.build decls SleanCheckedSig.initial).isSome=true := by decide +kernel
def C : CheckEnv := ⟨checked.sig,fun _=>none⟩
def rules := FormTermData.entries.map FormTermData.Entry.rule
def env := withRules C rules
#print axioms built
end FormTermAuthority

namespace NativeFormTerm
open NativeNatIota

/-- Only saturated nonindexed Peanis.Term/Form constructors, after exact
contextual readback and already identical major premise. No unproved WHNF,
K, string/literal-major conversion, eta or parameter behavior. -/
def checkMajor (o:Obs) (e:Event) : Option (List Nat) := do
  let raw ← o.values e.ctx e.rawMajor
  let m ← o.values e.ctx e.major
  if raw=m ∧ e.kind=.ctor then
    match o.spines e.major with
    | none=>if e.nfields=0 ∧ m=.const e.ctorName [] then some [] else none
    | some (hd,fs)=>do
      let h ← o.values e.ctx hd
      let fields ← fs.mapM (o.values e.ctx)
      if fs.length=e.nfields ∧ h=.const e.ctorName [] ∧ m=SleanIota.apps h fields then some fs else none
  else none

structure Checked (o:Obs) (e:Event) (A:RExpr) where
  g : List RExpr
  input : RExpr
  output : RExpr
  contextRead : o.contexts e.ctx=some g
  inputRead : o.values e.ctx e.before=some input
  outputRead : o.values e.ctx e.out=some output
  proof : EqR FormTermAuthority.C FormTermAuthority.rules 0 g input output A

/-- General ordinary Term/Form recursor check using exact authorized stock
metadata, source original RHS ID, evaluated RHS, constructor field vector,
recursor input, universe argument, and assembled raw application result.
Proof-producing typed iota never relies on the native verdict. -/
def check (o:Obs) (e:Event) (A:RExpr) : Option (Checked o e A) := do
  match hq:FormTermData.entries.find? (fun q=>q.recName==e.recName && q.ordinal==e.ordinal) with
  | none=>none
  | some q=>
    have hm:q ∈ FormTermData.entries := List.mem_of_find?_eq_some hq
    have hr:q.rule ∈ FormTermAuthority.rules := List.mem_map_of_mem hm
    let first:=1+q.minors
    if e.recName=q.recName ∧ e.ctorName=q.ctor ∧ e.params=0 ∧ e.motives=1 ∧ e.minors=q.minors ∧
      e.indices=0 ∧ e.k=false ∧ e.eta=false ∧ e.string=false ∧ e.levels.length=1 ∧ e.args.length>first ∧
      e.nfields=q.fields ∧ o.ruleRawId e.recName e.ordinal=some e.rhsExpr ∧ e.args[first]?=some e.rawMajor then
      let rawRhs ← o.terms e.rhsExpr
      let rVal ← o.values e.ctx e.rhsVal
      let (head,as) ← o.spines e.before
      let hd ← o.values e.ctx head
      let args ← e.args.mapM (o.values e.ctx)
      let fields ← checkMajor o e
      let all ← e.assembled.mapM (o.values e.ctx)
      if rawRhs=q.rule.rhs ∧ rVal=instL e.levels q.rule.rhs ∧
         as=e.args ∧ hd=.const e.recName e.levels ∧
         e.assembled=e.args.take first ++ fields ++ e.args.drop (first+1) then
        match hg:o.contexts e.ctx,hi:o.values e.ctx e.before,ho:o.values e.ctx e.out with
        | some g,some input,some output =>
          if input=SleanIota.apps hd args ∧ output=SleanIota.apps rVal all then
            let p ← SleanIota.actualIota FormTermAuthority.C FormTermAuthority.rules 0 g q.rule hr e.levels all input output A
            return ⟨g,input,output,hg,hi,ho,p.down⟩
          else none
        | _,_,_=>none
      else none
    else none

theorem sound {o:Obs} {e:Event} {A:RExpr} {x:Checked o e A}
    (_h:check o e A=some x) : EqR FormTermAuthority.C FormTermAuthority.rules 0 x.g x.input x.output A := x.proof

structure Terminal (o:Obs) (e:Event) (A:RExpr) (target:Nat) where
  g : List RExpr
  input : RExpr
  result : RExpr
  contextRead : o.contexts e.ctx=some g
  inputRead : o.values e.ctx e.before=some input
  resultRead : o.values e.ctx target=some result
  proof : EqR FormTermAuthority.C FormTermAuthority.rules 0 g input result A

def post (o:Obs) (e:Event) (A:RExpr) (target fuel:Nat) :
    Option (Terminal o e A target) := do
  let q ← check o e A
  match hr:o.values e.ctx target with
  | none=>none
  | some result =>
    let h ← SleanIota.seek FormTermAuthority.C FormTermAuthority.rules 0 q.g result A fuel q.output (.trans (.symm q.proof) q.proof)
    return ⟨q.g,q.input,result,q.contextRead,q.inputRead,hr,.trans q.proof h.down⟩

def toFrame (o:Obs) (t:NativeTyping.Obs) (hEnv:t.env=FormTermAuthority.env) (hU:t.U=0)
    (e:Event) (A:RExpr) (target:Nat) (q:Terminal o e A target) :
    Option (NativeTyping.Checked t) := do
  let g ← NativeTyping.readCtx t e.ctx
  if h:g.gamma=q.g.map erase then
    have pr : t.env.IsDefEq t.U g.gamma (erase q.input) (erase q.result) (erase A) :=
      hEnv.symm ▸ hU.symm ▸ h.symm ▸ q.proof
    NativeTyping.emit t (.C e.ctx e.before target (erase A))
      (.eq g (erase q.input) (erase q.result) (erase A)) pr
  else none

#print axioms checkMajor
#print axioms check
#print axioms sound
#print axioms post
#print axioms toFrame
end NativeFormTerm

namespace FormTermTree
open Lean4Lean CompactDependent RestrictedDependent NativeTyping NativeNatIota

inductive Mode where | E | C deriving DecidableEq
structure NativeFrame where
  id : Nat
  parent : Nat
  ctx : Nat
  mode : Mode
  left : Nat
  right : Nat
  children : List Nat

inductive Recipe where
  | ident
  | core (ref:Nat)
  | memo (ref:Nat)
  | finish (event fuel:Nat)
  | app (event fuel reduced:Nat) (headRef:Nat) (argRefs:List Nat)

def Recipe.childRefs : Recipe → List Nat
 | .core i=>[i]
 | .app _ _ _ h as=>h::as
 | _=>[]
def Recipe.refs : Recipe → List Nat
 | .memo i=>[i]
 | r=>r.childRefs

structure Plan where
  f : NativeFrame
  recipe : Recipe

def rawFrameMatches (f:NativeFrame) : Raw → Bool
 | .E c l r _=>decide (f.mode=.E ∧ f.ctx=c ∧ f.left=l ∧ f.right=r)
 | .C c l r _=>decide (f.mode=.C ∧ f.ctx=c ∧ f.left=l ∧ f.right=r)
 | _=>false

structure Verified (t:NativeTyping.Obs) where
  f : NativeFrame
  w : Checked t
  exact : rawFrameMatches f w.raw=true

def readChildren (p:List (Verified t)) (parent:Nat) (refs:List Nat) : Option (List Nat) :=
  refs.mapM fun i=>do
    let q←p[i]?
    if q.f.parent=parent then some q.f.id else none

def makeSteps (p:Array (Checked t)) (c:Nat) (ls rs refs:List Nat) : Option (List ConversionFrames.EqStep) :=
  match ls,rs,refs with
  | [],[],[]=>some []
  | l::ls,r::rs,i::refs=>do
    let q←p[i]?
    match q.raw with
    | .E c' l' r' _ =>
      if c=c' ∧ l=l' ∧ r=r' then return ⟨l,r,i,none⟩::(←makeSteps p c ls rs refs) else none
    | _=>none
  | _,_,_=>none

/-- Restricted successful conversion subtree replay. Source child IDs and
order are independently checked, memo only references an exact prior E
proof, and all recursor output and subsequent congruence are typed. -/
def derive (o:NativeNatIota.Obs) (t:NativeTyping.Obs)
    (he:t.env=FormTermAuthority.env) (hu:t.U=0) (events:List Event)
    (prior:Array (Checked t)) (p:Plan) : Option (Checked t) := do
  let f:=p.f
  let c:=f.ctx
  let l:=f.left
  let r:=f.right
  match p.recipe with
  | .ident =>
    if l=r then
      let g←readCtx t c
      let v←t.values c l
      let A←infer t.env t.U g.gamma v
      TypedLazy.eExact t c l A
    else none
  | .core i =>
    let q←prior[i]?
    match q.raw with
    | .C _ _ _ A=>TypedLazy.fromCore t prior c l r i A
    | _=>none
  | .memo i=>prior[i]?
  | .finish j fuel =>
    let e←events[j]?
    if e.ctx=c ∧ e.before=l then
      let q←NativeFormTerm.post o e NatIotaAuthority.nty r fuel
      NativeFormTerm.toFrame o t he hu e NatIotaAuthority.nty r q
    else none
  | .app j fuel reduced headRef argRefs =>
    let e←events[j]?
    if e.ctx=c ∧ e.before=l then
      let q←NativeFormTerm.post o e NatIotaAuthority.nty reduced fuel
      let step←NativeFormTerm.toFrame o t he hu e NatIotaAuthority.nty reduced q
      let (hl,ls)←t.spines c reduced
      let (hr,rs)←t.spines c r
      let head←prior[headRef]?
      match head.raw with
      | .E _ _ _ F =>
        let args←makeSteps prior c ls rs argRefs
        let N:=erase NatIotaAuthority.nty
        let app←ConversionFrames.cApp t prior c reduced r hl hr headRef F N args none
        NativeNatIota.completeLeft t #[step,app] c l r reduced 0 1 N
      | _=>none
    else none

def step (o:NativeNatIota.Obs) (t:NativeTyping.Obs)
    (he:t.env=FormTermAuthority.env) (hu:t.U=0) (events:List Event)
    (prior:List (Verified t)) (p:Plan) : Option (Verified t) := do
  if p.recipe.refs.all (fun i=>decide (i<prior.length)) &&
    !(prior.any fun q=>q.f.id==p.f.id) then
    if readChildren prior p.f.id p.recipe.childRefs=some p.f.children then
      let w←derive o t he hu events (prior.map Verified.w).toArray p
      if h:rawFrameMatches p.f w.raw=true then return ⟨p.f,w,h⟩ else none
    else none
  else none

def replay (o:NativeNatIota.Obs) (t:NativeTyping.Obs)
    (he:t.env=FormTermAuthority.env) (hu:t.U=0) (events:List Event)
    (prior:List (Verified t)) : List Plan → Option (List (Verified t))
  | []=>some prior
  | p::ps=>do replay o t he hu events (prior++[←step o t he hu events prior p]) ps

theorem verified_sound {t:NativeTyping.Obs} (v:Verified t) :
    rawFrameMatches v.f v.w.raw=true ∧ Valid t.env t.U v.w.sem := ⟨v.exact,v.w.proof⟩
#print axioms makeSteps
#print axioms derive
#print axioms step
#print axioms replay
#print axioms verified_sound
end FormTermTree
