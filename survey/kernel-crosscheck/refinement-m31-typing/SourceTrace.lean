import ConversionFrames
open Lean4Lean NativeTyping DependentFrames ConversionFrames
namespace SourceTrace

inductive Branch where
  | tSort | tConst | tNat | tLocal | tCache | tApp | tLam | tPi
  | aIdentity | aConvert | eIdentity | eCore | eMemo
  | cQuick | cSort | cConst | cAppFirst | cArgsReverse | cBinder | cProofIrrel
  | unsupported
deriving DecidableEq

inductive Rule where
  | tSort (c v t:Nat)
  | tConst (c v t:Nat)
  | tNat (c v t:Nat)
  | tLocal (c v t:Nat)
  | tCache (c v t i:Nat)
  | tApp (c v t h ht hp:Nat) (steps:List AppStep)
  | tLam (c v t:Nat) (steps:List BinderStep) (leaf:BodyRef) (result:Option CastStep)
  | tPi (c v t:Nat) (steps:List BinderStep) (leaf:BodyRef)
  | aIdentity (c a d tp:Nat)
  | aConvert (c a t d tp ep:Nat) (u:VLevel)
  | eIdentity (c v t tp:Nat) (A:VExpr)
  | eCore (c l r cp:Nat) (A:VExpr)
  | eMemo (c l r ix:Nat) (A:VExpr) (swap:Bool)
  | cQuick (c l r t tp:Nat) (A:VExpr)
  | cSort (c l r:Nat) (A:VExpr)
  | cConst (c l r:Nat) (A:VExpr)
  | cApp (c l r hl hr headRef:Nat) (F A:VExpr) (steps:List EqStep) (final:Option CastStep) (reverseArgs:Bool)
  | cBinder (c l r:Nat) (A:VExpr) (steps:List EqBinder) (leaf:EqBody) (final:Option CastStep)
  | cProofIrrel (c l r P Q pTy pRef lRef rRef eqRef:Nat) (A:VExpr)
  | unsupported (raw:Raw)
deriving instance DecidableEq for EqStep, EqBinder, EqBody, Rule
def Rule.raw : Rule→Raw
  | .tSort c v t | .tConst c v t | .tNat c v t | .tLocal c v t
  | .tCache c v t _ | .tApp c v t .. | .tLam c v t .. | .tPi c v t ..=>.T c v t
  | .aIdentity c a d _=>.A c a d d
  | .aConvert c a t d ..=>.A c a t d
  | .eIdentity c v _ _ A=>.E c v v A
  | .eCore c l r _ A | .eMemo c l r _ A _=>.E c l r A
  | .cQuick c l r _ _ A | .cSort c l r A | .cConst c l r A
  | .cApp c l r _ _ _ _ A .. | .cBinder c l r A ..
  | .cProofIrrel c l r _ _ _ _ _ _ _ A=>.C c l r A
  | .unsupported r=>r
def Rule.branch : Rule→Branch
  | .tSort ..=>.tSort | .tConst ..=>.tConst | .tNat ..=>.tNat | .tLocal ..=>.tLocal
  | .tCache ..=>.tCache | .tApp ..=>.tApp | .tLam ..=>.tLam | .tPi ..=>.tPi
  | .aIdentity ..=>.aIdentity | .aConvert ..=>.aConvert
  | .eIdentity ..=>.eIdentity | .eCore ..=>.eCore | .eMemo ..=>.eMemo
  | .cQuick ..=>.cQuick | .cSort ..=>.cSort | .cConst ..=>.cConst
  | .cApp _ _ _ _ _ _ _ _ _ _ rev=>if rev then .cArgsReverse else .cAppFirst
  | .cBinder ..=>.cBinder | .cProofIrrel ..=>.cProofIrrel
  | .unsupported ..=>.unsupported

def castRefs (s:Option CastStep) : List Nat := match s with | none=>[] | some v=>[v.ref]

/-- All proof dependencies, including independent metatheory annotations for
native operations whose untyped return is insufficient. -/
def Rule.refs : Rule→List Nat
  | .tSort .. | .tConst .. | .tNat .. | .tLocal .. | .cSort .. | .cConst ..=>[]
  | .tCache _ _ _ i=>[i]
  | .tApp _ _ _ _ _ hp ss=>hp::ss.flatMap (fun s=>castRefs s.ensurePi++[s.ref])
  | .tLam _ _ _ ss leaf final=>ss.flatMap (fun s=>s.domainRef::castRefs s.ensureSort)++[leaf.ref]++castRefs final
  | .tPi _ _ _ ss leaf=>ss.flatMap (fun s=>s.domainRef::castRefs s.ensureSort)++[leaf.ref]++castRefs leaf.ensureSort
  | .aIdentity _ _ _ tp=>[tp]
  | .aConvert _ _ _ _ tp ep _=>[tp,ep]
  | .eIdentity _ _ _ tp _=>[tp]
  | .eCore _ _ _ cp _=>[cp]
  | .eMemo _ _ _ ix _ _=>[ix]
  | .cQuick _ _ _ _ tp _=>[tp]
  | .cApp _ _ _ _ _ headRef _ _ ss final _=>headRef::(ss.flatMap fun s=>castRefs s.ensurePi++[s.ref])++castRefs final
  | .cBinder _ _ _ _ ss leaf final=>(ss.map EqBinder.domainRef)++[leaf.ref]++castRefs final
  | .cProofIrrel _ _ _ _ _ _ pRef lRef rRef eqRef _=>[pRef,lRef,rRef,eqRef]
  | .unsupported ..=>[]

/-- Native recursive child order, separate from semantic typing annotations.
A memo reference or auxiliary typed ensure-sort/ensure-Pi proof may be a
previous source frame rather than a recursive child; those remain exact
earlier evidence, not mislabeled native call edges. -/
def Rule.children : Rule→List Nat
  | .tApp _ _ _ _ _ hp ss=>hp::ss.map AppStep.ref
  | .tLam _ _ _ ss leaf _ | .tPi _ _ _ ss leaf=>ss.map BinderStep.domainRef++[leaf.ref]
  | .aIdentity _ _ _ tp=>[tp]
  | .aConvert _ _ _ _ tp ep _=>[tp,ep]
  | .eCore _ _ _ cp _=>[cp]
  | .cApp _ _ _ _ _ h _ _ ss _ rev=>
    if rev then (ss.map EqStep.ref).reverse else h::ss.map EqStep.ref
  | .cBinder _ _ _ _ ss leaf _=>(ss.filter (fun s=>!s.identity)).map EqBinder.domainRef++[leaf.ref]
  | .cProofIrrel _ _ _ _ _ _ _ _ _ eqRef _=>[eqRef]
  | _=>[]

def derive (o:Obs) (henv:o.env.Ordered) (p:Array (Checked o)) : Rule→Option (Checked o)
  | .tSort c v t=>tSort o c v t
  | .tConst c v t=>tConst o c v t
  | .tNat c v t=>tNat o c v t
  | .tLocal c v t=>tLocal o c v t
  | .tCache c v t i=>tCache o p c v t i
  | .tApp c v t h ht hp ss=>tApp o p c v t h ht hp ss
  | .tLam c v t ss leaf result=>tLam o p c v t ss leaf result
  | .tPi c v t ss leaf=>tPi o p c v t ss leaf
  | .aIdentity c a d tp=>aIdent o p c a d tp
  | .aConvert c a t d tp ep u=>aConvert o p c a t d tp ep u
  | .eIdentity c v t tp A=>eIdentity o p c v t tp A
  | .eCore c l r cp A=>eCore o p c l r cp A
  | .eMemo c l r ix A swap=>eMemo o p c l r ix A swap
  | .cQuick c l r t tp A=>cQuick o p c l r t tp A
  | .cSort c l r A=>cSort o c l r A
  | .cConst c l r A=>cConst o c l r A
  | .cApp c l r hl hr headRef F A ss final _=>cApp o p c l r hl hr headRef F A ss final
  | .cBinder c l r A ss leaf final=>cBinder o p henv c l r A ss leaf final
  | .cProofIrrel c l r P Q pTy pRef lRef rRef eqRef A=>cProofIrrel o p c l r P Q pTy pRef lRef rRef eqRef A
  | .unsupported _=>none

inductive Mode where | T | A | E | C
deriving DecidableEq
structure NativeFrame where
  id : Nat
  parent : Nat
  ctx : Nat
  mode : Mode
  lhs : Nat
  rhs : Option Nat
  result : Nat
  actual : Option Nat
  branch : Branch
  children : List Nat
deriving DecidableEq

/-- Native E/C result is a boolean success, never an inferred type. -/
def rawMatches (f:NativeFrame) : Raw→Bool
  | .T c v t=>decide (f.mode=.T ∧ f.ctx=c ∧ f.lhs=v ∧ f.rhs=none ∧ f.result=t ∧ f.actual=none)
  | .A c a t d=>decide (f.mode=.A ∧ f.ctx=c ∧ f.lhs=a ∧ f.rhs=some d ∧ f.result=1 ∧ f.actual=some t)
  | .E c l r _=>decide (f.mode=.E ∧ f.ctx=c ∧ f.lhs=l ∧ f.rhs=some r ∧ f.result=1 ∧ f.actual=none)
  | .C c l r _=>decide (f.mode=.C ∧ f.ctx=c ∧ f.lhs=l ∧ f.rhs=some r ∧ f.result=1 ∧ f.actual=none)
  | .AuxT ..=>false

structure Plan where
  source : NativeFrame
  rule : Rule

deriving instance DecidableEq for Plan
structure Verified (o:Obs) where
  plan : Plan
  judgment : Checked o
  exactRaw : judgment.raw=plan.rule.raw
  exactBranch : plan.source.branch=plan.rule.branch
  exactFrame : rawMatches plan.source judgment.raw=true

def earlier (p:Array (Verified o)) (refs:List Nat) : Bool := refs.all (fun j=>decide (j<p.size))
def childIDs (p:Array (Verified o)) (parent:Nat) (refs:List Nat) : Option (List Nat) :=
  refs.mapM fun j=>do
    let x←p[j]?
    if x.plan.source.parent=parent then some x.plan.source.id else none

def step (o:Obs) (henv:o.env.Ordered) (p:Array (Verified o)) (q:Plan) : Option (Verified o) := do
  if earlier p q.rule.refs && !(p.any fun r=>r.plan.source.id==q.source.id) then
    if hc:childIDs p q.source.id q.rule.children=some q.source.children then
      let w←derive o henv (p.map Verified.judgment) q.rule
      if h:w.raw=q.rule.raw ∧ q.source.branch=q.rule.branch ∧ rawMatches q.source w.raw=true then
        return ⟨q,w,h.1,h.2.1,h.2.2⟩
      else none
    else none
  else none

structure Tail (o:Obs) (plans:List Plan) where
  frames : List (Verified o)
  order : frames.map Verified.plan=plans

def replay (o:Obs) (henv:o.env.Ordered) (p:Array (Verified o)) :
    (plans:List Plan)→Option (Tail o plans)
  | []=>some ⟨[],rfl⟩
  | q::qs=>do
    let h←step o henv p q
    if hp:h.plan=q then
      let rest←replay o henv (p.push h) qs
      return ⟨h::rest.frames,by simp [hp,rest.order]⟩
    else none

theorem frame_exact (o:Obs) (plans:List Plan) (t:Tail o plans) (i:Nat) (q:Plan)
    (h:plans[i]?=some q) :
    ∃ f,t.frames[i]?=some f ∧ f.plan=q ∧ f.judgment.raw=q.rule.raw ∧
      q.source.branch=q.rule.branch ∧ rawMatches q.source f.judgment.raw=true ∧
      observe o f.judgment.raw=some f.judgment.sem ∧ Valid o.env o.U f.judgment.sem := by
  have ho:=congrArg (fun xs:List Plan=>xs[i]?) t.order
  simp only [List.getElem?_map,h,Option.map_some] at ho
  cases hf:t.frames[i]? with
  | none=>simp [hf] at ho
  | some f=>
    simp [hf] at ho
    subst q
    exact ⟨f,rfl,rfl,f.exactRaw,f.exactBranch,f.exactFrame,f.judgment.exact,f.judgment.proof⟩

#print axioms derive
#print axioms step
#print axioms replay
#print axioms frame_exact
end SourceTrace