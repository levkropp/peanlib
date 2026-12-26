import DeclarationGate
open Lean4Lean NativeTyping SourceTrace DeclarationGate
namespace AuxReplay
inductive AuxSpec where
  | type (c v:Nat) (A:VExpr)
  | exactType (c v t:Nat)

def buildAux (o:Obs) (specs:List AuxSpec) : Option (Array (Checked o)) :=
  (specs.mapM fun (s:AuxSpec)=>match s with
    | .type c v A=>auxType o c v A
    | .exactType c v t=>auxExactType o c v t).map List.toArray

/-- Auxiliary independent typing evidence is not a native event and is
prohibited in any actual recursive call edge. It is usable only as exact
typed semantic evidence for prior proof references (e.g. native untyped E's
carrier, or an independently revalidated actual T cache answer). -/
def directIDs (aux:Nat) (p:Array (Verified o)) (parent:Nat) (refs:List Nat) : Option (List Nat) :=
  refs.mapM fun j=>do
    if j<aux then none else
      let x←p[j-aux]?
      if x.plan.source.parent=parent then some x.plan.source.id else none

theorem direct_no_aux (aux:Nat) (p:Array (Verified o)) (parent:Nat) (j:Nat) (rs:List Nat)
    (h:j<aux) : directIDs aux p parent (j::rs)=none := by
  simp [directIDs,List.mapM_cons,h]

def step (o:Obs) (henv:o.env.Ordered) (aux:Array (Checked o)) (p:Array (Verified o))
    (q:Plan) : Option (Verified o) := do
  let all:=aux++p.map Verified.judgment
  if q.rule.refs.all (fun i=>decide (i<all.size)) &&
     !(p.any fun r=>r.plan.source.id==q.source.id) then
    if _hc:directIDs aux.size p q.source.id q.rule.children=some q.source.children then
      let w←SourceTrace.derive o henv all q.rule
      if h:w.raw=q.rule.raw ∧ q.source.branch=q.rule.branch ∧ rawMatches q.source w.raw=true then
        return ⟨q,w,h.1,h.2.1,h.2.2⟩
      else none
    else none
  else none

def replay (o:Obs) (henv:o.env.Ordered) (aux:Array (Checked o)) (p:Array (Verified o)) :
    (plans:List Plan)→Option (SourceTrace.Tail o plans)
  | []=>some ⟨[],rfl⟩
  | q::qs=>do
    let h←step o henv aux p q
    if hp:h.plan=q then
      let rest←replay o henv aux (p.push h) qs
      return ⟨h::rest.frames,by simp [hp,rest.order]⟩
    else none

/-- Final native header/value and optional E result must themselves be real
source frames, not auxiliary-only observations. -/
def checkReplayed (o:Obs) (authorized:Name) (d:NativeDecl) (aux:Array (Checked o))
    (plans:List Plan) (t:SourceTrace.Tail o plans) (expected value:SourceRead o) :
    Option (Accepted o authorized) :=
  if aux.size≤d.headerRef ∧ aux.size≤d.valueRef ∧
    (d.finalRef.isNone ∨ ∃ i,d.finalRef=some i ∧ aux.size≤i) then
    checkDecl o authorized d (aux++(t.frames.map Verified.judgment).toArray) expected value
  else none

#print axioms buildAux
#print axioms direct_no_aux
#print axioms step
#print axioms replay
#print axioms checkReplayed
end AuxReplay