import SubRaw
open Lean4Lean CompactDependent PermitsModel SubReadback
namespace ActualSub
def append (prior : Array (Nat×RExpr)) (node : SubRaw.ValueRow) :
    Option (Array (Nat×RExpr)) := do
  let e ← match node.node with
    | .constant n universeOne => some (.const n (if universeOne then [.succ .zero] else []))
    | .nat n => some (.nat n)
    | .app head args => do
      let h ← prior[head]?
      let as ← args.mapM (fun i => (prior[i]?).map Prod.snd)
      some (as.foldl RExpr.app h.2)
  return prior.push (node.raw,e)

def decode : List SubRaw.ValueRow → Array (Nat×RExpr) → Option (Array (Nat×RExpr))
  | [],prior => some prior
  | r::rs,prior => do decode rs (← append prior r)

structure PairWitness where
  sourceLeft : Nat
  sourceRight : Nat
  left : RExpr
  right : RExpr
  proof : SubEnv.full.env.IsDefEq 0 [] (erase left) (erase right) T

def checkCase (prior : Array (Nat×RExpr)) (raw : SubRaw.Case) : Option PairWitness := do
  let l ← prior[raw.expr]?
  let r ← prior[raw.ty]?
  if l.1=raw.arg ∧ r.1=raw.expected then
    let p ← SubReadback.compare l.2 r.2
    return ⟨l.1,r.1,l.2,r.2,p.down⟩
  else none

theorem checkCase_exact (prior : Array (Nat×RExpr)) (raw : SubRaw.Case)
    (p : PairWitness) (h : checkCase prior raw = some p) :
    p.sourceLeft=raw.arg ∧ p.sourceRight=raw.expected ∧
      prior[raw.expr]?=some (p.sourceLeft,p.left) ∧
      prior[raw.ty]?=some (p.sourceRight,p.right) ∧
      SubEnv.full.env.IsDefEq 0 [] (erase p.left) (erase p.right) T := by
  unfold checkCase at h
  cases hl : prior[raw.expr]? with
  | none=>simp [hl] at h
  | some l =>
    cases hr : prior[raw.ty]? with
    | none=>simp [hl,hr] at h
    | some r =>
      simp only [hl,hr] at h
      change (if l.1=raw.arg ∧ r.1=raw.expected then
        (do let q ← SubReadback.compare l.2 r.2; some ⟨l.1,r.1,l.2,r.2,q.down⟩) else none) = some p at h
      by_cases hh : l.1=raw.arg ∧ r.1=raw.expected
      · rw [if_pos hh] at h
        cases hp : SubReadback.compare l.2 r.2 with
        | none=>simp [hp] at h
        | some q =>
          simp [hp] at h
          subst p
          exact ⟨hh.1,hh.2,rfl,rfl,q.down⟩
      · simp [hh] at h

def runSubset (nodes cases : Nat) : Option (Nat×Nat) := do
  let prior ← decode (SubRaw.nodes.take nodes) #[]
  let good := (SubRaw.cases.take cases).filter (fun c => (checkCase prior c).isSome)
  return (prior.size,good.length)

#eval runSubset 100000 100000
#eval runSubset 128 32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem actual_prefix : runSubset 128 32 = some (128,32) := by decide
#print axioms actual_prefix
#print axioms checkCase_exact
end ActualSub