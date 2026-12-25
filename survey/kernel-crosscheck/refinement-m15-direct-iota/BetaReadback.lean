import SemanticBridge
import Lean4Lean.Theory.VExpr
namespace SleanIota
open Lean4Lean

/-- Actual source push_all partitions values into values consumed in whole
runs (ENV_RUN+1) and remaining ordinary pushes. Frame publication is modeled
by the exact reversed sequence above the existing environment;
the actual frame arena proof is a separate premise. -/
abbrev frameCount := SleanSourceExtract.frameCount

theorem frameCount_bound (n depth : Nat) : frameCount n depth ≤ n := by
  by_cases h : n < 7-depth
  · simp [frameCount,SleanSourceExtract.frameCount,SleanSourceExtract.envRun,h]
  · simp [frameCount,SleanSourceExtract.frameCount,SleanSourceExtract.envRun,h]
    have hd := Nat.div_mul_le_self (n-(7-depth)) 7
    omega
def pushList (env : List α) (vals : List α) :=
  vals.foldl (fun e v => v::e) env

theorem pushList_exact (env vals : List α) : pushList env vals = vals.reverse ++ env := by
  induction vals generalizing env with
  | nil => rfl
  | cons v vs ih =>
    simp [pushList,List.reverse_cons,ih,List.append_assoc]

def sourcePushAll (env vals : List α) (depth : Nat) :=
  let k := frameCount vals.length depth
  pushList ((vals.take k).reverse ++ env) (vals.drop k)

theorem sourcePushAll_exact (env vals : List α) (depth : Nat) :
    sourcePushAll env vals depth = vals.reverse ++ env := by
  simp only [sourcePushAll,pushList_exact]
  rw [← List.append_assoc,← List.reverse_append,List.take_append_drop]

/-- Source closed-lambda RHS cache-miss publication stores the original
ExprId, EMPTY environment and exact positional universe-subst handle.
The raw RHS body is not prematurely evaluated. -/
structure ClosedLambda where
  expr : Nat
  env : Nat
  sub : Nat
  openFlag : Bool
  deriving DecidableEq

def sourceClosedLambda (expr sub : Nat) : ClosedLambda := ⟨expr,SleanSourceExtract.emptyEnv,sub,false⟩

def closedReadback (lookupExpr : Nat → Option VExpr)
    (lookupSub : Nat → Option (List VLevel)) (n : ClosedLambda) : Option VExpr := do
  if n.env != SleanSourceExtract.emptyEnv || n.openFlag then none else do
    let e ← lookupExpr n.expr
    let ls ← lookupSub n.sub
    match e with
    | .lam .. => some (e.instL ls)
    | _ => none

theorem sourceClosedLambda_readback
    (lookupExpr : Nat → Option VExpr) (lookupSub : Nat → Option (List VLevel))
    (eid sid : Nat) (A b : VExpr) (ls : List VLevel)
    (he : lookupExpr eid = some (.lam A b)) (hs : lookupSub sid = some ls) :
    closedReadback lookupExpr lookupSub (sourceClosedLambda eid sid) =
      some ((VExpr.lam A b).instL ls) := by
  simp [closedReadback,sourceClosedLambda,he,hs]

/-- Source beta loops through the *raw binder shape*, not readback values.
Consumed arguments are in outer-to-inner order, followed by any excess. -/
structure Peeled where
  body : VExpr
  taken : List VExpr
  left : List VExpr

def peel : VExpr → List VExpr → Peeled
  | .lam _ b,a::as => let q := peel b as; ⟨q.body,a::q.taken,q.left⟩
  | e,args => ⟨e,[],args⟩

def pushSigma (s : VExpr.Subst) (args : List VExpr) :=
  args.foldl VExpr.Subst.cons s

/-- Actual source beta: walk raw Lam telescope, push all arguments,
evaluate remaining body in substituted environment, then mk_apps leftover. -/
def sourceBeta (e : VExpr) (s : VExpr.Subst) (args : List VExpr) : VExpr × List VExpr :=
  let q := peel e args
  (q.body.subst (pushSigma s q.taken),q.left)

/-- Independent semantic repeated capture-free beta substitution:
consume at most the exact requested number of binders. -/
def betaN : Nat → VExpr → List VExpr → VExpr × List VExpr
  | 0,e,args => (e,args)
  | n+1,.lam _ b,a::as => betaN n (b.inst a) as
  | _,e,args => (e,args)

theorem raw_beta_refines (e : VExpr) (s : VExpr.Subst) (args : List VExpr) :
    betaN (peel e args).taken.length (e.subst s) args = sourceBeta e s args := by
  induction args generalizing e s with
  | nil => cases e <;> rfl
  | cons a as ih =>
    cases e with
    | lam A B =>
      simp only [peel,List.length_cons,VExpr.subst,betaN,sourceBeta,pushSigma,List.foldl_cons]
      rw [VExpr.inst_lift_cons]
      exact ih B (s.cons a)
    | _ => rfl

#print axioms frameCount_bound
#print axioms pushList_exact
#print axioms sourcePushAll_exact
#print axioms sourceClosedLambda_readback
#print axioms raw_beta_refines
end SleanIota