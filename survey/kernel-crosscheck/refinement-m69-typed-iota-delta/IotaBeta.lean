import IotaStep
import BulkBeta
namespace RustIota
open Lean4Lean RustRec RustInd RustCore RustApp
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def pushSubst (σ : VExpr.Subst) (xs : List VExpr) : VExpr.Subst :=
  xs.foldl (fun s x=>s.cons x) σ

theorem wrap_lam_instL (ds : List VExpr) (body : VExpr) (us : List VLevel) :
    (wrapLam ds body).instL us=wrapLam (ds.map (VExpr.instL us)) (body.instL us) := by
  induction ds with
  | nil=>rfl
  | cons d ds ih=>simp [wrapLam,VExpr.instL,ih]

theorem beta_binders_prefix (ds vals : List VExpr) (body : VExpr) (σ : VExpr.Subst)
    (tail : List VExpr) (len : ds.length=vals.length) :
    bulkReadback (wrapLam ds body) σ (vals++tail)=bulkReadback body (pushSubst σ vals) tail := by
  induction ds generalizing vals σ with
  | nil => cases vals with
    | nil=>rfl
    | cons a as=>simp at len
  | cons d ds ih =>
    cases vals with
    | nil=>simp at len
    | cons a as=>exact ih _ _ (Nat.succ.inj len)

def isLam : VExpr→Bool
  | .lam ..=>true
  | _=>false
theorem apps_no_lam (head : VExpr) (args : List VExpr) (h : isLam head=false) :
    isLam (apps head args)=false := by
  induction args generalizing head with
  | nil=>exact h
  | cons a as ih=>exact ih _ rfl

theorem instL_no_lam (e : VExpr) (us : List VLevel) (h : isLam e=false) :
    isLam (e.instL us)=false := by
  cases e <;> simp_all [isLam,VExpr.instL]

theorem beta_non_lam (body : VExpr) (σ : VExpr.Subst) (tail : List VExpr)
    (h : isLam body=false) : bulkReadback body σ tail=apps (body.subst σ) tail := by
  cases tail <;> cases body <;> simp_all [isLam,bulkReadback,apps]

theorem rule_body_no_lam (s : SimpleSig) (j : Nat) (c : SimpleCtor) (us : List VLevel) :
    isLam ((ruleBody s j c).instL us)=false := by
  apply instL_no_lam
  exact apps_no_lam _ _ rfl

theorem plan_full_prefix (s : SimpleSig) (args : List VExpr) (p : IotaPlan)
    (h : selectPlan s args=some p) : p.preArgs.length=s.ctors.length+1 := by
  obtain ⟨_,_,hp,_,hm⟩ := select_plan_sound _ _ _ h
  have lt : s.ctors.length+1<args.length := (List.getElem?_eq_some_iff.mp hm).1
  rw [hp,List.length_take,Nat.min_eq_left (by omega)]

theorem rule_binder_count (s : SimpleSig) (c : SimpleCtor) :
    (prefixTypes s++selfFields s c.arity).length=s.ctors.length+1+c.arity := by
  simp [prefixTypes,allMinors,selfFields,Nat.add_comm,Nat.add_assoc]

/-- Source generated rule RHS evaluates with the exact source assembled
motive/minor prefix followed by the exact constructor fields, and only then
re-applies leftover arguments. Arbitrary source native NBE readback is not
assumed; this is independent bulk substitution on its exact generated term. -/
theorem iota_beta_exact (s : SimpleSig) (us : List VLevel) (args : List VExpr) (p : IotaPlan)
    (h : selectPlan s args=some p) :
    sourceBulkBeta ((ruleRhs s p.ordinal p.ctor).instL us) .id (assembled p)=
      some (apps (((ruleBody s p.ordinal p.ctor).instL us).subst
        (pushSubst .id (p.preArgs++p.fields))) p.tail) := by
  have len : ((prefixTypes s++selfFields s p.ctor.arity).map (VExpr.instL us)).length=(p.preArgs++p.fields).length := by
    rw [List.length_map,rule_binder_count,List.length_append,plan_full_prefix _ _ _ h,(select_plan_sound _ _ _ h).2.1]
  simp only [sourceBulkBeta,source_beta,↓reduceIte,ruleRhs,wrap_lam_instL,assembled]
  rw [beta_binders_prefix _ _ _ _ _ len,beta_non_lam _ _ _ (rule_body_no_lam _ _ _ _)]

#print axioms wrap_lam_instL
#print axioms beta_binders_prefix
#print axioms apps_no_lam
#print axioms instL_no_lam
#print axioms beta_non_lam
#print axioms rule_body_no_lam
#print axioms plan_full_prefix
#print axioms rule_binder_count
#print axioms iota_beta_exact
end RustIota
