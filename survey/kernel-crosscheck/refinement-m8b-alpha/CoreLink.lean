import Intern
import CompactNat
namespace BinderAlpha
open Lean Lean4Lean

def paramIndex (n : Name) : List Name → Option Nat
  | [] => none
  | p::ps => if p=n then some 0 else (paramIndex n ps).map Nat.succ

def level (params : List Name) : Level → Option VLevel
  | .zero => some .zero
  | .succ a => return .succ (← level params a)
  | .max a b => return .max (← level params a) (← level params b)
  | .imax a b => return .imax (← level params a) (← level params b)
  | .param n => (paramIndex n params).map VLevel.param
  | .mvar _ => none

/-- Actual M8 compact expression projection. M7 already drops display binder names
from the independent typing AST; M8 also checks Nat literals. Explicitly reject
constructors not implemented by M8 rather than assuming an extension's correctness. -/
def project (params : List Name) : Raw → Option CompactDependent.RExpr
  | .bvar i => some (.bvar i)
  | .sort l => (level params l).map CompactDependent.RExpr.sort
  | .const n ls => return .const n (← ls.mapM (level params))
  | .app f a => return .app (← project params f) (← project params a)
  | .lam _ a b _ => return .lam (← project params a) (← project params b)
  | .pi _ a b _ => return .pi (← project params a) (← project params b)
  | .nat n => some (.nat n)
  | .proj .. | .letE .. | .emptyMeta .. => none

theorem alpha_project {a b : Raw} (h : Alpha a b) (ps : List Name) :
    project ps a=project ps b := by
  induction h <;> simp_all [project]

theorem canonical_projects_same {g i j a b} (u : UniqueDesc g)
    (ha : Denotes g i (tree a)) (hb : Denotes g j (tree b)) (e : i=j) (ps : List Name) :
    project ps a = project ps b :=
  alpha_project ((canonical_id_iff_alpha u ha hb).1 e) ps

theorem alpha_hasType {a b ta tb : Raw} {ea eb eta etb : CompactDependent.RExpr}
    (he : Alpha a b) (ht : Alpha ta tb)
    (ha : project ps a=some ea) (hb : project ps b=some eb)
    (hta : project ps ta=some eta) (htb : project ps tb=some etb)
    (env : VEnv) (u : Nat) (ctx : List VExpr) :
    env.HasType u ctx (CompactDependent.erase ea) (CompactDependent.erase eta) ↔
      env.HasType u ctx (CompactDependent.erase eb) (CompactDependent.erase etb) := by
  have e : ea=eb := Option.some.inj (ha.symm.trans ((alpha_project he ps).trans hb))
  have t : eta=etb := Option.some.inj (hta.symm.trans ((alpha_project ht ps).trans htb))
  subst eb
  subst etb
  rfl

theorem alpha_isDefEq {a b c d ta tb : Raw} {ea eb ec ed eta etb : CompactDependent.RExpr}
    (h1 : Alpha a b) (h2 : Alpha c d) (ht : Alpha ta tb)
    (ha : project ps a=some ea) (hb : project ps b=some eb)
    (hc : project ps c=some ec) (hd : project ps d=some ed)
    (hta : project ps ta=some eta) (htb : project ps tb=some etb)
    (env : VEnv) (u : Nat) (ctx : List VExpr) :
    env.IsDefEq u ctx (CompactDependent.erase ea) (CompactDependent.erase ec) (CompactDependent.erase eta) ↔
      env.IsDefEq u ctx (CompactDependent.erase eb) (CompactDependent.erase ed) (CompactDependent.erase etb) := by
  have e : ea=eb := Option.some.inj (ha.symm.trans ((alpha_project h1 ps).trans hb))
  have f : ec=ed := Option.some.inj (hc.symm.trans ((alpha_project h2 ps).trans hd))
  have t : eta=etb := Option.some.inj (hta.symm.trans ((alpha_project ht ps).trans htb))
  subst eb
  subst ed
  subst etb
  rfl

#print axioms alpha_project
#print axioms canonical_projects_same
#print axioms alpha_hasType
#print axioms alpha_isDefEq
end BinderAlpha

