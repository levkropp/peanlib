import ClosureSupport
namespace SleanIota
open Lean4Lean RestrictedDependent CompactDependent

def vApps : VExpr → List VExpr → VExpr
  | f,[] => f
  | f,a::as => vApps (.app f a) as

theorem vApps_append (f : VExpr) (as bs : List VExpr) :
    vApps f (as++bs) = vApps (vApps f as) bs := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => exact ih (.app f a)

/-- Actual source eval_app_wide appends outer arguments while walking toward
the head, then iterates them in reverse. -/
def walkReverse : VExpr → List VExpr → VExpr × List VExpr
  | .app f a,acc => walkReverse f (acc++[a])
  | e,acc => (e,acc)

theorem walkReverse_exact (e : VExpr) (acc : List VExpr) :
    vApps (walkReverse e acc).1 (walkReverse e acc).2.reverse =
      vApps e acc.reverse := by
  induction e generalizing acc with
  | app f a ihf _ =>
    simp only [walkReverse]
    rw [ihf]
    simp [List.reverse_append,vApps]
  | _ => rfl

theorem source_app_order (e : VExpr) :
    vApps (walkReverse e []).1 (walkReverse e []).2.reverse = e := by
  simpa [vApps] using walkReverse_exact e []

@[simp] theorem natSem_subst (n : Nat) (s : VExpr.Subst) :
    (natSem n).subst s = natSem n := by
  induction n <;> simp [natSem,VExpr.subst, *]

/-- Semantic readback model of exact core source evaluation:
bound variable read via environment substitution; sort/const via positional
level substitution; nonreducing applications; lambda closure readback
without evaluating body; Pi domain evaluated then closure body; compact
Nat literal interpreted by stock builtins. No lets/projections/quotients.
Actual Rust node lookup, ensure_const, arena allocation/caches, support
trim, levels and runtime semantics must satisfy separately tied contracts. -/
def evalCore (ls : List VLevel) (s : VExpr.Subst) : RExpr → VExpr
  | .bvar i => s i
  | .sort l => .sort (l.inst ls)
  | .const n us => .const n (us.map fun l => l.inst ls)
  | .app f a => .app (evalCore ls s f) (evalCore ls s a)
  | .lam A b => .lam (((erase A).instL ls).subst s) (((erase b).instL ls).subst s.lift)
  | .pi A b => .forallE (evalCore ls s A) (((erase b).instL ls).subst s.lift)
  | .nat n => natSem n

theorem evalCore_readback (ls : List VLevel) (s : VExpr.Subst) (e : RExpr) :
    evalCore ls s e = ((erase e).instL ls).subst s := by
  induction e with
  | bvar i => rfl
  | sort l => rfl
  | const n us => rfl
  | app f a hf ha => simp [evalCore,erase,VExpr.instL,VExpr.subst,hf,ha]
  | lam A b ha hb => rfl
  | pi A b ha hb => simp [evalCore,erase,VExpr.instL,VExpr.subst,ha]
  | nat n => simp [evalCore,erase,natSem_instL]

/-- Source lambda readback is invariant under trimming if the actual source
vars_read/support_node checker omitted only unread indices. -/
theorem evalCore_trim_agree (ls : List VLevel) (s t : VExpr.Subst) (e : RExpr)
    (h : ∀ i, Reads ((erase e).instL ls) i → s i = t i) :
    evalCore ls s e = evalCore ls t e := by
  rw [evalCore_readback,evalCore_readback]
  exact subst_reads_agree _ _ _ h

#print axioms walkReverse_exact
#print axioms source_app_order
#print axioms evalCore_readback
#print axioms evalCore_trim_agree
end SleanIota