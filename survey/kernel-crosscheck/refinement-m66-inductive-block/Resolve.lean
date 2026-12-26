import SameModel
import EvalSemantics
namespace RustSame
open Lean4Lean RustEval RustApp RustTypedReadback SleanMetadata
set_option maxHeartbeats 8000000

def underN (env : PartialEnv) : Nat→PartialEnv
  | 0=>env
  | d+1=>under (underN env d)

theorem lookup_under_bound (env : PartialEnv) (d i : Nat) (h : i<d) :
    lookup (underN env d) i=some (.bvar i) := by
  induction d generalizing i with
  | zero => omega
  | succ d ih =>
    cases i with
    | zero => exact under_zero _
    | succ i =>
      rw [underN,under_lookup,ih _ (by omega)]
      simp [VExpr.lift,VExpr.liftN,liftVar,Nat.add_comm]

theorem lookup_under_loose (env : PartialEnv) (d i : Nat) (h : d≤i) :
    lookup (underN env d) i=(lookup env (i-d)).map (VExpr.liftN d ·) := by
  induction d generalizing i with
  | zero => simp [underN]
  | succ d ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [underN,under_lookup,ih _ (by omega)]
      have hn : i+1-(d+1)=i-d := by omega
      rw [hn]
      cases he : lookup env (i-d) <;> simp [VExpr.liftN_succ]

/-- Actual resolve of Term BVar under d binders: if bound, fixed index;
otherwise read exact environment slot k-d. De Bruijn readback accounts for
all d inner binders by lifting the captured value. -/
def sourceResolveVar (env : PartialEnv) (d i : Nat) : Option VExpr :=
  if parseApp ExactSame.resolveRust SameGrammar.resolveRust && parseApp ExactSame.fixedRust SameGrammar.fixedRust then
    if i<d then some (.bvar i) else (lookup env (i-d)).map (VExpr.liftN d ·)
  else none

theorem resolve_var_exact (env : PartialEnv) (d i : Nat) :
    sourceResolveVar env d i=evalReadback (underN env d) (.bvar i) := by
  simp only [sourceResolveVar,source_resolve,source_fixed,Bool.and_self,↓reduceIte,evalReadback]
  split
  · exact (lookup_under_bound _ _ _ (by assumption)).symm
  · exact (lookup_under_loose _ _ _ (by omega)).symm

theorem underN_bound_agree (a b : PartialEnv) (d i : Nat) (h : i<d) :
    lookup (underN a d) i=lookup (underN b d) i := by
  rw [lookup_under_bound _ _ _ h,lookup_under_bound _ _ _ h]

/-- Native resolved At::Fixed can ignore captured closure env exactly when
raw loose range fits under d. Saturated range is not admitted at d≥wordMax. -/
theorem fixed_term_agree (raw : RawExpr) (ps : List Nat) (e : VExpr) (us : List VLevel)
    (a b : PartialEnv) (d : Nat) (hr : toVExpr ps raw=some e)
    (bound : nativeRange (build (eraseMetadata raw))≤d) (safe : d<wordMax) :
    evalReadback (underN a d) (e.instL us)=evalReadback (underN b d) (e.instL us) := by
  apply eval_trim_agree
  intro i hi
  have hreads : reads (eraseMetadata raw) i=true := by
    rw [translated_reads _ _ _ hr,←RustEval.reads_instL e us i]
    exact hi
  have hm := reads_lt_range _ _ hreads
  have exactRange : nativeRange (build (eraseMetadata raw))=mathematicalRange (eraseMetadata raw) := by
    have hb : nativeRange (build (eraseMetadata raw))≠wordMax := by omega
    exact (build_range_exact _).resolve_left hb
  rw [exactRange] at bound
  exact underN_bound_agree _ _ _ _ (by omega)

#print axioms lookup_under_bound
#print axioms lookup_under_loose
#print axioms resolve_var_exact
#print axioms underN_bound_agree
#print axioms fixed_term_agree
end RustSame
