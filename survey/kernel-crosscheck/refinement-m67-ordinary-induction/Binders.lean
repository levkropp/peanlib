import Application
import Normalize
namespace RustApp
open RustInst RustNorm RustConst RustCheck Lean4Lean RestrictedDependent KernelLevels
set_option maxHeartbeats 8000000

def extendCtx (Γ : List VExpr) : List VExpr→List VExpr
  | [] => Γ
  | d::ds => extendCtx (d::Γ) ds

def wrapLam : List VExpr→VExpr→VExpr
  | [],body => body
  | d::ds,body => .lam d (wrapLam ds body)

def wrapPi : List VExpr→VExpr→VExpr
  | [],body => body
  | d::ds,body => .forallE d (wrapPi ds body)

/-- Exact ordered domain checks under each preceding binder. Native source
opens variables in this order and closes in reverse; their physical local IDs
and closure readback are implementation correspondence obligations. -/
inductive Telescope (env : VEnv) (U : Nat) : List VExpr→List VExpr→List VLevel→Prop where
  | nil (g : List VExpr) : Telescope env U g [] []
  | cons {g : List VExpr} {d : VExpr} {u : VLevel} {ds : List VExpr} {us : List VLevel}
      (dom : env.HasType U g d (.sort u)) (rest : Telescope env U (d::g) ds us) :
      Telescope env U g (d::ds) (u::us)

theorem lambda_telescope_typed (env : VEnv) (U : Nat) (Γ ds : List VExpr) (us : List VLevel)
    (body inner : VExpr) (domains : Telescope env U Γ ds us)
    (hbody : env.HasType U (extendCtx Γ ds) body inner) :
    env.HasType U Γ (wrapLam ds body) (wrapPi ds inner) := by
  induction domains with
  | nil => exact hbody
  | cons dom rest ih => exact .lamDF dom (ih hbody)

/-- Source lambda_type's cheap_beta stage is either exact readback or an
independently typed conversion, and bind_pi wraps the whole telescope. -/
theorem lambda_result_typed (env : VEnv) (U : Nat) (Γ ds : List VExpr) (us : List VLevel)
    (body inner reduced : VExpr) (domains : Telescope env U Γ ds us)
    (hbody : env.HasType U (extendCtx Γ ds) body inner)
    (betaView : TypeView env U (extendCtx Γ ds) inner reduced) :
    env.HasType U Γ (wrapLam ds body) (wrapPi ds reduced) :=
  lambda_telescope_typed _ _ _ _ _ _ _ domains (view_typed _ _ _ _ _ _ betaView hbody)

def foldIMaxV : List VLevel→VLevel→VLevel
  | [],b => b
  | u::us,b => .imax u (foldIMaxV us b)

def foldIMaxRaw : List Level→Level→Level
  | [],b => b
  | u::us,b => mkIMaxSimp u (foldIMaxRaw us b)

theorem pi_telescope_typed (env : VEnv) (U : Nat) (Γ ds : List VExpr) (us : List VLevel)
    (body : VExpr) (u : VLevel) (domains : Telescope env U Γ ds us)
    (hbody : env.HasType U (extendCtx Γ ds) body (.sort u)) :
    env.HasType U Γ (wrapPi ds body) (.sort (foldIMaxV us u)) := by
  induction domains with
  | nil => exact hbody
  | cons dom rest ih => exact .forallEDF dom (ih hbody)

theorem fold_imax_wf (U : Nat) (us : List VLevel) (u : VLevel)
    (h : ∀ l∈us,l.WF U) (hu : u.WF U) : (foldIMaxV us u).WF U := by
  induction us with
  | nil => exact hu
  | cons a as ih =>
    exact ⟨h a (by simp),ih (fun l hl=>h l (by simp [hl]))⟩

/-- Actual pi_type closes binders and folds reverse domain universes via
mk_imax_simp. Semantic equality is independent of simplification choices. -/
theorem fold_imax_eval (ps ns : List Nat) (ls : List Level) (us : List VLevel) (base : Level) (u : VLevel)
    (hl : ls.mapM (translate ps)=some us) (hb : translate ps base=some u) :
    (foldIMaxRaw ls base).eval (assignment ps ns)=(foldIMaxV us u).eval ns := by
  induction ls generalizing us with
  | nil => simp at hl;subst us;exact translated_eval _ _ _ _ hb
  | cons l ls ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at hl
    obtain ⟨v,hv,vs,hvs,he⟩ := hl
    subst us
    simp only [foldIMaxRaw,foldIMaxV]
    rw [eval_mkIMaxSimp]
    simp [Level.eval,VLevel.eval,Lean.Nat.imax,translated_eval _ _ _ _ hv,ih _ hvs]

theorem source_pi_result_typed (env : VEnv) (ps : List Nat) (Γ ds : List VExpr) (us : List VLevel)
    (body : VExpr) (base out : VLevel) (rawSorts : List Level) (rawBody : Level)
    (domains : Telescope env ps.length Γ ds us)
    (hbody : env.HasType ps.length (extendCtx Γ ds) body (.sort base))
    (hs : rawSorts.mapM (translate ps)=some us) (hb : translate ps rawBody=some base)
    (ho : translate ps (foldIMaxRaw rawSorts rawBody)=some out) :
    env.HasType ps.length Γ (wrapPi ds body) (.sort out) := by
  have equivalence : foldIMaxV us base≈out := by
    apply VLevel.equiv_def.mpr
    intro ns
    exact (fold_imax_eval ps ns _ _ _ _ hs hb).symm.trans (translated_eval _ _ _ _ ho)
  have wf := fold_imax_wf _ _ _ (translated_list_wf _ _ _ hs) (translated_wf _ _ _ hb)
  have wfOut := translated_wf _ _ _ ho
  exact .defeqDF (.sortDF wf wfOut equivalence) (pi_telescope_typed _ _ _ _ _ _ _ domains hbody)

/-- Actual local_type accepts only a live local type; independent readback
represents the exact binder by de Bruijn position, not the native local ID.
The missing type path is explicit failure. -/
def sourceLocal (Γ : List VExpr) (i : Nat) : Option VExpr :=
  if parseApp ExactApp.localTypeRust AppGrammar.localTypeRust then lookupTy Γ i else none

theorem source_local_typed (env : VEnv) (U : Nat) (Γ : List VExpr) (i : Nat) (t : VExpr)
    (h : sourceLocal Γ i=some t) : env.HasType U Γ (.bvar i) t := by
  have hl : lookupTy Γ i=some t := by simpa [sourceLocal,source_local_type] using h
  exact .bvar (lookupTy_sound hl)

theorem source_local_unknown (i : Nat) : sourceLocal [] i=none := by
  simp [sourceLocal,source_local_type,lookupTy]

#print axioms lambda_telescope_typed
#print axioms lambda_result_typed
#print axioms pi_telescope_typed
#print axioms fold_imax_wf
#print axioms fold_imax_eval
#print axioms source_pi_result_typed
#print axioms source_local_typed
#print axioms source_local_unknown
end RustApp
