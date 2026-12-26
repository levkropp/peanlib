import InstLevels
import Lean4Lean.Theory.Typing.Strong
namespace RustInst
open RustNorm KernelLevels RustConst RustCheck RustTypedReadback Lean4Lean
set_option maxHeartbeats 8000000

def substTerms (s : Substitution) : RawExpr→RawExpr
  | .bvar i => .bvar i
  | .sort l => .sort (rawSub s l)
  | .constant n ls => .constant n (ls.map (rawSub s))
  | .app f a => .app (substTerms s f) (substTerms s a)
  | .lam n t b bi => .lam n (substTerms s t) (substTerms s b) bi
  | .pi n t b bi => .pi n (substTerms s t) (substTerms s b) bi
  | .letE n t v b nd => .letE n (substTerms s t) (substTerms s v) (substTerms s b) nd
  | .proj n i e => .proj n i (substTerms s e)
  | .natLit n => .natLit n
  | .strLit bs => .strLit bs
  | .mdataEmpty e => .mdataEmpty (substTerms s e)

theorem source_inst_list_eq (s : Substitution) (cur : List Nat) (args old new : List VLevel)
    (ls : List Level) (v : s.Valid)
    (hargs : s.values.mapM (translate cur)=some args)
    (ho : ls.mapM (translate s.ps)=some old)
    (hn : (ls.map (rawSub s)).mapM (translate cur)=some new) :
    List.Forall₂ (fun a b=>a≈b) (old.map (VLevel.inst args)) new := by
  induction ls generalizing old new with
  | nil => simp at ho hn;subst old;subst new;exact .nil
  | cons l ls ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ho hn
    obtain ⟨a,ha,as,has,he⟩ := ho
    obtain ⟨b,hb,bs,hbs,he'⟩ := hn
    subst old;subst new
    exact .cons (source_inst_equiv _ _ _ _ _ _ v hargs ha hb).symm (ih _ _ has (by simpa using hbs))

theorem source_inst_expr_eq
    (s : Substitution) (cur : List Nat) (args : List VLevel) (e : RawExpr) (old new : VExpr)
    (v : s.Valid) (hargs : s.values.mapM (translate cur)=some args)
    (ho : toVExpr s.ps e=some old) (hn : toVExpr cur (substTerms s e)=some new) :
    VEnv.EqUpToLevels cur.length (old.instL args) new := by
  have wfArgs := translated_list_wf _ _ _ hargs
  induction e generalizing old new with
  | bvar i => simp [toVExpr,substTerms] at ho hn;subst old;subst new;exact .bvar
  | sort l =>
    simp [toVExpr,substTerms,Option.bind_eq_some_iff] at ho hn
    obtain ⟨a,ha,he⟩ := ho
    obtain ⟨b,hb,he'⟩ := hn
    subst old;subst new
    exact .sort (.inst wfArgs) (translated_wf _ _ _ hb) (source_inst_equiv _ _ _ _ _ _ v hargs ha hb).symm
  | constant n ls =>
    simp [toVExpr,substTerms,Option.bind_eq_some_iff] at ho hn
    obtain ⟨name,hname,us,hu,he⟩ := ho
    obtain ⟨name',hname',vs,hv,he'⟩ := hn
    subst old;subst new
    have heq := Option.some.inj (hname.symm.trans hname')
    subst name'
    have wfs : ∀ l∈us.map (VLevel.inst args),l.WF cur.length := by
      intro l h
      obtain ⟨u,hu,he⟩ := List.mem_map.mp h
      subst l;exact .inst wfArgs
    have hv' : (ls.map (rawSub s)).mapM (translate cur)=some vs := by simpa using hv
    exact .const wfs (translated_list_wf _ _ _ hv') (source_inst_list_eq _ _ _ _ _ _ v hargs hu hv')
  | app f a ihf iha =>
    simp [toVExpr,substTerms,Option.bind_eq_some_iff] at ho hn
    obtain ⟨f',hf,a',ha,he⟩ := ho
    obtain ⟨fn',hfn,an',han,he'⟩ := hn
    subst old;subst new
    exact .app (ihf _ _ hf hfn) (iha _ _ ha han)
  | lam n t b bi iht ihb =>
    simp [toVExpr,substTerms,Option.bind_eq_some_iff] at ho hn
    obtain ⟨t',ht,b',hb,he⟩ := ho
    obtain ⟨tn',htn,bn',hbn,he'⟩ := hn
    subst old;subst new
    exact .lam (iht _ _ ht htn) (ihb _ _ hb hbn)
  | pi n t b bi iht ihb =>
    simp [toVExpr,substTerms,Option.bind_eq_some_iff] at ho hn
    obtain ⟨t',ht,b',hb,he⟩ := ho
    obtain ⟨tn',htn,bn',hbn,he'⟩ := hn
    subst old;subst new
    exact .forallE (iht _ _ ht htn) (ihb _ _ hb hbn)
  | letE | proj | natLit | strLit | mdataEmpty => cases ho

theorem verified_ordered (rows : List RustByteGate.WRow) (env : VEnv) (v : Verified rows env) :
    env.Ordered := by
  induction v with
  | empty => exact .empty
  | @next env next prior n t proof ps source names path n' hnames hpath hname out hread ht hv ha ih =>
    exact .const ih ⟨.zero,ht⟩ ha

/-- Independent typed correspondence of the const_type universe-substitution
result. The logical eval readback substitutes source tree levels (no
computational term reductions). Source runtime evaluation/readback is a
separate implementation correspondence obligation; the typed transport is
not an assumed oracle. The environment has the verified prior theorem history. -/
theorem const_type_transport (rows : List RustByteGate.WRow) (env : VEnv) (g : List VExpr)
    (name : Lean.Name) (ci : VConstant) (s : Substitution) (cur : List Nat) (args : List VLevel)
    (raw : RawExpr) (out : VExpr) (verified : Verified rows env)
    (ctx : OnCtx g (env.IsType cur.length)) (hc : env.constants name=some ci)
    (v : s.Valid) (arity : s.ps.length=ci.uvars)
    (hargs : s.values.mapM (translate cur)=some args)
    (hraw : toVExpr s.ps raw=some ci.type)
    (hout : toVExpr cur (substTerms s raw)=some out) :
    env.HasType cur.length g (.const name args) out := by
  have ordered := verified_ordered _ _ verified
  have wf := translated_list_wf _ _ _ hargs
  have hlen : args.length=ci.uvars := (translated_values_length _ _ _ hargs).trans (v.symm.trans arity)
  have base : env.HasType cur.length g (.const name args) (ci.type.instL args) := VEnv.HasType.const hc wf hlen
  have rel := source_inst_expr_eq _ _ _ _ _ _ v hargs hraw hout
  obtain ⟨level,hTy⟩ := base.isType ordered ctx
  have eq := VEnv.IsDefEq.eqUpToLevels ordered ctx hTy rel
  exact .defeqDF eq base

#print axioms source_inst_list_eq
#print axioms source_inst_expr_eq
#print axioms verified_ordered
#print axioms const_type_transport
#print axioms Lean4Lean.VEnv.IsDefEq.eqUpToLevels
#print axioms Lean4Lean.VEnv.IsDefEq.isType
end RustInst
