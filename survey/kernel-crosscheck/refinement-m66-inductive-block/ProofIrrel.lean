import CoreSource
import DefEqStep
import ConstComplete
namespace RustCore
open Lean4Lean RestrictedDependent RustApp RustSame
set_option maxHeartbeats 8000000

/-- Direct exact independent syntax counterpart of native normalizes_to_zero.
Metavariable syntax is not in the admitted VLevel representation. -/
def normalZero : VLevel→Bool
  | .zero=>true
  | .succ _ | .param _=>false
  | .max a b=>normalZero a && normalZero b
  | .imax _ b=>normalZero b

theorem normal_zero_sound (l : VLevel) (h : normalZero l=true) : l≈VLevel.zero := by
  apply VLevel.equiv_def.mpr
  intro ls
  induction l with
  | zero=>rfl
  | succ | param =>cases h
  | max a b ha hb =>
    simp only [normalZero,Bool.and_eq_true] at h
    simp [VLevel.eval,ha h.1,hb h.2]
  | imax a b ha hb =>
    simp only [normalZero] at h
    simp [VLevel.eval,hb h,Lean.Nat.imax]

/-- Native is_prop uses inferred type of p, ensure_sort, level-zero check.
This independently typed version admits direct sort readback only. -/
theorem is_prop_sound (env : VEnv) (U : Nat) (Γ : List VExpr) (p : VExpr) (l : VLevel)
    (typed : env.HasType U Γ p (.sort l)) (wf : l.WF U) (hz : normalZero l=true) :
    env.HasType U Γ p (.sort .zero) :=
  .defeqDF (.sortDF wf (by trivial) (normal_zero_sound _ hz)) typed

/-- Exact typed proof-irrel condition: inferred t's type is a proposition,
and independently typed equality of t/s types allows conversion of s. -/
theorem proof_irrel_types (env : VEnv) (U : Nat) (Γ : List VExpr)
    (p q t s : VExpr) (l : VLevel)
    (prop : env.HasType U Γ p (.sort .zero))
    (tTyped : env.HasType U Γ t p) (sTyped : env.HasType U Γ s q)
    (typeEq : env.IsDefEq U Γ p q (.sort l)) :
    env.IsDefEq U Γ t s p :=
  .proofIrrel prop tTyped (.defeqDF (.symm typeEq) sTyped)

/-- Executable restricted source proof-irrel. We admit only Lam (source
statically_not_proof wildcard false), exact inferred type equality, exact
sort and verified normalized-to-zero level. No arbitrary native memo or
conversion success trusted. -/
def irrelCandidate : VExpr→Bool
  | .lam ..=>true
  | _=>false
def sourceIrrel (env : VEnv) (U : Nat) (Γ : List VExpr) (A t s : VExpr) : Bool :=
  if parseApp ExactCore.irrelRust CoreGrammar.irrelRust &&
    parseApp ExactCore.propRust CoreGrammar.propRust &&
    parseApp ExactCore.zeroRust CoreGrammar.zeroRust &&
    parseApp ExactCore.sortRust CoreGrammar.sortRust &&
    parseApp ExactCore.typeRust CoreGrammar.typeRust then
    if !irrelCandidate t then false else
    match infer env U Γ t,infer env U Γ s,infer env U Γ A with
    | some p,some q,some (.sort l)=>
      decide (p=A ∧ q=A ∧ l.WF U) && normalZero l
    | _,_,_=>false
  else false

theorem source_irrel_sound (env : VEnv) (U : Nat) (Γ : List VExpr) (A t s : VExpr)
    (h : sourceIrrel env U Γ A t s=true) : env.IsDefEq U Γ t s A := by
  simp only [sourceIrrel,source_irrel,source_prop,source_zero,source_sort,source_type,
    Bool.and_self,↓reduceIte] at h
  split at h
  · cases h
  · split at h
    · rename_i p q l hp hq hl
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨hpt,hqt,hwf⟩,hz⟩ := h
      have tp : env.HasType U Γ t A := hpt ▸ infer_sound hp
      have sp : env.HasType U Γ s A := hqt ▸ infer_sound hq
      have pp := is_prop_sound _ _ _ _ _ (infer_sound hl) hwf hz
      exact .proofIrrel pp tp sp
    · cases h

def enhancedCore (env : VEnv) (U : Nat) (Γ : List VExpr) (A t s : VExpr) : Bool :=
  readSame t s || sourceIrrel env U Γ A t s

theorem enhanced_core_sound (env : VEnv) (U : Nat) (Γ : List VExpr) (A : VExpr) :
    CoreSound env U Γ A (enhancedCore env U Γ A) := by
  intro e f typed h
  simp only [enhancedCore,Bool.or_eq_true] at h
  rcases h with same|irrel
  · exact structural_core_sound _ _ _ _ _ _ typed same
  · exact source_irrel_sound _ _ _ _ _ _ irrel

#print axioms normal_zero_sound
#print axioms is_prop_sound
#print axioms proof_irrel_types
#print axioms source_irrel_sound
#print axioms enhanced_core_sound
end RustCore
