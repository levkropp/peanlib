import QuotFixtureProof
import BulkBeta
namespace RustQuot
open Lean4Lean RustRec RustApp RustCore RustEval RustIota RestrictedDependent
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

/-- Checked cold bulk head-beta step: the pinned source model supplies the
candidate and independently typed sequential beta must agree exactly. -/
def checkedBulk (env : VEnv) (U : Nat) (Γ : List VExpr) (A e : VExpr) : Option VExpr := do
  let (f,rev) := rawSpine e
  let args := rev.reverse
  let n := peelCount f args
  if n=0 then none else
  let candidate ← sourceBulkBeta f .id args
  let typed ← betaMany env U Γ A n e
  if candidate=typed then some candidate else none

theorem checked_bulk_sound (env : VEnv) (U : Nat) (Γ : List VExpr) (A e out : VExpr)
    (h : checkedBulk env U Γ A e=some out) : env.IsDefEq U Γ e out A := by
  unfold checkedBulk at h
  split at h
  rename_i f rev heq
  by_cases hn : peelCount f rev.reverse=0
  · simp [hn] at h
  · simp [hn] at h
    obtain ⟨c,hc,t,ht,hct,hco⟩ := h
    subst out
    exact hct ▸ beta_many_sound _ _ _ _ _ _ _ ht

theorem checked_bulk_source (env : VEnv) (U : Nat) (Γ : List VExpr) (A e out : VExpr)
    (h : checkedBulk env U Γ A e=some out) :
    let (f,rev) := rawSpine e
    0 < peelCount f rev.reverse ∧
    sourceBulkBeta f .id rev.reverse=some out ∧
    betaMany env U Γ A (peelCount f rev.reverse) e=some out := by
  unfold checkedBulk at h
  split at h
  rename_i f rev heq
  by_cases hn : peelCount f rev.reverse=0
  · simp [hn] at h
  · simp [hn,Option.bind_eq_some_iff] at h
    obtain ⟨c,hc,t,ht,hct,hco⟩ := h
    subst out
    exact ⟨Nat.pos_of_ne_zero hn,hc,hct ▸ ht⟩

def ctorShape (e : VExpr) : Bool :=
  match (rawSpine e).1,(rawSpine e).2.reverse with
  | .const `Quot.mk [_],[_,_,_]=>true
  | _,_=>false

theorem ctor_shape_exact (e : VExpr) (h : ctorShape e=true) :
    ∃ l alpha rel a, e=apps (.const `Quot.mk [l]) [alpha,rel,a] := by
  have hr:=raw_spine_exact e
  unfold ctorShape at h
  split at h
  · rename_i l alpha rel a hf ha
    rw [hf,ha] at hr
    exact ⟨l,alpha,rel,a,hr.symm⟩
  · cases h

/-- Bounded constructor-directed weak-head normalization on the cold
lambda-only source branch. Unsupported heads fail rather than reduce. -/
def ctorWhnf (env : VEnv) (U : Nat) (Γ : List VExpr) (A : VExpr) :
    Nat → VExpr → Option VExpr
  | fuel,e =>
    if ctorShape e then
      if infer env U Γ e=some A then some e else none
    else match fuel with
      | 0 => none
      | n+1 => (checkedBulk env U Γ A e).bind (ctorWhnf env U Γ A n)

theorem ctor_whnf_sound (env : VEnv) (U : Nat) (Γ : List VExpr) (A e out : VExpr)
    (fuel : Nat) (h : ctorWhnf env U Γ A fuel e=some out) :
    env.IsDefEq U Γ e out A ∧ ∃ l alpha rel a, out=apps (.const `Quot.mk [l]) [alpha,rel,a] := by
  induction fuel generalizing e with
  | zero =>
    simp only [ctorWhnf] at h
    split at h
    · rename_i hs
      split at h
      · rename_i ht
        cases h
        exact ⟨infer_sound ht,ctor_shape_exact _ hs⟩
      · cases h
    · cases h
  | succ n ih =>
    simp only [ctorWhnf] at h
    split at h
    · rename_i hs
      split at h
      · rename_i ht
        cases h
        exact ⟨infer_sound ht,ctor_shape_exact _ hs⟩
      · cases h
    · rw [Option.bind_eq_some_iff] at h
      obtain ⟨mid,hm,hr⟩:=h
      obtain ⟨he,hs⟩:=ih _ hr
      exact ⟨.trans (checked_bulk_sound _ _ _ _ _ _ hm) he,hs⟩

/-- Every successful bounded normalization yields a raw cold-source path;
the terminal constructor check cannot be replaced by arbitrary type equality. -/
inductive ColdPath (env : VEnv) (U : Nat) (Γ : List VExpr) (A : VExpr) :
    Nat → VExpr → VExpr → Prop where
  | done {fuel e} : ctorShape e=true → infer env U Γ e=some A →
      ColdPath env U Γ A fuel e e
  | step {fuel e mid out} :
      ctorShape e=false → checkedBulk env U Γ A e=some mid →
      ColdPath env U Γ A fuel mid out → ColdPath env U Γ A (fuel+1) e out

theorem ctor_whnf_trace (env : VEnv) (U : Nat) (Γ : List VExpr) (A e out : VExpr)
    (fuel : Nat) (h : ctorWhnf env U Γ A fuel e=some out) :
    ColdPath env U Γ A fuel e out := by
  induction fuel generalizing e with
  | zero =>
    simp only [ctorWhnf] at h
    split at h
    · rename_i hs
      split at h
      · rename_i ht
        cases h
        exact .done hs ht
      · cases h
    · cases h
  | succ n ih =>
    simp only [ctorWhnf] at h
    split at h
    · rename_i hs
      split at h
      · rename_i ht
        cases h
        exact .done hs ht
      · cases h
    · rename_i hs
      rw [Option.bind_eq_some_iff] at h
      obtain ⟨mid,hm,hr⟩:=h
      exact .step (Bool.eq_false_iff.mpr hs) hm (ih _ hr)

theorem cold_path_replay (env : VEnv) (U : Nat) (Γ : List VExpr) (A e out : VExpr)
    (fuel : Nat) (h : ColdPath env U Γ A fuel e out) :
    ctorWhnf env U Γ A fuel e=some out := by
  induction h with
  | @done fuel e hs ht => cases fuel <;> simp [ctorWhnf,hs,ht]
  | step hs hm _ ih => simp [ctorWhnf,hs,hm,ih]

#print axioms ctor_whnf_trace
#print axioms cold_path_replay

def majorFixture : VExpr := apps (.const `Quot.mk [u]) [b 5,b 4,b 0]
def majorType : VExpr := apps (.const `Quot [u]) [b 5,b 4]
def majorRedex : VExpr := .app (.lam majorType (b 0)) majorFixture
def nestedMajor : VExpr := .app (.lam majorType (b 0)) majorRedex

theorem concrete_major : ctorWhnf quotEnv 2 liftCtx majorType 1 majorRedex=some majorFixture := by decide
theorem concrete_nested_major : ctorWhnf quotEnv 2 liftCtx majorType 2 nestedMajor=some majorFixture := by decide
theorem insufficient_major_fuel : ctorWhnf quotEnv 2 liftCtx majorType 1 nestedMajor=none := by decide
theorem wrong_major_type : ctorWhnf quotEnv 2 liftCtx (b 3) 2 nestedMajor=none := by decide
theorem raw_major_rejected : ctorWhnf quotEnv 2 liftCtx majorType 2 (b 0)=none := by decide

theorem actual_normalized_major_eq : quotEnv.IsDefEq 2 liftCtx nestedMajor majorFixture majorType :=
  (ctor_whnf_sound _ _ _ _ _ _ _ concrete_nested_major).1

#print axioms concrete_major
#print axioms concrete_nested_major
#print axioms insufficient_major_fuel
#print axioms wrong_major_type
#print axioms raw_major_rejected
#print axioms actual_normalized_major_eq
#print axioms checked_bulk_source
#print axioms checked_bulk_sound
#print axioms ctor_shape_exact
#print axioms ctor_whnf_sound
end RustQuot
