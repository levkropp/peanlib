import DefEqStep
namespace RustSame
open Lean4Lean RustMemo
set_option maxHeartbeats 8000000

inductive EqReach (db : Readback) (env : VEnv) (U : Nat) (Γ : List VExpr) (A : VExpr)
    (core : VExpr→VExpr→Bool) : EqState→Prop where
  | empty (bits : Nat) : EqReach db env U Γ A core (EqState.empty bits)
  | step {s next : EqState} {e f : VExpr} {most t u : Nat} {bt bu : Bool} {ht hu : UInt64} :
      EqReach db env U Γ A core s→db t=some e→db u=some f→env.HasType U Γ e A→
      defeqStep db core s most t u bt bu ht hu=some next→EqReach db env U Γ A core next

theorem eq_reachable_valid (db : Readback) (env : VEnv) (U : Nat) (Γ : List VExpr) (A : VExpr)
    (core : VExpr→VExpr→Bool) (s : EqState) (hc : CoreSound env U Γ A core)
    (r : EqReach db env U Γ A core s) : EqStateValid db env U Γ A s := by
  induction r with
  | empty => exact ⟨.empty,.empty _ _ _⟩
  | step _ he hf typed h ih => exact (defeq_step_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih he hf typed hc h).2

theorem structural_reachable_sound (db : Readback) (env : VEnv) (U : Nat) (Γ : List VExpr) (A e f : VExpr)
    (s next : EqState) (most t u : Nat) (bt bu : Bool) (ht hu : UInt64)
    (r : EqReach db env U Γ A readSame s) (he : db t=some e) (hf : db u=some f)
    (typed : env.HasType U Γ e A)
    (h : defeqStep db readSame s most t u bt bu ht hu=some next) :
    env.IsDefEq U Γ e f A ∧ EqReach db env U Γ A readSame next :=
  ⟨(structural_defeq_step_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (eq_reachable_valid _ _ _ _ _ _ _ (structural_core_sound _ _ _ _) r) he hf typed h).1,
    .step r he hf typed h⟩

#print axioms eq_reachable_valid
#print axioms structural_reachable_sound
end RustSame
