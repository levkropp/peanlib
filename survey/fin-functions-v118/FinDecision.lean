import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinDecision
theorem splitLT {p : Nat → Prop} (n:Nat) : (∃m, m<n ∧ p m) ∨ p n ↔ ∃m, m<n+1 ∧ p m := by
  constructor
  · intro h
    cases h with
    | inl h =>
      obtain ⟨m,hm,hp⟩ := h
      exact ⟨m,Nat.lt_trans hm (Nat.lt_succ_self n),hp⟩
    | inr h => exact ⟨n,Nat.lt_succ_self n,h⟩
  · intro ⟨m,hm,hp⟩
    have hle := Nat.le_of_lt_succ hm
    by_cases he : m=n
    · exact Or.inr (Eq.mp (congrArg p he) hp)
    · exact Or.inl ⟨m,Nat.lt_of_le_of_ne hle he,hp⟩
@[instance_reducible] noncomputable def existsLT {p : Nat → Prop} [h:DecidablePred p] : DecidablePred fun n => ∃m:Nat, m<n ∧ p m
  | 0 => isFalse (fun ⟨m,hm,_⟩ => Nat.not_lt_zero m hm)
  | n+1 => @decidable_of_decidable_of_iff _ _ (@instDecidableOr _ _ (existsLT (p:=p) n) (h n)) (splitLT n)
noncomputable def existsFin {n:Nat} (P:Fin n→Prop) [DecidablePred P] : Decidable (∃i,P i) :=
  @decidable_of_iff (∃ i,P i) (∃k, k<n ∧ ((h:k<n)→P ⟨k,h⟩))
    ⟨fun ⟨k,a⟩=>⟨⟨k,a.1⟩,a.2 a.1⟩,fun ⟨i,e⟩=>⟨i.val,i.isLt,fun _=>e⟩⟩ (existsLT n)
end Peanlib.FinDecision
#print axioms Peanlib.FinDecision.existsLT
#print axioms Peanlib.FinDecision.existsFin
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let .ok true := Kernel.isDefEq env {} (mkConst `Nat.decidableExistsFin) (mkConst `Peanlib.FinDecision.existsFin) | throwError "kernel rejected Fin existence decision"
  IO.println "kernel Fin existence decision definitional identity"
