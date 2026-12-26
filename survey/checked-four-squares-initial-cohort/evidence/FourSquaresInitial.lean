import Replay
import QuadraticHost
import Mathlib.NumberTheory.SumFourSquares
import Lean.Util.CollectAxioms
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
namespace Peanlib.FourSquaresInitial
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.QuadraticHost
def Initial (p:Nat) : Prop := ∃ a b k:Nat,0<k ∧ k<p ∧ a*a+b*b+1=k*p
theorem selfLeSq (a:Nat) : a≤a*a := by
  cases a with
  | zero => exact Nat.le_refl _
  | succ a => exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
theorem initialStable (p:Nat) : (¬¬Initial p)→Initial p := by
  intro h
  let P (a b k:Nat) : Prop := 0<k ∧ k<p ∧ a*a+b*b+1=k*p
  let bound:=p*p
  let Pk (a b:Nat) : Prop := ∃ k,k≤p ∧ P a b k
  let Pb (a:Nat) : Prop := ∃ b,b≤bound ∧ Pk a b
  let dec : Decidable (∃ a,a≤bound ∧ Pb a) :=
    boundedDec Pb (fun a=>boundedDec (Pk a) (fun b=>boundedDec (P a b) (fun k=>inferInstanceAs (Decidable (0<k ∧ k<p ∧ a*a+b*b+1=k*p))) p) bound) bound
  have e : ∃ a,a≤bound ∧ Pb a := by
    apply @Decidable.byContradiction _ dec
    intro no
    apply h
    intro H
    obtain ⟨a,b,k,hk,hp,e⟩:=H
    have kmul : k*p≤bound := Nat.mul_le_mul_right p (Nat.le_of_lt hp)
    have an : a≤a*a+b*b+1 := Nat.le_trans (selfLeSq a) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))
    have bn : b≤a*a+b*b+1 := Nat.le_trans (selfLeSq b) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _))
    exact no ⟨a,Nat.le_trans (e ▸ an) kmul,b,Nat.le_trans (e ▸ bn) kmul,k,Nat.le_of_lt hp,hk,hp,e⟩
  obtain ⟨a,_,b,_,k,_,hk,hp,e⟩:=e
  exact ⟨a,b,k,hk,hp,e⟩
theorem sqEq (x:Nat) : Nat.pow x 2=x*x := congrArg (fun n:Nat=>n*x) (Nat.one_mul x)
theorem exact (p:Nat) [hp : Fact (factorPrime p)] :
    ∃ a b k:Nat,0<k ∧ k<p ∧ Nat.pow a 2+Nat.pow b 2+1=k*p := by
  have H : Initial p := by
    apply initialStable
    intro deny
    exact Replay.exportedNegative p (primePAFromValue p hp.out) (fun a ha=>ha (fun b hb=>hb (fun k hk=>hk (fun pos rest=>rest (fun lt e=>deny ⟨a,b,k,(nltIff 0 k).mp pos,(nltIff k p).mp lt,e⟩)))))
  obtain ⟨a,b,k,hk,hp,e⟩:=H
  exact ⟨a,b,k,hk,hp,(congrArg (fun n:Nat=>n+Nat.pow b 2+1) (sqEq a)).trans ((congrArg (fun n:Nat=>a*a+n+1) (sqEq b)).trans e)⟩
end Peanlib.FourSquaresInitial
#print axioms Peanlib.FourSquaresInitial.initialStable
#print axioms Peanlib.FourSquaresInitial.exact
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.exists_sq_add_sq_add_one_eq_mul
  let t ← getConstInfo ``Peanlib.FourSquaresInitial.exact
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "type mismatch {s.type} vs {t.type}"
  let ax ← collectAxioms ``Peanlib.FourSquaresInitial.exact
  unless ax.isEmpty do throwError "Axioms {ax}"
  logInfo "exact zero-axiom: Int.exists_sq_add_sq_add_one_eq_mul"
