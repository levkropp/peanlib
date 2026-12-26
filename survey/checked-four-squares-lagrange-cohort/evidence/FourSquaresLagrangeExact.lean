import FourSquaresLagrangeFormal
import QuadraticHost
import Mathlib.NumberTheory.SumFourSquares
import Lean.Util.CollectAxioms
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
namespace Peanlib.FourSquaresLagrangeExact
open Peanlib.Compare Peanlib.QuadraticHost Peanlib.ScopeListSum
def norm (a b c d:Nat) := a*a+b*b+c*c+d*d
def Rep (n:Nat) := ∃ a b c d:Nat,norm a b c d=n
theorem selfLeSq (a:Nat) : a≤a*a := by
  cases a with
  | zero => exact Nat.le_refl _
  | succ a => exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
theorem repBounds {a b c d n:Nat} (e:norm a b c d=n) : a≤n ∧ b≤n ∧ c≤n ∧ d≤n := by
  unfold norm at e
  exact ⟨e ▸ Nat.le_trans (selfLeSq a) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))),
    e ▸ Nat.le_trans (selfLeSq b) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))),
    e ▸ Nat.le_trans (selfLeSq c) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)),
    e ▸ Nat.le_trans (selfLeSq d) (Nat.le_add_left _ _)⟩
theorem repStable (n:Nat) : (¬¬Rep n)→Rep n := by
  intro h
  let Pd (a b c:Nat) := ∃ d,d≤n ∧ norm a b c d=n
  let Pc (a b:Nat) := ∃ c,c≤n ∧ Pd a b c
  let Pb (a:Nat) := ∃ b,b≤n ∧ Pc a b
  let dd : Decidable (∃ a,a≤n ∧ Pb a) := boundedDec Pb (fun a=>boundedDec (Pc a)
    (fun b=>boundedDec (Pd a b) (fun c=>boundedDec (fun d=>norm a b c d=n) (fun _=>Nat.decEq _ _) n) n) n) n
  have e : ∃ a,a≤n ∧ Pb a := by
    apply @Decidable.byContradiction _ dd
    intro deny
    apply h
    intro H
    obtain ⟨a,b,c,d,e⟩:=H
    have bounds:=repBounds e
    exact deny ⟨a,bounds.1,b,bounds.2.1,c,bounds.2.2.1,d,bounds.2.2.2,e⟩
  obtain ⟨a,_,b,_,c,_,d,_,e⟩:=e
  exact ⟨a,b,c,d,e⟩
def normPow (a b c d:Nat) := Nat.pow a 2+Nat.pow b 2+Nat.pow c 2+Nat.pow d 2
theorem sqEq (a:Nat) : Nat.pow a 2=a*a := congrArg (fun m:Nat=>m*a) (Nat.one_mul a)
theorem normEq (a b c d:Nat) : normPow a b c d=norm a b c d := by
  unfold normPow norm
  rw [sqEq a,sqEq b,sqEq c,sqEq d]
theorem exact_prime {p:Nat} (hp:factorPrime p) : ∃ a b c d:Nat,normPow a b c d=p := by
  have H:Rep p := by
    apply repStable
    intro deny
    exact Peanlib.FourSquaresLagrangeFormal.exportedNegative (fun l _=>l p (primePAFromValue p hp)
      (fun a ha=>ha (fun b hb=>hb (fun c hc=>hc (fun d e=>deny ⟨a,b,c,d,e⟩)))))
  obtain ⟨a,b,c,d,e⟩:=H
  exact ⟨a,b,c,d,(normEq _ _ _ _).trans e⟩
theorem exact_all (n:Nat) : ∃ a b c d:Nat,normPow a b c d=n := by
  have H:Rep n := by
    apply repStable
    intro deny
    exact Peanlib.FourSquaresLagrangeFormal.exportedNegative (fun _ r=>r n
      (fun a ha=>ha (fun b hb=>hb (fun c hc=>hc (fun d e=>deny ⟨a,b,c,d,e⟩)))))
  obtain ⟨a,b,c,d,e⟩:=H
  exact ⟨a,b,c,d,(normEq _ _ _ _).trans e⟩
end Peanlib.FourSquaresLagrangeExact
#print axioms Peanlib.FourSquaresLagrangeExact.repStable
#print axioms Peanlib.FourSquaresLagrangeExact.exact_prime
#print axioms Peanlib.FourSquaresLagrangeExact.exact_all
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  for (source,proof) in [(`Nat.Prime.sum_four_squares,`Peanlib.FourSquaresLagrangeExact.exact_prime),(`Nat.sum_four_squares,`Peanlib.FourSquaresLagrangeExact.exact_all)] do
    let s ← getConstInfo source
    let t ← getConstInfo proof
    let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "type mismatch {source}: {s.type} vs {t.type}"
    let ax ← collectAxioms proof
    unless ax.isEmpty do throwError "Axioms {source}: {ax}"
    logInfo m!"exact zero-axiom: {source}"
