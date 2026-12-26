import Replay
import Mathlib.NumberTheory.SumTwoSquares
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace Peanlib.SumTwoSquares
theorem mulGapLeft (a b x y u v r : Nat)
    (ha : a=x*x+y*y) (hb:b=u*u+v*v) (h:x*u+r=y*v) :
    a*b = r*r+(x*v+y*u)*(x*v+y*u) := by
  apply Decidable.byContradiction
  intro no
  exact Replay.exportedNegative (fun left _ => no (left a b x y u v r ha hb h))
theorem mulGapRight (a b x y u v r : Nat)
    (ha : a=x*x+y*y) (hb:b=u*u+v*v) (h:y*v+r=x*u) :
    a*b = r*r+(x*v+y*u)*(x*v+y*u) := by
  apply Decidable.byContradiction
  intro no
  exact Replay.exportedNegative (fun _ rest => rest (fun right _ => no (right a b x y u v r ha hb h)))
theorem existsGap {x y : Nat} (h : x ≤ y) : ∃ r : Nat, x+r=y := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | step h ih =>
    obtain ⟨r,hr⟩ := ih
    exact ⟨r+1, congrArg Nat.succ hr⟩
theorem sqEq (x : Nat) : Nat.pow x 2=x*x := by
  change (1*x)*x=x*x
  exact congrArg (fun m : Nat => m*x) (Nat.one_mul x)
theorem sumSqEq (x y : Nat) : Nat.pow x 2+Nat.pow y 2=x*x+y*y :=
  (congrArg (fun m=>m+Nat.pow y 2) (sqEq x)).trans (congrArg (fun m=>x*x+m) (sqEq y))
theorem mulExact {a b x y u v : Nat} (ha : a=Nat.pow x 2+Nat.pow y 2) (hb:b=Nat.pow u 2+Nat.pow v 2) :
    ∃ r s : Nat, a*b = Nat.pow r 2+Nat.pow s 2 := by
  have hx : a=x*x+y*y := ha.trans (sumSqEq x y)
  have hy : b=u*u+v*v := hb.trans (sumSqEq u v)
  cases Nat.le_total (x*u) (y*v) with
  | inl l =>
    obtain ⟨r,hg⟩ := existsGap l
    exact ⟨r,x*v+y*u,(mulGapLeft a b x y u v r hx hy hg).trans (sumSqEq r (x*v+y*u)).symm⟩
  | inr l =>
    obtain ⟨r,hg⟩ := existsGap l
    exact ⟨r,x*v+y*u,(mulGapRight a b x y u v r hx hy hg).trans (sumSqEq r (x*v+y*u)).symm⟩
#print axioms mulGapLeft
#print axioms mulGapRight
#print axioms Nat.pow_succ
#print axioms Nat.pow_zero
#print axioms Nat.one_mul
#print axioms Nat.le_total
#print axioms Nat.add_comm
#print axioms existsGap
#print axioms sqEq
#print axioms sumSqEq
#print axioms mulExact
end Peanlib.SumTwoSquares
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Nat.sq_add_sq_mul
  let t ← getConstInfo ``Peanlib.SumTwoSquares.mulExact
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "type mismatch"
  let ax ← collectAxioms ``Peanlib.SumTwoSquares.mulExact
  unless ax.isEmpty do throwError "Axioms: {ax}"
  logInfo "exact zero-axiom: Nat.sq_add_sq_mul"
