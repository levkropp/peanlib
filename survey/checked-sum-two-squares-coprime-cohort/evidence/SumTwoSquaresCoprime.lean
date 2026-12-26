import Replay
import SumTwoSquaresRootView
import Lean.Util.CollectAxioms
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
namespace Peanlib.SumTwoSquaresCoprime
open Peanlib.Compare Peanlib.QuadraticHost Peanlib.ZModBridge Peanlib.ZModExtBridge Peanlib.SumTwoSquaresRootView
theorem sqEq (x : Nat) : Nat.pow x 2=x*x :=
  congrArg (fun m : Nat=>m*x) (Nat.one_mul x)
theorem powSumEq (x y : Nat) : Nat.pow x 2+Nat.pow y 2=x*x+y*y :=
  (congrArg (fun m=>m+Nat.pow y 2) (sqEq x)).trans (congrArg (fun m=>x*x+m) (sqEq y))
theorem exact_nat {n x y : Nat} (h : n=Nat.pow x 2+Nat.pow y 2) (hc : Nat.Coprime x y) :
    cleanSquare n (zneg n (zone n)) := by
  apply rootFrom
  intro deny
  exact Replay.exportedNegative (fun l _=>l n x y (h.trans (powSumEq x y)) ((nCoprimeIff x y).mpr hc) deny)
end Peanlib.SumTwoSquaresCoprime
#print axioms Peanlib.SumTwoSquaresCoprime.exact_nat
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime
  let t ← getConstInfo ``Peanlib.SumTwoSquaresCoprime.exact_nat
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "type mismatch {s.type} vs {t.type}"
  let ax ← collectAxioms ``Peanlib.SumTwoSquaresCoprime.exact_nat
  unless ax.isEmpty do throwError "Axioms {ax}"
  logInfo "exact zero-axiom: ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime"
