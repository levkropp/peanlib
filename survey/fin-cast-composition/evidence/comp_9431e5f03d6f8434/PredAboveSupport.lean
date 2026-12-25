import Mathlib.Data.Fin.SuccPred
open Lean Elab Command
namespace Peanlib.FinAboveSupport
set_option autoImplicit false
theorem aboveGraph {n : Nat} (p : Fin (n+1)) (i : Fin n) :
    (i.val < p.val → (p.succAbove i).val = i.val) ∧
    (p.val ≤ i.val → (p.succAbove i).val = Nat.succ i.val) := by
  constructor
  · intro h
    unfold Fin.succAbove
    exact congrArg Fin.val (if_pos (show i.castSucc < p from h))
  · intro h
    unfold Fin.succAbove
    exact congrArg Fin.val (if_neg (show ¬ i.castSucc < p from Nat.not_lt_of_ge h))
private theorem predBound {a n : Nat} (h : a < n+1) (hp : 0 < a) : a-1 < n := by
  cases a with
  | zero => exact False.elim (Nat.not_lt_zero 0 hp)
  | succ a => exact Nat.lt_of_succ_lt_succ h
private theorem predAdd {a : Nat} (h : 0<a) : a-1+1=a := by
  cases a with
  | zero => exact False.elim (Nat.not_lt_zero 0 h)
  | succ a => rfl

def predClean {n : Nat} (i : Fin (n+1)) (h : 0 < i.val) : Fin n := ⟨i.val-1,predBound i.isLt h⟩
theorem predCleanPositive {n : Nat} (i : Fin (n+1)) (h : i ≠ (⟨0,Nat.zero_lt_succ n⟩ : Fin (n+1))) : 0<i.val := Nat.pos_of_ne_zero (fun e => h (Fin.eq_of_val_eq e))

def predAboveClean {n : Nat} (p : Fin n) (i : Fin (n+1)) : Fin n :=
  if h : p.castSucc < i then predClean i (Nat.lt_of_le_of_lt (Nat.zero_le p.val) h)
  else ⟨i.val,Nat.lt_of_le_of_lt (Nat.le_of_not_gt h) p.isLt⟩
theorem predCleanGraph {n : Nat} (i : Fin (n+1)) (h : 0<i.val) : (predClean i h).val + 1 = i.val := predAdd h

theorem predAboveGraph {n : Nat} (p : Fin n) (i : Fin (n+1)) :
    (p.val < i.val → (predAboveClean p i).val + 1 = i.val) ∧
    (i.val ≤ p.val → (predAboveClean p i).val = i.val) := by
  constructor
  · intro h
    unfold predAboveClean
    rw [dif_pos (show p.castSucc < i from h)]
    exact predAdd (Nat.lt_of_le_of_lt (Nat.zero_le p.val) h)
  · intro h
    unfold predAboveClean
    rw [dif_neg (show ¬p.castSucc < i from Nat.not_lt_of_ge h)]
end Peanlib.FinAboveSupport
#print axioms Peanlib.FinAboveSupport.aboveGraph
#print axioms Peanlib.FinAboveSupport.predClean
#print axioms Peanlib.FinAboveSupport.predCleanPositive
#print axioms Peanlib.FinAboveSupport.predAboveClean
#print axioms Peanlib.FinAboveSupport.predCleanGraph
#print axioms Peanlib.FinAboveSupport.predAboveGraph
run_cmd liftTermElabM do
  let env ← getEnv
  let .ok true := Kernel.isDefEq env {} (mkConst `Fin.predAbove) (mkConst `Peanlib.FinAboveSupport.predAboveClean) | throwError "predAbove clean view not defeq"
  IO.println "predAbove variable function defeq"