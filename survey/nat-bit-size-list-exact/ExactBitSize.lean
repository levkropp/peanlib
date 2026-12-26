import ExactBinaryDigits
import Mathlib.Data.Nat.Size
namespace Peanlib.BitSizeExact
open Peanlib.BinaryDigitsExact
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384

def sizeStep (n:Nat)
    (rec:(m:Nat)→InvImage (fun x y:Nat=>x<y) bitMeasure m n→Nat) : Nat :=
  if h:n=0 then 0 else (rec (n>>>1) (bitDecrease n h)).succ

def cleanSize : Nat→Nat := WellFounded.Nat.fix bitMeasure sizeStep

theorem goLength (f n:Nat) (h:bitMeasure n<f) :
    (WellFounded.Nat.fix.go bitMeasure cleanBitsStep f n h).length =
      WellFounded.Nat.fix.go bitMeasure sizeStep f n h := by
  induction f generalizing n with
  | zero=>exact False.elim (Nat.not_lt_zero _ h)
  | succ f ih=>
    cases n with
    | zero=>rfl
    | succ n=>
      let hn : n+1≠0 := fun h=>Nat.noConfusion h
      have hd:=bitDecrease (n+1) hn
      exact congrArg Nat.succ (ih ((n+1)>>>1) (Nat.lt_of_lt_of_le hd (Nat.le_of_lt_succ h)))

theorem size_eq_bits_len (n:Nat) : (cleanBits n).length=cleanSize n := by
  unfold cleanBits cleanSize WellFounded.Nat.fix
  exact goLength _ _ _
end Peanlib.BitSizeExact
#print axioms Peanlib.BitSizeExact.cleanSize
#print axioms Peanlib.BitSizeExact.size_eq_bits_len
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let .ok true:=Kernel.isDefEq env {} (mkConst `Nat.size) (mkConst `Peanlib.BitSizeExact.cleanSize) | throwError "clean size not defeq"
  IO.println "whole native Nat.size definitionally equals cleanSize"
