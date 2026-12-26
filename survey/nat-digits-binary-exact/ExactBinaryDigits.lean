import ExactDigitRecurrence
import BitOddPAExact
import BitLogPAExact
import Mathlib.Data.Nat.Digits.Lemmas
import Lean
namespace Peanlib.BinaryDigitsExact
open Peanlib.ScopeListSum Peanlib.DigitRecurrenceExact
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384

def bitMeasure (n:Nat) : Nat := if n=0 then 0 else n.log2.succ

theorem bitDecrease (n:Nat) (hn:n≠0) : bitMeasure (n>>>1)<bitMeasure n := by
  unfold bitMeasure
  rw [if_neg hn]
  by_cases q:n>>>1=0
  · rw [if_pos q];exact Nat.succ_pos _
  · rw [if_neg q, BitLogPA.StructuralExtra.exact q]
    exact Nat.lt_succ_self _

def cleanBitsStep (n:Nat)
    (rec:(m:Nat)→InvImage (fun x y:Nat=>x<y) bitMeasure m n→List Bool) : List Bool :=
  if h:n=0 then [] else BitOddPA.BitView.cleanBodd n :: rec (n>>>1) (bitDecrease n h)
def cleanBits : Nat→List Bool := WellFounded.Nat.fix bitMeasure cleanBitsStep

theorem bitsGoCongr (f g n:Nat) (h1:bitMeasure n<f) (h2:bitMeasure n<g) :
    WellFounded.Nat.fix.go bitMeasure cleanBitsStep f n h1 =
    WellFounded.Nat.fix.go bitMeasure cleanBitsStep g n h2 := by
  induction f generalizing g n with
  | zero=>exact False.elim (Nat.not_lt_zero _ h1)
  | succ f ih=>cases g with
    | zero=>exact False.elim (Nat.not_lt_zero _ h2)
    | succ g=>cases n with
      | zero=>rfl
      | succ n=>
        have hd:=bitDecrease (n+1) (fun h=>Nat.noConfusion h)
        exact congrArg (List.cons (BitOddPA.BitView.cleanBodd (n+1)))
          (ih g ((n+1)>>>1) (Nat.lt_of_lt_of_le hd (Nat.le_of_lt_succ h1)) (Nat.lt_of_lt_of_le hd (Nat.le_of_lt_succ h2)))

theorem bitsFuel (fuel n:Nat) (h:bitMeasure n<fuel) :
    cleanBits n=WellFounded.Nat.fix.go bitMeasure cleanBitsStep fuel n h := by
  unfold cleanBits WellFounded.Nat.fix
  exact bitsGoCongr _ _ _ _ _

theorem bitsStepEq (n:Nat) (hn:n≠0) :
    cleanBits n=BitOddPA.BitView.cleanBodd n::cleanBits (n>>>1) := by
  cases n with
  | zero=>exact False.elim (hn rfl)
  | succ n=>
    have hd:=bitDecrease (n+1) hn
    have h:=bitsFuel ((bitMeasure (n+1))+1) (n+1) (Nat.lt_succ_self _)
    exact h.trans (congrArg (List.cons (BitOddPA.BitView.cleanBodd (n+1))) (bitsFuel _ _ hd).symm)

theorem boolNat (b:Bool) : (cond b 1 0)=b.toNat := by cases b <;> rfl

theorem digits_two_eq_bits (n:Nat) : cleanDigits 2 n=(cleanBits n).map (fun b:Bool=>cond b 1 0) := by
  induction n using Nat.strongRecOn with
  | ind n ih=>
    by_cases hn:n=0
    · subst n;rfl
    · have hd:=digitDecrease (Nat.le_refl 2) (Nat.pos_of_ne_zero hn)
      have db:n%2=(cond (BitOddPA.BitView.cleanBodd n) 1 0) :=
        (BitOddPA.StructuralExtra.exact n).trans (boolNat _).symm
      calc
        cleanDigits 2 n=n%2::cleanDigits 2 (n/2):=stepCF (Nat.le_refl 2) (Nat.pos_of_ne_zero hn)
        _=(cond (BitOddPA.BitView.cleanBodd n) 1 0)::(cleanBits (n>>>1)).map (fun b:Bool=>cond b 1 0):=
          congrArg₂ List.cons db (ih (n/2) hd)
        _=(cleanBits n).map (fun b:Bool=>cond b 1 0):=
          congrArg (List.map (fun b:Bool=>cond b 1 0)) (bitsStepEq n hn).symm
end Peanlib.BinaryDigitsExact
#print axioms Peanlib.BinaryDigitsExact.cleanBits
#print axioms Peanlib.BinaryDigitsExact.digits_two_eq_bits
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let .ok true:=Kernel.isDefEq env {} (mkConst `Nat.bits) (mkConst `Peanlib.BinaryDigitsExact.cleanBits) | throwError "clean bits not defeq"
  IO.println "whole native Nat.bits definitionally equals cleanBits"
