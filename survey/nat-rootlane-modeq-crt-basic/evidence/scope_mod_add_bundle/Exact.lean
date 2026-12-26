import Replay
import GraphHost
import Mathlib.Data.Nat.ModEq
namespace Peanlib.CRTArit
open Peanlib.Compare
theorem addModCarry : ∀ (a b c:Nat), (a+b)%c+(if c≤a%c+b%c then c else 0)=a%c+b%c := by
  intro a b c
  cases c with
  | zero =>
    rw [modZero a,modZero b,modZero (a+b),if_pos (Nat.zero_le _),Nat.add_zero]
  | succ m =>
    let c := m+1
    have hc : 0<c := Nat.succ_pos m
    change (a+b)%c+(if c≤a%c+b%c then c else 0)=a%c+b%c
    cases Nat.decLe c (a%c+b%c) with
    | isTrue H =>
      rw [if_pos H,Nat.add_comm ((a+b)%c)]
      apply Decidable.byContradiction
      intro deny
      apply Replay.exportedNegative
      intro nc carry
      exact deny (carry a b c (a/c) (b/c) ((a+b)/c) (a%c) (b%c) ((a+b)%c) (splitNat hc a) (splitNat hc b) (splitNat hc (a+b)) ((nltIff _ _).mpr (Nat.mod_lt _ hc)) ((nltIff _ _).mpr (Nat.mod_lt _ hc)) ((nltIff _ _).mpr (Nat.mod_lt _ hc)) ((nleIff _ _).mpr H))
    | isFalse H =>
      rw [if_neg H,Nat.add_zero]
      apply Decidable.byContradiction
      intro deny
      apply Replay.exportedNegative
      intro nc carry
      exact deny (nc a b c (a/c) (b/c) ((a+b)/c) (a%c) (b%c) ((a+b)%c) (splitNat hc a) (splitNat hc b) (splitNat hc (a+b)) ((nltIff _ _).mpr (Nat.mod_lt _ hc)) ((nltIff _ _).mpr (Nat.mod_lt _ hc)) ((nltIff _ _).mpr (Nat.mod_lt _ hc)) ((nltIff _ _).mpr (Nat.lt_of_not_ge H)))
end Peanlib.CRTArit
#print axioms Peanlib.CRTArit.addModCarry
