import FinTableBase
import Mathlib.Data.Nat.Init
namespace Peanlib.NatDiagExact
open Peanlib.FinTableBase
abbrev Cancel := ∀ a b:Nat, NLt a.succ b.succ → NLt a b
abbrev Separate := ∀ a b:Nat, NLt a b → (a.succ=b → False) → NLt a.succ b
abbrev Advance := ∀ a b:Nat, NLt a b → NLt a b.succ
abbrev Cert := NPair Cancel (NPair Separate Advance)
theorem cancel (c:Cert) {a b:Nat} (h:a.succ<b.succ):a<b := (nLtIff _ _).mp (fun no=>c (fun p _=>p a b ((nLtIff _ _).mpr h) no))
theorem separate (c:Cert) {a b:Nat} (h:a<b) (he:a.succ≠b):a.succ<b := (nLtIff _ _).mp (fun no=>c (fun _ p=>p (fun q _=>q a b ((nLtIff _ _).mpr h) he no)))
theorem advance (c:Cert) {a b:Nat} (h:a<b):a<b.succ := (nLtIff _ _).mp (fun no=>c (fun _ p=>p (fun _ q=>q a b ((nLtIff _ _).mpr h) no)))
theorem diagonal (c:Cert) (P:Nat→Nat→Prop) (ha:∀ a,P (a+1) (a+1)) (hb:∀ b,P 0 (b+1)) (hd:∀ a b,a<b→P (a+1) b→P a (b+1)→P (a+1) (b+1)) : ∀ a b,a<b→P a b := by
  intro a b h
  induction b generalizing a with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ b ih =>
    induction a with
    | zero => exact hb b
    | succ a ia =>
      have hc:=cancel c h
      apply hd a b hc
      · by_cases he:a.succ=b
        · rw [← he]; exact ha a
        · exact ih a.succ (separate c hc he)
      · exact ia (advance c hc)
end Peanlib.NatDiagExact
#print axioms Peanlib.NatDiagExact.diagonal
