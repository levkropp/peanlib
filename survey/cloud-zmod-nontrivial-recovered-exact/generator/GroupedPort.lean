import Arithmetic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Cast.NeZero
namespace Peanlib.CloudZModNontrivial

theorem nontrivial : ∀ (n:Nat) [Fact (1<n)], Nontrivial (ZMod n) := by
  intro n h
  have cert := Replay.arithmetic.1 n h.out
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ cert.1)
  | succ n =>
    let x : Fin n.succ := ⟨0,cert.1⟩
    let y : Fin n.succ := ⟨1,cert.2.1⟩
    exact ⟨⟨x,y,fun hxy=>cert.2.2 (congrArg Fin.val hxy)⟩⟩
theorem nontrivialZero : Nontrivial (ZMod 0) :=
  ⟨⟨Int.ofNat 0,Int.ofNat 1,fun h=>Replay.arithmetic.2.1 (congrArg Int.natAbs h)⟩⟩
theorem nonzeroOneLe : ∀ {n:Nat} [@NeZero Nat ⟨0⟩ n], 1≤n := by
  intro n h
  exact Replay.arithmetic.2.2 n h.out
end Peanlib.CloudZModNontrivial
#print axioms Peanlib.CloudZModNontrivial.nontrivial
#print axioms Peanlib.CloudZModNontrivial.nontrivialZero
#print axioms Peanlib.CloudZModNontrivial.nonzeroOneLe

#print axioms NeZero.out
#print axioms NeZero
#print axioms Replay.arithmetic
