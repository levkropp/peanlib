import JacobiSuppNative
import Mathlib.NumberTheory.LegendreSymbol.Basic
namespace Peanlib.ChiSuppSemantic
open Peanlib.ScopeListSum Peanlib.JacobiNative Peanlib.JacobiSuppNative
set_option maxHeartbeats 128000000
theorem oddNEquiv (a:Nat) : Odd a ↔ OddN a := by
  constructor
  · intro h
    obtain ⟨k,hk⟩:=h
    exact ⟨k,hk.trans (congrArg (fun q=>q+1) (Nat.two_mul k))⟩
  · intro h
    obtain ⟨k,hk⟩:=h
    exact ⟨k,hk.trans (congrArg (fun q=>q+1) (Nat.two_mul k).symm)⟩

theorem chi4Decode (n:Nat) (hn:n%2=1) : decode3 (chiCode n 1 5)=ZMod.χ₄ n := by
  rw [ZMod.χ₄_nat_eq_if_mod_four,hn,if_neg (by decide : (1:Nat)≠0)]
  have h2 : (n%8)%2=1 := (Nat.mod_mod_of_dvd n (by decide : 2∣8)).trans hn
  have h4 : n%4=(n%8)%4 := (Nat.mod_mod_of_dvd n (by decide : 4∣8)).symm
  have hbound : n%8<8 := Nat.mod_lt _ (by decide)
  have h8 : n%8=1 ∨ n%8=3 ∨ n%8=5 ∨ n%8=7 := by omega
  rw [h4]
  rcases h8 with h|h|h|h <;> simp [chiCode,decode3,h]

theorem chi8Decode (n:Nat) (hn:n%2=1) : decode3 (chiCode n 1 7)=ZMod.χ₈ n := by
  rw [ZMod.χ₈_nat_eq_if_mod_eight,hn,if_neg (by decide : (1:Nat)≠0)]
  by_cases h1:n%8=1
  · simp [chiCode,decode3,h1]
  · by_cases h7:n%8=7
    · simp [chiCode,decode3,h1,h7]
    · simp [chiCode,decode3,h1,h7]

theorem chi8NegDecode (n:Nat) (hn:n%2=1) : decode3 (chiCode n 1 3)=ZMod.χ₈' n := by
  rw [ZMod.χ₈'_nat_eq_if_mod_eight,hn,if_neg (by decide : (1:Nat)≠0)]
  by_cases h1:n%8=1
  · simp [chiCode,decode3,h1]
  · by_cases h3:n%8=3
    · simp [chiCode,decode3,h1,h3]
    · simp [chiCode,decode3,h1,h3]
end Peanlib.ChiSuppSemantic
#print axioms Peanlib.ChiSuppSemantic.oddNEquiv
#print axioms Peanlib.ChiSuppSemantic.chi4Decode
#print axioms Peanlib.ChiSuppSemantic.chi8Decode
#print axioms Peanlib.ChiSuppSemantic.chi8NegDecode
