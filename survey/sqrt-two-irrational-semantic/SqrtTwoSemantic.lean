import Replay
import Mathlib.NumberTheory.Real.Irrational

namespace Peanlib.SqrtTwoSemantic

abbrev RawSqrtTwo : Prop := Irrational (Real.sqrt (2:ℝ))
abbrev CodedSqrtTwo : Prop := ∀ k : Nat, k*k≠2

theorem rawToCoded (raw : RawSqrtTwo) : CodedSqrtTwo := by
  intro k H
  have noSquare : ¬IsSquare (2:Nat) := (irrational_sqrt_ofNat_iff (n:=2)).mp raw
  exact noSquare ⟨k,H.symm⟩

theorem codedToRaw (coded : CodedSqrtTwo) : RawSqrtTwo := by
  apply (irrational_sqrt_ofNat_iff (n:=2)).mpr
  intro H
  obtain ⟨k,e⟩ := H
  exact coded k e.symm

theorem codedTarget : CodedSqrtTwo := Replay.exportedNegative

theorem closedSemanticEquivalence : RawSqrtTwo ↔ CodedSqrtTwo :=
  ⟨rawToCoded,codedToRaw⟩

end Peanlib.SqrtTwoSemantic

#print axioms Peanlib.SqrtTwoSemantic.rawToCoded
#print axioms Peanlib.SqrtTwoSemantic.codedToRaw
#print axioms Peanlib.SqrtTwoSemantic.codedTarget
#print axioms Peanlib.SqrtTwoSemantic.closedSemanticEquivalence
