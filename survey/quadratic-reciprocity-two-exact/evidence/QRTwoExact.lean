import QRTwoFormalLinks
import QRNative
namespace Peanlib.QRTwoExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.ZModBridge Peanlib.ZModExtBridge Peanlib.QuadraticHost Peanlib.QRNative
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
abbrev TwoRemainders (p : Nat) := (nRem p 8 1 → False) → nRem p 8 7
abbrev TwoLaw := ∀ p:Nat, PrimePA p→p≠2→NPair (SquarePA p 2→TwoRemainders p) (TwoRemainders p→SquarePA p 2)
theorem checkedTwo : TwoLaw := Peanlib.QRTwoLinks.exportedNegative
theorem exists_sq_eq_two_iff (p : Nat) [hp : Fact (factorPrime p)] (hp2 : p≠2) :
    cleanSquare p (zcast p 2) ↔ p % 8 = 1 ∨ p % 8 = 7 := by
  have pp:0<p := Nat.lt_trans (Nat.zero_lt_succ _) (factorPrimeLower _ hp.out)
  constructor
  · intro hs
    match decEq (p%8) 1 with
    | isTrue h => exact Or.inl h
    | isFalse h =>
      apply Or.inr
      apply Eq.symm
      apply (nmodIff _ _ _).mp
      intro reject
      apply checkedTwo p (primePAFromValue _ hp.out) hp2
      intro forward _
      exact forward (squareNatTo p 2 pp hs) (fun hr=>h ((nmodIff _ _ _).mp hr).symm) reject
  · intro h
    apply squareNatFrom p 2 pp
    intro reject
    apply checkedTwo p (primePAFromValue _ hp.out) hp2
    intro _ backward
    apply backward
    · intro h1
      cases h with
      | inl e => exact False.elim (h1 ((nmodIff _ _ _).mpr e.symm))
      | inr e => exact (nmodIff _ _ _).mpr e.symm
    · exact reject
end Peanlib.QRTwoExact
#print axioms Peanlib.QRTwoExact.checkedTwo
#print axioms Peanlib.QRTwoExact.exists_sq_eq_two_iff
