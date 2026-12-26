import QRNegTwoFormalLinks
import QRNative
namespace Peanlib.QRNegTwoExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.ZModBridge Peanlib.ZModExtBridge Peanlib.QuadraticHost Peanlib.QRNative
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
abbrev TwoRemainders (p : Nat) := (nRem p 8 1 → False) → nRem p 8 3
abbrev TwoLaw := ∀ p b:Nat, PrimePA p→p≠2→p=b.succ.succ→NPair (SquarePA p b→TwoRemainders p) (TwoRemainders p→SquarePA p b)
theorem checkedNegTwo : TwoLaw := Peanlib.QRNegTwoLinks.exportedNegative
theorem castNegTwo (p:Nat) (h:2<p) : zcast p (p-2) = zneg p (zcast p 2) := by
  have pp:0<p := Nat.lt_trans (Nat.zero_lt_succ _) h
  apply (posValEq _ _ pp).mp
  rw [castVal, posNegVal _ pp, castVal, smallMod pp h]
theorem exists_sq_eq_neg_two_iff (p : Nat) [hp : Fact (factorPrime p)] (hp2 : p≠2) :
    cleanSquare p (zneg p (zcast p 2)) ↔ p % 8 = 1 ∨ p % 8 = 3 := by
  have pp:0<p := Nat.lt_trans (Nat.zero_lt_succ _) (factorPrimeLower _ hp.out)
  have hle:2≤p := factorPrimeLower _ hp.out
  have hlt:2<p := Nat.lt_of_le_of_ne hle (fun e=>hp2 e.symm)
  have hb:p=(p-2).succ.succ := ((Nat.add_comm (p-2) 2).trans (Peanlib.Compare.addSub hle)).symm
  rw [←castNegTwo p hlt]
  constructor
  · intro hs
    match decEq (p%8) 1 with
    | isTrue h => exact Or.inl h
    | isFalse h =>
      apply Or.inr
      apply Eq.symm
      apply (nmodIff _ _ _).mp
      intro reject
      apply checkedNegTwo p (p-2) (primePAFromValue _ hp.out) hp2 hb
      intro forward _
      exact forward (squareNatTo p (p-2) pp hs) (fun hr=>h ((nmodIff _ _ _).mp hr).symm) reject
  · intro h
    apply squareNatFrom p (p-2) pp
    intro reject
    apply checkedNegTwo p (p-2) (primePAFromValue _ hp.out) hp2 hb
    intro _ backward
    apply backward
    · intro h1
      cases h with
      | inl e => exact False.elim (h1 ((nmodIff _ _ _).mpr e.symm))
      | inr e => exact (nmodIff _ _ _).mpr e.symm
    · exact reject
end Peanlib.QRNegTwoExact
#print axioms Peanlib.QRNegTwoExact.checkedNegTwo
#print axioms Peanlib.QRNegTwoExact.castNegTwo
#print axioms Peanlib.QRNegTwoExact.exists_sq_eq_neg_two_iff
