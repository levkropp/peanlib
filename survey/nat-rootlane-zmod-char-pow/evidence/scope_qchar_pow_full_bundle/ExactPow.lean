import ExactNat
namespace Peanlib.ModCharPowExact
open Peanlib.Compare Peanlib.ModChar Peanlib.ModCharExact
theorem halfQuotient (n:Nat) : n/2=2*(n/4)+(n%4)/2 := by
  apply Decidable.byContradiction
  intro deny
  apply Replay.exportedNegative
  intro previous pair
  apply pair
  intro half parity
  exact deny (half n (n/4) (n%4) (n/2) (n%2) ((n%4)/2) ((n%4)%2) (splitNat (show 0<4 by decide) n) (splitNat (show 0<2 by decide) n) (splitNat (show 0<2 by decide) (n%4)) ((nltIff _ _).mpr (Nat.mod_lt _ (show 0<2 by decide))) ((nltIff _ _).mpr (Nat.mod_lt _ (show 0<2 by decide))))
theorem powParity (q i:Nat) (h:i<2) : (2*q+i)%2=i := by
  apply Decidable.byContradiction
  intro deny
  apply Replay.exportedNegative
  intro previous pair
  apply pair
  intro half parity
  exact deny (parity q ((2*q+i)/2) ((2*q+i)%2) i (splitNat (show 0<2 by decide) (2*q+i)).symm ((nltIff _ _).mpr (Nat.mod_lt _ (show 0<2 by decide))) ((nltIff _ _).mpr h))
theorem powEven (q:Nat) : Int.pow (-1) (2*q)=1 := by
  have h : (2*q)%2=0 := powParity q 0 (by decide)
  change (if (2*q)%2=0 then Int.ofNat (Nat.pow 1 (2*q)) else - Int.ofNat (Nat.pow 1 (2*q))) = 1
  have H : Nat.pow 1 (2*q)=1 := Nat.one_pow _
  rw [if_pos h,H]
  rfl
theorem powOdd (q:Nat) : Int.pow (-1) (2*q+1) = -1 := by
  have h : (2*q+1)%2=1 := powParity q 1 (by decide)
  change (if (2*q+1)%2=0 then Int.ofNat (Nat.pow 1 (2*q+1)) else - Int.ofNat (Nat.pow 1 (2*q+1))) = -1
  rw [h]
  change -Int.ofNat (Nat.pow 1 (2*q+1)) = -1
  have H : Nat.pow 1 (2*q+1)=1 := Nat.one_pow _
  rw [H]
  rfl
theorem powDivOne : ∀ {n:Nat}, n%4=1 → Int.pow (-1) (n/2)=1 := by
  intro n h
  rw [halfQuotient n,h]
  exact powEven (n/4)
theorem powDivThree : ∀ {n:Nat}, n%4=3 → Int.pow (-1) (n/2)=-1 := by
  intro n h
  rw [halfQuotient n,h]
  exact powOdd (n/4)
theorem char4Pow : ∀ {n:Nat}, n%2=1 → char4 (castN 4 n (by decide))=Int.pow (-1) (n/2) := by
  intro n h
  have p := (parityRem 4 n 2 rfl (by decide)).symm.trans h
  rcases range4 (n%4) (Nat.mod_lt _ (by decide)) with h0|h1|h2|h3
  · rw [h0] at p
    exact False.elim (Nat.noConfusion p)
  · exact (char4Nat1 h1).trans (powDivOne h1).symm
  · rw [h2] at p
    exact False.elim (Nat.noConfusion p)
  · exact (char4Nat3 h3).trans (powDivThree h3).symm
end Peanlib.ModCharPowExact
#print axioms Peanlib.ModCharPowExact.halfQuotient
#print axioms Peanlib.ModCharPowExact.powEven
#print axioms Peanlib.ModCharPowExact.powOdd
#print axioms Peanlib.ModCharPowExact.powDivOne
#print axioms Peanlib.ModCharPowExact.powDivThree
#print axioms Peanlib.ModCharPowExact.char4Pow

#print axioms Peanlib.ModCharPowExact.powParity
