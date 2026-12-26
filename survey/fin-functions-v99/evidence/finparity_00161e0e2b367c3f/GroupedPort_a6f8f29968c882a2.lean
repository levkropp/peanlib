import Replay
import FinTableBase
import FinTableSupport
import FinFindClean
import FinPredicateSupport
import FinCountClean
import NatCountPA
import FinDecision
import NatCountExtra
import ModListScalar
import NatModList
import FinTupleRepeat
import FinParityExact
import Mathlib.Data.Fin.Parity
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_254f75afd1d2 : type_of% @Fin.even_of_val := by
  intro n k h
  have certificate := Replay.exportedNegative
  exact Peanlib.FinParityExact.evenOfVal certificate k h

theorem exact_9e2604a2fb71 : ∀ {n:Nat} {k:Fin n} [h:Peanlib.FinParityExact.CleanNZ n], Peanlib.FinParityExact.oddNat k.val → Peanlib.FinParityExact.oddFin k := by
  intro n k inst h
  have certificate := Replay.exportedNegative
  exact Peanlib.FinParityExact.oddOfVal certificate k h

theorem exact_3dc713c8b551 : ∀ {n:Nat}, Peanlib.FinParityExact.oddNat n → ∀ k:Fin n, Even k := by
  intro n h k
  have certificate := Replay.exportedNegative
  exact Peanlib.FinParityExact.evenOfOdd certificate h k

theorem exact_6afa6d4a83d3 : ∀ {n:Nat} [h:Peanlib.FinParityExact.CleanNZ n], Peanlib.FinParityExact.oddNat n → ∀ k:Fin n, Peanlib.FinParityExact.oddFin k := by
  intro n inst h k
  have certificate := Replay.exportedNegative
  exact Peanlib.FinParityExact.oddOfOdd certificate h k

theorem exact_fcae2e6117c1 : type_of% @Fin.even_iff_of_even := by
  intro n k h
  have certificate := Replay.exportedNegative
  exact Peanlib.FinParityExact.evenIffEven certificate k h

theorem exact_a311605d0f51 : ∀ {n:Nat} {k:Fin n} [h:Peanlib.FinParityExact.CleanNZ n], Even n → (Peanlib.FinParityExact.oddFin k ↔ Peanlib.FinParityExact.oddNat k.val) := by
  intro n k inst h
  have certificate := Replay.exportedNegative
  exact Peanlib.FinParityExact.oddIffEven certificate k h

theorem exact_0477a6bbeed8 : ∀ {n:Nat} {k:Fin n}, Even k ↔ Peanlib.FinParityExact.oddNat n ∨ Even k.val := by
  intro n k
  have certificate := Replay.exportedNegative
  exact Peanlib.FinParityExact.evenIff certificate k

theorem exact_af7710ddf2a5 : type_of% @Fin.even_iff_imp := by
  intro n k
  have certificate := Replay.exportedNegative
  exact Peanlib.FinParityExact.evenIffImp certificate k

theorem exact_0e8ada43cdba : ∀ {n:Nat} {k:Fin n} [h:Peanlib.FinParityExact.CleanNZ n], Peanlib.FinParityExact.oddFin k ↔ Peanlib.FinParityExact.oddNat n ∨ Peanlib.FinParityExact.oddNat k.val := by
  intro n k inst
  have certificate := Replay.exportedNegative
  exact Peanlib.FinParityExact.oddIff certificate k

theorem exact_ee2e89850954 : ∀ {n:Nat} {k:Fin n} [h:Peanlib.FinParityExact.CleanNZ n], Peanlib.FinParityExact.oddFin k ↔ (Even n → Peanlib.FinParityExact.oddNat k.val) := by
  intro n k inst
  have certificate := Replay.exportedNegative
  exact Peanlib.FinParityExact.oddIffImp certificate k

theorem exact_6127b61500c9 : type_of% @Fin.even_iff_mod_of_even := by
  intro n k h
  have certificate := Replay.exportedNegative
  exact Peanlib.FinParityExact.evenIffMod certificate k h

theorem exact_9ed58fd8a35b : ∀ {n:Nat} {k:Fin n} [h:Peanlib.FinParityExact.CleanNZ n], Even n → (Peanlib.FinParityExact.oddFin k ↔ k.val%2=1) := by
  intro n k inst h
  have certificate := Replay.exportedNegative
  exact Peanlib.FinParityExact.oddIffMod certificate k h

theorem exact_a2e47a885997 : ∀ {n:Nat} {k:Fin n} [h:Peanlib.FinParityExact.CleanNZ n], Even n → ((¬Peanlib.FinParityExact.oddFin k) ↔ Even k) := by
  intro n k inst h
  have certificate := Replay.exportedNegative
  exact Peanlib.FinParityExact.notOddIffEven certificate k h

theorem exact_90e8d37a3875 : ∀ {n:Nat} {k:Fin n} [h:Peanlib.FinParityExact.CleanNZ n], Even n → ((¬Even k) ↔ Peanlib.FinParityExact.oddFin k) := by
  intro n k inst h
  have certificate := Replay.exportedNegative
  exact Peanlib.FinParityExact.notEvenIffOdd certificate k h

theorem exact_1c0ed548dda1 : ∀ {n:Nat} {k:Fin n} [h:Peanlib.FinParityExact.CleanNZ n], Peanlib.FinParityExact.oddFin (Peanlib.FinParityExact.succValue k) ↔ Even k := by
  intro n k inst
  have certificate := Replay.exportedNegative
  exact Peanlib.FinParityExact.oddSuccIffEven certificate k

theorem exact_8cde57989e0e : ∀ {n:Nat} {k:Fin n} [h:Peanlib.FinParityExact.CleanNZ n], Even (Peanlib.FinParityExact.succValue k) ↔ Peanlib.FinParityExact.oddFin k := by
  intro n k inst
  have certificate := Replay.exportedNegative
  exact Peanlib.FinParityExact.evenSuccIffOdd certificate k

theorem exact_3eb13748d8f7 : ∀ {n:Nat} (i:Fin (n+1)) (j:Fin n), Even ((Peanlib.FinParityExact.succAboveCF i j).val+(Peanlib.FinParityExact.predAboveCF j i).val) ↔ Peanlib.FinParityExact.oddNat (i.val+j.val) := by
  intro n i j
  have certificate := Replay.exportedNegative
  exact Peanlib.FinParityExact.deletionParity certificate i j
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_254f75afd1d2
#print axioms Peanlib.FinFunctionExact.exact_9e2604a2fb71
#print axioms Peanlib.FinFunctionExact.exact_3dc713c8b551
#print axioms Peanlib.FinFunctionExact.exact_6afa6d4a83d3
#print axioms Peanlib.FinFunctionExact.exact_fcae2e6117c1
#print axioms Peanlib.FinFunctionExact.exact_a311605d0f51
#print axioms Peanlib.FinFunctionExact.exact_0477a6bbeed8
#print axioms Peanlib.FinFunctionExact.exact_af7710ddf2a5
#print axioms Peanlib.FinFunctionExact.exact_0e8ada43cdba
#print axioms Peanlib.FinFunctionExact.exact_ee2e89850954
#print axioms Peanlib.FinFunctionExact.exact_6127b61500c9
#print axioms Peanlib.FinFunctionExact.exact_9ed58fd8a35b
#print axioms Peanlib.FinFunctionExact.exact_a2e47a885997
#print axioms Peanlib.FinFunctionExact.exact_90e8d37a3875
#print axioms Peanlib.FinFunctionExact.exact_1c0ed548dda1
#print axioms Peanlib.FinFunctionExact.exact_8cde57989e0e
#print axioms Peanlib.FinFunctionExact.exact_3eb13748d8f7
