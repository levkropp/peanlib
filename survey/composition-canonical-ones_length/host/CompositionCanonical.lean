-- DRAFT ONLY until actual stock source type/axiom and fresh raw gates.
-- Uses published PA list-index certificate unchanged.
import Mathlib.Combinatorics.Enumerative.Composition
import CanonicalSupport
open Peanlib.ScopeListSum Peanlib.MatrixDotFinite
namespace Peanlib.CompositionCanonical
set_option maxHeartbeats 0
set_option maxRecDepth 100000
abbrev cert := Replay.exportedNegative
def sumCF (l:List Nat):Nat := l.foldr Nat.add 0

theorem getUnshift (n i:Nat)(h:i+1<n+1):i<n :=
  (nLtIff _ _).mp (unshiftC cert n i ((nLtIff _ _).mpr h))

theorem takeStepPA (l:List Nat)(i:Nat)(h:i<l.length):l.take (i+1)=l.take i++[l.get ⟨i,h⟩] := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>cases i with
    | zero=>rfl
    | succ i=>exact congrArg (List.cons a) (ih i (getUnshift l.length i h))

theorem takeGEPA (l:List Nat)(i:Nat)(h:l.length≤i):l.take i=l := by
  induction l generalizing i with
  | nil=>cases i <;> rfl
  | cons a l ih=>cases i with
    | zero=>exact False.elim (Nat.not_succ_le_zero _ h)
    | succ i=>
      have live:l.length+1<(i+1)+1:=Nat.succ_le_succ h
      have shifted:=getUnshift (i+1) l.length live
      exact congrArg (List.cons a) (ih i (Nat.le_of_succ_le_succ shifted))

theorem exact_ones_length (n:Nat):(List.replicate n (1:Nat)).length=n :=
  (congrArg List.length (ofFnConstPA (shiftC cert) (unshiftC cert) (zeroC cert) n (1:Nat))).symm.trans (ofFnLenCF n _)

theorem exact_ones_blocksFun (n:Nat)(i:Fin (List.replicate n (1:Nat)).length):(List.replicate n (1:Nat)).get i=1 :=
  ofFnRepReadPA (unshiftC cert) 1 n i.val i.isLt

theorem repSum (n : Nat) : sumCF (List.replicate n 1) = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (1+·) ih).trans (Nat.add_comm 1 n)

theorem takeRep (n i:Nat) : sumCF ((List.replicate n 1).take i) = min i n := by
  induction n generalizing i with
  | zero => cases i <;> rfl
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have er : (List.replicate (n+1) (1:Nat)).length=n+1 := exact_ones_length (n+1)
      cases Nat.lt_or_ge i n with
      | inl h =>
        have hs : i+1<(List.replicate (n+1) (1:Nat)).length := er.symm ▸ Nat.succ_lt_succ h
        have h0 : i<n := getUnshift n i (er ▸ hs)
        change 1+sumCF ((List.replicate n 1).take i) = min (i+1) (n+1)
        rw [ih i, Nat.min_eq_left (Nat.le_of_lt h0),Nat.min_eq_left (Nat.succ_le_succ (Nat.le_of_lt h0))]
        exact Nat.add_comm 1 i
      | inr h =>
        have hle: (List.replicate (n+1) (1:Nat)).length≤i+1 := er.symm ▸ Nat.succ_le_succ h
        rw [takeGEPA _ _ hle,repSum,Nat.min_eq_right (Nat.succ_le_succ h)]

theorem exact_ones_sizeUpTo (n i:Nat) : sumCF ((List.replicate n 1).take i)=min i n :=
  takeRep n i

theorem exact_single_blocksFun {n:Nat} (h:0<n)(i:Fin ([n]:List Nat).length) : ([n]:List Nat).get i=n :=
  ofFnRepReadPA (unshiftC cert) n 1 i.val i.isLt
end Peanlib.CompositionCanonical
