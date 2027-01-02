import FiniteSumPort
import Mathlib.Data.Finite.Defs
namespace Peanlib.CloudFiniteDecidable
open Peanlib.CloudFiniteSum Peanlib.ScopeListSum
universe u
private def finOneEq (a b:Fin 1) : Decidable (a=b) :=
  isTrue (Fin.ext ((Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a.isLt)).trans
    (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ b.isLt)).symm))
private def sumDecEq {A:Type u} {B:Type u}
    (dA:DecidableEq A) (dB:DecidableEq B) : DecidableEq (Sum A B)
  | .inl a,.inl b =>
    match dA a b with
    | .isTrue h=>.isTrue (congrArg Sum.inl h)
    | .isFalse h=>.isFalse (fun e=>h (Sum.inl.inj e))
  | .inr a,.inr b =>
    match dB a b with
    | .isTrue h=>.isTrue (congrArg Sum.inr h)
    | .isFalse h=>.isFalse (fun e=>h (Sum.inr.inj e))
  | .inl _,.inr _ => .isFalse (fun h=>by cases h)
  | .inr _,.inl _ => .isFalse (fun h=>by cases h)
private def eqFromEquiv {A:Sort u} {B:Type} (e:A≃B) (d:DecidableEq B) : DecidableEq A :=
  fun a b =>
  match d (e.toFun a) (e.toFun b) with
  | .isTrue h=>.isTrue ((e.left_inv a).symm.trans ((congrArg e.invFun h).trans (e.left_inv b)))
  | .isFalse h=>.isFalse (fun q=>h (congrArg e.toFun q))
private def finDecEq : (n:Nat) → DecidableEq (Fin n)
  | 0 => fun a _=>False.elim (Nat.not_lt_zero _ a.isLt)
  | n+1 =>
    let e := finSumEquivCF Replay.exportedNegative n 1
    eqFromEquiv e.symm (sumDecEq (finDecEq n) finOneEq)
theorem nonemptyDecEq (A:Sort u) [h:Finite A] : Nonempty (DecidableEq A) := by
  cases h with
  | @intro n e => exact ⟨eqFromEquiv e (finDecEq n)⟩
private def boolSum : Bool ≃ Sum (Fin 1) (Fin 1) where
  toFun x := match x with
    | false=>.inl ⟨0,Nat.succ_pos _⟩
    | true=>.inr ⟨0,Nat.succ_pos _⟩
  invFun x := match x with | .inl _=>false | .inr _=>true
  left_inv := by intro x;cases x <;> rfl
  right_inv := by
    intro x
    cases x with
    | inl a=>exact congrArg Sum.inl (Fin.ext ((Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a.isLt)).symm))
    | inr a=>exact congrArg Sum.inr (Fin.ext ((Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a.isLt)).symm))
theorem boolFinite : Finite Bool := by
  let e:=finSumEquivCF Replay.exportedNegative 1 1
  exact ⟨⟨fun x=>e.toFun (boolSum.toFun x),fun i=>boolSum.invFun (e.invFun i),
    fun x=>(congrArg boolSum.invFun (e.left_inv (boolSum.toFun x))).trans (boolSum.left_inv x),
    fun i=>(congrArg e.toFun (boolSum.right_inv (e.invFun i))).trans (e.right_inv i)⟩⟩
#print axioms nonemptyDecEq
#print axioms boolFinite
end Peanlib.CloudFiniteDecidable
