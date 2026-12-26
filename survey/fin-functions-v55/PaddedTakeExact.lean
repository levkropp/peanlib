import ReplicateExact
import Mathlib.Data.List.TakeDrop
namespace Peanlib.PaddedTakeExact
open Peanlib.NatRangeExact Peanlib.ReplicateExact Peanlib.FinCountClean Peanlib.ListUnitShape

theorem takeDShape {α:Type u} (n:Nat) (l:List α) (a:α) : (List.takeD n l a).length=tally unit n := by
  induction n generalizing l with
  | zero=>rfl
  | succ n ih=>cases l with | nil=>exact congrArg Nat.succ (ih []) | cons b l=>exact congrArg Nat.succ (ih l)
theorem takeDLen (c:RangeCert) {α:Type u} (n:Nat) (l:List α) (a:α) : (List.takeD n l a).length=n :=
  (takeDShape n l a).trans (unitIdentity (sumCert c) n)
theorem takeILen (c:RangeCert) {α:Type u} [Inhabited α] (n:Nat) (l:List α) : (List.takeI n l).length=n := takeDLen c n l default

theorem paddedNil {α:Type u} (n:Nat) (a:α) : ∀ x∈List.takeD n ([]:List α) a,x=a := by
  induction n with
  | zero=>intro x hx;exact False.elim (nomatch hx)
  | succ n ih=>intro x hx;change x∈a::List.takeD n [] a at hx;cases hx with | head=>rfl | tail _ hx=>exact ih x hx

theorem takeDNil (c:RangeCert) {α:Type u} (n:Nat) (a:α) : List.takeD n ([]:List α) a=List.replicate n a := by
  have h:=allReplicate a (List.takeD n [] a) (paddedNil n a)
  rw [takeDLen c n [] a] at h;exact h

theorem takeINil (c:RangeCert) {α:Type u} [Inhabited α] (n:Nat) : List.takeI n ([]:List α)=List.replicate n default := takeDNil c n default

theorem takeNative {α:Type u} (n:Nat) (l:List α) (a:α) (h:(List.takeD n l a).length≤l.length) : List.takeD n l a=List.take n l := by
  induction n generalizing l with
  | zero=>rfl
  | succ n ih=>
    cases l with
    | nil=>exact False.elim (Nat.not_succ_le_zero _ h)
    | cons b l=>exact congrArg (List.cons b) (ih l (Nat.le_of_succ_le_succ h))
theorem takeDEq (c:RangeCert) {α:Type u} (n:Nat) (l:List α) (a:α) (h:n≤l.length) : List.takeD n l a=List.take n l := takeNative n l a (Eq.mpr (congrArg (fun k=>k≤l.length) (takeDLen c n l a)) h)
theorem takeIEq (c:RangeCert) {α:Type u} [Inhabited α] (n:Nat) (l:List α) (h:n≤l.length) : List.takeI n l=List.take n l := takeDEq c n l default h

theorem takePrefix {α:Type u} (l r:List α) : (l++r).take l.length=l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg (List.cons a) ih

theorem takeDLeft (c:RangeCert) {α:Type u} (l r:List α) (a:α) : List.takeD l.length (l++r) a=l :=
  (takeDEq c l.length (l++r) a (Eq.mpr (congrArg (Nat.le l.length) (appendLen l r)) (Nat.le_add_right _ _))).trans (takePrefix l r)
theorem takeILeft (c:RangeCert) {α:Type u} [Inhabited α] (l r:List α) : List.takeI l.length (l++r)=l := takeDLeft c l r default

theorem takeDLeftEq (c:RangeCert) {α:Type u} (l r:List α) (n:Nat) (a:α) (h:l.length=n) : List.takeD n (l++r) a=l := h ▸ takeDLeft c l r a
theorem takeILeftEq (c:RangeCert) {α:Type u} [Inhabited α] (l r:List α) (n:Nat) (h:l.length=n) : List.takeI n (l++r)=l := takeDLeftEq c l r n default h
end Peanlib.PaddedTakeExact
#print axioms Peanlib.PaddedTakeExact.takeDShape
#print axioms Peanlib.PaddedTakeExact.takeDLen
#print axioms Peanlib.PaddedTakeExact.takeILen
#print axioms Peanlib.PaddedTakeExact.paddedNil
#print axioms Peanlib.PaddedTakeExact.takeDNil
#print axioms Peanlib.PaddedTakeExact.takeINil
#print axioms Peanlib.PaddedTakeExact.takeNative
#print axioms Peanlib.PaddedTakeExact.takeDEq
#print axioms Peanlib.PaddedTakeExact.takeIEq
#print axioms Peanlib.PaddedTakeExact.takePrefix
#print axioms Peanlib.PaddedTakeExact.takeDLeft
#print axioms Peanlib.PaddedTakeExact.takeILeft
#print axioms Peanlib.PaddedTakeExact.takeDLeftEq
#print axioms Peanlib.PaddedTakeExact.takeILeftEq