import PellRecurrenceSupport
namespace Peanlib.CheckedPellOrder
open Peanlib.CheckedPellRecurrence Peanlib.Compare
structure OrderCert : Prop where
 total : ∀ a d n, nEx fun x=>nEx fun y=>nPell a d n x y
 xpos : ∀ a d, nle 2 a → ∀ n x y, nPell a d n x y → nle 1 x
 xgt : ∀ a d, nle 2 a → ∀ n x y, nPell a d n x y → nle n.succ x
 yge : ∀ a d, nle 2 a → ∀ n x y, nPell a d n x y → nle n y
 mono : ∀ a d, nle 2 a → ∀ n m x y z w, nle m.succ n → nPell a d m x y → nPell a d n z w → nPair (nle x.succ z) (nle y.succ w)

theorem actualTrace (C:OrderCert) (a:Nat) (a1:1<a) (n:Nat) : nPell a (a*a-1) n (xnClean a a1 n) (ynClean a a1 n) :=
 (pellIff C.total a (a*a-1) n _ _).mpr rfl

theorem xposCF (C:OrderCert) (a:Nat) (h:1<a) (n:Nat) : 0<xnClean a h n :=
 (nltIff _ _).mp (C.xpos a (a*a-1) ((nltIff _ _).mpr h) n _ _ (actualTrace C a h n))
theorem xgtCF (C:OrderCert) (a:Nat) (h:1<a) (n:Nat) : n<xnClean a h n :=
 (nltIff _ _).mp (C.xgt a (a*a-1) ((nltIff _ _).mpr h) n _ _ (actualTrace C a h n))
theorem ygeCF (C:OrderCert) (a:Nat) (h:1<a) (n:Nat) : n≤ynClean a h n :=
 (nleIff _ _).mp (C.yge a (a*a-1) ((nltIff _ _).mpr h) n _ _ (actualTrace C a h n))
theorem monoCF (C:OrderCert) (a:Nat) (h:1<a) {m n:Nat} (mn:m<n) : xnClean a h m<xnClean a h n ∧ ynClean a h m<ynClean a h n := by
 have H := C.mono a (a*a-1) ((nltIff _ _).mpr h) n m _ _ _ _ ((nltIff _ _).mpr mn) (actualTrace C a h m) (actualTrace C a h n)
 exact ⟨(nltIff _ _).mp (fun no=>H (fun p _=>p no)),(nltIff _ _).mp (fun no=>H (fun _ q=>q no))⟩
end Peanlib.CheckedPellOrder
#print axioms Peanlib.CheckedPellOrder.xposCF
#print axioms Peanlib.CheckedPellOrder.xgtCF
#print axioms Peanlib.CheckedPellOrder.ygeCF
#print axioms Peanlib.CheckedPellOrder.monoCF
