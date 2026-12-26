import PellRecurrenceSupport
namespace Peanlib.CheckedPellPeriod
open Peanlib.CheckedPellRecurrence Peanlib.Compare
abbrev nMod (m a b:Nat) := nEx fun u=>nEx fun v=>a+m*u=b+m*v
structure PeriodCert : Prop where
 total : ∀ a d n, nEx fun x=>nEx fun y=>nPell a d n x y
 dvdLem : ∀ a d n j x y u v, a*a=d+1 → nPell a d n x y → nPell a d j u v → nDvd x (d*y*(y*u)+u)
 add2 : ∀ a d n j x y u v z w, a*a=d+1 → nPell a d n x y → nPell a d j u v → nPell a d (2*n+j) z w → nMod x (z+u) 0
 sub2 : ∀ a d n j k x y u v z w, a*a=d+1 → k+j=2*n → nPell a d n x y → nPell a d j u v → nPell a d k z w → nMod x (z+u) 0
 add4 : ∀ a d n j x y u v z w, a*a=d+1 → nPell a d n x y → nPell a d j u v → nPell a d (4*n+j) z w → nMod x z u
 sub4 : ∀ a d n j k r x y u v z w, a*a=d+1 → k+j=4*n → r+j=2*n → nPell a d n x y → nPell a d j u v → nPell a d k z w → nMod x z u

theorem paramCF (a:Nat) (h:1<a) : a*a=(a*a-1)+1 := by
 have h' : 1≤a := Nat.le_of_lt h
 have hp : 1≤a*a := Nat.mul_le_mul h' h'
 exact (Peanlib.Compare.addSub hp).symm.trans (Nat.add_comm 1 (a*a-1))
theorem actualTrace (C:PeriodCert) (a:Nat) (a1:1<a) (n:Nat) : nPell a (a*a-1) n (xnClean a a1 n) (ynClean a a1 n) :=
 (pellIff C.total a (a*a-1) n _ _).mpr rfl

theorem dvdLemCF (C:PeriodCert) (a:Nat) (a1:1<a) (n j:Nat) : xnClean a a1 n ∣ (a*a-1)*ynClean a a1 n*(ynClean a a1 n*xnClean a a1 j)+xnClean a a1 j :=
 (nDvdIff _ _).mp (C.dvdLem a (a*a-1) n j _ _ _ _ (paramCF a a1) (actualTrace C a a1 n) (actualTrace C a a1 j))
theorem add2CF (C:PeriodCert) (a:Nat) (a1:1<a) (n j:Nat) : sameMod (xnClean a a1 n) (xnClean a a1 (2*n+j)+xnClean a a1 j) 0 :=
 (nModEqIff _ _ _).mp (C.add2 a (a*a-1) n j _ _ _ _ _ _ (paramCF a a1) (actualTrace C a a1 n) (actualTrace C a a1 j) (actualTrace C a a1 (2*n+j)))
theorem sub2CF (C:PeriodCert) (a:Nat) (a1:1<a) {n j:Nat} (h:j≤2*n) : sameMod (xnClean a a1 n) (xnClean a a1 (2*n-j)+xnClean a a1 j) 0 :=
 (nModEqIff _ _ _).mp (C.sub2 a (a*a-1) n j (2*n-j) _ _ _ _ _ _ (paramCF a a1) ((Nat.add_comm _ _).trans (Peanlib.Compare.addSub h)) (actualTrace C a a1 n) (actualTrace C a a1 j) (actualTrace C a a1 (2*n-j)))
theorem twiceGe (n:Nat) : n≤2*n := by
 have H := Nat.mul_le_mul_right n (Nat.le_succ 1)
 rw [Nat.one_mul] at H
 exact H
theorem fourGe (n:Nat) : 2*n≤4*n := Nat.mul_le_mul_right n (Nat.le_trans (Nat.le_succ 2) (Nat.le_succ 3))
theorem sub2LemCF (C:PeriodCert) (a:Nat) (a1:1<a) {n j:Nat} (h:j≤n) : sameMod (xnClean a a1 n) (xnClean a a1 (2*n-j)+xnClean a a1 j) 0 :=
 sub2CF C a a1 (Nat.le_trans h (twiceGe n))
theorem add4CF (C:PeriodCert) (a:Nat) (a1:1<a) (n j:Nat) : sameMod (xnClean a a1 n) (xnClean a a1 (4*n+j)) (xnClean a a1 j) :=
 (nModEqIff _ _ _).mp (C.add4 a (a*a-1) n j _ _ _ _ _ _ (paramCF a a1) (actualTrace C a a1 n) (actualTrace C a a1 j) (actualTrace C a a1 (4*n+j)))
theorem sub4CF (C:PeriodCert) (a:Nat) (a1:1<a) {n j:Nat} (h:j≤2*n) : sameMod (xnClean a a1 n) (xnClean a a1 (4*n-j)) (xnClean a a1 j) :=
 (nModEqIff _ _ _).mp (C.sub4 a (a*a-1) n j (4*n-j) (2*n-j) _ _ _ _ _ _ (paramCF a a1)
   ((Nat.add_comm _ _).trans (Peanlib.Compare.addSub (Nat.le_trans h (fourGe n))))
   ((Nat.add_comm _ _).trans (Peanlib.Compare.addSub h)) (actualTrace C a a1 n) (actualTrace C a a1 j) (actualTrace C a a1 (4*n-j)))
end Peanlib.CheckedPellPeriod
#print axioms Peanlib.CheckedPellPeriod.dvdLemCF
#print axioms Peanlib.CheckedPellPeriod.add2CF
#print axioms Peanlib.CheckedPellPeriod.sub2CF
#print axioms Peanlib.CheckedPellPeriod.sub2LemCF
#print axioms Peanlib.CheckedPellPeriod.add4CF
#print axioms Peanlib.CheckedPellPeriod.sub4CF
