import Exact
namespace Peanlib.IntFermat
open Peanlib.FermatView Peanlib.FermatExact
private theorem diffPos (a:Nat) : Int.subNatNat a 0 = Int.ofNat a :=
  Int.subNatNat_of_sub_eq_zero (Nat.zero_sub a)
private theorem diffAsSub (a b:Nat) : Int.subNatNat a b = Int.sub (Int.ofNat a) (Int.ofNat b) := by
  cases b with
  | zero=>exact diffPos a
  | succ b=>rfl
private theorem diffCancel (a b:Nat) : Int.subNatNat (a+1) (b+1) = Int.subNatNat a b := by
  unfold Int.subNatNat
  rw [Nat.succ_sub_succ,Nat.succ_sub_succ]
private theorem diffCancelRight (a b c:Nat) : Int.subNatNat (a+c) (b+c) = Int.subNatNat a b := by
  induction c with
  | zero=>rfl
  | succ c ih=>exact (diffCancel (a+c) (b+c)).trans ih
private theorem nativeGap {A B C:Nat} (h:A+B=C) : Int.ofNat A=Int.sub (Int.ofNat C) (Int.ofNat B) := by
  rw [← diffAsSub,← h]
  have e := diffCancelRight A 0 B
  rw [Nat.zero_add] at e
  exact (e.trans (diffPos A)).symm
private theorem natSubCast {A B:Nat} (h:B≤A) : Int.ofNat (A-B)=Int.sub (Int.ofNat A) (Int.ofNat B) :=
  nativeGap ((Nat.add_comm (A-B) B).trans (Peanlib.Compare.addSub h))
theorem exact : ∀ n : Nat, Int.ofNat (fermatVal (n+2))=Int.sub (Int.pow (Int.ofNat (fermatVal (n+1))) 2) (Int.mul (Int.ofNat 2) (Int.pow (Int.sub (Int.ofNat (fermatVal n)) (Int.ofNat 1)) 2)) := by
  intro n
  have eqN := exactSecond n
  have boundN := exactSquareBound n
  have eqGap : fermatVal (n+2)+2*Nat.pow (fermatVal n-1) 2=Nat.pow (fermatVal (n+1)) 2 :=
    eqN ▸ (Nat.add_comm _ _).trans (Peanlib.Compare.addSub boundN)
  have h1 : 1≤fermatVal n := Nat.le_trans (by decide : 1≤3) (exactLower n)
  have gap := nativeGap eqGap
  have ha : Int.ofNat (Nat.pow (fermatVal (n+1)) 2)=Int.pow (Int.ofNat (fermatVal (n+1))) 2 := Int.natCast_pow _ _
  have hb : Int.ofNat (2*Nat.pow (fermatVal n-1) 2)=Int.mul (Int.ofNat 2) (Int.ofNat (Nat.pow (fermatVal n-1) 2)) := rfl
  have hc : Int.ofNat (Nat.pow (fermatVal n-1) 2)=Int.pow (Int.ofNat (fermatVal n-1)) 2 := Int.natCast_pow _ _
  rw [ha,hb,hc,natSubCast h1] at gap
  exact gap
end Peanlib.IntFermat
#print axioms Peanlib.IntFermat.natSubCast
#print axioms Peanlib.IntFermat.exact
