import PellRecurrenceSupport
import QuadDifference
namespace Peanlib.CheckedPellSecond
open Peanlib.CheckedPellRecurrence Peanlib.Compare
structure SecondCert : Prop where
 total : ∀ a d n, nEx fun x=>nEx fun y=>nPell a d n x y
 second : ∀ a d n x y u v z w, a*a=d+1 → nPell a d n x y → nPell a d n.succ u v → nPell a d n.succ.succ z w →
 nPair (z+x=2*a*u) (w+y=2*a*v)

theorem paramCF (a:Nat) (h:1<a) : a*a=(a*a-1)+1 := by
 have h' : 1≤a := Nat.le_of_lt h
 have hp : 1≤a*a := Nat.mul_le_mul h' h'
 exact (Peanlib.Compare.addSub hp).symm.trans (Nat.add_comm 1 (a*a-1))

theorem secondCF (C:SecondCert) (a:Nat) (a1:1<a) (n:Nat) :
 xnClean a a1 (n+2)+xnClean a a1 n=2*a*xnClean a a1 (n+1) ∧
 ynClean a a1 (n+2)+ynClean a a1 n=2*a*ynClean a a1 (n+1) := by
 let d:=a*a-1
 let x:=xnClean a a1 n
 let y:=ynClean a a1 n
 let u:=xnClean a a1 (n+1)
 let v:=ynClean a a1 (n+1)
 let z:=xnClean a a1 (n+2)
 let w:=ynClean a a1 (n+2)
 have H := C.second a d n x y u v z w (paramCF a a1)
  ((pellIff C.total a d n x y).mpr rfl) ((pellIff C.total a d n.succ u v).mpr rfl) ((pellIff C.total a d n.succ.succ z w).mpr rfl)
 exact ⟨Decidable.byContradiction (fun no=>H (fun p _=>no p)),Decidable.byContradiction (fun no=>H (fun _ p=>no p))⟩

theorem subCastEqCF (a b:Nat) : Int.ofNat a-Int.ofNat b=Int.subNatNat a b := by
 cases b with
 | zero=>rw [Int.subNatNat_of_sub_eq_zero (Nat.zero_sub a)];rfl
 | succ b=>rfl

theorem subIntGap {A B C:Nat} (H:A+B=C) : Int.ofNat A=Int.ofNat C-Int.ofNat B := by
 rw [subCastEqCF,← H]
 have K := Peanlib.CheckedQuad.Difference.cancel_right A 0 B
 change Int.subNatNat (A+B) (0+B)=Int.subNatNat A 0 at K
 rw [Nat.zero_add] at K
 exact (K.trans (Peanlib.CheckedQuad.Difference.pos A)).symm

theorem secondIntCF (C:SecondCert) (a:Nat) (a1:1<a) (n:Nat) :
 xzClean a a1 (n+2)=Int.ofNat (2*a)*xzClean a a1 (n+1)-xzClean a a1 n ∧
 yzClean a a1 (n+2)=Int.ofNat (2*a)*yzClean a a1 (n+1)-yzClean a a1 n :=
 ⟨subIntGap (secondCF C a a1 n).1,subIntGap (secondCF C a a1 n).2⟩

def pAdd {d:Int} (z w:Zsqrtd d) : Zsqrtd d := ⟨z.re+w.re,z.im+w.im⟩

theorem secondZdCF (C:SecondCert) (a:Nat) (a1:1<a) (n:Nat) :
 pAdd (pellZdClean a a1 (n+2)) (pellZdClean a a1 n) = pMul ⟨Int.ofNat (2*a),0⟩ (pellZdClean a a1 (n+1)) := by
 have H := secondCF C a a1 n
 change (⟨Int.ofNat (xnClean a a1 (n+2)+xnClean a a1 n), Int.ofNat (ynClean a a1 (n+2)+ynClean a a1 n)⟩:Zsqrtd (Int.ofNat (a*a-1))) =
   ⟨Int.ofNat (2*a*xnClean a a1 (n+1)+(a*a-1)*0*ynClean a a1 (n+1)), Int.ofNat (2*a*ynClean a a1 (n+1)+0*xnClean a a1 (n+1))⟩
 rw [Nat.mul_zero (a*a-1),Nat.zero_mul (ynClean a a1 (n+1)),Nat.add_zero,Nat.zero_mul (xnClean a a1 (n+1)),Nat.add_zero]
 exact congrArg₂ (fun x y:Nat=>(⟨Int.ofNat x,Int.ofNat y⟩:Zsqrtd (Int.ofNat (a*a-1)))) H.1 H.2
end Peanlib.CheckedPellSecond
#print axioms Peanlib.CheckedPellSecond.secondCF
#print axioms Peanlib.CheckedPellSecond.secondIntCF
#print axioms Peanlib.CheckedPellSecond.secondZdCF
