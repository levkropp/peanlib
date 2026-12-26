import PellRecurrenceSupport
import QuadDifference
namespace Peanlib.CheckedPellSub
open Peanlib.CheckedPellRecurrence Peanlib.Compare
structure SubCert : Prop where
 total : ∀ a d n, nEx fun x=>nEx fun y=>nPell a d n x y
 sub : ∀ a d m n k x y u v z w, a*a=d+1 → k+n=m → nPell a d k x y → nPell a d n u v → nPell a d m z w →
 nPair (x+d*w*v=z*u) (y+z*v=u*w)

theorem paramCF (a:Nat) (h:1<a) : a*a=(a*a-1)+1 := by
 have h' : 1≤a := Nat.le_of_lt h
 have hp : 1≤a*a := Nat.mul_le_mul h' h'
 exact (Peanlib.Compare.addSub hp).symm.trans (Nat.add_comm 1 (a*a-1))

theorem subNatCF (C:SubCert) (a:Nat) (a1:1<a) {m n:Nat} (h:n≤m) :
 xnClean a a1 (m-n)+(a*a-1)*ynClean a a1 m*ynClean a a1 n=xnClean a a1 m*xnClean a a1 n ∧
 ynClean a a1 (m-n)+xnClean a a1 m*ynClean a a1 n=xnClean a a1 n*ynClean a a1 m := by
 let k:=m-n
 let x:=xnClean a a1 k
 let y:=ynClean a a1 k
 let u:=xnClean a a1 n
 let v:=ynClean a a1 n
 let z:=xnClean a a1 m
 let w:=ynClean a a1 m
 have hk:k+n=m := (Nat.add_comm k n).trans (Peanlib.Compare.addSub h)
 have H := C.sub a (a*a-1) m n k x y u v z w (paramCF a a1) hk
   ((pellIff C.total a (a*a-1) k x y).mpr rfl) ((pellIff C.total a (a*a-1) n u v).mpr rfl) ((pellIff C.total a (a*a-1) m z w).mpr rfl)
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

theorem subIntCF (C:SubCert) (a:Nat) (a1:1<a) {m n:Nat} (h:n≤m) :
 xzClean a a1 (m-n)=xzClean a a1 m*xzClean a a1 n-Int.ofNat (a*a-1)*yzClean a a1 m*yzClean a a1 n ∧
 yzClean a a1 (m-n)=xzClean a a1 n*yzClean a a1 m-xzClean a a1 m*yzClean a a1 n :=
 ⟨subIntGap (subNatCF C a a1 h).1,subIntGap (subNatCF C a a1 h).2⟩

def pStar {d:Int} (z:Zsqrtd d) : Zsqrtd d := ⟨z.re,-z.im⟩

theorem mulNatNegCF (a b:Nat) : Int.ofNat a*(-Int.ofNat b)=-(Int.ofNat (a*b)) := by
 cases b with
 | zero => rw [Nat.mul_zero];exact Int.mul_zero _
 | succ b => rfl

theorem negPlusNatCF (a b:Nat) : (-Int.ofNat a)+Int.ofNat b=Int.ofNat b+(-Int.ofNat a) := by
 cases a with
 | zero => exact (congrArg Int.ofNat (Nat.zero_add b)).trans (Int.add_zero (Int.ofNat b)).symm
 | succ a => rfl

theorem subZdCF (C:SubCert) (a:Nat) (a1:1<a) {m n:Nat} (h:n≤m) :
 pellZdClean a a1 (m-n)=pMul (pellZdClean a a1 m) (pStar (pellZdClean a a1 n)) := by
 have H := subIntCF C a a1 h
 apply congrArg₂ (fun x y:Int=>(⟨x,y⟩:Zsqrtd (Int.ofNat (a*a-1))))
 · change xzClean a a1 (m-n)=xzClean a a1 m*xzClean a a1 n+Int.ofNat (a*a-1)*yzClean a a1 m*(-yzClean a a1 n)
   have E : Int.ofNat (a*a-1)*yzClean a a1 m*(-yzClean a a1 n)=-(Int.ofNat (a*a-1)*yzClean a a1 m*yzClean a a1 n) := mulNatNegCF ((a*a-1)*ynClean a a1 m) (ynClean a a1 n)
   rw [E]
   exact H.1
 · change yzClean a a1 (m-n)=xzClean a a1 m*(-yzClean a a1 n)+yzClean a a1 m*xzClean a a1 n
   have E : xzClean a a1 m*(-yzClean a a1 n)=-(xzClean a a1 m*yzClean a a1 n) := mulNatNegCF (xnClean a a1 m) (ynClean a a1 n)
   rw [E]
   have F := negPlusNatCF (xnClean a a1 m*ynClean a a1 n) (ynClean a a1 m*xnClean a a1 n)
   have G := congrArg Int.ofNat (Nat.mul_comm (ynClean a a1 m) (xnClean a a1 n))
   exact H.2.trans ((congrArg (fun x:Int=>x+-(xzClean a a1 m*yzClean a a1 n)) G.symm).trans F.symm)
end Peanlib.CheckedPellSub
#print axioms Peanlib.CheckedPellSub.subNatCF
#print axioms Peanlib.CheckedPellSub.subIntCF
#print axioms Peanlib.CheckedPellSub.subZdCF
