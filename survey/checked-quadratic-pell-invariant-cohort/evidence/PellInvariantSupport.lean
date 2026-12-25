import PellRecurrenceSupport
import QuadDifference
namespace Peanlib.CheckedPellInvariant
open Peanlib.Compare Peanlib.CheckedPellRecurrence
structure InvCert : Prop where
 total : ∀ a d n, nEx fun x=>nEx fun y=>nPell a d n x y
 invariant : ∀ a d, a*a=d+1 → ∀ n x y, nPell a d n x y → x*x=d*(y*y)+1

theorem paramCF (a:Nat) (h:1<a) : a*a=(a*a-1)+1 := by
 have h' : 1≤a := Nat.le_of_lt h
 have hp : 1≤a*a := Nat.mul_le_mul h' h'
 exact (Peanlib.Compare.addSub hp).symm.trans (Nat.add_comm 1 (a*a-1))

theorem natMulAssocCF (a b c:Nat) : a*b*c=a*(b*c) := by
  induction c with
  | zero => rw [Nat.mul_zero,Nat.mul_zero,Nat.mul_zero]
  | succ c ih => rw [Nat.mul_succ (a*b) c,Nat.mul_succ b c,Nat.mul_add,ih]

theorem normNatCF (C:InvCert) (a:Nat) (h:1<a) (n:Nat) :
 xnClean a h n*xnClean a h n=(a*a-1)*ynClean a h n*ynClean a h n+1 := by
 let x := xnClean a h n
 let y := ynClean a h n
 have H : nPell a (a*a-1) n x y := (pellIff C.total a (a*a-1) n x y).mpr rfl
 have K := C.invariant a (a*a-1) (paramCF a h) n x y H
 exact K.trans (congrArg (fun z:Nat=>z+1) (natMulAssocCF (a*a-1) y y).symm)

theorem natSubOne {A B:Nat} (H:A=B+1) : A-B=1 := by
 exact (Peanlib.Compare.readSub H.symm).symm

theorem subCastEqCF (a b:Nat) : Int.ofNat a-Int.ofNat b=Int.subNatNat a b := by
 cases b with
 | zero=>rw [Int.subNatNat_of_sub_eq_zero (Nat.zero_sub a)];rfl
 | succ b=>rfl

theorem intSubOne {A B:Nat} (H:A=B+1) : Int.ofNat A-Int.ofNat B=1 := by
 rw [subCastEqCF,H,Nat.add_comm B 1]
 have K := Peanlib.CheckedQuad.Difference.cancel_right 1 0 B
 change Int.subNatNat (1+B) (0+B)=Int.subNatNat 1 0 at K
 rw [Nat.zero_add] at K
 exact K.trans (Peanlib.CheckedQuad.Difference.pos 1)

def isPellClean {d:Int} : Zsqrtd d→Prop
 | ⟨x,y⟩ => x*x-d*y*y=1

theorem normIntCF (C:InvCert) (a:Nat) (h:1<a) (n:Nat) :
 xzClean a h n*xzClean a h n-Int.ofNat (a*a-1)*yzClean a h n*yzClean a h n=1 :=
 intSubOne (normNatCF C a h n)

theorem normOneCF (C:InvCert) (a:Nat) (h:1<a) :
 isPellClean (⟨Int.ofNat a,1⟩:Zsqrtd (Int.ofNat (a*a-1))) := by
 have K := normIntCF C a h 1
 have hx : xnClean a h 1=a := by change 1*a+(a*a-1)*0=a; rw [Nat.one_mul,Nat.mul_zero,Nat.add_zero]
 have hy : ynClean a h 1=1 := by change 1+0*a=1;rw [Nat.zero_mul,Nat.add_zero]
 unfold xzClean yzClean at K
 rw [hx,hy] at K
 exact K
end Peanlib.CheckedPellInvariant
#print axioms Peanlib.CheckedPellInvariant.paramCF
#print axioms Peanlib.CheckedPellInvariant.normNatCF
#print axioms Peanlib.CheckedPellInvariant.natSubOne
#print axioms Peanlib.CheckedPellInvariant.intSubOne
#print axioms Peanlib.CheckedPellInvariant.normIntCF
#print axioms Peanlib.CheckedPellInvariant.normOneCF
