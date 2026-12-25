import Replay
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Int
namespace Peanlib.CheckedMagnitude
def NLe (a b:Nat) : Prop := (∀ k:Nat,a+k=b→False)→False

theorem nleToLe {a b:Nat} (h:NLe a b) : a≤b :=
  Decidable.byContradiction (fun no=>h (fun k e=>no (Nat.le.intro e)))

theorem natSubZeroCF {x y:Nat} (h:x≤y) : x-y=0 := by
  induction x generalizing y with
  | zero=>exact Nat.zero_sub _
  | succ x ih=>cases y with
    | zero=>exact False.elim (Nat.not_succ_le_zero _ h)
    | succ y=>exact (Nat.succ_sub_succ x y).trans (ih (Nat.le_of_succ_le_succ h))

theorem undoCF (x z:Nat) : x+z-x=z := by
  induction x with
  | zero=>exact Nat.zero_add z
  | succ x ih=>exact (congrArg (fun a=>a-x.succ) (Nat.succ_add x z)).trans ((Nat.succ_sub_succ (x+z) x).trans ih)

theorem natAddSubCF {x y:Nat} (h:x≤y) : x+(y-x)=y := by
  obtain ⟨k,e⟩:=Nat.le.dest h
  have H:k=y-x:=(undoCF x k).symm.trans (congrArg (fun z=>z-x) e)
  exact (congrArg (Nat.add x) H).symm.trans e

theorem subCastEqCF (a b:Nat) : Int.ofNat a-Int.ofNat b=Int.subNatNat a b := by
  cases b with
  | zero=>rw [Int.subNatNat_of_sub_eq_zero (Nat.zero_sub a)];rfl
  | succ b=>rfl

theorem natAddLeCancelCF (a b c:Nat) (h:a+b≤a+c) : b≤c := by
  induction a with
  | zero=>rw [Nat.zero_add,Nat.zero_add] at h;exact h
  | succ a ih=>rw [Nat.succ_add,Nat.succ_add] at h;exact ih (Nat.le_of_succ_le_succ h)
theorem intOfNatLeCF {a b:Nat} (h:a≤b) : Int.ofNat a≤Int.ofNat b := by
  change (Int.ofNat b-Int.ofNat a).NonNeg
  rw [subCastEqCF,Int.subNatNat_of_sub_eq_zero (natSubZeroCF h)]
  exact Int.NonNeg.mk _
abbrev NegCert := ∀ a b:Nat,a+b=b+a
abbrev MulCert := ∀ a b c d:Nat,((a*c+b*d)+(b*c+a*d))=(a+b)*(c+d)
abbrev SqCert := ∀ n:Nat,NLe n (n*n)

def pos (z:Int) : Nat := match z with | .ofNat n=>n | .negSucc _=>0
def neg (z:Int) : Nat := match z with | .ofNat _=>0 | .negSucc n=>n.succ

theorem magCoordCF (z:Int) : z.natAbs=pos z+neg z := by
  cases z with
  | ofNat n=>rfl
  | negSucc n=>exact (Nat.zero_add n.succ).symm

theorem negMagCoordCF (z:Int) : (-z).natAbs=neg z+pos z := by
  cases z with
  | ofNat n=>cases n with
    | zero=>rfl
    | succ n=>exact (Nat.zero_add n.succ).symm
  | negSucc n=>rfl

theorem negMagCF (H:NegCert) (z:Int) : (-z).natAbs=z.natAbs :=
  (negMagCoordCF z).trans ((H (neg z) (pos z)).trans (magCoordCF z).symm)

theorem absNegOfNatCF (n:Nat) : (Int.negOfNat n).natAbs=n := by cases n <;> rfl

theorem mulMagCoordCF (x y:Int) : (x*y).natAbs=(pos x*pos y+neg x*neg y)+(neg x*pos y+pos x*neg y) := by
  cases x with
  | ofNat x=>cases y with
    | ofNat y=>
      change x*y=(x*y+0*0)+(0*y+x*0)
      rw [Nat.mul_zero,Nat.zero_mul,Nat.mul_zero,Nat.add_zero]
    | negSucc y=>
      change (Int.negOfNat (x*y.succ)).natAbs=(x*0+0*y.succ)+(0*0+x*y.succ)
      rw [absNegOfNatCF,Nat.mul_zero,Nat.zero_mul,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.zero_add]
  | negSucc x=>cases y with
    | ofNat y=>
      change (Int.negOfNat (x.succ*y)).natAbs=(0*y+x.succ*0)+(x.succ*y+0*0)
      rw [absNegOfNatCF,Nat.zero_mul,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.add_zero]
    | negSucc y=>
      change x.succ*y.succ=(0*0+x.succ*y.succ)+(x.succ*0+0*y.succ)
      rw [Nat.zero_mul,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.add_zero]

theorem mulMagCF (H:MulCert) (x y:Int) : (x*y).natAbs=x.natAbs*y.natAbs :=
  (mulMagCoordCF x y).trans ((H (pos x) (neg x) (pos y) (neg y)).trans (congrArg₂ Nat.mul (magCoordCF x).symm (magCoordCF y).symm))

def absClean (x:Int) : Int := if x≤-x then -x else x

theorem absMagCF (H:NegCert) (x:Int) : (absClean x).natAbs=x.natAbs := by
  unfold absClean
  by_cases e:x≤-x
  · rw [if_pos e];exact negMagCF H x
  · rw [if_neg e]

theorem squareCF (x:Int) : Int.pow x 2=Int.ofNat (x.natAbs*x.natAbs) := by
  cases x with
  | ofNat n=>
    change Int.ofNat ((1*n)*n)=Int.ofNat (n*n)
    rw [Nat.one_mul]
  | negSucc n=>
    change Int.ofNat ((1*n.succ)*n.succ)=Int.ofNat (n.succ*n.succ)
    rw [Nat.one_mul]

theorem magSquareLeCF (H:SqCert) (x:Int) : Int.ofNat x.natAbs≤Int.pow x 2 := by
  rw [squareCF]
  exact intOfNatLeCF (nleToLe (H x.natAbs))

theorem squareLeCF (H:SqCert) (x:Int) : x≤Int.pow x 2 := by
  cases x with
  | ofNat n=>exact magSquareLeCF H (Int.ofNat n)
  | negSucc n=>
    rw [squareCF]
    change (Int.ofNat (n.succ*n.succ+n.succ)).NonNeg
    exact Int.NonNeg.mk _
end Peanlib.CheckedMagnitude
#print axioms Peanlib.CheckedMagnitude.magCoordCF
#print axioms Peanlib.CheckedMagnitude.negMagCF
#print axioms Peanlib.CheckedMagnitude.mulMagCF
#print axioms Peanlib.CheckedMagnitude.absMagCF
#print axioms Peanlib.CheckedMagnitude.magSquareLeCF
#print axioms Peanlib.CheckedMagnitude.squareLeCF
