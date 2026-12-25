import Mathlib.Data.Int.Order.Lemmas
import ENatPowGraphRealize
import AbsDvdSupport
namespace Peanlib.IntSqrt
open Peanlib.ENatPowCompare Peanlib.SignedMagnitude
def rootG (n r:Nat) : Prop := nPair (nle (r*r) n) (nle n.succ (r.succ*r.succ))
theorem rootReal (n:Nat) : rootG n n.sqrt := (nSqrtIff _ _).mpr rfl
def RootTotalCert : Prop := ∀ n:Nat,nEx (rootG n)
def RootSquareCert : Prop := ∀ a r:Nat,rootG (a*a) r → (r = a)
def RootLeCert : Prop := ∀ a b:Nat,nPair ((∀ r:Nat,rootG b r→nle a r)→nle (a*a) b) (nle (a*a) b→∀ r:Nat,rootG b r→nle a r)
theorem natRootSquareCF (H:RootSquareCert) (a:Nat) : (a*a).sqrt=a := H a _ (rootReal _)
theorem natRootLeCF (H:RootLeCert) (a b:Nat) : a≤b.sqrt↔a*a≤b := by
  have lhs:(∀ r:Nat,rootG b r→nle a r)↔a≤b.sqrt := by
    constructor
    · intro h;exact (nleIff _ _).mp (h _ (rootReal _))
    · intro h r hr
      have e: r=b.sqrt:=(nSqrtIff _ _).mp hr
      subst r;exact (nleIff _ _).mpr h
  exact (nBiIff lhs (nleIff _ _)).mp (H a b)
theorem sqrtGraphTotalCF (H:RootTotalCert) (n:Nat) : rootG n n.sqrt := by
  intro bad
  apply H n
  intro r hr
  have he:r=n.sqrt:=(nSqrtIff _ _).mp hr
  subst r
  exact hr bad
def iRoot (n:Int) : Int := Int.ofNat n.toNat.sqrt
def iAbs (n:Int) : Int := if n≤-n then -n else n
theorem absMagCF (n:Int) : iAbs n=Int.ofNat n.natAbs := by
  cases n with
  | ofNat n=>
    cases n with
    | zero=>rfl
    | succ n=>
      unfold iAbs
      have h:¬Int.ofNat n.succ≤ -Int.ofNat n.succ:=by
        intro h;change (Int.negSucc (n+n+1)).NonNeg at h;cases h
      rw [if_neg h];rfl
  | negSucc n=>
    unfold iAbs
    have h:Int.negSucc n≤ -Int.negSucc n:=by
      change (Int.ofNat ((n+1)+(n+1))).NonNeg
      exact Int.NonNeg.mk _
    rw [if_pos h];rfl
theorem iRootSquareCF (H:RootSquareCert) (n:Int) : iRoot (n*n)=Int.ofNat n.natAbs := by
  cases n <;> exact congrArg Int.ofNat (natRootSquareCF H _)
theorem iRootExistsSquareCF (H:RootSquareCert) (n:Int) : (∃ x:Int,x*x=n)↔iRoot n*iRoot n=n := by
  constructor
  · rintro ⟨x,hx⟩
    rw [←hx,iRootSquareCF H]
    cases x <;> rfl
  · intro h;exact ⟨iRoot n,h⟩
theorem iRootNonnegCF (H:RootTotalCert) (n:Int) : 0≤iRoot n := by
  have h:=sqrtGraphTotalCF H n.toNat
  have e: n.toNat.sqrt=n.toNat.sqrt:=(nSqrtIff _ _).mp h
  exact Eq.mp (congrArg (fun v:Nat=>0≤Int.ofNat v) e) (Int.NonNeg.mk n.toNat.sqrt)
theorem iRootNatCF (H:RootTotalCert) (n:Nat) : iRoot (Int.ofNat n)=Int.ofNat n.sqrt :=
  congrArg Int.ofNat ((nSqrtIff _ _).mp (sqrtGraphTotalCF H n))
theorem iAbsRootCF (H:RootLeCert) {a b:Int} (hb:0≤b) : iAbs a≤iRoot b↔a*a≤b := by
  cases b with
  | negSucc b=>
    change (Int.negSucc b).NonNeg at hb;cases hb
  | ofNat b=>
    rw [absMagCF]
    have q:a*a=Int.ofNat (a.natAbs*a.natAbs):=by cases a <;> rfl
    rw [q]
    exact (castLeAbsCF _ _).symm.trans ((natRootLeCF H _ _).trans (castLeAbsCF _ _))
theorem iAbsRootPowCF (H:RootLeCert) {a b:Int} (hb:0≤b) : iAbs a≤iRoot b↔Int.pow a 2≤b := by
  have q:Int.pow a 2=a*a:=by
    cases a with
    | ofNat a=>change Int.ofNat (Nat.pow a 2)=Int.ofNat (a*a);exact congrArg Int.ofNat (congrArg (fun n=>n*a) (Nat.one_mul a))
    | negSucc a=>change Int.ofNat (Nat.pow a.succ 2)=Int.ofNat (a.succ*a.succ);exact congrArg Int.ofNat (congrArg (fun n=>n*a.succ) (Nat.one_mul a.succ))
  rw [q];exact iAbsRootCF H hb
end Peanlib.IntSqrt
#print axioms Peanlib.IntSqrt.iRoot
#print axioms Peanlib.IntSqrt.iAbs
#print axioms Peanlib.IntSqrt.natRootSquareCF
#print axioms Peanlib.IntSqrt.natRootLeCF
#print axioms Peanlib.IntSqrt.sqrtGraphTotalCF
#print axioms Peanlib.IntSqrt.absMagCF
#print axioms Peanlib.IntSqrt.iRootSquareCF
#print axioms Peanlib.IntSqrt.iRootExistsSquareCF
#print axioms Peanlib.IntSqrt.iRootNonnegCF
#print axioms Peanlib.IntSqrt.iRootNatCF
#print axioms Peanlib.IntSqrt.iAbsRootCF
#print axioms Peanlib.IntSqrt.iAbsRootPowCF
