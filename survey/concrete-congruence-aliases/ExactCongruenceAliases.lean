import NatCRTSupport
import ModeqPort_0c884883ada34103
import ModeqPort_241e2cc38a27d828
import AbsDvdAliasSupport
import NatAddModReplay
import NatSymModReplay
namespace RootExtract.CongruenceAliases
open RootExtract.Compare RootExtract.CRT
open Peanlib.SignedCongr Peanlib.SignedBits Peanlib.SignedDiv Peanlib.SignedMagnitude Peanlib.IntFibRecPort Peanlib.IntXgcd Peanlib.ZModInt Peanlib.IntUnit Peanlib.SignedRoot
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
theorem natAddModLeft : ∀ {n a:Nat}, Nat.ModEq n (n+a) a := by
  intro n a
  have h := (nModEqIff n (n*1+a) a).mp (NatAddModReplay.exportedNegative n 1 a)
  rw [Nat.mul_one] at h
  exact h
theorem natAddModRight : ∀ {n a:Nat}, Nat.ModEq n (a+n) a := by
  intro n a
  rw [Nat.add_comm]
  exact natAddModLeft
theorem intAddModRight : ∀ {n a:Int}, Int.ModEq n (a+n) a := by
  intro n a
  have h := modeq_auto_int_modeq_add_fac_self a 1 n
  rw [intMulOneCF] at h
  exact h
theorem intAddModLeft : ∀ {n a:Int}, Int.ModEq n (n+a) a := by
  intro n a
  rw [intAddCommCF n a]
  exact intAddModRight
theorem natModDvd : ∀ {n a b:Nat}, Nat.ModEq n a b ↔ Int.ofNat n ∣ Int.ofNat b-Int.ofNat a :=
  fun {n a b} => intModNat.trans (modeq_auto_int_modeq_iff_dvd (Int.ofNat n) (Int.ofNat a) (Int.ofNat b))
theorem natModEqAbsLt : ∀ {m a b:Nat}, Nat.ModEq m a b → iabs (Int.ofNat b-Int.ofNat a)<Int.ofNat m → a=b := by
  intro m a b h hsmall
  have e := absdvd_auto_int_eq_zero_of_abs_lt_dvd (Int.ofNat m) (Int.ofNat b-Int.ofNat a) (natModDvd.mp h) hsmall
  exact Int.ofNat.inj (subZeroEqCF e).symm
theorem natSwapSum (a n u:Nat) : a+n*u=u*n+a :=
  (Nat.add_comm a (n*u)).trans (congrArg (·+a) (Nat.mul_comm n u))
theorem balancedNatExact : ∀ {a b n:Nat}, (∃ u v:Nat,u*n+a=v*n+b) ↔ Nat.ModEq n a b := by
  intro a b n
  constructor
  · rintro ⟨u,v,e⟩
    have eb : b+n*v=a+n*u := (natSwapSum b n v).trans (e.symm.trans (natSwapSum a n u).symm)
    have neg := NatSymModReplay.exportedNegative n b a (fun no=>no v (fun f=>f u eb))
    exact (nModEqIff n a b).mp neg
  · intro h
    have e := writeBalanced h
    exact ⟨b/n,a/n,(natSwapSum a n (b/n)).symm.trans (e.trans (natSwapSum b n (a/n)))⟩
theorem balancedDiff (X Y a b:Int) (h:X+a=Y+b) : b-a=X-Y := by
  have shift : (X+a)-Y=(X-Y)+a := by
    change (X+a)+(-Y)=(X+(-Y))+a
    exact (intAddAssocClean _ _ _).trans ((congrArg (X+·) (intAddCommCF a (-Y))).trans (intAddAssocClean _ _ _).symm)
  calc
    _=((Y+b)-Y)-a := congrArg (·-a) (Peanlib.IntFibRec.signedSubSumLeftCF Y b).symm
    _=((X+a)-Y)-a := congrArg (fun z=>z-Y-a) h.symm
    _=((X-Y)+a)-a := congrArg (·-a) shift
    _=X-Y := Peanlib.IntFibRec.signedSubSumRightCF _ _
theorem balancedIntExact : ∀ {a b z:Int}, (∃ u v:Nat,Int.ofNat u*z+a=Int.ofNat v*z+b) ↔ Int.ModEq z a b := by
  intro a b z
  constructor
  · rintro ⟨u,v,e⟩
    apply (modeq_auto_int_modeq_iff_dvd z a b).mpr
    refine ⟨Int.ofNat u-Int.ofNat v,?_⟩
    calc
      _=Int.ofNat u*z-Int.ofNat v*z := balancedDiff _ _ _ _ e
      _=z*Int.ofNat u-z*Int.ofNat v := congrArg₂ Int.sub (intMulCommXCF _ _) (intMulCommXCF _ _)
      _=z*(Int.ofNat u-Int.ofNat v) := by
        change z*Int.ofNat u+-(z*Int.ofNat v)=z*(Int.ofNat u+ -Int.ofNat v)
        rw [intMulAddClean,intMulNegCF]
  · intro h
    obtain ⟨t,e⟩:=modFac z b a h.symm
    cases t with
    | ofNat k=>
      refine ⟨k,0,?_⟩
      change Int.ofNat k*z+a=0*z+b
      rw [intMulCommXCF (Int.ofNat k) z,intAddCommCF (z*Int.ofNat k) a,intMulCommXCF 0 z,Int.mul_zero,zeroAddCF]
      exact e.symm
    | negSucc k=>
      refine ⟨0,k+1,?_⟩
      have H : b=a-(z*Int.ofNat (k+1)) := by
        change b=a+z*(-Int.ofNat (k+1)) at e
        rw [intMulNegCF] at e
        exact e
      have A : b+z*Int.ofNat (k+1)=a := by
        have q := Peanlib.IntFibRec.signedSubSumRightCF a (-(z*Int.ofNat (k+1)))
        change a+-(z*Int.ofNat (k+1))+-(-(z*Int.ofNat (k+1)))=a at q
        rw [intNegNegCF] at q
        exact (congrArg (·+z*Int.ofNat (k+1)) H).trans q
      change 0*z+a=Int.ofNat (k+1)*z+b
      rw [intMulCommXCF 0 z,Int.mul_zero,zeroAddCF,intMulCommXCF (Int.ofNat (k+1)) z,intAddCommCF (z*Int.ofNat (k+1)) b]
      exact A.symm
end RootExtract.CongruenceAliases
#print axioms RootExtract.CongruenceAliases.natAddModLeft
#print axioms RootExtract.CongruenceAliases.natAddModRight
#print axioms RootExtract.CongruenceAliases.intAddModRight
#print axioms RootExtract.CongruenceAliases.intAddModLeft
#print axioms RootExtract.CongruenceAliases.natModDvd
#print axioms RootExtract.CongruenceAliases.natModEqAbsLt
#print axioms RootExtract.CongruenceAliases.balancedNatExact
#print axioms RootExtract.CongruenceAliases.balancedIntExact
