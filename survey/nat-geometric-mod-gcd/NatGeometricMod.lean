import SignedRootProof
import GeometricStepArithmetic
import GeometricStrictReplay
import GeometricAddReplay
import Mathlib.Data.Nat.GCD.Basic
namespace RootExtract.GeometricMod
open RootExtract.Compare
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
theorem powAddPA (a d b:Nat) : Nat.pow a (d+b)=Nat.pow a d*Nat.pow a b :=
  Peanlib.ENatPow.natAddExp GeometricAddReplay.exportedNegative a d b
theorem powStrictPA {a d b:Nat} (ha:1<a) (hdb:d<b) : Nat.pow a d<Nat.pow a b :=
  Peanlib.ENatPow.natStrictExp GeometricStrictReplay.exportedNegative ha hdb
theorem predSucc (x:Nat) (h:0<x) : x-1+1=x := by
  cases x with
  | zero=>exact False.elim (Nat.not_lt_zero _ h)
  | succ x=>rfl
theorem predStrict (x y:Nat) (hx:0<x) (hy:0<y) (h:x<y) : x-1<y-1 := by
  cases x with
  | zero=>exact False.elim (Nat.not_lt_zero _ hx)
  | succ x=>
    cases y with
    | zero=>exact False.elim (Nat.not_lt_zero _ hy)
    | succ y=>exact Nat.le_of_succ_le_succ h
theorem geometricStep (x y:Nat) (hx:0<x) (hy:0<y) : x*y-1=y*(x-1)+(y-1) := by
  have e:=GeometricStepReplay.arithmetic (x-1) (y-1)
  rw [predSucc x hx,predSucc y hy] at e
  exact congrArg (·-1) e
theorem modPlusMultiple (m a q:Nat) : (m*q+a)%m=a%m := by
  apply readBalanced (u:=0) (v:=q)
  rw [Nat.mul_zero,Nat.add_zero,Nat.add_comm]
theorem zeroBaseMinusOne (n:Nat) : Nat.pow 0 n-1=0 := by cases n <;> rfl
theorem oneBaseMinusOne (n:Nat) : Nat.pow 1 n-1=0 := by
  have h : Nat.pow 1 n=1 := Nat.one_pow n
  rw [h]
theorem modGeometricCore (a b:Nat) (ha:1<a) (hb:0<b) (c:Nat) :
    (Nat.pow a c-1)%(Nat.pow a b-1)=Nat.pow a (c%b)-1 := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
    have ap : 0<a:=Nat.lt_trans (Nat.succ_pos 0) ha
    by_cases h:c<b
    · have powLt:=predStrict _ _ (Nat.pow_pos ap) (Nat.pow_pos ap) (powStrictPA ha h)
      have e1 : (Nat.pow a c-1)%(Nat.pow a b-1)=Nat.pow a c-1 := Peanlib.ZModInt.smallModPACF Replay_divext_auto_8023228f2c6e6f69.exportedNegative _ _ powLt
      have e2 : c%b=c := Peanlib.ZModInt.smallModPACF Replay_divext_auto_8023228f2c6e6f69.exportedNegative _ _ h
      exact e1.trans (congrArg (fun z=>Nat.pow a z-1) e2.symm)
    · have le : b≤c:=Nat.le_of_not_gt h
      let d:=c-b
      have db : d+b=c := (Nat.add_comm d b).trans (addSub le)
      have dc : d<c := by
        have hh := Nat.add_lt_add_left hb d
        rw [Nat.add_zero,db] at hh
        exact hh
      have ep : Nat.pow a c-1=Nat.pow a d*(Nat.pow a b-1)+(Nat.pow a d-1) := by
        rw [← db,powAddPA,Nat.mul_comm (Nat.pow a d) (Nat.pow a b)]
        exact geometricStep _ _ (Nat.pow_pos ap) (Nat.pow_pos ap)
      have modPow : (Nat.pow a c-1)%(Nat.pow a b-1)=(Nat.pow a d-1)%(Nat.pow a b-1) := by
        rw [ep,Nat.mul_comm (Nat.pow a d) (Nat.pow a b-1)]
        exact modPlusMultiple _ _ _
      have modExp : c%b=d%b := by
        have e := db.symm.trans ((Nat.add_comm d b).trans (congrArg (·+d) (Nat.mul_one b).symm))
        exact (congrArg (·%b) e).trans (modPlusMultiple b d 1)
      exact modPow.trans ((ih d dc).trans (congrArg (fun r=>Nat.pow a r-1) modExp.symm))
theorem modGeometricExact (a b c:Nat) : (Nat.pow a c-1)%(Nat.pow a b-1)=Nat.pow a (c%b)-1 := by
  cases a with
  | zero=>rw [zeroBaseMinusOne c,zeroBaseMinusOne b,zeroBaseMinusOne (c%b)]
  | succ a=>
    cases a with
    | zero=>rw [oneBaseMinusOne c,oneBaseMinusOne b,oneBaseMinusOne (c%b)]
    | succ a=>
      cases b with
      | zero=>change (Nat.pow a.succ.succ c-1)%0=Nat.pow a.succ.succ (c%0)-1
              rw [modZero,modZero]
      | succ b=>exact modGeometricCore _ _ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le a))) (Nat.succ_pos b) c
theorem gcdZeroLeftClean (b:Nat) : Nat.gcd 0 b=b :=
  ((greatestIff 0 b b).mp ⟨dvdToZero _,dvdSelf _,fun _ _ h=>h⟩).symm
theorem gcdRecClean (a b:Nat) (ha:0<a) : Nat.gcd a b=Nat.gcd (b%a) a :=
  ((greatestIff a b (Nat.gcd (b%a) a)).mp (stepGreatest ha (gcdGreatest (b%a) a))).symm
theorem gcdGeometricCore (a:Nat) (ha:1<a) (b c:Nat) :
    Nat.gcd (Nat.pow a b-1) (Nat.pow a c-1)=Nat.pow a (Nat.gcd b c)-1 := by
  induction b using Nat.strongRecOn generalizing c with
  | ind b ih =>
    by_cases hb:b=0
    · subst b
      change Nat.gcd 0 (Nat.pow a c-1)=Nat.pow a (Nat.gcd 0 c)-1
      rw [gcdZeroLeftClean,gcdZeroLeftClean]
    · have bp:=RootExtract.ScopeListSum.nPosNe b hb
      have pp : 1<Nat.pow a b := powStrictPA (d:=0) ha bp
      have mp : 0<Nat.pow a b-1 := predStrict 1 _ (Nat.succ_pos 0) (Nat.lt_trans (Nat.succ_pos 0) pp) pp
      rw [gcdRecClean _ _ mp,modGeometricExact,ih (c%b) (Nat.mod_lt c bp) b,←gcdRecClean b c bp]
theorem gcdGeometricExact (a b c:Nat) :
    Nat.gcd (Nat.pow a b-1) (Nat.pow a c-1)=Nat.pow a (Nat.gcd b c)-1 := by
  cases a with
  | zero=>rw [zeroBaseMinusOne b,zeroBaseMinusOne c,zeroBaseMinusOne (Nat.gcd b c)];rfl
  | succ a=>
    cases a with
    | zero=>rw [oneBaseMinusOne b,oneBaseMinusOne c,oneBaseMinusOne (Nat.gcd b c)];rfl
    | succ a=>exact gcdGeometricCore _ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le a))) b c
end RootExtract.GeometricMod
#print axioms RootExtract.GeometricMod.modGeometricExact
#print axioms RootExtract.GeometricMod.gcdGeometricExact
