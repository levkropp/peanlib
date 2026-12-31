import GroupPowerPort
import Mathlib.Algebra.GroupWithZero.WithZero
namespace Peanlib.CloudWithZeroLogPower
open Peanlib.CloudNatCastMapPrime Peanlib.CloudGroupPower
universe u
private def logCF {M:Type u} [Zero M] : Option M→M
  | none=>0
  | some a=>a

section Nat
variable {M:Type u} [AddMonoid M]
private theorem zeroScalar (n:Nat) : n • (0:M)=0 := by
  refine propagate (fun k=>k•(0:M)=0) ?_ ?_ n
  · exact zero_nsmul _
  · intro k ih;rw [succ_nsmul,ih,add_zero]
private def powCF (x:Option M) (n:Nat) : Option M :=
  match x,n with
  | none,0=>some 0
  | none,_+1=>none
  | some a,n=>some (n•a)
theorem logPow (x:Option M) (n:Nat) : logCF (powCF x n)=n•logCF x := by
  cases x with
  | none=>cases n with
    | zero=>exact (zeroScalar (M:=M) 0).symm
    | succ k=>exact (zeroScalar (M:=M) (k+1)).symm
  | some a=>rfl
end Nat
section Int
variable {M:Type u} [g:AddGroup M]
local instance (priority:=4000) cleanSN : SubNegMonoid M := g.toSubNegMonoid
local instance (priority:=4000) cleanAM : AddMonoid M := cleanSN.toAddMonoid
local instance (priority:=4000) cleanZero : Zero M := cleanAM.toZero
local instance (priority:=4000) cleanNeg : Neg M := cleanSN.toNeg
private theorem zeroSignedScalar (n:Int) : n • (0:M)=0 := by
  cases n with
  | ofNat k=>change (k:Int)•(0:M)=0;rw [natCastScalar];exact zeroScalar k
  | negSucc k=>
    rw [negSuccScalar,zeroScalar]
    exact (add_zero (-(0:M))).symm.trans (g.neg_add_cancel (0:M))
private def zpowCF (x:Option M) (n:Int) : Option M :=
  match x,n with
  | none,.ofNat 0=>some 0
  | none,.ofNat (_+1)=>none
  | none,.negSucc _=>none
  | some a,n=>some (n•a)
theorem logZpow (x:Option M) (n:Int) : logCF (zpowCF x n)=n•logCF x := by
  cases x with
  | none=>cases n with
    | ofNat k=>cases k with
      | zero=>exact (zeroSignedScalar (M:=M) 0).symm
      | succ k=>exact (zeroSignedScalar (M:=M) (.ofNat (k+1))).symm
    | negSucc k=>exact (zeroSignedScalar (M:=M) (.negSucc k)).symm
  | some a=>rfl
end Int
end Peanlib.CloudWithZeroLogPower
