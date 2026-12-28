-- Source only; unverified.
import GroupPowerPort
import Mathlib.Algebra.Group.ModEq
namespace Peanlib.CloudModEqTransport
open Peanlib.CloudGroupPower
universe u
set_option maxHeartbeats 0
section NatWitness
variable {M:Type u} [AddCommMonoid M] {a b c d p:M}
abbrev Rel (p a b:M) := ∃ m n:Nat,m • p+a=n • p+b
theorem scalarMul (a:M) (n:Nat) : ∀ m:Nat,(m*n) • a=m • (n • a) := by
  intro m
  refine Peanlib.CloudNatCastMapPrime.propagate (fun m=>(m*n) • a=m • (n • a)) ?_ ?_ m
  · rw [Nat.zero_mul,zero_nsmul,zero_nsmul]
  · intro m ih; rw [Nat.succ_mul,addScalar,ih,succ_nsmul]
theorem scalarDistrib (a b:M) (n:Nat) : n • (a+b)=n • a+n • b :=
  addCommuteSumScalar (show AddCommute a b from add_comm a b) n
theorem transRel (hab:Rel p a b) (hbc:Rel p b c) : Rel p a c := by
  obtain ⟨m,n,hm⟩ := hab
  obtain ⟨k,l,hk⟩ := hbc
  refine ⟨k+m,n+l,?_⟩
  rw [addScalar,add_assoc,hm,addScalar,add_assoc,←hk,add_left_comm]
theorem shuffle (x y z w:M) : x+y+(z+w)=x+z+(y+w) := by
  rw [add_assoc x y, ←add_assoc y z,add_comm y z,add_assoc z y,←add_assoc x z]
theorem addRel (hab:Rel p a b) (hcd:Rel p c d) : Rel p (a+c) (b+d) := by
  obtain ⟨k,l,hk⟩ := hab
  obtain ⟨m,n,hm⟩ := hcd
  refine ⟨k+m,l+n,?_⟩
  rw [addScalar,shuffle,hk,hm,addScalar,shuffle]
theorem ofScalar {n:Nat} (h:Rel (n • p) a b) : Rel p a b := by
  obtain ⟨k,l,e⟩:=h
  exact ⟨k*n,l*n,by rw [scalarMul,scalarMul];exact e⟩
theorem scale {n:Nat} (h:Rel p a b) : Rel (n • p) (n • a) (n • b) := by
  obtain ⟨k,l,e⟩:=h
  refine ⟨k,l,?_⟩
  calc
    k • (n • p)+n • a = n • (k • p+a) := by rw [scalarDistrib,←scalarMul,←scalarMul,Nat.mul_comm k n]
    _ = n • (l • p+b) := congrArg (fun t=>n • t) e
    _ = l • (n • p)+n • b := by rw [scalarDistrib,←scalarMul,←scalarMul,Nat.mul_comm l n]
theorem scaleCancel [IsAddTorsionFree M] {n:Nat} (hn:n≠0) :
    Rel (n • p) (n • a) (n • b) ↔ Rel p a b := by
  constructor
  · intro h;obtain ⟨k,l,e⟩:=h
    rw [←scalarMul,←scalarMul,Nat.mul_comm k n,Nat.mul_comm l n,scalarMul,scalarMul,←scalarDistrib,←scalarDistrib] at e
    exact ⟨k,l,(nsmul_right_inj hn).mp e⟩
  · exact scale
theorem scaleCancelForward [IsAddTorsionFree M] {n:Nat} (hn:n≠0) :
    Rel (n • p) (n • a) (n • b) → Rel p a b := (scaleCancel hn).mp

theorem shiftRight (n:Nat) (h:Rel p a b) : Rel p (a+n • p) b := by
  obtain ⟨k,l,e⟩:=h
  refine ⟨k,n+l,?_⟩
  rw [←add_assoc,e,addScalar,add_assoc (n • p),add_comm (l • p+b) (n • p)]
theorem shiftLeft (n:Nat) (h:Rel p a b) : Rel p (n • p+a) b := by
  rw [add_comm (n • p) a]
  exact shiftRight n h
theorem shiftSelfRight (n:Nat) : Rel p (a+n • p) a := by
  exact shiftRight n ⟨0,0,rfl⟩
theorem shiftSelfLeft (n:Nat) : Rel p (n • p+a) a := by
  exact shiftLeft n ⟨0,0,rfl⟩

end NatWitness
end Peanlib.CloudModEqTransport
