import GroupPowerPort
import Mathlib.Algebra.Ring.GeomSum
namespace Peanlib.CloudNatOddPowerDiv
open Peanlib.CloudNatCastMapPrime Peanlib.Compare
private theorem natAddMul (a b c:Nat): (a+b)*c=a*c+b*c :=
  (Nat.mul_comm _ _).trans ((Nat.mul_add c a b).trans
    ((congrArg (fun x => x+c*b) (Nat.mul_comm c a)).trans (congrArg (fun x => a*c+x) (Nat.mul_comm c b))))
private theorem squareSplit (x t:Nat) :
    (x+t)*(x+t)=x*x+(x+(x+t))*t := by
  calc
    (x+t)*(x+t)=(x+t)*x+(x+t)*t := Nat.mul_add _ _ _
    _=x*x+t*x+(x+t)*t := congrArg (fun k=>k+(x+t)*t) (natAddMul x t x)
    _=x*x+(x*t+(x+t)*t) := by rw [Nat.mul_comm t x,Nat.add_assoc]
    _=x*x+(x+(x+t))*t := congrArg (fun z=>x*x+z) (natAddMul x (x+t) t).symm
private theorem powTwo (a n:Nat) : Nat.pow a (n+2)=Nat.pow a n*(a*a) :=
  mulAssoc _ _ _
private theorem expStep (k:Nat) : 2*(k+1)+1=(2*k+1)+2 := by
  rw [Nat.mul_succ]
private theorem oddWitness (x t k:Nat) : ∃ w:Nat,
    Nat.pow x (2*k+1)+Nat.pow (x+t) (2*k+1)=(x+(x+t))*w := by
  let y:=x+t
  refine propagate (fun k=>∃ w:Nat,Nat.pow x (2*k+1)+Nat.pow y (2*k+1)=(x+y)*w) ?_ ?_ k
  · refine ⟨1,?_⟩
    change 1*x+1*y=(x+y)*1
    rw [Nat.one_mul,Nat.one_mul,Nat.mul_one]
  · intro j ⟨w,hw⟩
    let n:=2*j+1
    refine ⟨w*(x*x)+t*Nat.pow y n,?_⟩
    rw [expStep,powTwo,powTwo]
    change Nat.pow x n*(x*x)+Nat.pow y n*(y*y)=(x+y)*(w*(x*x)+t*Nat.pow y n)
    symm
    calc
      (x+y)*(w*(x*x)+t*Nat.pow y n)=((x+y)*w)*(x*x)+((x+y)*t)*Nat.pow y n := by
        rw [Nat.mul_add, mulAssoc, mulAssoc]
      _=(Nat.pow x n+Nat.pow y n)*(x*x)+Nat.pow y n*((x+y)*t) := by
        rw [←hw,Nat.mul_comm ((x+y)*t) (Nat.pow y n)]
      _=Nat.pow x n*(x*x)+Nat.pow y n*(x*x+(x+y)*t) := by
        rw [natAddMul,Nat.mul_add,Nat.add_assoc]
      _=Nat.pow x n*(x*x)+Nat.pow y n*(y*y) := by
        exact congrArg (fun z=>Nat.pow x n*(x*x)+Nat.pow y n*z) (squareSplit x t).symm

theorem oddSumDvd (x y:Nat) {n:Nat} (h:∃ k:Nat,n=2*k+1) : x+y ∣ Nat.pow x n+Nat.pow y n := by
  obtain ⟨k,rfl⟩:=h
  rcases Nat.le_total x y with hxy|hyx
  · obtain ⟨t,rfl⟩:=Nat.le.dest hxy
    obtain ⟨w,hw⟩:=oddWitness x t k
    exact ⟨w,hw⟩
  · obtain ⟨t,rfl⟩:=Nat.le.dest hyx
    obtain ⟨w,hw⟩:=oddWitness y t k
    refine ⟨w,?_⟩
    rw [Nat.add_comm (y+t) y,Nat.add_comm (Nat.pow (y+t) _) (Nat.pow y _)]
    exact hw
end Peanlib.CloudNatOddPowerDiv
