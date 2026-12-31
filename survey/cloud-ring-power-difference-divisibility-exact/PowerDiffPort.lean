import GroupPowerPort
import Mathlib.Algebra.Ring.GeomSum
namespace Peanlib.CloudPowerDiff
open Peanlib.CloudNatCastMapPrime Peanlib.CloudGroupPower Peanlib.Compare
universe u
set_option linter.unusedSectionVars false
variable {R:Type u} [g:Ring R]
local instance (priority:=4000) cleanNeg : Neg R := g.toAddGroupWithOne.toAddGroup.toSubNegMonoid.toNeg
local instance (priority:=4000) cleanSub : Sub R := g.toAddGroupWithOne.toAddGroup.toSubNegMonoid.toSub
local instance (priority:=3000) cleanSubNegZero : SubNegZeroMonoid R where
  toSubNegMonoid := g.toAddGroupWithOne.toAddGroup.toSubNegMonoid
  neg_zero := by
    let ag := g.toAddGroupWithOne.toAddGroup
    let z := ag.toSubNegMonoid.toAddMonoid.toAddZeroClass.toZero.zero
    exact (ag.toSubNegMonoid.toAddMonoid.toAddZeroClass.add_zero (ag.toSubNegMonoid.toNeg.neg z)).symm.trans (ag.neg_add_cancel z)
theorem commuteDvd {x y:R} (h:Commute x y) (n:Nat) : x-y ∣ x^n-y^n := by
  refine propagate (fun k=>x-y ∣ x^k-y^k) ?_ ?_ n
  · exact ⟨0,by rw [pow_zero,pow_zero,sub_self,mul_zero]⟩
  · intro k ⟨z,hz⟩
    refine ⟨x^k+y*z,?_⟩
    have hc:(x-y)*y=y*(x-y) := by rw [sub_mul,mul_sub,show x*y=y*x from h]
    symm
    calc
      (x-y)*(x^k+y*z) = (x-y)*x^k + y*((x-y)*z) := by rw [mul_add,←mul_assoc (x-y) y z,hc,mul_assoc]
      _= x*x^k-y*x^k + y*(x^k-y^k) := by rw [sub_mul,←hz]
      _= x*x^k-y*y^k := by rw [mul_sub,sub_add_sub_cancel]
      _=x^(k+1)-y^(k+1) := by rw [leftSucc,leftSucc]
theorem oneSubDvd (x:R) (n:Nat) : 1-x ∣ 1-x^n := by
  have h:Commute (1:R) x := by change 1*x=x*1;rw [one_mul,mul_one]
  have d:=commuteDvd h n
  rw [onePower] at d
  exact d
theorem subOneDvd (x:R) (n:Nat) : x-1 ∣ x^n-1 := by
  have h:Commute x (1:R) := by change x*1=1*x;rw [one_mul,mul_one]
  have d:=commuteDvd h n
  rw [onePower] at d
  exact d
theorem powMulDvd (x:R) (m n:Nat) : x^m-1 ∣ x^(m*n)-1 := by
  rw [mulPower];exact subOneDvd _ _
theorem expDvd {r:R} {a b:Nat} (h:a∣b) : r^a-1 ∣ r^b-1 := by
  obtain ⟨k,hk⟩:=h
  rw [hk];exact powMulDvd r a k
theorem commDvd {S:Type u} [CommRing S] (x y:S) (n:Nat) : x-y ∣ x^n-y^n :=
  commuteDvd (show Commute x y from mul_comm _ _) n
private theorem negOddPower (y:R) {n:Nat} (h:∃ k:Nat,n=2*k+1) : (-y)^n= -(y^n) := by
  obtain ⟨k,hk⟩:=h
  have e:(-y)^2=y^2 := by rw [pow_succ,pow_one,pow_succ,pow_one,neg_mul,mul_neg,neg_neg]
  rw [hk,pow_succ,mulPower,e,←mulPower,pow_succ,mul_neg]
private theorem oddCommDvd {x y:R} (hc:Commute x y) {n:Nat} (h:∃ k:Nat,n=2*k+1) :
    x+y ∣ x^n+y^n := by
  have hneg:Commute x (-y) := by
    change x*(-y)=(-y)*x
    rw [mul_neg,neg_mul,show x*y=y*x from hc]
  have d:=commuteDvd hneg n
  rw [negOddPower y h,sub_eq_add_neg,sub_eq_add_neg,neg_neg,neg_neg] at d
  exact d
theorem oddDvd {S:Type u} [CommRing S] (x y:S) {n:Nat} (h:∃ k:Nat,n=2*k+1) :
    x+y ∣ x^n+y^n := oddCommDvd (show Commute x y from mul_comm _ _) h
private theorem npZero (p:Nat) : Nat.pow p 0=1 := rfl
private theorem npSucc (p k:Nat) : Nat.pow p (k+1)=Nat.pow p k*p := rfl
private theorem natAddMul (a b c:Nat): (a+b)*c=a*c+b*c :=
  (Nat.mul_comm _ _).trans ((Nat.mul_add c a b).trans
    ((congrArg (fun x => x+c*b) (Nat.mul_comm c a)).trans (congrArg (fun x => a*c+x) (Nat.mul_comm c b))))
private theorem natGeomWitness (p:Nat) (hp:1≤p) (n:Nat) : ∃ w:Nat,Nat.pow p n=1+(p-1)*w := by
  refine propagate (fun k=>∃ w:Nat,Nat.pow p k=1+(p-1)*w) ?_ ?_ n
  · exact ⟨0,rfl⟩
  · intro k ⟨w,hw⟩
    refine ⟨1+w*p,?_⟩
    calc
      Nat.pow p (k+1) = (1+(p-1)*w)*p := by rw [npSucc,hw]
      _=p+(p-1)*(w*p) := by rw [natAddMul,Nat.one_mul,Peanlib.Compare.mulAssoc]
      _=1+(p-1)+(p-1)*(w*p) := congrArg (fun z:Nat=>z+(p-1)*(w*p))
        (addSub hp).symm
      _=1+(p-1)*(1+w*p) := by rw [Nat.mul_add,Nat.mul_one,Nat.add_assoc]
private theorem natPowAdd (p m n:Nat) : Nat.pow p (m+n)=Nat.pow p m*Nat.pow p n := by
  refine propagate (fun k=>Nat.pow p (m+k)=Nat.pow p m*Nat.pow p k) ?_ ?_ n
  · rw [Nat.add_zero,npZero,Nat.mul_one]
  · intro k ih;rw [Nat.add_succ,npSucc,ih,npSucc,Peanlib.Compare.mulAssoc]
private theorem natPowMul (p m n:Nat) : Nat.pow p (m*n)=Nat.pow (Nat.pow p m) n := by
  refine propagate (fun k=>Nat.pow p (m*k)=Nat.pow (Nat.pow p m) k) ?_ ?_ n
  · rw [Nat.mul_zero,npZero,npZero]
  · intro k ih;rw [Nat.mul_succ,natPowAdd,ih,npSucc]
private theorem natExpDiffDvd {p a b:Nat} (hp:1≤p) (h:a∣b) : Nat.pow p a-1 ∣ Nat.pow p b-1 := by
  obtain ⟨q,hq⟩:=h
  rw [hq]
  have pos:1≤Nat.pow p a:=Nat.pow_pos hp
  obtain ⟨w,hw⟩:=natGeomWitness (Nat.pow p a) pos q
  have e:Nat.pow p (a*q)=Nat.pow (Nat.pow p a) q:=natPowMul p a q
  refine ⟨w,?_⟩
  rw [e,hw,Nat.add_comm 1]
  rfl
theorem nestedExpDvd {r:R} {p a b:Nat} (h:a∣b) : r^(Nat.pow p a)-r ∣ r^(Nat.pow p b)-r := by
  cases p with
  | zero =>
    cases b with
    | zero=>refine ⟨0,?_⟩;rw [npZero,pow_one,sub_self,mul_zero]
    | succ b=>
      cases a with
      | zero=>obtain ⟨q,hq⟩:=h;rw [Nat.zero_mul] at hq;exact False.elim (Nat.noConfusion hq)
      | succ a=>refine ⟨1,?_⟩;rw [npSucc,Nat.mul_zero,npSucc,Nat.mul_zero,mul_one]
  | succ p=>
    have hp:1≤p+1:=Nat.succ_le_succ (Nat.zero_le p)
    have ha:1≤Nat.pow (p+1) a:=Nat.pow_pos hp
    have hb:1≤Nat.pow (p+1) b:=Nat.pow_pos hp
    have d:=natExpDiffDvd hp h
    have eq (k:Nat) (hk:1≤k) : r^k-r=r*(r^(k-1)-1) := by
      rw [mul_sub,mul_one,←leftSucc,Nat.add_comm (k-1) 1,addSub hk]
    rw [eq _ ha,eq _ hb]
    obtain ⟨q,hq⟩:=expDvd (r:=r) d
    exact ⟨q,by rw [hq,mul_assoc]⟩
end Peanlib.CloudPowerDiff
#print axioms Peanlib.CloudPowerDiff.commuteDvd
#print axioms Peanlib.CloudPowerDiff.oneSubDvd
#print axioms Peanlib.CloudPowerDiff.subOneDvd
#print axioms Peanlib.CloudPowerDiff.powMulDvd
#print axioms Peanlib.CloudPowerDiff.expDvd
#print axioms Peanlib.CloudPowerDiff.commDvd
#print axioms Peanlib.CloudPowerDiff.oddDvd

#print axioms Peanlib.CloudPowerDiff.nestedExpDvd

