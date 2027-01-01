import GroupPowerPort
import Mathlib.Algebra.Ring.Divisibility.Lemmas
namespace Peanlib.CloudNilpotent
open Peanlib.CloudNatCastMapPrime Peanlib.CloudGroupPower
universe u
set_option linter.unusedSectionVars false
variable {R:Type u}
section Semiring
variable {x y:R} {n m p:Nat} [Semiring R]
private theorem powComm (h:Commute x y) (k:Nat) : y^k*x=x*y^k := by
  refine propagate (fun k=>y^k*x=x*y^k) ?_ ?_ k
  · rw [pow_zero,one_mul,mul_one]
  · intro j ih
    rw [pow_succ,mul_assoc (y^j),←show x*y=y*x from h,←mul_assoc (y^j),ih,mul_assoc]
private theorem zeroPowFrom {n k:Nat} (h:n≤k) (hy:y^n=0):y^k=0 := by
  obtain ⟨d,hd⟩:=Nat.le.dest h
  rw [←hd,addPower,hy,zero_mul]
private theorem stepBound (n m p k:Nat) (h:n+(m+1)≤(p+1)+k+1) : n+m≤p+k+1 := by
  have e1 : n+(m+1)=(n+m)+1 := (Nat.add_assoc n m 1).symm
  have e2 : (p+1)+k+1=(p+k+1)+1 := by rw [Nat.add_right_comm p 1 k]
  rw [e1,e2] at h
  exact Nat.le_of_succ_le_succ h
private theorem weightBound (n m p k:Nat) (h:n+(m+1)≤(p+1)+k+1) : n+(m+1)≤p+(k+1)+1 := by
  rw [←Nat.add_assoc p k 1,Nat.add_right_comm p k 1]
  exact h
private theorem baseBound (n m k:Nat) (h:n+(m+1)≤0+k+1) : n≤k := by
  rw [Nat.zero_add,←Nat.add_assoc] at h
  exact Nat.le_trans (Nat.le_add_right n m) (Nat.le_of_succ_le_succ h)
private theorem weighted (hc:Commute x y) (n:Nat) (hy:y^n=0) (p:Nat) :
    ∀ m k:Nat,n+m≤p+k+1→x^m∣y^k*(x+y)^p := by
  refine propagate (fun p=>∀ m k:Nat,n+m≤p+k+1→x^m∣y^k*(x+y)^p) ?_ ?_ p
  · intro m k h
    cases m with
    | zero => exact ⟨y^k*(x+y)^0,by rw [pow_zero x,one_mul]⟩
    | succ m =>
      refine ⟨0,?_⟩
      rw [zeroPowFrom (baseBound n m k h) hy,zero_mul,mul_zero]
  · intro j ih m k h
    cases m with
    | zero => exact ⟨y^k*(x+y)^(j+1),by rw [pow_zero x,one_mul]⟩
    | succ m =>
      obtain ⟨a,ha⟩:=ih m k (stepBound n m j k h)
      obtain ⟨b,hb⟩:=ih (m+1) (k+1) (weightBound n m j k h)
      refine ⟨a+b,?_⟩
      calc
        y^k*(x+y)^(j+1) = y^k*((x+y)*(x+y)^j) := by rw [leftSucc]
        _ = y^k*(x*(x+y)^j+y*(x+y)^j) := by rw [add_mul]
        _ = y^k*(x*(x+y)^j)+y^k*(y*(x+y)^j) := by rw [mul_add]
        _ = x*(y^k*(x+y)^j)+y^(k+1)*(x+y)^j := by rw [←mul_assoc (y^k) x, powComm hc, mul_assoc x, ←mul_assoc (y^k) y, ←pow_succ]
        _ = x*(x^m*a)+x^(m+1)*b := by rw [ha,hb]
        _ = x^(m+1)*(a+b) := by rw [mul_add, leftSucc x m, ←mul_assoc x (x^m) a]
theorem addRight (hp:n+m≤p+1) (h_comm:Commute x y) (hy:y^n=0) : x^m∣(x+y)^p := by
  have h:=weighted h_comm n hy p m 0 (by rw [Nat.add_zero];exact hp)
  rw [pow_zero,one_mul] at h
  exact h
theorem addLeft (hp:n+m≤p+1) (h_comm:Commute x y) (hx:x^n=0) : y^m∣(x+y)^p := by
  rw [add_comm x y]
  exact addRight hp h_comm.symm hx
end Semiring
section Ring
variable {x y:R} {n m p:Nat} [g:Ring R]
local instance (priority:=4000) cleanNeg : Neg R := g.toAddGroupWithOne.toAddGroup.toSubNegMonoid.toNeg
local instance (priority:=4000) cleanSub : Sub R := g.toAddGroupWithOne.toAddGroup.toSubNegMonoid.toSub
local instance (priority:=3000) cleanSubNegZero : SubNegZeroMonoid R where
  toSubNegMonoid := g.toAddGroupWithOne.toAddGroup.toSubNegMonoid
  neg_zero := by
    let ag := g.toAddGroupWithOne.toAddGroup
    let z := ag.toSubNegMonoid.toAddMonoid.toAddZeroClass.toZero.zero
    exact (ag.toSubNegMonoid.toAddMonoid.toAddZeroClass.add_zero (ag.toSubNegMonoid.toNeg.neg z)).symm.trans (ag.neg_add_cancel z)
private theorem negChoice (a:R) (k:Nat) : (-a)^k=a^k ∨ (-a)^k= -(a^k) := by
  refine propagate (fun k=> (-a)^k=a^k ∨ (-a)^k= -(a^k)) ?_ ?_ k
  · exact Or.inl (by rw [pow_zero,pow_zero])
  · intro j ih
    cases ih with
    | inl h => exact Or.inr (by rw [pow_succ,pow_succ,h,mul_neg])
    | inr h => exact Or.inl (by rw [pow_succ,pow_succ,h,neg_mul,mul_neg,neg_neg])
private theorem negNilpotent {a:R} {k:Nat} (h:a^k=0) : (-a)^k=0 := by
  cases negChoice a k with
  | inl e => exact e.trans h
  | inr e => rw [e,h,neg_zero]
private theorem commuteNeg (h:Commute x y):Commute x (-y) := by
  change x*(-y)=(-y)*x
  rw [mul_neg,neg_mul,show x*y=y*x from h]
private theorem commuteSub (h:Commute x y):Commute x (y-x) := by
  change x*(y-x)=(y-x)*x
  rw [mul_sub,sub_mul,show x*y=y*x from h]
private theorem negTarget {a b:R} (k:Nat) (h:a∣(-b)^k):a∣b^k := by
  obtain ⟨w,hw⟩:=h
  cases negChoice b k with
  | inl e => exact ⟨w,e.symm.trans hw⟩
  | inr e =>
    refine ⟨-w,?_⟩
    rw [mul_neg,←hw,e,neg_neg]
private theorem negSource {a b:R} (k:Nat) (h:(-a)^k∣b):a^k∣b := by
  obtain ⟨w,hw⟩:=h
  cases negChoice a k with
  | inl e => exact ⟨w,by rw [hw,e]⟩
  | inr e => exact ⟨-w,by rw [hw,e,neg_mul,mul_neg]⟩
theorem subPow (hp:n+m≤p+1) (h_comm:Commute x y) (h:(x-y)^n=0): x^m∣y^p := by
  have he:-(x-y)=y-x := by rw [sub_eq_add_neg,sub_eq_add_neg,neg_add_rev,neg_neg]
  have hy:(y-x)^n=0 := by rw [←he];exact negNilpotent h
  have d:=addRight hp (commuteSub h_comm) hy
  have e:x+(y-x)=y := by rw [add_comm,sub_add_cancel]
  rw [e] at d
  exact d
theorem addPow (hp:n+m≤p+1) (h_comm:Commute x y) (h:(x+y)^n=0): x^m∣y^p := by
  have hn:(x-(-y))^n=0 := by rw [sub_eq_add_neg,neg_neg];exact h
  exact negTarget p (subPow hp (commuteNeg h_comm) hn)
theorem subRight (hp:n+m≤p+1) (h_comm:Commute x y) (hy:y^n=0): x^m∣(x-y)^p := by
  have d:=addRight hp (commuteNeg h_comm) (negNilpotent hy)
  rw [←sub_eq_add_neg] at d
  exact d
theorem subLeft (hp:n+m≤p+1) (h_comm:Commute x y) (hx:x^n=0): y^m∣(x-y)^p := by
  have d:=addLeft hp (commuteNeg h_comm) hx
  rw [←sub_eq_add_neg] at d
  exact negSource m d
theorem addDvdRight (hp:n+m≤p+1) (h_comm:Commute x y) (hx:x^n=0): (x+y)^m∣y^p := by
  have hc:Commute (x+y) y := by
    change (x+y)*y=y*(x+y)
    rw [add_mul,mul_add,show x*y=y*x from h_comm]
  have hh:((x+y)-y)^n=0 := by rw [add_sub_cancel_right];exact hx
  exact subPow hp hc hh
theorem addDvdLeft (hp:n+m≤p+1) (h_comm:Commute x y) (hy:y^n=0): (x+y)^m∣x^p := by
  rw [add_comm x y]
  exact addDvdRight hp h_comm.symm hy
end Ring
section Scalar
theorem dvdNatSMul [NonUnitalSemiring R] {x y:R} (n:Nat) (h:x∣y):x∣n•y := by
  obtain ⟨a,ha⟩:=h
  refine propagate (fun n=>x∣n•y) ?_ ?_ n
  · exact ⟨0,by rw [zero_nsmul,mul_zero]⟩
  · intro j ⟨b,hb⟩
    exact ⟨b+a,by rw [succ_nsmul,hb,ha,mul_add]⟩
section SignedScalar
variable [g:NonUnitalRing R]
local instance (priority:=4000) scalarNeg : Neg R := g.toNonUnitalNonAssocRing.toAddCommGroup.toAddGroup.toSubNegMonoid.toNeg
local instance (priority:=4000) scalarAddGroup : AddGroup R := g.toNonUnitalNonAssocRing.toAddCommGroup.toAddGroup
theorem dvdIntSMul {x y:R} (z:Int) (h:x∣y):x∣z•y := by
  have hz (n:Nat) : (Int.ofNat n)•y=n•y := by
    refine propagate (fun n=>(Int.ofNat n)•y=n•y) ?_ ?_ n
    · exact (SubNegMonoid.zsmul_zero' y).trans (zero_nsmul y).symm
    · intro j ih
      calc
        (Int.ofNat j.succ)•y=(Int.ofNat j)•y+y:=SubNegMonoid.zsmul_succ' j y
        _=j•y+y:=congrArg (fun a:R=>a+y) ih
        _=j.succ•y:=(AddMonoid.nsmul_succ j y).symm
  cases z with
  | ofNat n => rw [hz];exact dvdNatSMul n h
  | negSucc n =>
    rw [SubNegMonoid.zsmul_neg']
    change x∣ -((Int.ofNat n.succ)•y)
    rw [hz]
    obtain ⟨a,ha⟩:=dvdNatSMul n.succ h
    exact ⟨-a,by rw [ha,mul_neg]⟩
end SignedScalar
end Scalar
end Peanlib.CloudNilpotent
