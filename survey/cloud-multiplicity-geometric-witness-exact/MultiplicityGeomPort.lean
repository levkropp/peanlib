import RangeFoldPort
import PowerDiffPort
import Mathlib.NumberTheory.Multiplicity
namespace Peanlib.CloudMultiplicityGeom
open Peanlib.CloudNatCastMapPrime Peanlib.CloudGeomRange Peanlib.CloudPowerDiff Peanlib.CloudGroupPower
universe u
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
section Arithmetic
variable {R : Type u} [g : CommRing R]
local instance (priority:=4000) cleanNeg : Neg R := g.toRing.toAddGroupWithOne.toAddGroup.toSubNegMonoid.toNeg
local instance (priority:=4000) cleanSub : Sub R := g.toRing.toAddGroupWithOne.toAddGroup.toSubNegMonoid.toSub
local instance (priority:=3000) cleanSubNegZero : SubNegZeroMonoid R where
  toSubNegMonoid := g.toRing.toAddGroupWithOne.toAddGroup.toSubNegMonoid
  neg_zero := by
    let ag := g.toRing.toAddGroupWithOne.toAddGroup
    let z := ag.toSubNegMonoid.toAddMonoid.toAddZeroClass.toZero.zero
    exact (ag.toSubNegMonoid.toAddMonoid.toAddZeroClass.add_zero (ag.toSubNegMonoid.toNeg.neg z)).symm.trans (ag.neg_add_cancel z)
private theorem dvdTransCF {a b c:R} (h:a∣b) (j:b∣c) : a∣c := by
  obtain ⟨x,hx⟩:=h
  obtain ⟨y,hy⟩:=j
  exact ⟨x*y,by rw [hy,hx,mul_assoc]⟩
private theorem dvdMulCF {p a:R} (h:p∣a) (b:R) : p∣a*b := by
  obtain ⟨w,hw⟩:=h
  exact ⟨w*b,by rw [hw,mul_assoc]⟩
private theorem dvdSumDiff (p:R) (f h:Nat→R) (n:Nat) :
    (∀ i<n,p∣f i-h i) → p∣sumCF f n-sumCF h n := by
  refine propagate (fun k=>(∀ i<k,p∣f i-h i)→p∣sumCF f k-sumCF h k) ?_ ?_ n
  · intro _
    refine ⟨0,?_⟩
    change (0:R)-0=p*0
    rw [sub_self,mul_zero]
  · intro k ih H
    obtain ⟨a,ha⟩:=H k (Nat.lt_succ_self k)
    obtain ⟨b,hb⟩:=ih (fun i hi=>H i (Nat.lt_trans hi (Nat.lt_succ_self k)))
    refine ⟨a+b,?_⟩
    rw [sumSucc,sumSucc,mul_add,←ha,←hb]
    conv_lhs => simp only [sub_eq_add_neg,neg_add_rev,add_assoc,add_comm,add_left_comm]
    conv_rhs => simp only [sub_eq_add_neg,neg_add_rev,add_assoc,add_comm,add_left_comm]
private theorem dvdTransfer {p a b:R} (h:p∣a-b) : (p∣a)↔(p∣b) := by
  obtain ⟨w,hw⟩:=h
  constructor
  · intro ⟨a',ha⟩
    refine ⟨a'-w,?_⟩
    rw [mul_sub,←ha,←hw,sub_eq_add_neg,sub_eq_add_neg,neg_add_rev,neg_neg]
    rw [←add_assoc,add_comm a b,add_assoc,add_neg_cancel,add_zero]
  · intro ⟨b',hb⟩
    refine ⟨w+b',?_⟩
    rw [mul_add,←hb,←hw,sub_add_cancel]
theorem dvdGeomRight {x y p:R} {n:Nat} (h:p∣x-y) :
    (p∣sumCF (fun i=>x^i*y^(n-1-i)) n) ↔ p∣(n:R)*y^(n-1) := by
  have diff := dvdSumDiff p (fun i=>x^i*y^(n-1-i)) (fun i=>y^i*y^(n-1-i)) n
    (fun i _=>by
      rw [←sub_mul]
      exact dvdMulCF (dvdTransCF h (commDvd x y i)) _)
  have e := geomSelf y n
  rw [e] at diff
  exact dvdTransfer diff
theorem dvdGeomLeft {x y p:R} {n:Nat} (h:p∣x-y) :
    (p∣sumCF (fun i=>x^i*y^(n-1-i)) n) ↔ p∣(n:R)*x^(n-1) := by
  obtain ⟨w,hw⟩:=h
  have hy:p∣y-x := ⟨-w,by
    rw [mul_neg,←hw,sub_eq_add_neg,sub_eq_add_neg,neg_add_rev,neg_neg]⟩
  rw [commGeom2Comm x y n]
  exact dvdGeomRight hy
theorem dvdGeomSelf {x y:R} {n:Nat} (h:(n:R)∣x-y) :
    (n:R)∣sumCF (fun i=>x^i*y^(n-1-i)) n :=
  (dvdGeomRight h).mpr ⟨y^(n-1),rfl⟩

theorem squareDvdTaylor (p x : R) (n : Nat) :
    p^2 ∣ (x+p)^n - x^(n-1)*p*(n:R) - x^n := by
  let S := sumCF (fun i=>(x+p)^i*x^(n-1-i)) n
  have cancel : (x+p)-x=p := by rw [sub_eq_add_neg,add_comm x p,add_assoc,add_neg_cancel,add_zero]
  have h : p∣(x+p)-x := ⟨1,by rw [cancel,mul_one]⟩
  have d := dvdSumDiff p (fun i=>(x+p)^i*x^(n-1-i)) (fun i=>x^i*x^(n-1-i)) n
    (fun i _=>by rw [←sub_mul]; exact dvdMulCF (dvdTransCF h (commDvd (x+p) x i)) _)
  rw [geomSelf x n] at d
  obtain ⟨w,hw⟩:=d
  have e : S*p=(x+p)^n-x^n := by
    have e := commGeom2Mul (x+p) x n
    rw [cancel] at e
    exact e
  refine ⟨w,?_⟩
  calc
    (x+p)^n-x^(n-1)*p*(n:R)-x^n
        = ((x+p)^n-x^n)-((n:R)*x^(n-1))*p := by
          conv_lhs => simp only [sub_eq_add_neg,add_assoc,add_comm,add_left_comm,mul_assoc,mul_comm,mul_left_comm]
          conv_rhs => simp only [sub_eq_add_neg,add_assoc,add_comm,add_left_comm,mul_assoc,mul_comm,mul_left_comm]
    _ = S*p-((n:R)*x^(n-1))*p := by rw [e]
    _ = (S-(n:R)*x^(n-1))*p := (sub_mul _ _ _).symm
    _ = (p*w)*p := congrArg (fun t:R=>t*p) hw
    _ = p^2*w := by rw [pow_succ,pow_one,mul_assoc,mul_comm w p,←mul_assoc]


private theorem primePowerDvd {p a:R} (hp:Prime p) (n:Nat) :
    p∣a^n → p∣a := by
  refine propagate (fun k=>p∣a^k → p∣a) ?_ ?_ n
  · intro h
    rw [pow_zero] at h
    obtain ⟨w,hw⟩:=h
    exact False.elim (hp.2.1 ⟨⟨p,w,hw.symm,(mul_comm w p).trans hw.symm⟩,rfl⟩)
  · intro k ih h
    rw [pow_succ] at h
    cases hp.2.2 _ _ h with
    | inl h => exact ih h
    | inr h => exact h
theorem notDvdGeom {p x y:R} {n:Nat} (hp:Prime p) (hxy:p∣x-y) (hx:¬p∣x) (hn:¬p∣(n:R)) :
    ¬p∣sumCF (fun i=>x^i*y^(n-1-i)) n := by
  intro h
  cases hp.2.2 _ _ ((dvdGeomLeft hxy).mp h) with
  | inl h => exact hn h
  | inr h => exact hx (primePowerDvd hp _ h)



private theorem sumAddCF (f h:Nat→R) (n:Nat) :
    sumCF (fun i=>f i+h i) n=sumCF f n+sumCF h n := by
  refine propagate (fun k=>sumCF (fun i=>f i+h i) k=sumCF f k+sumCF h k) ?_ ?_ n
  · change (0:R)=0+0; exact (zero_add 0).symm
  · intro k ih
    rw [sumSucc,sumSucc,sumSucc,ih]
    conv_lhs => simp only [add_assoc,add_comm,add_left_comm]
    conv_rhs => simp only [add_assoc,add_comm,add_left_comm]
private theorem sumMulCF (a:R) (f:Nat→R) (n:Nat) :
    sumCF (fun i=>a*f i) n=a*sumCF f n := by
  refine propagate (fun k=>sumCF (fun i=>a*f i) k=a*sumCF f k) ?_ ?_ n
  · change (0:R)=a*0; exact (mul_zero _).symm
  · intro k ih;rw [sumSucc,sumSucc,ih,mul_add]
private theorem castAddCF (a b:Nat) : ((a+b:Nat):R)=(a:R)+b := by
  refine propagate (fun k=>((a+k:Nat):R)=(a:R)+k) ?_ ?_ b
  · rw [Nat.add_zero,Nat.cast_zero,add_zero]
  · intro k ih;rw [Nat.add_succ,Nat.cast_succ,ih,Nat.cast_succ,add_assoc]
private theorem castMulCF (a b:Nat) : ((a*b:Nat):R)=(a:R)*b := by
  refine propagate (fun k=>((a*k:Nat):R)=(a:R)*k) ?_ ?_ b
  · rw [Nat.mul_zero,Nat.cast_zero,mul_zero]
  · intro k ih;rw [Nat.mul_succ,castAddCF,ih,Nat.cast_succ,mul_add,mul_one]
private theorem oddTriangular (k:Nat) :
    sumCF (fun i:Nat=>(i:R)) (2*k+1)=((2*k+1:Nat):R)*(k:R) := by
  refine propagate (fun j=>sumCF (fun i:Nat=>(i:R)) (2*j+1)=((2*j+1:Nat):R)*(j:R)) ?_ ?_ k
  · change ((0:Nat):R)+0=((1:Nat):R)*((0:Nat):R)
    rw [Nat.cast_zero,add_zero,mul_zero]
  · intro j ih
    have e : 2*(j+1)+1=(2*j+1)+1+1 := by rw [Nat.mul_succ]
    have twoCast : ((2:Nat):R)=1+1 := by
      change ((Nat.succ (Nat.succ 0):Nat):R)=1+1
      rw [Nat.cast_succ,Nat.cast_succ,Nat.cast_zero,zero_add]
    rw [e,sumSucc,sumSucc,ih]
    rw [Nat.cast_succ j]
    conv_lhs => simp only [castAddCF,castMulCF,Nat.cast_one,twoCast]
    conv_rhs => simp only [castAddCF,castMulCF,Nat.cast_one,twoCast]
    conv_lhs => simp only [add_mul,mul_add,mul_one,one_mul,add_assoc,add_comm,add_left_comm]
    conv_rhs => simp only [add_mul,mul_add,mul_one,one_mul,add_assoc,add_comm,add_left_comm]
private theorem expLinear {n i:Nat} (hi:i<n) (hip:0<i) :
    (i-1)+(n-1-i)=n-2 := by
  cases i with
  | zero => exact False.elim (Nat.not_lt_zero 0 hip)
  | succ j =>
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ hi)
    | succ n =>
      cases n with
      | zero => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hi))
      | succ k =>
        change j+((k+1)-(j+1))=k
        rw [Nat.succ_sub_succ]
        exact Peanlib.Compare.addSub (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hi))
theorem oddSquareGeom (a b:R) {p:Nat} (hp:∃ k:Nat,p=2*k+1) :
    (p:R)^2 ∣ sumCF (fun i=>(a+(p:R)*b)^i*a^(p-1-i)) p-(p:R)*a^(p-1) := by
  obtain ⟨k,hk⟩:=hp
  let q : R := (p:R)
  let L : Nat→R := fun i => a^(i-1)*(q*b)*(i:R)*a^(p-1-i)
  let A : Nat→R := fun i => a^i*a^(p-1-i)
  let F : Nat→R := fun i => (a+q*b)^i*a^(p-1-i)
  have qdiv : q^2∣(q*b)^2 := by
    refine ⟨b^2,?_⟩
    rw [pow_succ,pow_one,pow_succ,pow_one,pow_succ,pow_one]
    conv_lhs => simp only [mul_assoc,mul_comm,mul_left_comm]
    conv_rhs => simp only [mul_assoc,mul_comm,mul_left_comm]
  have term (i:Nat) (_:i<p) : q^2∣F i-(L i+A i) := by
    have t := dvdTransCF qdiv (squareDvdTaylor (q*b) a i)
    have t' : q^2 ∣ (a+q*b)^i-(a^(i-1)*(q*b)*(i:R)+a^i) := by
      have e : (a+q*b)^i-(a^(i-1)*(q*b)*(i:R)+a^i)=(a+q*b)^i-a^(i-1)*(q*b)*(i:R)-a^i := by
        conv_lhs => simp only [sub_eq_add_neg,neg_add_rev,add_assoc,add_comm,add_left_comm]
        conv_rhs => simp only [sub_eq_add_neg,neg_add_rev,add_assoc,add_comm,add_left_comm]
      rw [e];exact t
    change q^2∣(a+q*b)^i*a^(p-1-i)-(a^(i-1)*(q*b)*(i:R)*a^(p-1-i)+a^i*a^(p-1-i))
    rw [←add_mul,←sub_mul]
    exact dvdMulCF t' _
  have d:=dvdSumDiff (q^2) F (fun i=>L i+A i) p term
  have linear : sumCF L p=(q*b*a^(p-2))*sumCF (fun i:Nat=>(i:R)) p := by
    refine (rangeCongr L (fun i=>(q*b*a^(p-2))*(i:R)) p ?_).trans (sumMulCF _ _ _)
    intro i hi
    cases i with
    | zero =>
      change a^(0-1)*(q*b)*((0:Nat):R)*a^(p-1-0)=(q*b*a^(p-2))*((0:Nat):R)
      rw [Nat.cast_zero,mul_zero,zero_mul,mul_zero]
    | succ j =>
      have e:=expLinear hi (Nat.succ_pos j)
      change a^(j+1-1)*(q*b)*(j.succ:R)*a^(p-1-j.succ)=(q*b*a^(p-2))*(j.succ:R)
      rw [←e,addPower]
      conv_lhs => simp only [mul_assoc,mul_comm,mul_left_comm]
      conv_rhs => simp only [mul_assoc,mul_comm,mul_left_comm]
  have tri : sumCF (fun i:Nat=>(i:R)) p=q*(k:R) := by
    change sumCF (fun i:Nat=>(i:R)) p=(p:R)*(k:R)
    rw [hk];exact oddTriangular k
  rw [sumAddCF,linear,tri] at d
  have ea : sumCF A p=q*a^(p-1) := geomSelf a p
  rw [ea] at d
  obtain ⟨w,hw⟩:=d
  refine ⟨w+b*a^(p-2)*(k:R),?_⟩
  have adjust : sumCF F p-q*a^(p-1)
      = (sumCF F p-((q*b*a^(p-2))*(q*(k:R))+q*a^(p-1)))+(q*b*a^(p-2))*(q*(k:R)) := by
    rw [sub_eq_add_neg,sub_eq_add_neg,neg_add_rev,add_assoc,add_assoc,neg_add_cancel,add_zero]
  change sumCF F p-q*a^(p-1)=q^2*(w+b*a^(p-2)*(k:R))
  rw [adjust,hw,mul_add,pow_succ,pow_one]
  conv_lhs => simp only [mul_assoc,mul_comm,mul_left_comm]
  conv_rhs => simp only [mul_assoc,mul_comm,mul_left_comm]

end Arithmetic
section OriginalOrder
variable {R : Type u} {n : Nat} [g : CommRing R]
local instance (priority:=4000) cleanNegExact : Neg R := g.toRing.toAddGroupWithOne.toAddGroup.toSubNegMonoid.toNeg
local instance (priority:=4000) cleanSubExact : Sub R := g.toRing.toAddGroupWithOne.toAddGroup.toSubNegMonoid.toSub
theorem exactDvdGeomRight {x y p:R} (h:p∣x-y) :
    (p∣sumCF (fun i=>x^i*y^(n-1-i)) n) ↔ p∣(n:R)*y^(n-1) := dvdGeomRight h
theorem exactDvdGeomLeft {x y p:R} (h:p∣x-y) :
    (p∣sumCF (fun i=>x^i*y^(n-1-i)) n) ↔ p∣(n:R)*x^(n-1) := dvdGeomLeft h
theorem exactDvdGeomSelf {x y:R} (h:(n:R)∣x-y) :
    (n:R)∣sumCF (fun i=>x^i*y^(n-1-i)) n := dvdGeomSelf h
theorem exactNotDvdGeom {x y p:R} (hp:Prime p) (hxy:p∣x-y) (hx:¬p∣x) (hn:¬p∣(n:R)) :
    ¬p∣sumCF (fun i=>x^i*y^(n-1-i)) n := notDvdGeom hp hxy hx hn
end OriginalOrder

end Peanlib.CloudMultiplicityGeom
#print axioms Peanlib.CloudMultiplicityGeom.dvdGeomRight
#print axioms Peanlib.CloudMultiplicityGeom.dvdGeomLeft
#print axioms Peanlib.CloudMultiplicityGeom.dvdGeomSelf

#print axioms Peanlib.CloudMultiplicityGeom.squareDvdTaylor

#print axioms Peanlib.CloudMultiplicityGeom.notDvdGeom

#print axioms Peanlib.CloudMultiplicityGeom.exactDvdGeomRight
#print axioms Peanlib.CloudMultiplicityGeom.exactDvdGeomLeft
#print axioms Peanlib.CloudMultiplicityGeom.exactDvdGeomSelf
#print axioms Peanlib.CloudMultiplicityGeom.exactNotDvdGeom

#print axioms Peanlib.CloudMultiplicityGeom.oddSquareGeom
