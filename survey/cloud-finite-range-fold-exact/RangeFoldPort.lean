import WordPort
import GroupPowerPort
import Mathlib.Algebra.Ring.GeomSum
namespace Peanlib.CloudGeomRange
open Peanlib.CloudNatCastMapPrime Peanlib.CloudFiniteWord Peanlib.CloudGroupPower
universe u v
private theorem rangeLoopAppend (n:Nat) (l t:List Nat) :
    List.range.loop n (l++t)=List.range.loop n l++t := by
  refine propagate (fun k=>∀ l t:List Nat,List.range.loop k (l++t)=List.range.loop k l++t) ?_ ?_ n l t
  · intro l t;rfl
  · intro k ih l t;exact ih (k::l) t
private theorem rangeSucc (n:Nat) : List.range (n+1)=List.range n++[n] := rangeLoopAppend n [] [n]
def sumCF {A:Type u} [AddMonoid A] (f:Nat→A) (n:Nat) : A :=
  ((List.range n).map f).foldr (·+·) 0
private theorem foldMapAppend {A:Type u} [AddMonoid A] (f:Nat→A) (l t:List Nat) :
    ((l++t).map f).foldr (·+·) 0=(l.map f).foldr (·+·) 0+(t.map f).foldr (·+·) 0 := by
  refine wordIndCons (motive:=fun l:List Nat=>((l++t).map f).foldr (·+·) 0=(l.map f).foldr (·+·) 0+(t.map f).foldr (·+·) 0) l ?_ ?_
  · exact (zero_add _).symm
  · intro a l ih
    change f a+((l++t).map f).foldr (·+·) 0=(f a+(l.map f).foldr (·+·) 0)+(t.map f).foldr (·+·) 0
    rw [ih,add_assoc]
theorem sumSucc {A:Type u} [AddCommMonoid A] (f:Nat→A) (n:Nat) : sumCF f (n+1)=f n+sumCF f n := by
  unfold sumCF
  rw [rangeSucc,foldMapAppend]
  change ((List.range n).map f).foldr (·+·) 0+(f n+0)=(f n)+((List.range n).map f).foldr (·+·) 0
  rw [add_zero,add_comm]
theorem geomSucc {R:Type u} [Semiring R] {x:R} {n:Nat} :
    sumCF (fun i=>x^i) (n+1)=x^n+sumCF (fun i=>x^i) n := sumSucc _ _
theorem geomShift {R:Type u} [Semiring R] {x:R} {n:Nat} :
    sumCF (fun i=>x^i) (n+1)=x*sumCF (fun i=>x^i) n+1 := by
  refine propagate (fun k=>sumCF (fun i=>x^i) (k+1)=x*sumCF (fun i=>x^i) k+1) ?_ ?_ n
  · rw [sumSucc,pow_zero]
    change 1+0=x*0+1
    rw [add_zero,mul_zero,zero_add]
  · intro k ih
    rw [sumSucc _ (k+1),sumSucc _ k,leftSucc x k,mul_add,add_assoc]
    exact congrArg (fun z:R=>x*x^k+z) ((sumSucc (fun i=>x^i) k).symm.trans ih)
theorem oneGeom {R:Type u} [Semiring R] (n:Nat) :
    sumCF (fun i=>(1:R)^i) n=(n:R) := by
  refine propagate (fun k=>sumCF (fun i=>(1:R)^i) k=(k:R)) ?_ ?_ n
  · exact (Nat.cast_zero).symm
  · intro k ih;rw [sumSucc,onePower,ih,Nat.cast_succ,add_comm]
theorem rangeCongr {A:Type u} [AddCommMonoid A] (f g:Nat→A) (n:Nat) (h:∀ i<n,f i=g i) : sumCF f n=sumCF g n := by
  refine propagate (fun k=>(∀ i<k,f i=g i)→sumCF f k=sumCF g k) ?_ ?_ n h
  · intro _;rfl
  · intro k ih hk
    rw [sumSucc,sumSucc, hk k (Nat.lt_succ_self k),ih (fun i hi=>hk i (Nat.lt_trans hi (Nat.lt_succ_self k)))]
theorem sumConstant {A:Type u} [AddCommMonoid A] (a:A) (n:Nat) : sumCF (fun _=>a) n=n•a := by
  refine propagate (fun k=>sumCF (fun _=>a) k=k•a) ?_ ?_ n
  · exact (zero_nsmul _).symm
  · intro k ih;rw [sumSucc,ih,succ_nsmul,add_comm]
private theorem scalarCast {R:Type u} [Semiring R] (a:R) (n:Nat) : n•a=(n:R)*a := by
  refine propagate (fun k=>k•a=(k:R)*a) ?_ ?_ n
  · rw [zero_nsmul,Nat.cast_zero,zero_mul]
  · intro k ih;rw [succ_nsmul,ih,Nat.cast_succ,add_mul,one_mul]
theorem geomWithOne {R:Type u} [Semiring R] (x:R) (n:Nat) :
    sumCF (fun i=>x^i*(1:R)^(n-1-i)) n=sumCF (fun i=>x^i) n := by
  apply rangeCongr
  intro i _;rw [onePower,mul_one]
theorem geomSelf {R:Type u} [Semiring R] (x:R) (n:Nat) :
    sumCF (fun i=>x^i*x^(n-1-i)) n=(n:R)*x^(n-1) := by
  have h:=rangeCongr (fun i=>x^i*x^(n-1-i)) (fun _=>x^(n-1)) n
    (fun i hi=>by rw [←addPower,Peanlib.Compare.addSub (Nat.le_sub_one_of_lt hi)])
  exact h.trans ((sumConstant _ _).trans (scalarCast _ _))
theorem geomMulAdd {R:Type u} [Semiring R] (x:R) (n:Nat) :
    sumCF (fun i=>(x+1)^i) n*x+1=(x+1)^n := by
  refine propagate (fun k=>sumCF (fun i=>(x+1)^i) k*x+1=(x+1)^k) ?_ ?_ n
  · change 0*x+1=(x+1)^0;rw [zero_mul,zero_add,pow_zero]
  · intro k ih
    rw [geomShift,add_mul,one_mul,mul_assoc,add_assoc]
    calc
      _=(x+1)*(sumCF (fun i=>(x+1)^i) k*x)+(x+1)*1 := congrArg (fun u:R=>(x+1)*(sumCF (fun i=>(x+1)^i) k*x)+u) (mul_one _).symm
      _=(x+1)*(sumCF (fun i=>(x+1)^i) k*x+1) := (mul_add _ _ _).symm
      _=(x+1)*(x+1)^k := congrArg ((x+1)*·) ih
      _=(x+1)^(k+1) := (leftSucc _ _).symm
theorem zeroGeom {R:Type u} [Semiring R] {n:Nat} :
    sumCF (fun i=>(0:R)^i) n=if n=0 then 0 else 1 := by
  cases n with
  | zero=>rfl
  | succ n=>
    have z:∀ k:Nat,sumCF (fun i=>(0:R)^i) (k+1)=1 := by
      refine propagate (fun k=>sumCF (fun i=>(0:R)^i) (k+1)=1) ?_ ?_
      · rw [sumSucc,pow_zero];exact add_zero _
      · intro k ih;rw [sumSucc _ (k+1),pow_succ,mul_zero,ih,zero_add]
    exact (z n).trans (if_neg (fun e=>Nat.noConfusion e)).symm
private theorem sumMulLeft {R:Type u} [Semiring R] (x:R) (f:Nat→R) (n:Nat) :
    sumCF (fun i=>x*f i) n=x*sumCF f n := by
  refine propagate (fun k=>sumCF (fun i=>x*f i) k=x*sumCF f k) ?_ ?_ n
  · exact (mul_zero _).symm
  · intro k ih;rw [sumSucc,sumSucc,ih,mul_add]
private theorem expStep {i n:Nat} (hi:i<n) : (n-1-i)+1=n-i := by
  have e1:=Peanlib.Compare.addSub (Nat.le_sub_one_of_lt hi)
  have e2:=Peanlib.Compare.addSub (Nat.le_of_lt hi)
  have e3:i+((n-1-i)+1)=n := by
    rw [←Nat.add_assoc,e1,Nat.add_comm (n-1) 1,Peanlib.Compare.addSub (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le i)) (Nat.succ_le_of_lt hi))]
  exact Peanlib.Compare.readSub e3
theorem geom2Succ {R:Type u} [Semiring R] {x y:R} (h:Commute x y) {n:Nat} :
    sumCF (fun i=>x^i*y^(n-i)) (n+1)=x^n+y*sumCF (fun i=>x^i*y^(n-1-i)) n := by
  rw [sumSucc,Nat.sub_self,pow_zero,mul_one]
  have e:=rangeCongr (fun i=>x^i*y^(n-i)) (fun i=>y*(x^i*y^(n-1-i))) n (fun i hi=>by
    rw [←expStep hi,leftSucc,←mul_assoc,show x^i*y=y*x^i from (commuteLeft h i),mul_assoc])
  rw [e,sumMulLeft]
theorem geom2MulAdd {R:Type u} [Semiring R] {x y:R} (h:Commute x y) (n:Nat) :
    sumCF (fun i=>(x+y)^i*y^(n-1-i)) n*x+y^n=(x+y)^n := by
  have hc:Commute (x+y) y := by change (x+y)*y=y*(x+y);rw [add_mul,mul_add,show x*y=y*x from h]
  refine propagate (fun k=>sumCF (fun i=>(x+y)^i*y^(k-1-i)) k*x+y^k=(x+y)^k) ?_ ?_ n
  · change 0*x+y^0=(x+y)^0;rw [zero_mul,zero_add,pow_zero,pow_zero]
  · intro k ih
    change sumCF (fun i=>(x+y)^i*y^(k+1-1-i)) (k+1)*x+y^(k+1)=(x+y)^(k+1)
    have sube:k+1-1=k:=rfl
    rw [sube,geom2Succ hc,add_mul,mul_assoc,leftSucc y k,add_assoc,←mul_add,ih]
    rw [show y*(x+y)^k=(x+y)^k*y from commuteRight hc.symm k,←mul_add,pow_succ]
private theorem sumShift {A:Type u} [AddCommMonoid A] (f:Nat→A) (n:Nat) :
    sumCF f (n+1)=f 0+sumCF (fun i=>f (i+1)) n := by
  refine propagate (fun k=>sumCF f (k+1)=f 0+sumCF (fun i=>f (i+1)) k) ?_ ?_ n
  · rfl
  · intro k ih
    rw [sumSucc _ (k+1),ih,sumSucc _ k,←add_assoc,add_comm (f (k+1)) (f 0),add_assoc]
theorem geom2LeftSucc {R:Type u} [Semiring R] (x y:R) (n:Nat) :
    sumCF (fun i=>x^i*y^(n-i)) (n+1)=y^n+x*sumCF (fun i=>x^i*y^(n-1-i)) n := by
  rw [sumShift,pow_zero,one_mul,Nat.sub_zero]
  have eq (i:Nat):n-(i+1)=n-1-i := by
    induction n generalizing i with
    | zero=>exact (Nat.zero_sub _).trans (Nat.zero_sub _).symm
    | succ n ih=>
      rw [Nat.succ_sub_succ]
      have e:n+1-1=n:=rfl
      rw [e]
  have e:=rangeCongr (fun i=>x^(i+1)*y^(n-(i+1))) (fun i=>x*(x^i*y^(n-1-i))) n (fun i _=>by rw [eq,leftSucc,mul_assoc])
  rw [e,sumMulLeft]
theorem geom2Comm {R:Type u} [Semiring R] {x y:R} (n:Nat) (h:Commute x y) :
    sumCF (fun i=>x^i*y^(n-1-i)) n=sumCF (fun i=>y^i*x^(n-1-i)) n := by
  refine propagate (fun k=>sumCF (fun i=>x^i*y^(k-1-i)) k=sumCF (fun i=>y^i*x^(k-1-i)) k) ?_ ?_ n
  · rfl
  · intro k ih
    have sube:k+1-1=k:=rfl
    rw [sube,geom2Succ h,geom2LeftSucc,ih]
theorem commGeom2MulAdd {R:Type u} [CommSemiring R] (x y:R) (n:Nat) :
    sumCF (fun i=>(x+y)^i*y^(n-1-i)) n*x+y^n=(x+y)^n :=
  geom2MulAdd (show Commute x y from mul_comm _ _) n
theorem commGeom2Comm {R:Type u} [CommSemiring R] (x y:R) (n:Nat) :
    sumCF (fun i=>x^i*y^(n-1-i)) n=sumCF (fun i=>y^i*x^(n-1-i)) n :=
  geom2Comm n (show Commute x y from mul_comm _ _)
private theorem homPow {R:Type u} {S:Type v} [Semiring R] [Semiring S] (f:R→+*S) (x:R) (n:Nat) :
    f (x^n)=(f x)^n := by
  refine propagate (fun k=>f (x^k)=(f x)^k) ?_ ?_ n
  · rw [pow_zero,pow_zero,map_one]
  · intro k ih;rw [pow_succ,map_mul,ih,pow_succ]
private theorem homSum {R:Type u} {S:Type v} [Semiring R] [Semiring S] (f:R→+*S) (g:Nat→R) (n:Nat) :
    f (sumCF g n)=sumCF (fun i=>f (g i)) n := by
  refine propagate (fun k=>f (sumCF g k)=sumCF (fun i=>f (g i)) k) ?_ ?_ n
  · exact map_zero _
  · intro k ih;rw [sumSucc,sumSucc,map_add,ih]
theorem homGeom {R:Type u} {S:Type v} [Semiring R] [Semiring S] (x:R) (n:Nat) (f:R→+*S) :
    f (sumCF (fun i=>x^i) n)=sumCF (fun i=>(f x)^i) n := by
  rw [homSum]
  exact rangeCongr _ _ _ (fun i _=>homPow f x i)
theorem homGeom2 {R:Type u} {S:Type v} [Semiring R] [Semiring S] (x y:R) (n:Nat) (f:R→+*S) :
    f (sumCF (fun i=>x^i*y^(n-1-i)) n)=sumCF (fun i=>(f x)^i*(f y)^(n-1-i)) n := by
  rw [homSum]
  exact rangeCongr _ _ _ (fun i _=>by rw [map_mul,homPow,homPow])
section Ring
variable {R:Type u} [g:Ring R]
local instance (priority:=4000) cleanNeg : Neg R := g.toAddGroupWithOne.toAddGroup.toSubNegMonoid.toNeg
local instance (priority:=4000) cleanSub : Sub R := g.toAddGroupWithOne.toAddGroup.toSubNegMonoid.toSub
local instance (priority:=3000) cleanSubNegZero : SubNegZeroMonoid R where
  toSubNegMonoid := g.toAddGroupWithOne.toAddGroup.toSubNegMonoid
  neg_zero := by
    let ag := g.toAddGroupWithOne.toAddGroup
    let z := ag.toSubNegMonoid.toAddMonoid.toAddZeroClass.toZero.zero
    exact (ag.toSubNegMonoid.toAddMonoid.toAddZeroClass.add_zero (ag.toSubNegMonoid.toNeg.neg z)).symm.trans (ag.neg_add_cancel z)
theorem geomMul (x:R) (n:Nat) : sumCF (fun i=>x^i) n*(x-1)=x^n-1 := by
  refine propagate (fun k=>sumCF (fun i=>x^i) k*(x-1)=x^k-1) ?_ ?_ n
  · change 0*(x-1)=x^0-1;rw [zero_mul,pow_zero,sub_self]
  · intro k ih;rw [sumSucc,add_mul,ih,mul_sub,mul_one,sub_add_sub_cancel,pow_succ]
theorem mulGeom (x:R) (n:Nat) : (x-1)*sumCF (fun i=>x^i) n=x^n-1 := by
  refine propagate (fun k=>(x-1)*sumCF (fun i=>x^i) k=x^k-1) ?_ ?_ n
  · change (x-1)*0=x^0-1;rw [mul_zero,pow_zero,sub_self]
  · intro k ih;rw [sumSucc,mul_add,ih,sub_mul,one_mul,sub_add_sub_cancel,leftSucc]
theorem geomMulNeg (x:R) (n:Nat) : sumCF (fun i=>x^i) n*(1-x)=1-x^n := by
  refine propagate (fun k=>sumCF (fun i=>x^i) k*(1-x)=1-x^k) ?_ ?_ n
  · change 0*(1-x)=1-x^0;rw [zero_mul,pow_zero,sub_self]
  · intro k ih;rw [sumSucc,add_mul,ih,mul_sub,mul_one,add_comm,sub_add_sub_cancel,pow_succ]
theorem mulNegGeom (x:R) (n:Nat) : (1-x)*sumCF (fun i=>x^i) n=1-x^n := by
  refine propagate (fun k=>(1-x)*sumCF (fun i=>x^i) k=1-x^k) ?_ ?_ n
  · change (1-x)*0=1-x^0;rw [mul_zero,pow_zero,sub_self]
  · intro k ih;rw [sumSucc,mul_add,ih,sub_mul,one_mul,add_comm,sub_add_sub_cancel,leftSucc]
theorem geom2Mul {x y:R} (h:Commute x y) (n:Nat) :
    sumCF (fun i=>x^i*y^(n-1-i)) n*(x-y)=x^n-y^n := by
  refine propagate (fun k=>sumCF (fun i=>x^i*y^(k-1-i)) k*(x-y)=x^k-y^k) ?_ ?_ n
  · change 0*(x-y)=x^0-y^0;rw [zero_mul,pow_zero,pow_zero,sub_self]
  · intro k ih
    have sube:k+1-1=k:=rfl
    rw [sube,geom2Succ h,add_mul,mul_assoc,ih,mul_sub,mul_sub,
      show x^k*y=y*x^k from commuteLeft h k,sub_add_sub_cancel,pow_succ,leftSucc y k]
theorem mulGeom2 {x y:R} (h:Commute x y) (n:Nat) :
    (x-y)*sumCF (fun i=>x^i*y^(n-1-i)) n=x^n-y^n := by
  have hc:(x-y)*y=y*(x-y) := by rw [sub_mul,mul_sub,show x*y=y*x from h]
  refine propagate (fun k=>(x-y)*sumCF (fun i=>x^i*y^(k-1-i)) k=x^k-y^k) ?_ ?_ n
  · change (x-y)*0=x^0-y^0;rw [mul_zero,pow_zero,pow_zero,sub_self]
  · intro k ih
    have sube:k+1-1=k:=rfl
    rw [sube,geom2Succ h,mul_add,←mul_assoc (x-y) y _,hc,mul_assoc,ih,sub_mul,mul_sub,
      sub_add_sub_cancel,leftSucc x k,leftSucc y k]
theorem mulNegGeom2 {x y:R} (h:Commute x y) (n:Nat) :
    (y-x)*sumCF (fun i=>x^i*y^(n-1-i)) n=y^n-x^n := by
  have hc:(y-x)*y=y*(y-x) := by rw [sub_mul,mul_sub,show x*y=y*x from h]
  refine propagate (fun k=>(y-x)*sumCF (fun i=>x^i*y^(k-1-i)) k=y^k-x^k) ?_ ?_ n
  · change (y-x)*0=y^0-x^0;rw [mul_zero,pow_zero,pow_zero,sub_self]
  · intro k ih
    have sube:k+1-1=k:=rfl
    rw [sube,geom2Succ h,mul_add,←mul_assoc (y-x) y _,hc,mul_assoc,ih,sub_mul,mul_sub,
      add_comm,sub_add_sub_cancel,leftSucc x k,leftSucc y k]
theorem geom2SuccRing {x y:R} (h:Commute x y) {n:Nat} :
    sumCF (fun i=>x^i*y^(n-i)) (n+1)=x^n+y*sumCF (fun i=>x^i*y^(n-1-i)) n := geom2Succ h
end Ring
theorem commGeom2Mul {R:Type u} [CommRing R] (x y:R) (n:Nat) :
    sumCF (fun i=>x^i*y^(n-1-i)) n*(x-y)=x^n-y^n :=
  geom2Mul (show Commute x y from mul_comm _ _) n
theorem commGeom2Succ {R:Type u} [CommRing R] (x y:R) {n:Nat} :
    sumCF (fun i=>x^i*y^(n-i)) (n+1)=x^n+y*sumCF (fun i=>x^i*y^(n-1-i)) n :=
  geom2Succ (show Commute x y from mul_comm _ _)
end Peanlib.CloudGeomRange
#print axioms Peanlib.CloudGeomRange.geomSucc
#print axioms Peanlib.CloudGeomRange.geomShift
#print axioms Peanlib.CloudGeomRange.oneGeom

#print axioms Peanlib.CloudGeomRange.rangeCongr
#print axioms Peanlib.CloudGeomRange.sumConstant
#print axioms Peanlib.CloudGeomRange.geomWithOne
#print axioms Peanlib.CloudGeomRange.geomSelf
#print axioms Peanlib.CloudGeomRange.geomMulAdd
#print axioms Peanlib.CloudGeomRange.zeroGeom
#print axioms Peanlib.CloudGeomRange.geomMul
#print axioms Peanlib.CloudGeomRange.mulGeom
#print axioms Peanlib.CloudGeomRange.geomMulNeg
#print axioms Peanlib.CloudGeomRange.mulNegGeom

#print axioms Peanlib.CloudGeomRange.geom2Succ
#print axioms Peanlib.CloudGeomRange.geom2MulAdd
#print axioms Peanlib.CloudGeomRange.geom2LeftSucc
#print axioms Peanlib.CloudGeomRange.geom2Comm
#print axioms Peanlib.CloudGeomRange.geom2Mul
#print axioms Peanlib.CloudGeomRange.mulGeom2
#print axioms Peanlib.CloudGeomRange.mulNegGeom2

#print axioms Peanlib.CloudGeomRange.commGeom2MulAdd
#print axioms Peanlib.CloudGeomRange.commGeom2Comm
#print axioms Peanlib.CloudGeomRange.homGeom
#print axioms Peanlib.CloudGeomRange.homGeom2
#print axioms Peanlib.CloudGeomRange.geom2SuccRing
#print axioms Peanlib.CloudGeomRange.commGeom2Mul
#print axioms Peanlib.CloudGeomRange.commGeom2Succ

namespace Peanlib.CloudIntervalFold
open Peanlib.CloudNatCastMapPrime Peanlib.CloudFiniteWord Peanlib.CloudGeomRange Peanlib.Compare
universe u
def sumList {A:Type u} [AddMonoid A] (f:Nat→A) (l:List Nat) : A := (l.map f).foldr (·+·) 0
def sumIco {A:Type u} [AddMonoid A] (f:Nat→A) (m n:Nat) : A := sumList f (List.range' m (n-m))
private theorem sumAppend {A:Type u} [AddMonoid A] (f:Nat→A) (l t:List Nat) :
    sumList f (l++t)=sumList f l+sumList f t := by
  refine wordIndCons (motive:=fun l:List Nat=>sumList f (l++t)=sumList f l+sumList f t) l ?_ ?_
  · exact (zero_add _).symm
  · intro a l ih
    change f a+sumList f (l++t)=(f a+sumList f l)+sumList f t
    rw [ih,add_assoc]
private theorem rangeAppend (s a b:Nat) :
    List.range' s (a+b)=List.range' s a++List.range' (s+a) b := by
  refine propagate (fun k=>∀ s:Nat,List.range' s (k+b)=List.range' s k++List.range' (s+k) b) ?_ ?_ a s
  · intro s;rw [Nat.zero_add,Nat.add_zero];rfl
  · intro k ih s
    rw [Nat.succ_add]
    change s::List.range' (s+1) (k+b)=s::(List.range' (s+1) k++List.range' (s+(k+1)) b)
    rw [ih, Nat.add_assoc s 1 k,Nat.add_comm 1 k]
private theorem shiftSum {A:Type u} [AddCommMonoid A] (f:Nat→A) (n:Nat) :
    sumCF f (n+1)=f 0+sumCF (fun i=>f (i+1)) n := by
  refine propagate (fun k=>sumCF f (k+1)=f 0+sumCF (fun i=>f (i+1)) k) ?_ ?_ n
  · rfl
  · intro k ih
    rw [sumSucc _ (k+1),ih,sumSucc _ k,←add_assoc,add_comm (f (k+1)) (f 0),add_assoc]
private theorem rangeShift {A:Type u} [AddCommMonoid A] (f:Nat→A) (a n:Nat) :
    sumList f (List.range' a n)=sumCF (fun i=>f (a+i)) n := by
  refine propagate (fun k=>∀ a:Nat,sumList f (List.range' a k)=sumCF (fun i=>f (a+i)) k) ?_ ?_ n a
  · intro a;rfl
  · intro k ih a
    change f a+sumList f (List.range' (a+1) k)=sumCF (fun i=>f (a+i)) (k+1)
    rw [ih,shiftSum,Nat.add_zero]
    exact congrArg (fun x=>f a+x) (rangeCongr _ _ k (fun i _=>by rw [Nat.add_assoc,Nat.add_comm 1 i]))
theorem sumIcoRange {A:Type u} [AddCommMonoid A] (f:Nat→A) (m n:Nat) :
    sumIco f m n=sumCF (fun i=>f (m+i)) (n-m) := rangeShift f m (n-m)
theorem sumConsecutive {A:Type u} [AddCommMonoid A] (f:Nat→A) {m n k:Nat} (hmn:m≤n) (hnk:n≤k) :
    sumIco f m n+sumIco f n k=sumIco f m k := by
  have e1:=addSub hmn
  have e2:=addSub hnk
  have e3:(n-m)+(k-n)=k-m := readSub ((Nat.add_assoc m _ _).symm.trans ((congrArg (fun a:Nat=>a+(k-n)) e1).trans e2))
  unfold sumIco
  rw [←e3,rangeAppend,e1,sumAppend]
theorem sumIcoSucc {A:Type u} [AddCommMonoid A] {a b:Nat} (h:a≤b) (f:Nat→A) :
    sumIco f a (b+1)=sumIco f a b+f b := by
  have e:1=b+1-b:=readSub rfl
  have z:sumIco f b (b+1)=f b := by unfold sumIco;rw [←e];change f b+0=f b;rw [add_zero]
  exact (sumConsecutive f h (Nat.le_succ b)).symm.trans (congrArg (fun x=>sumIco f a b+x) z)
private theorem zeroInterval {A:Type u} [AddCommMonoid A] (f:Nat→A) (n:Nat) :
    sumIco f 0 n=sumCF f n := by
  rw [sumIcoRange,Nat.sub_zero]
  exact rangeCongr _ _ n (fun i _=>congrArg f (Nat.zero_add i))
theorem sumRangeAddIco {A:Type u} [AddCommMonoid A] (f:Nat→A) {m n:Nat} (h:m≤n) :
    sumCF f m+sumIco f m n=sumCF f n := by
  rw [←zeroInterval f m,←zeroInterval f n];exact sumConsecutive f (Nat.zero_le _) h
theorem sumRangeEqIco {A:Type u} [AddCommMonoid A] (f:Nat→A) {n:Nat} (h:0<n) :
    sumCF f n=f 0+sumIco f 1 n := by
  cases n with
  | zero=>exact False.elim (Nat.not_lt_zero _ h)
  | succ k=>
    rw [shiftSum,sumIcoRange]
    have e:k+1-1=k:=rfl
    rw [e]
    exact congrArg (fun x=>f 0+x) (rangeCongr _ _ k (fun i _=>congrArg f (Nat.add_comm i 1)))
@[instance_reducible] private def cleanAdditive {A:Type u} [CommMonoid A] : AddCommMonoid (Additive A) where
  add := fun a b=>(show A from a)*(show A from b)
  add_assoc := fun a b c=>mul_assoc (show A from a) (show A from b) (show A from c)
  zero := (1:A)
  zero_add := fun a=>one_mul (show A from a)
  add_zero := fun a=>mul_one (show A from a)
  nsmul := fun n a=>(show A from a)^n
  nsmul_zero := fun a=>pow_zero (show A from a)
  nsmul_succ := fun n a=>pow_succ (show A from a) n
  add_comm := fun a b=>mul_comm (show A from a) (show A from b)
def prodCF {A:Type u} [Monoid A] (f:Nat→A) (n:Nat) : A :=
  ((List.range n).map f).foldr (·*·) 1
def prodIco {A:Type u} [Monoid A] (f:Nat→A) (m n:Nat) : A :=
  ((List.range' m (n-m)).map f).foldr (·*·) 1
theorem prodIcoRange {A:Type u} [CommMonoid A] (f:Nat→A) (m n:Nat) :
    prodIco f m n=prodCF (fun i=>f (m+i)) (n-m) := @sumIcoRange (Additive A) (cleanAdditive (A:=A)) f m n
theorem prodConsecutive {A:Type u} [CommMonoid A] (f:Nat→A) {m n k:Nat} (hmn:m≤n) (hnk:n≤k) :
    prodIco f m n*prodIco f n k=prodIco f m k := @sumConsecutive (Additive A) (cleanAdditive (A:=A)) f m n k hmn hnk
theorem prodIcoSucc {A:Type u} [CommMonoid A] {a b:Nat} (h:a≤b) (f:Nat→A) :
    prodIco f a (b+1)=prodIco f a b*f b := @sumIcoSucc (Additive A) (cleanAdditive (A:=A)) a b h f
theorem prodRangeMulIco {A:Type u} [CommMonoid A] (f:Nat→A) {m n:Nat} (h:m≤n) :
    prodCF f m*prodIco f m n=prodCF f n := @sumRangeAddIco (Additive A) (cleanAdditive (A:=A)) f m n h
theorem prodRangeEqIco {A:Type u} [CommMonoid A] (f:Nat→A) {n:Nat} (h:0<n) :
    prodCF f n=f 0*prodIco f 1 n := @sumRangeEqIco (Additive A) (cleanAdditive (A:=A)) f n h
theorem sumReflect {A:Type u} [AddCommMonoid A] (f:Nat→A) (n:Nat) :
    sumCF (fun i=>f (n-1-i)) n=sumCF f n := by
  refine propagate (fun k=>sumCF (fun i=>f (k-1-i)) k=sumCF f k) ?_ ?_ n
  · rfl
  · intro k ih
    have e:k+1-1=k:=rfl
    rw [e,shiftSum,sumSucc f k,Nat.sub_zero]
    have eq:sumCF (fun i=>f (k-(i+1))) k=sumCF (fun i=>f (k-1-i)) k := by
      apply rangeCongr
      intro i hi
      apply congrArg f
      cases k with
      | zero=>exact (Nat.zero_sub _).trans (Nat.zero_sub _).symm
      | succ k=>rw [Nat.succ_sub_succ];rfl
    rw [eq,ih]
theorem prodReflect {A:Type u} [CommMonoid A] (f:Nat→A) (n:Nat) :
    prodCF (fun i=>f (n-1-i)) n=prodCF f n := @sumReflect (Additive A) (cleanAdditive (A:=A)) f n
section AddGroup
variable {A:Type u} [g:AddCommGroup A]
local instance (priority:=4000) cleanNeg : Neg A := g.toAddGroup.toSubNegMonoid.toNeg
local instance (priority:=4000) cleanSub : Sub A := g.toAddGroup.toSubNegMonoid.toSub
local instance (priority:=3000) cleanSNZ : SubNegZeroMonoid A where
  toSubNegMonoid := g.toAddGroup.toSubNegMonoid
  neg_zero := by
    let ag := g.toAddGroup
    let z := ag.toSubNegMonoid.toAddMonoid.toAddZeroClass.toZero.zero
    exact (ag.toSubNegMonoid.toAddMonoid.toAddZeroClass.add_zero (ag.toSubNegMonoid.toNeg.neg z)).symm.trans (ag.neg_add_cancel z)
private theorem addCancelR {a b c:A} (h:a+b=c) : b=c+(-a) := by
  calc
    b=b+0 := (add_zero _).symm
    _=b+(a+(-a)) := congrArg (fun x=>b+x) (add_neg_cancel a).symm
    _=(a+b)+(-a) := by rw [←add_assoc,add_comm b a]
    _=c+(-a) := congrArg (fun x=>x+(-a)) h
theorem sumIcoEqNeg (f:Nat→A) {m n:Nat} (h:m≤n) :
    sumIco f m n=sumCF f n+(-sumCF f m) := addCancelR (sumRangeAddIco f h)
theorem sumIcoEqSub (f:Nat→A) {m n:Nat} (h:m≤n) :
    sumIco f m n=sumCF f n-sumCF f m := by rw [sub_eq_add_neg];exact sumIcoEqNeg f h
theorem sumRangeSuccSubSum {f:Nat→A} {n:Nat} :
    sumCF f (n+1)-sumCF f n=f n := by
  rw [sumSucc,sub_eq_add_neg,add_assoc,add_neg_cancel,add_zero]
theorem sumRangeSuccSubTop {f:Nat→A} {n:Nat} :
    sumCF f (n+1)-f n=sumCF f n := by
  rw [sumSucc,add_comm (f n),sub_eq_add_neg,add_assoc,add_neg_cancel,add_zero]
theorem sumIcoSuccSubTop {f:Nat→A} {m n:Nat} (h:m≤n) :
    sumIco f m (n+1)-f n=sumIco f m n := by
  rw [sumIcoSucc h,sub_eq_add_neg,add_assoc,add_neg_cancel,add_zero]
theorem sumIcoSubBot {f:Nat→A} {m n:Nat} (h:m<n) :
    sumIco f m n-f m=sumIco f (m+1) n := by
  have e:sumIco f m (m+1)=f m := by
    have hq:1=m+1-m:=readSub rfl
    unfold sumIco;rw [←hq];change f m+0=f m;rw [add_zero]
  have ee:=sumConsecutive f (Nat.le_succ m) (Nat.succ_le_of_lt h)
  rw [e] at ee
  rw [←ee,add_comm,sub_eq_add_neg,add_assoc,add_neg_cancel,add_zero]
theorem sumIcoSub {f:Nat→A} {m n:Nat} (h:m≤n) :
    sumIco (fun i=>f (i+1)-f i) m n=f n-f m := by
  have e:∀ k:Nat,sumIco (fun i=>f (i+1)-f i) m (m+k)=f (m+k)-f m := by
    refine propagate (fun k=>sumIco (fun i=>f (i+1)-f i) m (m+k)=f (m+k)-f m) ?_ ?_
    · rw [Nat.add_zero,sub_self];unfold sumIco;rw [Nat.sub_self];rfl
    · intro k ih
      rw [Nat.add_succ,sumIcoSucc (Nat.le.intro rfl),ih,add_comm,sub_add_sub_cancel]
  have q:=e (n-m)
  rw [addSub h] at q;exact q
theorem sumIccSub {m n:Nat} (h:m≤n) (f:Nat→A) :
    sumIco (fun i=>f (i+1)-f i) m (n+1)=f (n+1)-f m := sumIcoSub (Nat.le_trans h (Nat.le_succ n))
end AddGroup
section Group
variable {A:Type u} [g:CommGroup A]
local instance (priority:=4000) cleanOne : One A := g.toGroup.toDivInvMonoid.toMonoid.toMulOneClass.toOne
local instance (priority:=4000) cleanInv : Inv A := g.toGroup.toDivInvMonoid.toInv
local instance (priority:=4000) cleanDiv : Div A := g.toGroup.toDivInvMonoid.toDiv
theorem prodIcoEqInv (f:Nat→A) {m n:Nat} (h:m≤n) :
    prodIco f m n=prodCF f n*(prodCF f m)⁻¹ := by
  have e:=prodRangeMulIco f h
  calc
    _=prodIco f m n*1 := (mul_one _).symm
    _=prodIco f m n*(prodCF f m*(prodCF f m)⁻¹) := by rw [mul_inv_cancel]
    _=(prodIco f m n*prodCF f m)*(prodCF f m)⁻¹ := (mul_assoc _ _ _).symm
    _=_ := by rw [mul_comm (prodIco f m n),e]
theorem prodIcoEqDiv (f:Nat→A) {m n:Nat} (h:m≤n) :
    prodIco f m n=prodCF f n/prodCF f m := by rw [g.toGroup.toDivInvMonoid.div_eq_mul_inv];exact prodIcoEqInv f h
private theorem prodSucc (f:Nat→A) (n:Nat) : prodCF f (n+1)=f n*prodCF f n :=
  @sumSucc (Additive A) (cleanAdditive (A:=A)) f n
theorem prodRangeSuccDivProd {f:Nat→A} {n:Nat} :
    prodCF f (n+1)/prodCF f n=f n := by
  rw [prodSucc,g.toGroup.toDivInvMonoid.div_eq_mul_inv,mul_assoc,mul_inv_cancel,mul_one]
theorem prodRangeSuccDivTop {f:Nat→A} {n:Nat} :
    prodCF f (n+1)/f n=prodCF f n := by
  rw [prodSucc,mul_comm (f n),g.toGroup.toDivInvMonoid.div_eq_mul_inv,mul_assoc,mul_inv_cancel,mul_one]
theorem prodIcoSuccDivTop {f:Nat→A} {m n:Nat} (h:m≤n) :
    prodIco f m (n+1)/f n=prodIco f m n := by
  rw [prodIcoSucc h,g.toGroup.toDivInvMonoid.div_eq_mul_inv,mul_assoc,mul_inv_cancel,mul_one]
theorem prodIcoDivBot {f:Nat→A} {m n:Nat} (h:m<n) :
    prodIco f m n/f m=prodIco f (m+1) n := by
  have e:prodIco f m (m+1)=f m := by
    have hq:1=m+1-m:=readSub rfl
    unfold prodIco;rw [←hq];change f m*1=f m;rw [mul_one]
  have ee:=prodConsecutive f (Nat.le_succ m) (Nat.succ_le_of_lt h)
  rw [e] at ee
  rw [←ee,mul_comm,g.toGroup.toDivInvMonoid.div_eq_mul_inv,mul_assoc,mul_inv_cancel,mul_one]
private theorem swapFour (a b c d:A) : (a*b)*(c*d)=(a*d)*(c*b) := by
  calc
    _=a*(b*(c*d)) := mul_assoc _ _ _
    _=a*(b*(d*c)) := congrArg (fun z=>a*(b*z)) (mul_comm c d)
    _=a*((b*d)*c) := congrArg (a*·) (mul_assoc b d c).symm
    _=a*((d*b)*c) := congrArg (fun z=>a*(z*c)) (mul_comm b d)
    _=a*(d*(b*c)) := congrArg (a*·) (mul_assoc d b c)
    _=a*(d*(c*b)) := congrArg (fun z=>a*(d*z)) (mul_comm b c)
    _=_ := (mul_assoc a d (c*b)).symm
theorem prodIcoDiv {f:Nat→A} {m n:Nat} (h:m≤n) :
    prodIco (fun i=>f (i+1)/f i) m n=f n/f m := by
  have e:∀ k:Nat,prodIco (fun i=>f (i+1)/f i) m (m+k)=f (m+k)/f m := by
    refine propagate (fun k=>prodIco (fun i=>f (i+1)/f i) m (m+k)=f (m+k)/f m) ?_ ?_
    · rw [Nat.add_zero,g.toGroup.toDivInvMonoid.div_eq_mul_inv,mul_inv_cancel];unfold prodIco;rw [Nat.sub_self];rfl
    · intro k ih
      rw [Nat.add_succ,prodIcoSucc (Nat.le.intro rfl),ih]
      rw [g.toGroup.toDivInvMonoid.div_eq_mul_inv,g.toGroup.toDivInvMonoid.div_eq_mul_inv,g.toGroup.toDivInvMonoid.div_eq_mul_inv]
      calc
        _=(f (m+k)*(f (m+k))⁻¹)*(f (m+k+1)*(f m)⁻¹) := swapFour _ _ _ _
        _=_ := by rw [mul_inv_cancel,one_mul]
  have q:=e (n-m)
  rw [addSub h] at q;exact q
theorem prodIccDiv {m n:Nat} (h:m≤n) (f:Nat→A) :
    prodIco (fun i=>f (i+1)/f i) m (n+1)=f (n+1)/f m := prodIcoDiv (Nat.le_trans h (Nat.le_succ n))
end Group
local instance (priority:=4000) reSub {A:Type u} [g:AddCommGroup A] : Sub A := g.toAddGroup.toSubNegMonoid.toSub
local instance (priority:=4000) reDiv {A:Type u} [g:CommGroup A] : Div A := g.toGroup.toDivInvMonoid.toDiv
theorem sumRangeSuccSubSumExact {A:Type u} (f:Nat→A) {n:Nat} [AddCommGroup A] :
    sumCF f (n+1)-sumCF f n=f n := sumRangeSuccSubSum
theorem sumRangeSuccSubTopExact {A:Type u} (f:Nat→A) {n:Nat} [AddCommGroup A] :
    sumCF f (n+1)-f n=sumCF f n := sumRangeSuccSubTop
theorem sumIcoSuccSubTopExact {A:Type u} (f:Nat→A) {m n:Nat} [AddCommGroup A] (h:m≤n) :
    sumIco f m (n+1)-f n=sumIco f m n := sumIcoSuccSubTop h
theorem prodRangeSuccDivProdExact {A:Type u} (f:Nat→A) {n:Nat} [CommGroup A] :
    prodCF f (n+1)/prodCF f n=f n := prodRangeSuccDivProd
theorem prodRangeSuccDivTopExact {A:Type u} (f:Nat→A) {n:Nat} [CommGroup A] :
    prodCF f (n+1)/f n=prodCF f n := prodRangeSuccDivTop
theorem prodIcoSuccDivTopExact {A:Type u} (f:Nat→A) {m n:Nat} [CommGroup A] (h:m≤n) :
    prodIco f m (n+1)/f n=prodIco f m n := prodIcoSuccDivTop h
theorem sumIcoSubBotExact {A:Type u} (f:Nat→A) {m n:Nat} [AddCommGroup A] (h:m<n) :
    sumIco f m n-f m=sumIco f (m+1) n := sumIcoSubBot h
theorem sumIcoSubExact {A:Type u} (f:Nat→A) {m n:Nat} [AddCommGroup A] (h:m≤n) :
    sumIco (fun i=>f (i+1)-f i) m n=f n-f m := sumIcoSub h
theorem sumIccSubExact {A:Type u} {m n:Nat} [AddCommGroup A] (h:m≤n) (f:Nat→A) :
    sumIco (fun i=>f (i+1)-f i) m (n+1)=f (n+1)-f m := sumIccSub h f
theorem prodIcoDivBotExact {A:Type u} (f:Nat→A) {m n:Nat} [CommGroup A] (h:m<n) :
    prodIco f m n/f m=prodIco f (m+1) n := prodIcoDivBot h
theorem prodIcoDivExact {A:Type u} (f:Nat→A) {m n:Nat} [CommGroup A] (h:m≤n) :
    prodIco (fun i=>f (i+1)/f i) m n=f n/f m := prodIcoDiv h
theorem prodIccDivExact {A:Type u} {m n:Nat} [CommGroup A] (h:m≤n) (f:Nat→A) :
    prodIco (fun i=>f (i+1)/f i) m (n+1)=f (n+1)/f m := prodIccDiv h f
def sumIoc {A:Type u} [AddMonoid A] (f:Nat→A) (m n:Nat) : A := sumList f (List.range' (m+1) (n-m))
def prodIoc {A:Type u} [Monoid A] (f:Nat→A) (m n:Nat) : A :=
  ((List.range' (m+1) (n-m)).map f).foldr (·*·) 1
private theorem sumIocShift {A:Type u} [AddCommMonoid A] (f:Nat→A) (m n:Nat) :
    sumIoc f m n=sumIco f (m+1) (n+1) := by unfold sumIoc sumIco;rw [Nat.succ_sub_succ]
theorem sumIocConsecutive {A:Type u} [AddCommMonoid A] (f:Nat→A) {m n k:Nat} (hmn:m≤n) (hnk:n≤k) :
    sumIoc f m n+sumIoc f n k=sumIoc f m k := by
  rw [sumIocShift,sumIocShift,sumIocShift]
  exact sumConsecutive f (Nat.succ_le_succ hmn) (Nat.succ_le_succ hnk)
theorem sumIocSucc {A:Type u} [AddCommMonoid A] {a b:Nat} (h:a≤b) (f:Nat→A) :
    sumIoc f a (b+1)=sumIoc f a b+f (b+1) := by
  rw [sumIocShift,sumIocShift];exact sumIcoSucc (Nat.succ_le_succ h) f
theorem sumIccSucc {A:Type u} [AddCommMonoid A] {a b:Nat} (h:a≤b+1) (f:Nat→A) :
    sumIco f a (b+1+1)=sumIco f a (b+1)+f (b+1) := sumIcoSucc h f
theorem prodIocConsecutive {A:Type u} [CommMonoid A] (f:Nat→A) {m n k:Nat} (hmn:m≤n) (hnk:n≤k) :
    prodIoc f m n*prodIoc f n k=prodIoc f m k := @sumIocConsecutive (Additive A) (cleanAdditive (A:=A)) f m n k hmn hnk
theorem prodIocSucc {A:Type u} [CommMonoid A] {a b:Nat} (h:a≤b) (f:Nat→A) :
    prodIoc f a (b+1)=prodIoc f a b*f (b+1) := @sumIocSucc (Additive A) (cleanAdditive (A:=A)) a b h f
theorem prodIccSucc {A:Type u} [CommMonoid A] {a b:Nat} (h:a≤b+1) (f:Nat→A) :
    prodIco f a (b+1+1)=prodIco f a (b+1)*f (b+1) := prodIcoSucc h f
end Peanlib.CloudIntervalFold
#print axioms Peanlib.CloudIntervalFold.sumIcoRange
#print axioms Peanlib.CloudIntervalFold.sumConsecutive
#print axioms Peanlib.CloudIntervalFold.sumIcoSucc
#print axioms Peanlib.CloudIntervalFold.sumRangeAddIco
#print axioms Peanlib.CloudIntervalFold.sumRangeEqIco

#print axioms Peanlib.CloudIntervalFold.prodIcoRange
#print axioms Peanlib.CloudIntervalFold.prodConsecutive
#print axioms Peanlib.CloudIntervalFold.prodIcoSucc
#print axioms Peanlib.CloudIntervalFold.prodRangeMulIco
#print axioms Peanlib.CloudIntervalFold.prodRangeEqIco
#print axioms Peanlib.CloudIntervalFold.sumReflect
#print axioms Peanlib.CloudIntervalFold.prodReflect
#print axioms Peanlib.CloudIntervalFold.sumIcoEqNeg
#print axioms Peanlib.CloudIntervalFold.sumIcoEqSub
#print axioms Peanlib.CloudIntervalFold.sumRangeSuccSubSum
#print axioms Peanlib.CloudIntervalFold.sumRangeSuccSubTop
#print axioms Peanlib.CloudIntervalFold.sumIcoSuccSubTop
#print axioms Peanlib.CloudIntervalFold.prodIcoEqInv
#print axioms Peanlib.CloudIntervalFold.prodIcoEqDiv
#print axioms Peanlib.CloudIntervalFold.prodRangeSuccDivProd
#print axioms Peanlib.CloudIntervalFold.prodRangeSuccDivTop
#print axioms Peanlib.CloudIntervalFold.prodIcoSuccDivTop

#print axioms Peanlib.CloudIntervalFold.sumIcoSubBot
#print axioms Peanlib.CloudIntervalFold.sumIcoSub
#print axioms Peanlib.CloudIntervalFold.sumIccSub
#print axioms Peanlib.CloudIntervalFold.prodIcoDivBot
#print axioms Peanlib.CloudIntervalFold.prodIcoDiv
#print axioms Peanlib.CloudIntervalFold.prodIccDiv

#print axioms Peanlib.CloudIntervalFold.sumRangeSuccSubSumExact
#print axioms Peanlib.CloudIntervalFold.sumRangeSuccSubTopExact
#print axioms Peanlib.CloudIntervalFold.sumIcoSuccSubTopExact
#print axioms Peanlib.CloudIntervalFold.prodRangeSuccDivProdExact
#print axioms Peanlib.CloudIntervalFold.prodRangeSuccDivTopExact
#print axioms Peanlib.CloudIntervalFold.prodIcoSuccDivTopExact
#print axioms Peanlib.CloudIntervalFold.sumIcoSubBotExact
#print axioms Peanlib.CloudIntervalFold.sumIcoSubExact
#print axioms Peanlib.CloudIntervalFold.sumIccSubExact
#print axioms Peanlib.CloudIntervalFold.prodIcoDivBotExact
#print axioms Peanlib.CloudIntervalFold.prodIcoDivExact
#print axioms Peanlib.CloudIntervalFold.prodIccDivExact

#print axioms Peanlib.CloudIntervalFold.sumIocConsecutive
#print axioms Peanlib.CloudIntervalFold.sumIocSucc
#print axioms Peanlib.CloudIntervalFold.sumIccSucc
#print axioms Peanlib.CloudIntervalFold.prodIocConsecutive
#print axioms Peanlib.CloudIntervalFold.prodIocSucc
#print axioms Peanlib.CloudIntervalFold.prodIccSucc
