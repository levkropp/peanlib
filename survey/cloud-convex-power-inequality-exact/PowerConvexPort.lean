import GroupPowerPort
import Mathlib.Algebra.Order.Ring.Basic
namespace Peanlib.CloudPowerConvex
open Peanlib.CloudNatCastMapPrime Peanlib.CloudGroupPower
universe u
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
section Convex
variable {R:Type u} [g:Semiring R] [l:LinearOrder R]
local instance (priority:=4000) cleanPartial : PartialOrder R := l.toPartialOrder
local instance (priority:=4000) cleanPre : Preorder R := l.toPartialOrder.toPreorder
local instance (priority:=4000) cleanLE : LE R := l.toPartialOrder.toPreorder.toLE
local instance (priority:=4000) cleanLT : LT R := l.toPartialOrder.toPreorder.toLT
variable [s:IsStrictOrderedRing R] [ExistsAddOfLE R]
private theorem tri (a b:R) : a<b∨a=b∨b<a := @lt_trichotomy R l a b
private theorem nonnegOrNeg (a:R) : 0≤a∨a<0 := by
  obtain h|h|h:=tri 0 a
  · exact Or.inl h.le
  · exact Or.inl (le_of_eq h)
  · exact Or.inr h
private theorem weakMulLeft {a b c:R} (ha:0≤a) (h:b≤c) : a*b≤a*c := by
  obtain k|k|k:=tri 0 a
  · obtain e|e|e:=tri b c
    · exact (mul_lt_mul_of_pos_left e k).le
    · exact le_of_eq (congrArg (fun t:R=>a*t) e)
    · exact False.elim (not_le_of_gt e h)
  · rw [←k,zero_mul,zero_mul]
  · exact False.elim (not_le_of_gt k ha)
private theorem weakMulRight {a b c:R} (hc:0≤c) (h:a≤b) : a*c≤b*c := by
  obtain k|k|k:=tri 0 c
  · obtain e|e|e:=tri a b
    · exact (mul_lt_mul_of_pos_right e k).le
    · exact le_of_eq (congrArg (fun t:R=>t*c) e)
    · exact False.elim (not_le_of_gt e h)
  · rw [←k,mul_zero,mul_zero]
  · exact False.elim (not_le_of_gt k hc)
local instance (priority:=4000) cleanPosMulMono : PosMulMono R := ⟨fun _ ha _ _ h=>weakMulLeft ha h⟩
local instance (priority:=4000) cleanMulPosMono : MulPosMono R := ⟨fun _ ha _ _ h=>weakMulRight ha h⟩
private theorem oneNonneg : (0:R)≤1 := s.toZeroLEOneClass.zero_le_one
private theorem addMono (x:R) {a b:R} (h:a≤b):x+a≤x+b :=
  s.toIsOrderedCancelAddMonoid.toIsOrderedAddMonoid.add_le_add_right _ _ h x
private theorem addMonoRight (x:R) {a b:R} (h:a≤b):a+x≤b+x :=
  s.toIsOrderedCancelAddMonoid.toIsOrderedAddMonoid.add_le_add_left _ _ h x
private theorem nonnegAdd {a b:R} (ha:0≤a) (hb:0≤b) : 0≤a+b := by
  have h:=addMono a hb
  rw [add_zero] at h
  exact le_trans ha h
private theorem nonnegMul {a b:R} (ha:0≤a) (hb:0≤b) : 0≤a*b := by
  have h:=weakMulLeft ha hb
  rwa [mul_zero] at h
private theorem gapNonneg {a b:R} (h:a≤b) : ∃ c:R,0≤c∧b=a+c := by
  obtain ⟨c,hc⟩:=exists_add_of_le h
  have H:a+0≤a+c:=by rw [add_zero,←hc];exact h
  exact ⟨c,s.toIsOrderedCancelAddMonoid.le_of_add_le_add_left a 0 c H,hc⟩
private theorem mixedBound {a b A B:R} (h:a≤b) (h':A≤B) :
    A*b+B*a≤A*a+B*b := by
  obtain ⟨c,hc,ec⟩:=gapNonneg h
  obtain ⟨d,hd,ed⟩:=gapNonneg h'
  have H:=addMono (A*b+B*a) (nonnegMul hd hc)
  rw [add_zero] at H
  have E:(A*b+B*a)+d*c=A*a+B*b:=by
    rw [ec,ed]
    conv_lhs=>simp only [mul_add,add_mul,add_assoc,add_comm,add_left_comm]
    conv_rhs=>simp only [mul_add,add_mul,add_assoc,add_comm,add_left_comm]
  exact E ▸ H
private theorem powNonneg (x:R) (h:0≤x) (n:Nat) : 0≤x^n := by
  refine propagate (fun k=>0≤x^k) ?_ ?_ n
  · rw [pow_zero];exact oneNonneg
  · intro k ih;rw [pow_succ];exact nonnegMul ih h
private theorem powMono {a b:R} (ha:0≤a) (h:a≤b) (n:Nat) : a^n≤b^n := by
  refine propagate (fun k=>a^k≤b^k) ?_ ?_ n
  · rw [pow_zero,pow_zero]
  · intro k ih
    rw [pow_succ a k,pow_succ b k]
    exact le_trans (weakMulRight ha ih) (weakMulLeft (powNonneg b (le_trans ha h) k) h)
private theorem sqNonneg (a:R) : 0≤a^2 := by
  rw [pow_succ,pow_one]
  obtain h|h:=nonnegOrNeg a
  · exact nonnegMul h h
  · obtain ⟨b,hb,e⟩:=gapNonneg h.le
    have eq : b*b=a*a := by
      calc
        b*b=b*b+a*(a+b) := by rw [←e,mul_zero,add_zero]
        _=a*a+(a+b)*b := by
          rw [mul_add,add_mul]
          conv_lhs=>simp only [add_assoc,add_comm,add_left_comm]
        _=a*a := by rw [←e,zero_mul,add_zero]
    exact eq ▸ nonnegMul hb hb
private theorem twoVal : ((2:Nat):R)=1+1 := by
  rw [Nat.cast_succ,Nat.cast_one]
private theorem sumSquareBound (a b:R) : (a+b)^2≤((2:Nat):R)*(a^2+b^2) := by
  have h : a*b+b*a≤a*a+b*b := by
    obtain e|e|e:=tri a b
    · exact mixedBound e.le e.le
    · rw [e]
    · have h:=mixedBound e.le e.le
      rwa [add_comm (b*a) (a*b),add_comm (b*b) (a*a)] at h
  have H:=addMono (a*a+b*b) h
  have E:(a+b)*(a+b)=(a*a+b*b)+(a*b+b*a):=by
    conv_lhs=>simp only [add_mul,mul_add,add_assoc,add_comm,add_left_comm]
    conv_rhs=>simp only [add_assoc,add_comm,add_left_comm]
  calc
    (a+b)^2=(a*a+b*b)+(a*b+b*a) := by rw [pow_succ,pow_one,E]
    _≤(a*a+b*b)+(a*a+b*b) := H
    _=((2:Nat):R)*(a^2+b^2) := by
      conv_rhs=>simp only [twoVal,pow_succ,pow_one,pow_zero,one_mul,add_mul]
theorem addSquare {a b:R} : (a+b)^2≤((2:Nat):R)*(a^2+b^2) := sumSquareBound a b
private theorem mixedPower {a b:R} (ha:0≤a) (hb:0≤b) (n:Nat) :
    a^n*b+b^n*a≤a^n*a+b^n*b := by
  obtain e|e|e:=tri a b
  · exact mixedBound e.le (powMono ha e.le n)
  · rw [e]
  · have h:=mixedBound e.le (powMono hb e.le n)
    rwa [add_comm (b^n*a) (a^n*b),add_comm (b^n*b) (a^n*a)] at h
theorem addPow {a b:R} (ha:0≤a) (hb:0≤b) : ∀ n:Nat,(a+b)^n≤((2:Nat):R)^(n-1)*(a^n+b^n) := by
  intro n
  cases n with
  | zero=>
    change (a+b)^0≤((2:Nat):R)^0*(a^0+b^0)
    rw [pow_zero,pow_zero,pow_zero,pow_zero,one_mul]
    have h:=addMono (1:R) (oneNonneg (R:=R))
    rwa [add_zero] at h
  | succ n=>
    refine propagate (fun k=>(a+b)^(k+1)≤((2:Nat):R)^k*(a^(k+1)+b^(k+1))) ?_ ?_ n
    · rw [pow_one,pow_one,pow_one,pow_zero,one_mul]
    · intro k ih
      have h0:=powNonneg ((2:Nat):R) (by rw [twoVal];exact nonnegAdd oneNonneg oneNonneg) k
      have h:=weakMulRight (nonnegAdd ha hb) ih
      rw [←pow_succ] at h
      calc
        (a+b)^((k+1)+1) ≤ ((2:Nat):R)^k*(a^(k+1)+b^(k+1))*(a+b) := h
        _=((2:Nat):R)^k*((a^((k+1)+1)+b^((k+1)+1))+(a^(k+1)*b+b^(k+1)*a)) := by
          rw [pow_succ a (k+1),pow_succ b (k+1)]
          conv_lhs=>simp only [mul_assoc,mul_add,add_mul,add_assoc,add_comm,add_left_comm]
          conv_rhs=>simp only [mul_add,add_mul,add_assoc,add_comm,add_left_comm,mul_assoc]
        _≤((2:Nat):R)^k*((a^((k+1)+1)+b^((k+1)+1))+(a^(k+1)*a+b^(k+1)*b)) :=
          weakMulLeft h0 (addMono _ (mixedPower ha hb (k+1)))
        _=((2:Nat):R)^(k+1)*(a^((k+1)+1)+b^((k+1)+1)) := by
          rw [←pow_succ a (k+1),←pow_succ b (k+1),pow_succ ((2:Nat):R) k,mul_assoc,twoVal,add_mul,one_mul]

theorem evenAddPow {a b:R} {n:Nat} (hn:∃ k:Nat,n=k+k) :
    (a+b)^n≤((2:Nat):R)^(n-1)*(a^n+b^n) := by
  obtain ⟨k,hk⟩:=hn
  rw [hk]
  cases k with
  | zero=>
    change (a+b)^0≤((2:Nat):R)^0*(a^0+b^0)
    rw [pow_zero,pow_zero,pow_zero,pow_zero,one_mul]
    have h:=addMono (1:R) (oneNonneg (R:=R))
    rwa [add_zero] at h
  | succ k=>
    rw [←Nat.two_mul]
    have c:Commute ((2:Nat):R) (a^2+b^2) := by
      change ((2:Nat):R)*(a^2+b^2)=(a^2+b^2)*((2:Nat):R)
      conv_lhs=>simp only [twoVal,add_mul,mul_add,one_mul,mul_one,add_assoc,add_comm,add_left_comm]
      conv_rhs=>simp only [twoVal,add_mul,mul_add,one_mul,mul_one,add_assoc,add_comm,add_left_comm]
    have h2:=powNonneg ((2:Nat):R) (by rw [twoVal]; exact nonnegAdd oneNonneg oneNonneg) (k+1)
    have e:2*(k+1)-1=(k+1)+k := by rw [Nat.two_mul,Nat.add_succ];rfl
    calc
      (a+b)^(2*(k+1))=((a+b)^2)^(k+1) := mulPower _ _ _
      _≤(((2:Nat):R)*(a^2+b^2))^(k+1) := powMono (sqNonneg (a+b)) (sumSquareBound a b) _
      _=((2:Nat):R)^(k+1)*(a^2+b^2)^(k+1) := commuteProductPower c _
      _≤((2:Nat):R)^(k+1)*(((2:Nat):R)^k*((a^2)^(k+1)+(b^2)^(k+1))) :=
        weakMulLeft h2 (addPow (sqNonneg a) (sqNonneg b) (k+1))
      _=((2:Nat):R)^(2*(k+1)-1)*(a^(2*(k+1))+b^(2*(k+1))) := by
        rw [←mul_assoc,←addPower,e,←mulPower a 2,←mulPower b 2]

private theorem onePositive : (0:R)<1 := by
  refine lt_of_le_of_ne oneNonneg ?_
  intro e
  obtain ⟨a,b,h⟩:=s.toNontrivial.exists_pair_ne
  have z (x:R):x=0 := calc
    x=x*1 := (mul_one _).symm
    _=x*0 := congrArg (fun t:R=>x*t) e.symm
    _=0 := mul_zero _
  exact h ((z a).trans (z b).symm)
private theorem powPositive (a:R) (ha:0<a) (n:Nat) : 0<a^n := by
  refine propagate (fun k=>0<a^k) ?_ ?_ n
  · rw [pow_zero];exact onePositive
  · intro k ih
    have q:a^k*0<a^k*a:=mul_lt_mul_of_pos_left ha ih
    rw [mul_zero,←pow_succ] at q
    exact q
private theorem positiveSquare (a:R) (ha:a≠0) : 0<a^2 := by
  rw [pow_succ,pow_one]
  obtain h|h|h:=tri 0 a
  · have q:=powPositive a h 2
    rwa [pow_succ,pow_one] at q
  · exact False.elim (ha h.symm)
  · obtain ⟨b,hb,e⟩:=gapNonneg h.le
    have hb':0<b:=lt_of_le_of_ne hb (fun hz=>by
      have eq := e
      rw [←hz,add_zero] at eq
      exact ha eq.symm)
    have eq : b*b=a*a := by
      calc
        b*b=b*b+a*(a+b) := by rw [←e,mul_zero,add_zero]
        _=a*a+(a+b)*b := by
          rw [mul_add,add_mul]
          conv_lhs=>simp only [add_assoc,add_comm,add_left_comm]
        _=a*a := by rw [←e,zero_mul,add_zero]
    have q:=powPositive b hb' 2
    rw [pow_succ,pow_one,eq] at q
    exact q
theorem squarePosIff {a:R} : 0<a^2 ↔ a≠0 := by
  constructor
  · intro h hz
    rw [hz,pow_succ,pow_one,mul_zero] at h
    exact lt_irrefl _ h
  · exact positiveSquare a
theorem squarePosOfNe {a:R} (h:a≠0) : 0<a^2 := positiveSquare a h


end Convex
section OriginalOrder
variable {R:Type u} [g:Semiring R] [l:LinearOrder R]
local instance (priority:=4000) cleanPartialO : PartialOrder R := l.toPartialOrder
variable [IsStrictOrderedRing R] {a b:R} {n:Nat}
variable [ExistsAddOfLE R]
theorem exactAddSquare : (a+b)^2≤((2:Nat):R)*(a^2+b^2) := by
  have h:=evenAddPow (a:=a) (b:=b) (n:=2) ⟨1,rfl⟩
  change (a+b)^2≤((2:Nat):R)^1*(a^2+b^2) at h
  rwa [pow_one] at h
theorem exactAddPow (ha:0≤a) (hb:0≤b) : ∀ k:Nat,(a+b)^k≤((2:Nat):R)^(k-1)*(a^k+b^k) := addPow ha hb
theorem exactEvenAddPow (hn:∃ k:Nat,n=k+k) :
    (a+b)^n≤((2:Nat):R)^(n-1)*(a^n+b^n) := evenAddPow hn
end OriginalOrder


section WeakOrdered
variable {R:Type u} [g:Semiring R] [l:LinearOrder R]
local instance (priority:=4000) cleanPartialW : PartialOrder R := l.toPartialOrder
variable [s:IsOrderedRing R] [ExistsAddOfLE R]
private theorem addMonoW (x:R) {a b:R} (h:a≤b):x+a≤x+b := s.toIsOrderedAddMonoid.add_le_add_right _ _ h x
private theorem squareNonnegW (a:R) : 0≤a^2 := by
  rw [pow_succ,pow_one]
  have p (x:R) (hx:0≤x):0≤x*x := by
    have q:x*0≤x*x:=mul_le_mul_of_nonneg_left hx hx
    rwa [mul_zero] at q
  obtain h|h|h:=@lt_trichotomy R l 0 a
  · exact p a h.le
  · exact p a (le_of_eq h)
  · obtain ⟨b,e⟩:=exists_add_of_le h.le
    have hb:0≤b := by
      obtain j|j|j:=@lt_trichotomy R l 0 b
      · exact j.le
      · exact le_of_eq j
      · have q:=addMonoW a j.le
        rw [←e,add_zero] at q
        exact False.elim (not_le_of_gt h q)
    have eq:b*b=a*a:=by
      calc
        b*b=b*b+a*(a+b) := by rw [←e,mul_zero,add_zero]
        _=a*a+(a+b)*b := by
          rw [mul_add,add_mul]
          conv_lhs=>simp only [add_assoc,add_comm,add_left_comm]
        _=a*a := by rw [←e,zero_mul,add_zero]
    exact eq ▸ p b hb
private theorem powNonnegW (a:R) (ha:0≤a) (n:Nat) : 0≤a^n := by
  refine propagate (fun k=>0≤a^k) ?_ ?_ n
  · rw [pow_zero];exact s.toZeroLEOneClass.zero_le_one
  · intro k ih;rw [pow_succ];exact mul_nonneg ih ha
private theorem powMonoW {a b:R} (ha:0≤a) (h:a≤b) (n:Nat) : a^n≤b^n := by
  refine propagate (fun k=>a^k≤b^k) ?_ ?_ n
  · rw [pow_zero,pow_zero]
  · intro k ih
    rw [pow_succ a k,pow_succ b k]
    exact le_trans (mul_le_mul_of_nonneg_right ih ha) (mul_le_mul_of_nonneg_left h (powNonnegW b (le_trans ha h) k))
theorem fourthLeSquare {a b:R} (h:a^2≤b) : a^4≤b^2 := by
  have h' := powMonoW (squareNonnegW a) h 2
  rw [←mulPower a 2 2] at h'
  exact h'
end WeakOrdered

end Peanlib.CloudPowerConvex
#print axioms Peanlib.CloudPowerConvex.addSquare
#print axioms Peanlib.CloudPowerConvex.addPow

#print axioms Peanlib.CloudPowerConvex.evenAddPow
#print axioms Peanlib.CloudPowerConvex.squarePosIff
#print axioms Peanlib.CloudPowerConvex.squarePosOfNe

#print axioms Peanlib.CloudPowerConvex.exactAddSquare
#print axioms Peanlib.CloudPowerConvex.exactAddPow
#print axioms Peanlib.CloudPowerConvex.exactEvenAddPow

#print axioms Peanlib.CloudPowerConvex.fourthLeSquare
