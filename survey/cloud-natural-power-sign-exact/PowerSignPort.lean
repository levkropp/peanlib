import WordPort
import Mathlib.Algebra.Order.Ring.Basic
namespace Peanlib.CloudPowerSign
open Peanlib.CloudNatCastMapPrime
universe u
variable {R:Type u}
private theorem powAdd [Monoid R] (a:R) (m n:Nat) : a^(m+n)=a^m*a^n := by
  refine propagate (fun n=>a^(m+n)=a^m*a^n) ?_ ?_ n
  · rw [Nat.add_zero,pow_zero,mul_one]
  · intro k ih
    change a^((m+k)+1)=a^m*a^(k+1)
    rw [pow_succ,pow_succ,ih,mul_assoc]
variable [s:Semiring R] [o:LinearOrder R]
local instance (priority:=4000) cleanPartial : PartialOrder R := o.toPartialOrder
local instance (priority:=4000) cleanPreorder : Preorder R := o.toPartialOrder.toPreorder
local instance (priority:=4000) cleanLE : LE R := o.toPartialOrder.toPreorder.toLE
local instance (priority:=4000) cleanLT : LT R := o.toPartialOrder.toPreorder.toLT
local instance (priority:=4000) cleanDecEq : DecidableEq R := o.toDecidableEq
private theorem squareNonneg [IsOrderedRing R] [ExistsAddOfLE R] (a:R) : 0≤a*a := by
  cases le_or_gt 0 a with
  | inl ha=>exact mul_nonneg ha ha
  | inr ha=>
    obtain ⟨b,e⟩:=exists_add_of_le ha.le
    have hb : 0<b := lt_of_not_ge fun h=> (ne_of_gt (add_neg_of_neg_of_nonpos ha h)) e
    calc
      0≤b*b:=mul_nonneg (le_of_lt hb) (le_of_lt hb)
      _=b*b+a*(a+b):=by rw [←e,mul_zero,add_zero]
      _=a*a+(a+b)*b:=by rw [add_mul,mul_add, add_comm (b*b),add_assoc]
      _=a*a:=by rw [←e,zero_mul,add_zero]
section Weak
variable [IsOrderedRing R] [ExistsAddOfLE R] {n:Nat}
theorem evenNonneg (hn:Even n) (a:R) : 0≤a^n := by
  obtain ⟨k,rfl⟩:=hn
  rw [powAdd]
  exact squareNonneg _
end Weak
section Strict
variable [r:IsStrictOrderedRing R] {a:R} {n:Nat} [ExistsAddOfLE R]
local instance (priority:=4000) cleanOrdered : IsOrderedRing R where
  toIsOrderedAddMonoid := r.toIsOrderedCancelAddMonoid.toIsOrderedAddMonoid
  toZeroLEOneClass := r.toZeroLEOneClass
  toPosMulMono := ⟨by
    intro a ha b c hbc
    by_cases e:a=0
    · cases e; rw [zero_mul,zero_mul]
    · by_cases e':b=c
      · cases e';exact le_refl _
      · exact le_of_lt (r.toPosMulStrictMono.mul_lt_mul_of_pos_left (lt_of_le_of_ne ha (Ne.symm e)) (lt_of_le_of_ne hbc e'))⟩
  toMulPosMono := ⟨by
    intro c ha a b hbc
    by_cases e:c=0
    · cases e; rw [mul_zero,mul_zero]
    · by_cases e':a=b
      · cases e';exact le_refl _
      · exact le_of_lt (r.toMulPosStrictMono.mul_lt_mul_of_pos_right (lt_of_le_of_ne ha (Ne.symm e)) (lt_of_le_of_ne hbc e'))⟩
local instance (priority:=4000) cleanRightStrict : AddRightStrictMono R := ⟨by
  intro c a b h
  have d: a≤b ∧ ¬b≤a := (o.toPartialOrder.toPreorder.lt_iff_le_not_ge a b).mp h
  apply (o.toPartialOrder.toPreorder.lt_iff_le_not_ge (a+c) (b+c)).mpr
  exact ⟨r.toIsOrderedCancelAddMonoid.toIsOrderedAddMonoid.add_le_add_left a b d.1 c,
    fun e=>d.2 (r.toIsOrderedCancelAddMonoid.le_of_add_le_add_right c b a e)⟩⟩
local instance (priority:=4000) cleanRightReflect : AddRightReflectLT R := ⟨by
  intro c a b h
  have d:(a+c)≤(b+c) ∧ ¬(b+c)≤(a+c) := (o.toPartialOrder.toPreorder.lt_iff_le_not_ge (a+c) (b+c)).mp h
  apply (o.toPartialOrder.toPreorder.lt_iff_le_not_ge a b).mpr
  exact ⟨r.toIsOrderedCancelAddMonoid.le_of_add_le_add_right c a b d.1,
    fun e=>d.2 (r.toIsOrderedCancelAddMonoid.toIsOrderedAddMonoid.add_le_add_left b a e c)⟩⟩
private theorem oneNZ : (1:R)≠0 := by
  intro e
  obtain ⟨a,b,h⟩:=r.toNontrivial.exists_pair_ne
  have zeroAll (x:R):x=0:=by
    calc x=x*1:=(mul_one x).symm
      _=x*0:=congrArg (fun z:R=>x*z) e
      _=0:=mul_zero x
  exact h ((zeroAll a).trans (zeroAll b).symm)
private theorem mulNZ {a b:R} (ha:a≠0) (hb:b≠0):a*b≠0 := by
  cases lt_or_ge 0 a with
  | inl ap =>
    cases lt_or_ge 0 b with
    | inl bp=>exact ne_of_gt (mul_pos ap bp)
    | inr bnp=>exact ne_of_lt (mul_neg_of_pos_of_neg ap (lt_of_le_of_ne bnp hb))
  | inr anp=>
    have an:=lt_of_le_of_ne anp ha
    cases lt_or_ge 0 b with
    | inl bp=>exact ne_of_lt (mul_neg_of_neg_of_pos an bp)
    | inr bnp=>exact ne_of_gt (mul_pos_of_neg_of_neg an (lt_of_le_of_ne bnp hb))
private theorem powNZ (a:R) (ha:a≠0) (n:Nat):a^n≠0 := by
  refine propagate (fun n=>a^n≠0) ?_ ?_ n
  · rw [pow_zero]
    exact oneNZ
  · intro k ih;rw [pow_succ];exact mulNZ ih ha
theorem evenPos (hn:Even n) (ha:a≠0) : 0<a^n :=
  lt_of_le_of_ne (evenNonneg hn a) (Ne.symm (powNZ a ha n))
private theorem zeroPowSucc (n:Nat) : (0:R)^(n+1)=0 := by rw [pow_succ,mul_zero]
theorem evenPosIff (hn:Even n) (h0:n≠0) : 0<a^n ↔ a≠0 := by
  constructor
  · intro hp e
    cases e
    cases n with
    | zero=>exact h0 rfl
    | succ n=>rw [zeroPowSucc] at hp;exact (lt_irrefl 0) hp
  · exact evenPos hn
private theorem evenDouble (k:Nat) : Even (2*k) :=
  ⟨k,Nat.two_mul k⟩
private theorem oddNonzero (h:∃ k:Nat,n=2*k+1) : n≠0 := by
  intro e;obtain ⟨k,hk⟩:=h;rw [e] at hk;cases hk
theorem oddNeg (hn:∃ k:Nat,n=2*k+1) : a^n<0 ↔ a<0 := by
  constructor
  · intro hp
    exact lt_of_not_ge fun h=>(not_lt_of_ge (pow_nonneg h n)) hp
  · intro ha
    obtain ⟨k,rfl⟩:=hn
    rw [pow_succ]
    exact mul_neg_of_pos_of_neg (evenPos (evenDouble k) (ne_of_lt ha)) ha
theorem oddNonneg (hn:∃ k:Nat,n=2*k+1) : 0≤a^n ↔ 0≤a := by
  constructor
  · intro h
    exact le_of_not_gt fun hlt=>not_lt_of_ge h ((oddNeg hn).mpr hlt)
  · intro h;exact pow_nonneg h n
theorem oddNonpos (hn:∃ k:Nat,n=2*k+1) : a^n≤0 ↔ a≤0 := by
  constructor
  · intro h;exact le_of_not_gt fun hpos=>not_lt_of_ge h (pow_pos hpos n)
  · intro h
    cases lt_or_ge a 0 with
    | inl ha=>exact le_of_lt ((oddNeg hn).mpr ha)
    | inr ha=>
      have e:=le_antisymm h ha
      cases e
      cases n with
      | zero=>exact False.elim (oddNonzero hn rfl)
      | succ n=>rw [zeroPowSucc]
theorem oddPos (hn:∃ k:Nat,n=2*k+1) : 0<a^n ↔ 0<a := by
  constructor
  · intro h;exact lt_of_not_ge fun ha => not_lt_of_ge ((oddNonpos hn).mpr ha) h
  · intro h;exact pow_pos h n
theorem oddNegOfNeg (hn:∃ k:Nat,n=2*k+1) (h:a<0) : a^n<0 := (oddNeg hn).mpr h
theorem oddNonposOfNonpos (hn:∃ k:Nat,n=2*k+1) (h:a≤0) : a^n≤0 := (oddNonpos hn).mpr h
theorem twoPos {a:R} (ha:a≠0) : 0<a^2 := evenPos ⟨1,rfl⟩ ha
private theorem powComm (a:R) (n:Nat) : a*a^n=a^n*a := by
  refine propagate (fun n=>a*a^n=a^n*a) ?_ ?_ n
  · rw [pow_zero,mul_one,one_mul]
  · intro k h;rw [pow_succ,←mul_assoc,h,mul_assoc]
private theorem powMul (a:R) (m n:Nat) : a^(m*n)=(a^m)^n := by
  refine propagate (fun n=>a^(m*n)=(a^m)^n) ?_ ?_ n
  · rw [Nat.mul_zero,pow_zero,pow_zero]
  · intro k ih;rw [Nat.mul_succ,powAdd,ih,pow_succ]
private theorem posPowStrict {a b:R} (ha:0≤a) (h:a<b) (n:Nat) : a^(n+1)<b^(n+1) := by
  refine propagate (fun n=>a^(n+1)<b^(n+1)) ?_ ?_ n
  · rw [pow_one,pow_one];exact h
  · intro k ih
    have hb:0<b := lt_of_le_of_lt ha h
    rw [pow_succ a (k+1),pow_succ b (k+1)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_of_lt ih) ha) (mul_lt_mul_of_pos_left h (pow_pos hb _))
private theorem complementSquare {a b:R} (h:0=a+b) : a*a=b*b := by
  calc a*a=a*a+(a+b)*b:=by rw [←h,zero_mul,add_zero]
    _=b*b+a*(a+b):=by rw [add_mul,mul_add,add_comm (b*b),add_assoc]
    _=b*b:=by rw [←h,mul_zero,add_zero]
private theorem oddCancel {a b:R} (hn:∃ k:Nat,n=2*k+1) (h:0=a+b) : a^n+b^n=0 := by
  obtain ⟨k,rfl⟩:=hn
  have es:a^2=b^2 := by rw [pow_succ,pow_one,pow_succ,pow_one,complementSquare h]
  have e:a^(2*k)=b^(2*k) := by rw [powMul,powMul,es]
  rw [pow_succ,pow_succ,←e,←mul_add,←h,mul_zero]
theorem oddStrict (hn:∃ k:Nat,n=2*k+1) : StrictMono (fun a:R=>a^n) := by
  intro a b hab
  have nz:=oddNonzero hn
  obtain ⟨k,ek⟩:=Nat.exists_eq_succ_of_ne_zero nz
  cases le_or_gt 0 a with
  | inl ha =>
    rw [ek]
    exact posPowStrict ha hab k
  | inr ha =>
    cases lt_or_ge 0 b with
    | inl hb=>exact lt_of_le_of_lt (oddNonposOfNonpos hn (le_of_lt ha)) (pow_pos hb n)
    | inr hb=>
      obtain ⟨c,hac⟩:=exists_add_of_le ha.le
      obtain ⟨d,hbd⟩:=exists_add_of_le hb
      have hd:0≤d := le_of_not_gt fun hlt=>ne_of_gt (add_neg_of_nonpos_of_neg hb hlt) hbd
      have hdc:d<c := by
        have h1:a+c<b+c:=cleanRightStrict.elim c hab
        rw [←hac,hbd] at h1
        have h2:d+b<c+b:=by rw [add_comm d b,add_comm c b];exact h1
        exact cleanRightReflect.elim b h2
      have hpow:d^n<c^n:=by rw [ek];exact posPowStrict hd hdc k
      have hsum:a^n+(c^n+d^n)<b^n+(c^n+d^n) := by
        rw [←add_assoc,oddCancel hn hac,zero_add,add_comm (c^n) (d^n),←add_assoc,oddCancel hn hbd,zero_add]
        exact hpow
      exact cleanRightReflect.elim (c^n+d^n) hsum
theorem oddInjective {n:Nat} (hn:∃ k:Nat,n=2*k+1) : Function.Injective (fun a:R=>a^n) := by
  intro a b h
  apply le_antisymm
  · exact le_of_not_gt fun hlt=>not_lt_of_ge (le_of_eq h) (oddStrict (R:=R) hn hlt)
  · exact le_of_not_gt fun hlt=>not_lt_of_ge (le_of_eq h.symm) (oddStrict (R:=R) hn hlt)
theorem oddLtIff {n:Nat} (hn:∃ k:Nat,n=2*k+1) {a b:R} : a^n<b^n ↔ a<b := by
  constructor
  · intro h
    apply lt_of_not_ge
    intro e
    cases lt_or_ge b a with
    | inl e'=>exact not_lt_of_ge (le_of_lt (oddStrict (R:=R) hn e')) h
    | inr e'=>cases le_antisymm e e';exact (lt_irrefl _) h
  · intro h;exact oddStrict (R:=R) hn h
theorem oddLeIff {n:Nat} (hn:∃ k:Nat,n=2*k+1) {a b:R} : a^n≤b^n ↔ a≤b := by
  constructor
  · intro h;exact le_of_not_gt fun e=>not_lt_of_ge h (oddStrict (R:=R) hn e)
  · intro h;cases lt_or_ge a b with
    | inl e=>exact le_of_lt (oddStrict (R:=R) hn e)
    | inr e=>cases le_antisymm h e;exact le_refl _
theorem oddEqIff {n:Nat} (hn:∃ k:Nat,n=2*k+1) {a b:R} : a^n=b^n ↔ a=b :=
  ⟨fun h=>oddInjective (R:=R) hn h,congrArg (fun a:R=>a^n)⟩
end Strict
end Peanlib.CloudPowerSign
