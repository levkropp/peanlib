import MonotoneGap
import Mathlib.Algebra.Order.GroupWithZero.Basic
namespace Peanlib.CloudPositiveZpow
open Peanlib.MonotoneGap
universe u
set_option linter.unusedSectionVars false
private theorem propagate (P:Nat→Prop) (h0:P 0) (hs:∀ n,P n→P (n+1)) (n:Nat):P n :=
  natRelLE (fun p q:Prop=>p→q) (fun _ h=>h) (fun h g p=>g (h p)) (f:=P) (a:=0) (fun k _=>hs k) (Nat.le_refl 0) (Nat.zero_le n) h0
private theorem pairLE (x y:Int) : Int.le x y ↔ (Peanlib.IntOrderElim.reprPair x).1+(Peanlib.IntOrderElim.reprPair y).2≤(Peanlib.IntOrderElim.reprPair x).2+(Peanlib.IntOrderElim.reprPair y).1 := by
  open Peanlib.IntOrderElim in
  have e:=Peanlib.CheckedQuad.Difference.le (reprPair x).1 (reprPair x).2 (reprPair y).1 (reprPair y).2
  rw [reprEq,reprEq] at e
  exact e
private theorem intLTorGE (x y:Int) : Int.lt x y ∨ Int.le y x := by
  let p:=Peanlib.IntOrderElim.reprPair x
  let q:=Peanlib.IntOrderElim.reprPair y
  cases Nat.lt_or_ge (p.1+q.2) (p.2+q.1) with
  | inl h=>
    apply Or.inl
    apply (Peanlib.IntArchimedean.preorderCF.lt_iff_le_not_ge x y).mpr
    refine ⟨(pairLE x y).mpr (Nat.le_of_lt h),?_⟩
    intro h'
    have t: q.1+p.2≤q.2+p.1 := (pairLE y x).mp h'
    rw [Nat.add_comm q.1 p.2,Nat.add_comm q.2 p.1] at t
    exact Nat.not_le_of_gt h t
  | inr h=>
    apply Or.inr
    apply (pairLE y x).mpr
    change q.1+p.2≤q.2+p.1
    rw [Nat.add_comm q.1 p.2,Nat.add_comm q.2 p.1];exact h
private theorem intEqOrLT {x y:Int} (h:Int.le x y) : x=y ∨ Int.lt x y := by
  let p:=Peanlib.IntOrderElim.reprPair x
  let q:=Peanlib.IntOrderElim.reprPair y
  have hu:p.1+q.2≤p.2+q.1:=(pairLE x y).mp h
  cases Nat.eq_or_lt_of_le hu with
  | inl e=>
    apply Or.inl
    have e': Peanlib.CheckedQuad.Difference.value p.1 p.2=Peanlib.CheckedQuad.Difference.value q.1 q.2 := (Peanlib.CheckedQuad.Difference.eq _ _ _ _).mpr e
    exact (Peanlib.IntOrderElim.reprEq x).symm.trans (e'.trans (Peanlib.IntOrderElim.reprEq y))
  | inr hlt=>
    apply Or.inr
    apply (Peanlib.IntArchimedean.preorderCF.lt_iff_le_not_ge x y).mpr
    refine ⟨h,?_⟩
    intro h'
    have t:q.1+p.2≤q.2+p.1 :=(pairLE y x).mp h'
    rw [Nat.add_comm q.1 p.2,Nat.add_comm q.2 p.1] at t
    exact Nat.not_le_of_gt hlt t
variable {M:Type u} [g:GroupWithZero M] [PartialOrder M] [PosMulReflectLT M]
local instance (priority:=4000) cleanMonoid : Monoid M := g.toMonoidWithZero.toMonoid
local instance (priority:=4000) cleanOne : One M := g.toMonoidWithZero.toMonoid.toMulOneClass.toMulOne.toOne
local instance (priority:=4000) cleanZero : Zero M := g.toMonoidWithZero.toMulZeroOneClass.toMulZeroClass.toZero
local instance (priority:=4000) cleanInv : Inv M := g.toDivInvMonoid.toInv
local instance (priority:=4000) cleanZPow : ZPow M := g.toDivInvMonoid.toZPow
private theorem oneNeZero : (1:M)≠0 := by
  intro e
  obtain ⟨x,y,hxy⟩:=g.toNontrivial.exists_pair_ne
  have e0 (z:M):z=0:=by
    calc z=z*1:=(mul_one z).symm
      _=z*0:=congrArg (fun u:M=>z*u) e
      _=0:=mul_zero z
  exact hxy ((e0 x).trans (e0 y).symm)
private theorem invNonzero {a:M} (ha:a≠0) : a⁻¹≠0 := by
  intro e
  apply oneNeZero (M:=M)
  exact (g.mul_inv_cancel a ha).symm.trans ((congrArg (fun z:M=>a*z) e).trans (mul_zero a))
private theorem invCancel {a:M} (ha:a≠0) : a⁻¹*a=1 := by
  have hi:=g.mul_inv_cancel a⁻¹ (invNonzero ha)
  have eq:a=(a⁻¹)⁻¹ := by
    calc a=a*1:=(mul_one a).symm
      _=a*(a⁻¹*(a⁻¹)⁻¹):=congrArg (fun z:M=>a*z) hi.symm
      _=(a*a⁻¹)*(a⁻¹)⁻¹:=(mul_assoc _ _ _).symm
      _=(a⁻¹)⁻¹:=by rw [g.mul_inv_cancel a ha,one_mul]
  exact (congrArg (fun z:M=>a⁻¹*z) eq).trans hi
private theorem rightInverseUnique {a z:M} (ha:a≠0) (hz:a*z=1) : z=a⁻¹ := by
  have q:=congrArg (fun y:M=>a⁻¹*y) hz
  rw [←mul_assoc,invCancel ha,one_mul,mul_one] at q
  exact q
private theorem mulNonzero {a b:M} (ha:a≠0) (hb:b≠0) : a*b≠0 := by
  intro e;apply hb
  have q:=congrArg (fun y:M=>a⁻¹*y) e
  rw [←mul_assoc,invCancel ha,one_mul,mul_zero] at q
  exact q
private theorem invMulReverse {a b:M} (ha:a≠0) (hb:b≠0) : (a*b)⁻¹=b⁻¹*a⁻¹ := by
  apply Eq.symm
  apply rightInverseUnique (mulNonzero ha hb)
  rw [mul_assoc a b (b⁻¹*a⁻¹),←mul_assoc b b⁻¹ a⁻¹,g.mul_inv_cancel b hb,one_mul,g.mul_inv_cancel a ha]
private theorem invPositive {a:M} (ha:0<a) : 0<a⁻¹ := by
  have h1:a*0<a*(a*a⁻¹) := by rw [mul_zero,g.mul_inv_cancel a (ne_of_gt ha),mul_one];exact ha
  have h2:0<a*a⁻¹ := lt_of_mul_lt_mul_left h1 (le_of_lt ha)
  exact lt_of_mul_lt_mul_left (a:=a) (by rw [mul_zero];exact h2) (le_of_lt ha)
private theorem prodStrict {a b c:M} (ha:0<a) (h:b<c) : a*b<a*c := by
  apply lt_of_mul_lt_mul_left (a:=a⁻¹) _ (le_of_lt (invPositive ha))
  rw [←mul_assoc,←mul_assoc,invCancel (ne_of_gt ha),one_mul,one_mul]
  exact h
private theorem powNZ {a:M} (ha:a≠0) (n:Nat) : a^n≠0 := by
  refine propagate (fun k=>a^k≠0) ?_ ?_ n
  · intro e
    have h:(1:M)=0:=(pow_zero a).symm.trans e
    obtain ⟨x,y,hxy⟩:=g.toNontrivial.exists_pair_ne
    have e0 (z:M):z=0:=by calc z=z*1:=(mul_one z).symm
      _=z*0:=congrArg (fun u:M=>z*u) h
      _=0:=mul_zero z
    exact hxy ((e0 x).trans (e0 y).symm)
  · intro k ih;rw [pow_succ];exact mulNonzero ih ha
private theorem powComm (a:M) (n:Nat) : a*a^n=a^n*a := by
  refine propagate (fun k=>a*a^k=a^k*a) ?_ ?_ n
  · rw [pow_zero,mul_one,one_mul]
  · intro k h;rw [pow_succ,←mul_assoc,h,mul_assoc]
private theorem natZpow (a:M) (n:Nat) : a^(Int.ofNat n)=a^n := by
  refine propagate (fun k=>a^(Int.ofNat k)=a^k) ?_ ?_ n
  · exact (DivInvMonoid.zpow_zero' a).trans (pow_zero a).symm
  · intro k h;exact (DivInvMonoid.zpow_succ' k a).trans ((congrArg (fun z:M=>z*a) h).trans (pow_succ a k).symm)
private theorem negZpow (a:M) (n:Nat) : a^(Int.negSucc n)=(a^(n+1))⁻¹ := by
  exact (DivInvMonoid.zpow_neg' n a).trans (congrArg Inv.inv (natZpow a (n+1)))
private theorem zstep {a:M} (ha:a≠0) (n:Int) : a^(n+1)=a^n*a := by
  cases n with
  | ofNat k=>
    change a^(Int.ofNat (k+1))=a^(Int.ofNat k)*a
    rw [natZpow,natZpow,pow_succ]
  | negSucc k=>
    cases k with
    | zero=>
      change a^(Int.ofNat 0)=a^(Int.negSucc 0)*a
      rw [natZpow,pow_zero,negZpow,pow_one,invCancel ha]
    | succ k=>
      change a^(Int.negSucc k)=a^(Int.negSucc (k+1))*a
      rw [negZpow,negZpow]
      have e:a^(k+1+1)=a*a^(k+1):=(pow_succ a (k+1)).trans (powComm a (k+1)).symm
      rw [e,invMulReverse ha (powNZ ha (k+1)),mul_assoc,invCancel ha,mul_one]
section Pos
variable {a:M} [ZeroLEOneClass M] {m n:Int}
private theorem onePos : (0:M)<1 := by
  have nn:(0:M)≠1 := by
    intro e
    obtain ⟨x,y,hxy⟩:=g.toNontrivial.exists_pair_ne
    have e0 (z:M):z=0:=by
      calc z=z*1:=(mul_one z).symm
        _=z*0:=congrArg (fun u:M=>z*u) e.symm
        _=0:=mul_zero z
    exact hxy ((e0 x).trans (e0 y).symm)
  exact lt_of_le_of_ne ZeroLEOneClass.zero_le_one nn
private theorem powPos {a:M} (ha:0<a) (n:Nat) : 0<a^n := by
  refine propagate (fun k=>0<a^k) ?_ ?_ n
  · rw [pow_zero];exact onePos
  · intro k ih;rw [pow_succ]
    have q:=prodStrict ih ha
    rw [mul_zero] at q;exact q
theorem zpowPos (ha:0<a) : ∀ n:Int,0<a^n := by
  intro n;cases n with
  | ofNat k=>rw [natZpow];exact powPos ha k
  | negSucc k=>rw [negZpow];exact invPositive (powPos ha (k+1))
theorem strictMonoZ (ha:1<a) : @StrictMono Int M Peanlib.IntArchimedean.preorderCF _ (fun n:Int=>a^n) := by
  apply Peanlib.MonotoneGap.strictMono_int_of_lt_succ
  intro n
  have pos:=lt_trans (onePos (M:=M)) ha
  rw [zstep (ne_of_gt pos)]
  have h:=prodStrict (zpowPos pos n) ha
  rw [mul_one] at h
  exact h
theorem strictAntiZ (ha₀:0<a) (ha₁:a<1) : @StrictAnti Int M Peanlib.IntArchimedean.preorderCF _ (fun n:Int=>a^n) := by
  apply Peanlib.MonotoneGap.strictAnti_int_of_succ_lt
  intro n
  rw [zstep (ne_of_gt ha₀)]
  have h:=prodStrict (zpowPos ha₀ n) ha₁
  rw [mul_one] at h
  exact h
theorem zpowLt (ha:1<a) (hmn:m<n) : a^m<a^n := strictMonoZ ha hmn
theorem zpowLtAnti (ha₀:0<a) (ha₁:a<1) (hmn:m<n) : a^n<a^m := strictAntiZ ha₀ ha₁ hmn
theorem oneLtZpow (ha:1<a) (hn:0<n) : 1<a^n := by
  have q:=strictMonoZ ha hn
  change a^(0:Int)<a^n at q
  rw [DivInvMonoid.zpow_zero'] at q;exact q
theorem zpowLtOne (ha₀:0<a) (ha₁:a<1) (hn:0<n) : a^n<1 := by
  have q:=strictAntiZ ha₀ ha₁ hn
  change a^n<a^(0:Int) at q
  rw [DivInvMonoid.zpow_zero'] at q;exact q
theorem zpowLtOneNeg (ha:1<a) (hn:n<0) : a^n<1 := by
  have q:=strictMonoZ ha hn
  change a^n<a^(0:Int) at q
  rw [DivInvMonoid.zpow_zero'] at q;exact q
theorem oneLtZpowNeg (ha₀:0<a) (ha₁:a<1) (hn:n<0) : 1<a^n := by
  have q:=strictAntiZ ha₀ ha₁ hn
  change a^(0:Int)<a^n at q
  rw [DivInvMonoid.zpow_zero'] at q;exact q
theorem zpowLeIff (ha:1<a) : a^m≤a^n ↔ m≤n := by
  constructor
  · intro h
    rcases intLTorGE n m with h'|h'
    · exact False.elim (not_lt_of_ge h (strictMonoZ ha h'))
    · exact h'
  · intro h
    rcases intEqOrLT h with e|e
    · rw [e]
    · exact le_of_lt (strictMonoZ ha e)
theorem zpowLtIff (ha:1<a) : a^m<a^n ↔ m<n := by
  constructor
  · intro h
    rcases intLTorGE m n with e|e
    · exact e
    · exact False.elim (not_lt_of_ge ((zpowLeIff ha).mpr e) h)
  · intro h;exact strictMonoZ ha h
theorem zpowLeIffAnti (ha₀:0<a) (ha₁:a<1) : a^m≤a^n ↔ n≤m := by
  constructor
  · intro h
    rcases intLTorGE m n with e|e
    · exact False.elim (not_lt_of_ge h (strictAntiZ ha₀ ha₁ e))
    · exact e
  · intro h
    rcases intEqOrLT h with e|e
    · rw [e]
    · exact le_of_lt (strictAntiZ ha₀ ha₁ e)
theorem zpowLtIffAnti (ha₀:0<a) (ha₁:a<1) : a^m<a^n ↔ n<m := by
  constructor
  · intro h
    rcases intLTorGE n m with e|e
    · exact e
    · exact False.elim (not_lt_of_ge ((zpowLeIffAnti ha₀ ha₁).mpr e) h)
  · intro h;exact strictAntiZ ha₀ ha₁ h
theorem oneLeIff (ha:1<a) : 1≤a^n ↔ 0≤n := by
  have h:=zpowLeIff (m:=0) (n:=n) ha
  rw [DivInvMonoid.zpow_zero'] at h;exact h
theorem oneLtIff (ha:1<a) : 1<a^n ↔ 0<n := by
  have h:=zpowLtIff (m:=0) (n:=n) ha
  rw [DivInvMonoid.zpow_zero'] at h;exact h
theorem oneLeIffAnti (ha₀:0<a) (ha₁:a<1) : 1≤a^n ↔ n≤0 := by
  have h:=zpowLeIffAnti (m:=0) (n:=n) ha₀ ha₁
  rw [DivInvMonoid.zpow_zero'] at h;exact h
theorem oneLtIffAnti (ha₀:0<a) (ha₁:a<1) : 1<a^n ↔ n<0 := by
  have h:=zpowLtIffAnti (m:=0) (n:=n) ha₀ ha₁
  rw [DivInvMonoid.zpow_zero'] at h;exact h
theorem leOneIff (ha:1<a) : a^n≤1 ↔ n≤0 := by
  have h:=zpowLeIff (m:=n) (n:=0) ha
  rw [DivInvMonoid.zpow_zero'] at h;exact h
theorem ltOneIff (ha:1<a) : a^n<1 ↔ n<0 := by
  have h:=zpowLtIff (m:=n) (n:=0) ha
  rw [DivInvMonoid.zpow_zero'] at h;exact h
theorem leOneIffAnti (ha₀:0<a) (ha₁:a<1) : a^n≤1 ↔ 0≤n := by
  have h:=zpowLeIffAnti (m:=n) (n:=0) ha₀ ha₁
  rw [DivInvMonoid.zpow_zero'] at h;exact h
theorem ltOneIffAnti (ha₀:0<a) (ha₁:a<1) : a^n<1 ↔ 0<n := by
  have h:=zpowLtIffAnti (m:=n) (n:=0) ha₀ ha₁
  rw [DivInvMonoid.zpow_zero'] at h;exact h
end Pos
end Peanlib.CloudPositiveZpow
