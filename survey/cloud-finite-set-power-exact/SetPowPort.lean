import CastMapPrimePort
import Mathlib.Algebra.Group.Pointwise.Set.Basic
namespace Peanlib.CloudSetPower
open Peanlib.CloudNatCastMapPrime
open scoped Pointwise
universe u
set_option linter.translateGenerateName false
section Mul
variable {M:Type u} [Monoid M] {s t:Set M} {a:M} {m n:Nat}
@[to_additive ssmulCF]
def spowCF (s:Set M) (n:Nat) : Set M := @npowRec (Set M) Set.one Set.mul n s
@[to_additive smulSetCF]
def mulSetCF (s t:Set M) : Set M := @Mul.mul (Set M) Set.mul s t
@[to_additive subsetSmulLeftCore]
theorem subsetPowLeft (h:s⊆t) : spowCF s n⊆spowCF t n := by
  refine propagate (fun k=>spowCF s k⊆spowCF t k) ?_ ?_ n
  · exact fun _ hx=>hx
  · intro k ih x hx
    change ∃ a∈spowCF s k,∃ b∈s,a*b=x at hx
    obtain ⟨a,ha,b,hb,e⟩:=hx
    exact ⟨a,ih ha,b,h hb,e⟩
@[to_additive subsetSmulStepCore]
theorem subsetPowStep (h:1∈s) (n:Nat) : spowCF s n⊆spowCF s (n+1) := by
  intro x hx;exact ⟨x,hx,1,h,mul_one x⟩
@[to_additive subsetSmulRightCore]
theorem subsetPowRight (h:1∈s) (hmn:m≤n) : spowCF s m⊆spowCF s n := by
  refine propagate (fun k=>∀ m:Nat,m≤k→spowCF s m⊆spowCF s k) ?_ ?_ n m hmn
  · intro m hm;have e:=Nat.eq_zero_of_le_zero hm;subst m;exact fun _ hx=>hx
  · intro k ih m hm
    cases Nat.eq_or_lt_of_le hm with
    | inl e=>subst m;exact fun _ hx=>hx
    | inr e=>exact fun _ hx=>subsetPowStep h k (ih m (Nat.le_of_lt_succ e) hx)
@[to_additive monotoneSmulCore]
theorem monotonePow (h:1∈s) : ∀ ⦃m n:Nat⦄,m≤n→spowCF s m⊆spowCF s n := fun _ _ hmn=>subsetPowRight h hmn
@[to_additive subsetSmulBothCore]
theorem subsetPowBoth (h:s⊆t) (ht:1∈t) (hmn:m≤n) : spowCF s m⊆spowCF t n :=
  fun _ hx=>subsetPowRight ht hmn (subsetPowLeft h hx)
@[to_additive subsetSmulNonzeroCore]
theorem subsetPowNonzero (h:1∈s) (hn:n≠0) : s⊆spowCF s n := by
  intro x hx
  have hp:x∈spowCF s 1 := ⟨1,rfl,x,hx,one_mul x⟩
  exact subsetPowRight h (Nat.pos_of_ne_zero hn) hp
@[to_additive subsetSmulSquareCore]
theorem subsetPowSquare (hst:spowCF s 2⊆mulSetCF t s) (hn:n≠0) : spowCF s n⊆mulSetCF (spowCF t (n-1)) s := by
  cases n with
  | zero=>exact False.elim (hn rfl)
  | succ n=>
    change spowCF s (n+1)⊆mulSetCF (spowCF t n) s
    refine propagate (fun k=>spowCF s (k+1)⊆mulSetCF (spowCF t k) s) ?_ ?_ n
    · intro x hx;exact hx
    · intro k ih x hx
      change ∃ y∈spowCF s (k+1),∃ z∈s,y*z=x at hx
      obtain ⟨y,hy,z,hz,e⟩:=hx
      obtain ⟨u,hu,v,hv,eq⟩:=ih hy
      have h1:v∈spowCF s 1:=⟨1,rfl,v,hv,one_mul v⟩
      have h2:v*z∈spowCF s 2:=⟨v,h1,z,hz,rfl⟩
      obtain ⟨p,hp,q,hq,e'⟩:=hst h2
      have hp':u*p∈spowCF t (k+1):=⟨u,hu,p,hp,rfl⟩
      refine ⟨u*p,hp',q,hq,?_⟩
      calc (u*p)*q=u*(p*q) := mul_assoc _ _ _
        _=u*(v*z):=congrArg (fun x:M=>u*x) e'
        _=(u*v)*z:=(mul_assoc _ _ _).symm
        _=y*z:=congrArg (fun x:M=>x*z) eq
        _=x:=e
@[to_additive nonemptySmulCore]
theorem nonemptyPow (hs:s.Nonempty) : ∀ {n:Nat},(spowCF s n).Nonempty := by
  intro n
  refine propagate (fun k=>(spowCF s k).Nonempty) ?_ ?_ n
  · exact ⟨1,rfl⟩
  · intro k ⟨x,hx⟩
    obtain ⟨y,hy⟩:=hs
    exact ⟨x*y,x,hx,y,hy,rfl⟩
@[to_additive smulMemSmulCore]
theorem powMemPow (h:a∈s) : a^n∈spowCF s n := by
  refine propagate (fun k=>a^k∈spowCF s k) ?_ ?_ n
  · rw [pow_zero];rfl
  · intro k ih;exact ⟨a^k,ih,a,h,(pow_succ a k).symm⟩
@[to_additive zeroMemSmulCore]
theorem oneMemPow (h:1∈s) : 1∈spowCF s n := by
  refine propagate (fun k=>(1:M)∈spowCF s k) ?_ ?_ n
  · rfl
  · intro k ih;exact ⟨1,ih,1,h,one_mul 1⟩
@[to_additive interSmulSubsetCore]
theorem interPowSubset : spowCF (s∩t) n⊆spowCF s n∩spowCF t n :=
  fun _ h=>⟨subsetPowLeft (fun _ h=>h.1) h,subsetPowLeft (fun _ h=>h.2) h⟩
end Mul
section Add
variable {M:Type u} [AddMonoid M] {s t:Set M} {a:M} {m n:Nat}
theorem subsetSmulLeft (h:s⊆t) : ssmulCF s n⊆ssmulCF t n := subsetSmulLeftCore h
theorem subsetSmulRight (h:0∈s) (hmn:m≤n) : ssmulCF s m⊆ssmulCF s n := subsetSmulRightCore h hmn
theorem monotoneSmul (h:0∈s) : ∀ ⦃m n:Nat⦄,m≤n→ssmulCF s m⊆ssmulCF s n := monotoneSmulCore h
theorem subsetSmulBoth (h:s⊆t) (ht:0∈t) (hmn:m≤n) : ssmulCF s m⊆ssmulCF t n := subsetSmulBothCore h ht hmn
theorem subsetSmulNonzero (h:0∈s) (hn:n≠0) : s⊆ssmulCF s n := subsetSmulNonzeroCore h hn
theorem subsetSmulSquare (hst:ssmulCF s 2⊆smulSetCF t s) (hn:n≠0) : ssmulCF s n⊆smulSetCF (ssmulCF t (n-1)) s := subsetSmulSquareCore hst hn
theorem nonemptySmul (hs:s.Nonempty) : ∀ {n:Nat},(ssmulCF s n).Nonempty := nonemptySmulCore hs
theorem smulMemSmul (h:a∈s) : n•a∈ssmulCF s n := smulMemSmulCore h
theorem zeroMemSmul (h:0∈s) : 0∈ssmulCF s n := zeroMemSmulCore h
theorem interSmulSubset : ssmulCF (s∩t) n⊆ssmulCF s n∩ssmulCF t n := interSmulSubsetCore
end Add
end Peanlib.CloudSetPower
