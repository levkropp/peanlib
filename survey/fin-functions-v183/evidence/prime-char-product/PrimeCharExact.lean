import PrimeCharPA
import Mathlib.Algebra.CharP.Basic
namespace Peanlib.PrimeCharExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.PrimeCharPA
universe u v
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem castAddCF {R:Type u}[AddMonoidWithOne R](a b:Nat) : ((a+b:Nat):R)=(a:R)+(b:R) := by
  induction b with
  | zero=>exact (add_zero (a:R)).symm.trans (congrArg ((a:R)+·) Nat.cast_zero.symm)
  | succ b ih=>exact (AddMonoidWithOne.natCast_succ (a+b)).trans ((congrArg (·+1) ih).trans ((add_assoc _ _ _).trans (congrArg ((a:R)+·) (AddMonoidWithOne.natCast_succ b).symm)))
theorem castMulCF {R:Type u}[NonAssocSemiring R](a b:Nat) : ((a*b:Nat):R)=(a:R)*(b:R) := by
  induction b with
  | zero=>exact (Nat.cast_zero).trans ((mul_zero (a:R)).symm.trans (congrArg ((a:R)*·) Nat.cast_zero.symm))
  | succ b ih=>exact (congrArg (fun z:Nat=>(z:R)) (Nat.mul_succ a b)).trans ((castAddCF (a*b) a).trans ((congrArg (·+(a:R)) ih).trans ((congrArg ((a:R)*(b:R)+·) (mul_one (a:R)).symm).trans ((mul_add _ _ _).symm.trans (congrArg ((a:R)*·) (AddMonoidWithOne.natCast_succ b).symm)))))
theorem castSelfZero {R:Type u}[AddMonoidWithOne R](p:Nat)[CharP R p] : (p:R)=0 := (CharP.cast_eq_zero_iff R p p).mpr ⟨1,(Nat.mul_one p).symm⟩
theorem oneNeZeroCF {R:Type u}[NonAssocSemiring R][Nontrivial R] : (1:R)≠0 := by
  intro h
  obtain ⟨a,b,hab⟩:=Nontrivial.exists_pair_ne (α:=R)
  have hz (x:R):x=0:=(mul_one x).symm.trans ((congrArg (x*·) h).trans (mul_zero x))
  exact hab ((hz a).trans (hz b).symm)

theorem charNeOneCF {R:Type u}[NonAssocSemiring R][Nontrivial R](p:Nat)[CharP R p] : p≠1 := by
  intro h
  exact oneNeZeroCF (R:=R) ((Nat.cast_one (R:=R)).symm.trans ((congrArg (fun z:Nat=>(z:R)) h).symm.trans (castSelfZero p)))

theorem exact_char_is_prime_of_two_le (R:Type u)[NonAssocSemiring R][NoZeroDivisors R](p:Nat)[CharP R p](hp:2≤p) : factorPrime p := by
  have hp0:0<p:=Nat.lt_trans (Nat.zero_lt_succ 0) hp
  constructor
  · intro h;exact Nat.ne_of_gt hp ((factorUnitOne p).mp h)
  · intro a b e
    change p=a*b at e
    have hz:(a:R)*(b:R)=0:=(castMulCF a b).symm.trans ((congrArg (fun z:Nat=>(z:R)) e).symm.trans (castSelfZero p))
    cases eq_zero_or_eq_zero_of_mul_eq_zero hz with
    | inl ha=>
      have ea:p=a:=antiPA ((CharP.cast_eq_zero_iff R p a).mp ha) ⟨b,e⟩
      have hmul:p*b=p*1:=(congrArg (·*b) ea).trans ((e.symm).trans (Nat.mul_one p).symm)
      exact Or.inr ((factorUnitOne b).mpr (Nat.eq_of_mul_eq_mul_left hp0 hmul))
    | inr hb=>
      have eb:p=b:=antiPA ((CharP.cast_eq_zero_iff R p b).mp hb) ⟨a,e.trans (Nat.mul_comm a b)⟩
      have hmul:a*p=1*p:=(congrArg (a*·) eb).trans ((e.symm).trans (Nat.one_mul p).symm)
      exact Or.inl ((factorUnitOne a).mpr (Nat.eq_of_mul_eq_mul_right hp0 hmul))

theorem exact_char_is_prime_or_zero (R:Type u)[NonAssocSemiring R][NoZeroDivisors R][Nontrivial R](p:Nat)[CharP R p] : factorPrime p ∨ p=0 := by
  cases p with
  | zero=>exact Or.inr rfl
  | succ p=>
    cases p with
    | zero=>exact False.elim (charNeOneCF (R:=R) 1 rfl)
    | succ p=>exact Or.inl (exact_char_is_prime_of_two_le R p.succ.succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le p))))
theorem exact_char_prime_of_ne_zero {R:Type u}[NonAssocSemiring R][NoZeroDivisors R][Nontrivial R]{p:Nat}[CharP R p](hp:p≠0) : factorPrime p :=
  (exact_char_is_prime_or_zero R p).elim id (fun e=>False.elim (hp e))
theorem exact_char_is_prime_of_pos (R:Type u)[NonAssocSemiring R][NoZeroDivisors R][Nontrivial R](p:Nat)[h:@NeZero Nat ⟨0⟩ p][CharP R p] : Fact (factorPrime p) := ⟨exact_char_prime_of_ne_zero (R:=R) h.out⟩

theorem exact_cast_ne_zero_of_ne_of_prime (R:Type u)[NonAssocSemiring R][Nontrivial R]{p q:Nat}[CharP R p](hq:factorPrime q)(hneq:p≠q) : (q:R)≠0 :=
  fun h=>hneq (factorPA hq ((CharP.cast_eq_zero_iff R p q).mp h) (charNeOneCF (R:=R) p))

theorem castModCF {R:Type u}[NonAssocSemiring R](p n:Nat)(hp:0<p)(h:(p:R)=0) : (n:R)=((n%p:Nat):R) := by
  have e:=Peanlib.Compare.splitNat hp n
  have hm:((p*(n/p):Nat):R)=0:=(castMulCF p (n/p)).trans ((congrArg (·*((n/p:Nat):R)) h).trans (zero_mul _))
  exact (congrArg (fun z:Nat=>(z:R)) e.symm).trans ((castAddCF _ _).trans ((congrArg (·+((n%p:Nat):R)) hm).trans (zero_add _)))

theorem exact_charP_iff_prime_eq_zero {R:Type u}[NonAssocSemiring R][Nontrivial R]{p:Nat}(hp:factorPrime p) : CharP R p ↔ (p:R)=0 := by
  constructor
  · intro h;exact @castSelfZero R _ p h
  · intro hz
    constructor
    intro n
    constructor
    · intro hn
      apply Peanlib.Compare.Stable.take
      intro deny
      apply inversePA hp deny
      intro i h
      have hpp:0<p:=Nat.lt_trans (Nat.zero_lt_succ 0) (factorPrimeLower p hp)
      have hmod:(n*i)%p=1%p:=(nModEqIff _ _ _).mp h
      have hprod:((n*i:Nat):R)=0:=(castMulCF n i).trans ((congrArg (·*(i:R)) hn).trans (zero_mul _))
      have h1:(1:R)=0:=(Nat.cast_one (R:=R)).symm.trans ((castModCF p 1 hpp hz).trans ((congrArg (fun z:Nat=>(z:R)) hmod.symm).trans ((castModCF p (n*i) hpp hz).symm.trans hprod)))
      exact oneNeZeroCF h1
    · intro h
      obtain ⟨i,hi⟩:=h
      exact (congrArg (fun z:Nat=>(z:R)) hi).trans ((castMulCF p i).trans ((congrArg (·*(i:R)) hz).trans (zero_mul _)))
@[instance_reducible] def pairAMO (R:Type u)(S:Type v)[AddMonoidWithOne R][AddMonoidWithOne S] : AddMonoidWithOne (R×S) where
  add := fun a b=>(a.1+b.1,a.2+b.2)
  add_assoc := fun a b c=>Prod.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero := (0,0)
  zero_add := fun a=>Prod.ext (zero_add _) (zero_add _)
  add_zero := fun a=>Prod.ext (add_zero _) (add_zero _)
  nsmul := fun n a=>(n • a.1,n • a.2)
  nsmul_zero := fun a=>Prod.ext (AddMonoid.nsmul_zero _) (AddMonoid.nsmul_zero _)
  nsmul_succ := fun n a=>Prod.ext (AddMonoid.nsmul_succ _ _) (AddMonoid.nsmul_succ _ _)
  one := (1,1)
  natCast := fun n=>((n:R),(n:S))
  natCast_zero := Prod.ext Nat.cast_zero Nat.cast_zero
  natCast_succ := fun n=>Prod.ext (AddMonoidWithOne.natCast_succ n) (AddMonoidWithOne.natCast_succ n)

theorem dvdTransCF {a b c:Nat}(h:a∣b)(k:b∣c):a∣c := by
  obtain ⟨j,hj⟩:=h
  obtain ⟨i,hi⟩:=k
  exact ⟨j*i,hi.trans ((congrArg (·*i) hj).trans (Peanlib.Compare.mulAssoc a j i))⟩

theorem exact_lcm_charP (R:Type u)(S:Type v)[AddMonoidWithOne R][AddMonoidWithOne S](p q:Nat)[CharP R p][CharP S q] : @CharP (R×S) (pairAMO R S) (Nat.lcm p q) := by
  constructor
  intro n
  change ((n:R),(n:S))=(0,0) ↔ Nat.lcm p q∣n
  constructor
  · intro h
    have hr:(n:R)=0:=congrArg Prod.fst h
    have hs:(n:S)=0:=congrArg Prod.snd h
    exact lcmLeastPA ((CharP.cast_eq_zero_iff R p n).mp hr) ((CharP.cast_eq_zero_iff S q n).mp hs)
  · intro h
    have hp:p∣n:=dvdTransCF (lcmLeftPA p q) h
    have hq:q∣n:=dvdTransCF (lcmRightPA p q) h
    exact Prod.ext ((CharP.cast_eq_zero_iff R p n).mpr hp) ((CharP.cast_eq_zero_iff S q n).mpr hq)

theorem exact_prod_charP (R:Type u)(S:Type v)[AddMonoidWithOne R][AddMonoidWithOne S](p:Nat)[CharP R p][CharP S p] : @CharP (R×S) (pairAMO R S) p := by
  have h:p∣p:=⟨1,(Nat.mul_one p).symm⟩
  have e:Nat.lcm p p=p:=antiPA (lcmLeastPA h h) (lcmLeftPA p p)
  exact e ▸ exact_lcm_charP R S p p
end Peanlib.PrimeCharExact
#print axioms Peanlib.PrimeCharExact.exact_char_is_prime_of_two_le
#print axioms Peanlib.PrimeCharExact.exact_char_is_prime_or_zero
#print axioms Peanlib.PrimeCharExact.exact_char_prime_of_ne_zero
#print axioms Peanlib.PrimeCharExact.exact_char_is_prime_of_pos
#print axioms Peanlib.PrimeCharExact.exact_cast_ne_zero_of_ne_of_prime
#print axioms Peanlib.PrimeCharExact.exact_charP_iff_prime_eq_zero



#print axioms Peanlib.PrimeCharExact.exact_lcm_charP


#print axioms Peanlib.PrimeCharExact.pairAMO
#print axioms Peanlib.PrimeCharExact.exact_prod_charP


