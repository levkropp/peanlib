import CastMapPrimePort
import GraphHost
import Mathlib.Data.Nat.Factorial.NatCast
namespace Peanlib.CloudFactNilpotent
open Peanlib.CloudNatCastMapPrime
universe u
variable {A:Type u}
private theorem castAddCF [AddMonoidWithOne A] (m n:Nat) : ((m+n:Nat):A)=(m:A)+n := by
  refine propagate (fun k=>((m+k:Nat):A)=(m:A)+k) ?_ ?_ n
  · rw [Nat.add_zero,Nat.cast_zero,add_zero]
  · intro k ih;rw [Nat.add_succ,Nat.cast_succ,ih,Nat.cast_succ,add_assoc]
private theorem castMulCF [NonAssocSemiring A] (m n:Nat) : ((m*n:Nat):A)=(m:A)*n := by
  refine propagate (fun k=>((m*k:Nat):A)=(m:A)*k) ?_ ?_ n
  · rw [Nat.mul_zero,Nat.cast_zero,mul_zero]
  · intro k ih;rw [Nat.mul_succ,castAddCF,ih,Nat.cast_succ,mul_add,mul_one]
open Peanlib.Compare
private theorem gcdZero (b:Nat) : Nat.gcd 0 b=b :=
  ((greatestIff 0 b b).mp ⟨dvdToZero _,dvdSelf _,fun _ _ h=>h⟩).symm
private theorem gcdStep (a b:Nat) (ha:0<a) : Nat.gcd a b=Nat.gcd (b%a) a :=
  ((greatestIff a b (Nat.gcd (b%a) a)).mp (stepGreatest ha (gcdGreatest (b%a) a))).symm
local instance (priority:=4000) cleanNeg [g:AddGroup A] : Neg A := g.toSubNegMonoid.toNeg
local instance (priority:=3000) cleanSubNegZero [g:AddGroup A] : SubNegZeroMonoid A where
  toSubNegMonoid := g.toSubNegMonoid
  neg_zero := by
    let z := g.toSubNegMonoid.toAddMonoid.toAddZeroClass.toZero.zero
    exact (g.toSubNegMonoid.toAddMonoid.toAddZeroClass.add_zero (g.toSubNegMonoid.toNeg.neg z)).symm.trans (g.neg_add_cancel z)
private theorem negUnique [AddGroup A] {x c:A} (h:x+c=0) : x = -c := by
  calc
    x=x+0 := (add_zero _).symm
    _=x+(c+(-c)) := congrArg (fun z:A=>x+z) (add_neg_cancel c).symm
    _=(x+c)+(-c) := (add_assoc _ _ _).symm
    _= -c := by rw [h,zero_add]
private theorem negMulCF [Ring A] (a b:A) : (-a)*b= -(a*b) :=
  negUnique (by rw [←add_mul,neg_add_cancel,zero_mul])
private theorem mulNegCF [Ring A] (a b:A) : a*(-b)= -(a*b) :=
  negUnique (by rw [←mul_add,neg_add_cancel,mul_zero])
private theorem bezoutRing [Ring A] (m n:Nat) :
    ∃ a b:A,(m:A)*a+(n:A)*b=(Nat.gcd m n:A) := by
  have h:∀ k:Nat,∀ i≤k,∀ j:Nat,∃ a b:A,(i:A)*a+(j:A)*b=(Nat.gcd i j:A) := by
    refine propagate (fun k=>∀ i≤k,∀ j:Nat,∃ a b:A,(i:A)*a+(j:A)*b=(Nat.gcd i j:A)) ?_ ?_
    · intro i hi j
      have e:=Nat.le_antisymm hi (Nat.zero_le i)
      subst i
      exact ⟨0,1,by rw [gcdZero,mul_zero,mul_one,zero_add]⟩
    · intro k ih i hi j
      cases Nat.lt_or_ge i (k+1) with
      | inl lt=>exact ih i (Nat.le_of_lt_succ lt) j
      | inr ge=>
        have e:=Nat.le_antisymm hi ge
        subst i
        have pos:=Nat.succ_pos k
        obtain ⟨a,b,hab⟩:=ih _ (Nat.le_of_lt_succ (Nat.mod_lt j pos)) (k+1)
        have eq:=congrArg (fun n:Nat=>(n:A)) (splitNat pos j)
        rw [castAddCF,castMulCF] at eq
        have r : ((j%(k+1):Nat):A)= (j:A)+ -(((k+1:Nat):A)*(j/(k+1):Nat)) := by
          let t:A:=((k+1:Nat):A)*(j/(k+1):Nat)
          change ((j%(k+1):Nat):A)=(j:A)+(-t)
          change t+((j%(k+1):Nat):A)=(j:A) at eq
          calc
            _ = 0+((j%(k+1):Nat):A) := (zero_add _).symm
            _ = (-t+t)+((j%(k+1):Nat):A) := congrArg (fun z:A=>z+((j%(k+1):Nat):A)) (neg_add_cancel t).symm
            _ = -t+(t+((j%(k+1):Nat):A)) := add_assoc _ _ _
            _ = -t+(j:A) := congrArg (fun z:A=>-t+z) eq
            _ = _ := add_comm _ _
        rw [gcdStep _ _ pos]
        refine ⟨b+ -(((j/(k+1):Nat):A)*a),a,?_⟩
        rw [r,add_mul,negMulCF] at hab
        rw [mul_add,mulNegCF,←mul_assoc]
        calc
          _ = (j:A)*a + -(((k+1:Nat):A)*(j/(k+1):Nat)*a) + ((k+1:Nat):A)*b := by
            exact (add_assoc _ _ _).trans ((congrArg (fun z:A=>((k+1:Nat):A)*b+z) (add_comm _ _)).trans (add_comm _ _))
          _ = _ := hab
  exact h m m (Nat.le_refl m) n
private theorem mulPowCF [CommMonoid A] (a b:A) (n:Nat) : (a*b)^n=a^n*b^n := by
  refine propagate (fun k=>(a*b)^k=a^k*b^k) ?_ ?_ n
  · rw [pow_zero,pow_zero,pow_zero,one_mul]
  · intro k ih;rw [pow_succ,pow_succ,pow_succ,ih]
    calc
      _ = a^k*(b^k*a)*b := by rw [←mul_assoc, mul_assoc (a^k) (b^k) a]
      _ = a^k*(a*b^k)*b := by rw [mul_comm (b^k) a]
      _ = _ := by rw [←mul_assoc (a^k) a (b^k),mul_assoc (a^k*a) (b^k) b]
private theorem geometric [CommRing A] (x y:A) (h:x+y=1) (n:Nat) :
    ∃ s:A,y*s+x^n=1 := by
  refine propagate (fun k=>∃ s:A,y*s+x^k=1) ?_ ?_ n
  · refine ⟨0,?_⟩;rw [mul_zero,pow_zero,zero_add]
  · intro k ⟨s,hs⟩
    refine ⟨s+x^k,?_⟩
    rw [mul_add,pow_succ,add_assoc,mul_comm y (x^k),←mul_add,add_comm y x,h,mul_one]
    exact hs
theorem nilpotentCoprime [CommRing A] {n p:Nat} (hp:IsNilpotent (p:A)) (h:Nat.Coprime p n) :
    IsUnit (n:A) := by
  obtain ⟨a,b,hab⟩:=bezoutRing (A:=A) p n
  have e:Nat.gcd p n=1:=h
  rw [e,Nat.cast_one] at hab
  obtain ⟨k,hk⟩:=hp
  have z:((p:A)*a)^k=0 := by rw [mulPowCF,hk,zero_mul]
  obtain ⟨s,hs⟩:=geometric ((p:A)*a) ((n:A)*b) hab k
  rw [z,add_zero,mul_assoc] at hs
  exact ⟨⟨(n:A),b*s,hs,(mul_comm _ _).trans hs⟩,rfl⟩
@[instance_reducible] def natMonoid : Monoid Nat where
  mul := Nat.mul
  mul_assoc := Peanlib.Compare.mulAssoc
  one := 1
  one_mul := Nat.one_mul
  mul_one := Nat.mul_one
  npow := fun m n => Nat.pow n m
  npow_zero := Nat.pow_zero
  npow_succ := fun n x => Nat.pow_succ x n
abbrev prime (a:Nat) := @Irreducible Nat natMonoid a
private theorem unitNat (n:Nat) (h:@IsUnit Nat natMonoid n) : n=1 := by
  obtain ⟨u,rfl⟩:=h
  exact dvdEqual (a:=u.val) (b:=1) ⟨u.inv,u.val_inv.symm⟩ ⟨u.val,(Nat.one_mul _).symm⟩
private theorem coprimeSmall {p n:Nat} (hp:prime p) (hn:0<n) (h:n<p) : Nat.Coprime p n := by
  have g:=gcdGreatest p n
  obtain ⟨k,hk⟩:=g.1
  cases hp.isUnit_or_isUnit (a:=Nat.gcd p n) (b:=k) hk with
  | inl hu=>exact unitNat _ hu
  | inr hu=>
    have e:=unitNat _ hu
    have ep:p=Nat.gcd p n:=hk.trans (by rw [e,Nat.mul_one])
    have d:p∣n:=ep.symm ▸ g.2.1
    exact False.elim (Nat.not_le_of_lt h (dvdSmaller d (Nat.ne_of_gt hn)))
theorem nilpotentFactorial [CommRing A] {n p:Nat} (hp:IsNilpotent (p:A)) [hprime:Fact (prime p)] (h:n<p) :
    IsUnit (Nat.factorial n:A) := by
  have e:∀ k:Nat,k<p→IsUnit (Nat.factorial k:A) := by
    refine propagate (fun k=>k<p→IsUnit (Nat.factorial k:A)) ?_ ?_
    · intro _;rw [Nat.factorial_zero,Nat.cast_one];exact isUnit_one
    · intro k ih hk
      rw [Nat.factorial_succ,castMulCF]
      exact (nilpotentCoprime hp (coprimeSmall hprime.out (Nat.succ_pos _) hk)).mul
        (ih (Nat.lt_trans (Nat.lt_succ_self _) hk))
  exact e n h
private theorem primeLarge (p:Nat) (hp:prime p) : 1<p := by
  cases p with
  | zero =>
    have h:¬(@IsUnit Nat natMonoid 0):=fun u=>Nat.noConfusion (unitNat 0 u)
    exact False.elim ((hp.isUnit_or_isUnit (a:=0) (b:=0) rfl).elim h h)
  | succ k =>
    cases k with
    | zero=>exact False.elim (hp.not_isUnit ⟨⟨1,1,rfl,rfl⟩,rfl⟩)
    | succ k=>exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
private theorem centralNat [Semiring A] (n:Nat) (b:A) : (n:A)*b=b*(n:A) := by
  refine propagate (fun k=>(k:A)*b=b*(k:A)) ?_ ?_ n
  · rw [Nat.cast_zero,zero_mul,mul_zero]
  · intro k ih;rw [Nat.cast_succ,add_mul,mul_add,ih,one_mul,mul_one]
theorem charFactorial [Ring A] (p:Nat) [hprime:Fact (prime p)] [CharP A p] {n:Nat} :
    IsUnit (Nat.factorial n:A) ↔ n<p := by
  have large:=primeLarge p hprime.out
  have pzero: (p:A)=0 := (CharP.cast_eq_zero_iff A p p).mpr (dvdSelf _)
  have zeroAt:∀ k:Nat,p≤k→(Nat.factorial k:A)=0 := by
    refine propagate (fun k=>p≤k→(Nat.factorial k:A)=0) ?_ ?_
    · intro h;exact False.elim (Nat.not_le_of_lt (Nat.lt_trans (Nat.succ_pos 0) large) h)
    · intro k ih hk
      rw [Nat.factorial_succ,castMulCF]
      cases Nat.lt_or_ge k p with
      | inl lt=>
        have e:=Nat.le_antisymm hk (Nat.succ_le_of_lt lt)
        have z:((k+1:Nat):A)=0:= (congrArg (fun z:Nat=>(z:A)) e.symm).trans pzero
        rw [z,zero_mul]
      | inr ge=>rw [ih ge,mul_zero]
  constructor
  · intro h
    cases Nat.lt_or_ge n p with
    | inl ht=>exact ht
    | inr he=>
      rw [zeroAt n he] at h
      obtain ⟨u,hu⟩:=h
      have e: (0:A)=1 := by have v:=u.val_inv;rw [hu,zero_mul] at v;exact v
      have d:p∣1 := (CharP.cast_eq_zero_iff A p 1).mp ((Nat.cast_one (R:=A)).trans e.symm)
      exact False.elim (Nat.not_le_of_lt large (dvdSmaller d (fun h=>Nat.noConfusion h)))
  · intro hn
    have e:∀ k:Nat,k<p→IsUnit (Nat.factorial k:A) := by
      refine propagate (fun k=>k<p→IsUnit (Nat.factorial k:A)) ?_ ?_
      · intro _;rw [Nat.factorial_zero,Nat.cast_one];exact isUnit_one
      · intro k ih hk
        have co:=coprimeSmall hprime.out (Nat.succ_pos k) hk
        obtain ⟨a,b,hab⟩:=bezoutRing (A:=A) p (k+1)
        have gcd1:Nat.gcd p (k+1)=1:=co
        rw [gcd1,Nat.cast_one,pzero,zero_mul,zero_add] at hab
        have u:IsUnit (((k+1:Nat):A)):=⟨⟨_,b,hab,(centralNat (A:=A) _ b).symm.trans hab⟩,rfl⟩
        rw [Nat.factorial_succ,castMulCF]
        exact u.mul (ih (Nat.lt_trans (Nat.lt_succ_self _) hk))
    exact e n hn
end Peanlib.CloudFactNilpotent
#print axioms Peanlib.CloudFactNilpotent.nilpotentCoprime
#print axioms Peanlib.CloudFactNilpotent.nilpotentFactorial
#print axioms Peanlib.CloudFactNilpotent.charFactorial
