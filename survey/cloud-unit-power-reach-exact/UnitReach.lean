import ConjReach
import Mathlib.Algebra.Group.Commute.Units
namespace Peanlib.CloudUnitReach
open Peanlib.CloudConjReach Peanlib.CloudNatCastMapPrime
universe u
variable {M:Type u}
section Monoid
variable [Monoid M] {a:M} {x y u:Mˣ} {n:Nat}
private theorem unitPowForward (a:M) (n:Nat) (h:IsUnit a) : IsUnit (a^n) := by
  refine propagate (fun k=>IsUnit (a^k)) ?_ ?_ n
  · rw [pow_zero];exact ⟨1,rfl⟩
  · intro k hk;rw [pow_succ];exact IsUnit.mul hk h
private theorem unitSuccBack (a:M) (k:Nat) (h:IsUnit (a^(k+1))) : IsUnit a := by
  obtain ⟨v,e⟩:=h
  have hc : Commute a (a^k) := semiPow (show SemiconjBy a a a from rfl) k
  have hv : (a^k)*a = (v:M) := (pow_succ a k).symm.trans e.symm
  have hav : a*(a^k)=(v:M) := hc.trans hv
  have hu : Commute a (v:M) := by
    change a*(v:M)=(v:M)*a
    calc
      a*(v:M) = a*(a^k*a) := congrArg (fun z:M=>a*z) hv.symm
      _=(a*a^k)*a := (mul_assoc _ _ _).symm
      _=(v:M)*a := congrArg (fun z:M=>z*a) hav
  have hi : Commute a (↑v⁻¹:M) := SemiconjBy.units_inv_right hu
  refine ⟨⟨a,a^k*(↑v⁻¹:M),?_,?_⟩,rfl⟩
  · rw [←mul_assoc,hav,v.mul_inv]
  · calc
      (a^k*(↑v⁻¹:M))*a = a^k*((↑v⁻¹:M)*a) := mul_assoc _ _ _
      _=a^k*(a*(↑v⁻¹:M)) := congrArg (fun z:M=>a^k*z) hi.symm
      _=(a^k*a)*(↑v⁻¹:M) := (mul_assoc _ _ _).symm
      _=1 := by rw [hv,v.mul_inv]
theorem powUnitIff {n:Nat} {a:M} (hn:n≠0) : IsUnit (a^n)↔IsUnit a := by
  constructor
  · intro h
    cases n with | zero=>exact False.elim (hn rfl) | succ k=>exact unitSuccBack a k h
  · exact unitPowForward a n
theorem powUnitSucc {n:Nat} {a:M} : IsUnit (a^(n+1))↔IsUnit a := powUnitIff (fun h=>Nat.noConfusion h)
theorem powUnitOnlyZero (hx:¬IsUnit a) {n:Nat} : IsUnit (a^n)↔n=0 := by
  constructor
  · intro h
    cases n with
    | zero=>rfl
    | succ k=>exact False.elim (hx (unitSuccBack a k h))
  · intro h;subst n;rw [pow_zero];exact ⟨1,rfl⟩
theorem unitOfPowEq {n:Nat} {a:M} (ha:a^n=1) (hn:n≠0) : IsUnit a := powUnitIff hn |>.mp ⟨1,ha.symm⟩
theorem conjPow (u:Mˣ) (x:M) (n:Nat) : ((u:M)*x*(↑u⁻¹:M))^n=(u:M)*x^n*(↑u⁻¹:M) := by
  have h:SemiconjBy (u:M) x ((u:M)*x*(↑u⁻¹:M)) := by
    change (u:M)*x=((u:M)*x*(↑u⁻¹:M))*(u:M)
    rw [mul_assoc ((u:M)*x) (↑u⁻¹:M) (u:M),u.inv_mul,mul_one]
  have e := semiPow h n
  change (u:M)*x^n=((u:M)*x*(↑u⁻¹:M))^n*(u:M) at e
  calc
    ((u:M)*x*(↑u⁻¹:M))^n = ((u:M)*x*(↑u⁻¹:M))^n*(u:M)*(↑u⁻¹:M) := by rw [mul_assoc (((u:M)*x*(↑u⁻¹:M))^n) (u:M) (↑u⁻¹:M),u.mul_inv,mul_one]
    _=(u:M)*x^n*(↑u⁻¹:M) := congrArg (fun z:M=>z*(↑u⁻¹:M)) e.symm
theorem conjPowInv (u:Mˣ) (x:M) (n:Nat) : ((↑u⁻¹:M)*x*(u:M))^n=(↑u⁻¹:M)*x^n*(u:M) := conjPow u⁻¹ x n
end Monoid
section AddMonoid
variable [AddMonoid M] {a:M} {x y u:AddUnits M} {n:Nat}
private theorem unitSMulForward (a:M) (n:Nat) (h:IsAddUnit a) : IsAddUnit (n•a) := by
  refine propagate (fun k=>IsAddUnit (k•a)) ?_ ?_ n
  · rw [zero_nsmul];exact ⟨0,rfl⟩
  · intro k hk;rw [succ_nsmul];exact IsAddUnit.add hk h
private theorem unitSMulSuccBack (a:M) (k:Nat) (h:IsAddUnit ((k+1)•a)) : IsAddUnit a := by
  obtain ⟨v,e⟩:=h
  have hc : AddCommute a (k•a) := semiSMul (show AddSemiconjBy a a a from rfl) k
  have hv : (k•a)+a = (v:M) := (succ_nsmul a k).symm.trans e.symm
  have hav : a+(k•a)=(v:M) := hc.trans hv
  have hu : AddCommute a (v:M) := by
    change a+(v:M)=(v:M)+a
    calc
      a+(v:M) = a+(k•a+a) := congrArg (fun z:M=>a+z) hv.symm
      _=(a+k•a)+a := (add_assoc _ _ _).symm
      _=(v:M)+a := congrArg (fun z:M=>z+a) hav
  have hi : AddCommute a (↑(-v):M) := AddSemiconjBy.addUnits_neg_right hu
  refine ⟨⟨a,k•a+(↑(-v):M),?_,?_⟩,rfl⟩
  · rw [←add_assoc,hav,v.add_neg]
  · calc
      (k•a+(↑(-v):M))+a = k•a+((↑(-v):M)+a) := add_assoc _ _ _
      _=k•a+(a+(↑(-v):M)) := congrArg (fun z:M=>k•a+z) hi.symm
      _=(k•a+a)+(↑(-v):M) := (add_assoc _ _ _).symm
      _=0 := by rw [hv,v.add_neg]
theorem smulUnitIff {n:Nat} {a:M} (hn:n≠0) : IsAddUnit (n•a)↔IsAddUnit a := by
  constructor
  · intro h;cases n with | zero=>exact False.elim (hn rfl) | succ k=>exact unitSMulSuccBack a k h
  · exact unitSMulForward a n
theorem smulUnitSucc {n:Nat} {a:M} : IsAddUnit ((n+1)•a)↔IsAddUnit a := smulUnitIff (fun h=>Nat.noConfusion h)
theorem unitOfSMulEq {n:Nat} {a:M} (ha:n•a=0) (hn:n≠0) : IsAddUnit a := smulUnitIff hn |>.mp ⟨0,ha.symm⟩
end AddMonoid
end Peanlib.CloudUnitReach
