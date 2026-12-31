import GroupPowerPort
import Mathlib.Algebra.Group.Torsion
namespace Peanlib.CloudTorsionPower
open Peanlib.CloudGroupPower Peanlib.CloudNatCastMapPrime
universe u
theorem natOneIffLeft {M:Type u} [Monoid M] [IsMulTorsionFree M] {n:Nat} {a:M} (hn:n≠0) :
    a^n=1 ↔ a=1 := by
  constructor
  · intro h
    exact IsMulTorsionFree.pow_left_injective hn (h.trans (onePower n).symm)
  · intro h;subst a;exact onePower n
theorem natOneIff {M:Type u} [Monoid M] [IsMulTorsionFree M] {n:Nat} {a:M} :
    a^n=1 ↔ a=1∨n=0 := by
  cases n with
  | zero=>constructor; · intro _;exact Or.inr rfl
          · intro _;exact pow_zero a
  | succ n=>
    have hn:n+1≠0:=(fun h=>Nat.noConfusion h)
    constructor
    · intro h;exact .inl ((natOneIffLeft hn).mp h)
    · intro h;cases h with | inl h=>exact (natOneIffLeft hn).mpr h | inr h=>exact False.elim (hn h)
theorem natOneIffRight {M:Type u} [Monoid M] [IsMulTorsionFree M] {n:Nat} {a:M} (ha:a≠1) :
    a^n=1 ↔ n=0 := by
  constructor
  · intro h;exact ((natOneIff.mp h).resolve_left ha)
  · intro h;subst n;exact pow_zero a
theorem squareOne {M:Type u} [Monoid M] [IsMulTorsionFree M] {a:M} : a^(2:Nat)=1↔a=1 :=
  natOneIffLeft ((fun h=>Nat.noConfusion h))
private theorem zeroScalar {M:Type u} [AddMonoid M] (n:Nat) : n•(0:M)=0 := by
  refine propagate (fun k=>k•(0:M)=0) ?_ ?_ n
  · rw [zero_nsmul]
  · intro k h;rw [succ_nsmul,h,add_zero]
theorem natScalarZeroIff {M:Type u} [AddMonoid M] [IsAddTorsionFree M] {n:Nat} {a:M} :
    n•a=0 ↔ a=0∨n=0 := by
  cases n with
  | zero=>constructor; · intro _;exact Or.inr rfl
          · intro _;exact zero_nsmul a
  | succ n=>
    have hn:n+1≠0:=(fun h=>Nat.noConfusion h)
    constructor
    · intro e;exact .inl (IsAddTorsionFree.nsmul_right_injective hn (e.trans (zeroScalar _).symm))
    · intro h;cases h with
      | inl h=>subst a;exact zeroScalar _
      | inr h=>exact False.elim (hn h)
private theorem invInjClean {G:Type u} [g:Group G] {a b:G} (e:g.toDivInvMonoid.toInv.inv a=g.toDivInvMonoid.toInv.inv b) : a=b := by
  letI : Inv G := g.toDivInvMonoid.toInv
  letI : One G := g.toDivInvMonoid.toMonoid.toMulOneClass.toOne
  letI : Mul G := g.toDivInvMonoid.toMonoid.toMulOneClass.toMul
  have q : a⁻¹*a=a⁻¹*b := (g.inv_mul_cancel a).trans ((congrArg (·*b) e).trans (g.inv_mul_cancel b)).symm
  calc
    a=1*a:=(one_mul a).symm
    _=(a⁻¹)⁻¹*a⁻¹*a:=congrArg (·*a) (g.inv_mul_cancel (a⁻¹)).symm
    _=(a⁻¹)⁻¹*(a⁻¹*a):=mul_assoc _ _ _
    _=(a⁻¹)⁻¹*(a⁻¹*b):=congrArg ((a⁻¹)⁻¹*·) q
    _=(a⁻¹)⁻¹*a⁻¹*b:=(mul_assoc _ _ _).symm
    _=1*b:=congrArg (·*b) (g.inv_mul_cancel (a⁻¹))
    _=b:=one_mul b
theorem signedInj {G:Type u} [Group G] [IsMulTorsionFree G] : ∀ {n:Int}, n≠0→Function.Injective (fun a:G=>a^n) := by
  intro n hn a b h
  cases n with
  | ofNat k=>
    cases k with
    | zero=>exact False.elim (hn rfl)
    | succ k=>
      change a^((k+1:Nat):Int)=b^((k+1:Nat):Int) at h
      rw [natCastZPower,natCastZPower] at h
      exact IsMulTorsionFree.pow_left_injective ((fun h=>Nat.noConfusion h)) h
  | negSucc k=>
    change a^(Int.negSucc k)=b^(Int.negSucc k) at h
    rw [negSuccZPower,negSuccZPower] at h
    exact IsMulTorsionFree.pow_left_injective ((fun h=>Nat.noConfusion h)) (invInjClean h)
theorem signedInjIff {G:Type u} [Group G] [IsMulTorsionFree G] {n:Int} {a b:G} (hn:n≠0) :
    a^n=b^n↔a=b := ⟨fun h=>signedInj hn h,fun h=>congrArg (·^n) h⟩
private theorem negInjClean {G:Type u} [g:AddGroup G] {a b:G}
    (e:g.toSubNegMonoid.toNeg.neg a=g.toSubNegMonoid.toNeg.neg b) : a=b := by
  letI : Neg G := g.toSubNegMonoid.toNeg
  letI : Zero G := g.toSubNegMonoid.toAddMonoid.toAddZeroClass.toZero
  letI : Add G := g.toSubNegMonoid.toAddMonoid.toAddZeroClass.toAdd
  have q : -a+a= -a+b := (g.neg_add_cancel a).trans ((congrArg (·+b) e).trans (g.neg_add_cancel b)).symm
  calc
    a=0+a:=(zero_add a).symm
    _=-(-a)+(-a)+a:=congrArg (·+a) (g.neg_add_cancel (-a)).symm
    _=-(-a)+(-a+a):=add_assoc _ _ _
    _=-(-a)+(-a+b):=congrArg (-(-a)+·) q
    _=-(-a)+(-a)+b:=(add_assoc _ _ _).symm
    _=0+b:=congrArg (·+b) (g.neg_add_cancel (-a))
    _=b:=zero_add b
private theorem signedScalarInj {G:Type u} [AddGroup G] [IsAddTorsionFree G] {n:Int} (hn:n≠0) :
    Function.Injective (fun a:G=>n•a) := by
  intro a b h
  cases n with
  | ofNat k=>
    cases k with
    | zero=>exact False.elim (hn rfl)
    | succ k=>
      change ((k+1:Nat):Int)•a=((k+1:Nat):Int)•b at h
      rw [natCastScalar,natCastScalar] at h
      exact IsAddTorsionFree.nsmul_right_injective (fun e=>Nat.noConfusion e) h
  | negSucc k=>
    change (Int.negSucc k)•a=(Int.negSucc k)•b at h
    rw [negSuccScalar,negSuccScalar] at h
    exact IsAddTorsionFree.nsmul_right_injective (fun e=>Nat.noConfusion e) (negInjClean h)
theorem signedScalarInjIff {G:Type u} [AddGroup G] [IsAddTorsionFree G] {n:Int} {a b:G} (hn:n≠0) :
    n•a=n•b↔a=b := ⟨fun h=>signedScalarInj hn h,fun h=>congrArg (n•·) h⟩
end Peanlib.CloudTorsionPower
