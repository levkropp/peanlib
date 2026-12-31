import GroupPowerSignedAddPort
import IntDivGraph
import Mathlib.Algebra.Order.Archimedean.Basic
namespace Peanlib.CloudSignedArch
open Peanlib.CloudNatCastMapPrime Peanlib.CloudGroupPower Peanlib.CloudGroupPowerBasic Peanlib.CloudGroupPowerSignedAdd
open Peanlib.SignedEncoding
universe u
set_option linter.unusedSectionVars false
private theorem intGap {j k:Int} (h:Int.lt j k) : ∃ d:Nat,k=(j+1)+(d:Int) := by
  let x:=encode j
  let y:=encode k
  have hn:x.pos+y.neg<x.neg+y.pos:= (rawLtIff x y).mpr (by rw [decode_encode,decode_encode];exact h)
  obtain ⟨d,hd⟩:=Nat.le.dest (show (x.pos+y.neg)+1≤x.neg+y.pos from hn)
  let z:=rawAdd (rawAdd x (natCode 1)) (natCode d)
  have hz:Eqv z y:=by
    change ((x.pos+1)+d)+y.neg=((x.neg+0)+0)+y.pos
    rw [Nat.add_zero,Nat.add_zero]
    calc
      ((x.pos+1)+d)+y.neg = ((x.pos+y.neg)+1)+d := by
        rw [Nat.add_right_comm (x.pos+1) d y.neg,Nat.add_right_comm x.pos 1 y.neg]
      _=x.neg+y.pos:=hd
  refine ⟨d,?_⟩
  have ez := (eqv_iff z y).mp hz
  rw [decode_encode] at ez
  calc
    k=decode z:=ez.symm
    _=(j+1)+(d:Int):=by
      change decode (rawAdd (rawAdd x (natCode 1)) (natCode d))=_
      rw [rawAdd_correct,rawAdd_correct,decode_encode,natCode_correct,natCode_correct]
      rfl

private theorem intCases (j k:Int) : j=k ∨ Int.lt j k ∨ Int.lt k j := by
  let x:=encode j
  let y:=encode k
  cases Nat.lt_or_ge (x.pos+y.neg) (x.neg+y.pos) with
  | inl h=>
    right
    left
    have h' := (rawLtIff x y).mp h
    rw [decode_encode,decode_encode] at h'
    exact h'
  | inr h=>
    cases Nat.eq_or_lt_of_le h with
    | inl e=>
      left
      have e':= (eqv_iff x y).mp e.symm
      rw [decode_encode,decode_encode] at e'
      exact e'
    | inr hlt=>
      right
      right
      have h' : y.pos+x.neg<y.neg+x.pos:=by rw [Nat.add_comm y.pos x.neg,Nat.add_comm y.neg x.pos];exact hlt
      have h'' := (rawLtIff y x).mp h'
      rw [decode_encode,decode_encode] at h''
      exact h''

variable {G:Type u} [g:CommGroup G] [o:LinearOrder G] [ord:IsOrderedMonoid G] [MulArchimedean G]
local instance cleanCG : CommMonoid G := g.toCommMonoid
local instance cleanG : Group G := g.toGroup
local instance cleanDivInv : DivInvMonoid G := g.toGroup.toDivInvMonoid
local instance cleanMonoid : Monoid G := g.toGroup.toDivInvMonoid.toMonoid
local instance cleanMulOne : MulOneClass G := cleanMonoid.toMulOneClass
local instance cleanMul : Mul G := cleanMulOne.toMul
local instance cleanOne : One G := cleanMulOne.toMulOne.toOne
local instance cleanOfNatOne : OfNat G 1 := ⟨cleanOne.one⟩
local instance cleanInv : Inv G := cleanDivInv.toInv
local instance cleanPowInt : Pow G Int := @ZPow.toPow G cleanDivInv.toZPow
local instance cleanPowNat : Pow G Nat := @NPow.toPow G cleanMonoid.toNPow
local instance cleanPartial : PartialOrder G := o.toPartialOrder
local instance cleanPre : Preorder G := o.toPartialOrder.toPreorder
local instance cleanLE : LE G := cleanPre.toLE
local instance cleanLT : LT G := cleanPre.toLT
private theorem leftLE {x y:G} (h:x≤y) (z:G) : z*x≤z*y := ord.mul_le_mul_right x y h z
private theorem leftCancelEq {x y z:G} (h:z*x=z*y) : x=y := by
  have e:=congrArg (fun t:G=>z⁻¹*t) h
  rw [←mul_assoc,←mul_assoc,inv_mul_cancel,one_mul,one_mul] at e
  exact e
private theorem leftLT {x y:G} (h:x<y) (z:G) : z*x<z*y := by
  apply lt_of_le_of_ne (leftLE h.le z)
  intro e;exact (ne_of_lt h) (leftCancelEq e)
private theorem rightLE {x y:G} (h:x≤y) (z:G) : x*z≤y*z := ord.mul_le_mul_left x y h z
private theorem inverseLE {x y:G} (h:x≤y) : y⁻¹≤x⁻¹ := by
  have t:=rightLE (leftLE h y⁻¹) x⁻¹
  rw [mul_assoc,mul_inv_cancel,mul_one,inv_mul_cancel,one_mul] at t
  exact t
private theorem zStep (a:G) (ha:1<a) (n:Int):a^n<a^(n+1) := by
  rw [signedAddOne]
  have h:=leftLT ha (a^n)
  rw [mul_one] at h
  exact h
private theorem natStep (a:G) (ha:1<a) (n:Nat):a^n<a^(n+1) := by
  rw [pow_succ]
  have h:=leftLT ha (a^n)
  rw [mul_one] at h
  exact h
private theorem natNonneg (a:G) (ha:1<a) (n:Nat):1≤a^n := by
  refine propagate (fun n=>1≤a^n) ?_ ?_ n
  · rw [pow_zero]
  · intro k ih
    exact le_trans ih (natStep a ha k).le
private theorem zMonoGap (a:G) (ha:1<a) {j k:Int} (h:Int.lt j k) : a^(j+1)≤a^k := by
  obtain ⟨d,hd⟩:=intGap h
  rw [hd,signedAddPower a (j+1) (d:Int),natCastZPower]
  have he:=leftLE (natNonneg a ha d) (a^(j+1))
  rw [mul_one] at he
  exact he
private theorem nearPositive {a:G} (ha:1<a) {x:G} (hx:1≤x) :
    ∃ k:Int,a^k≤x ∧ x<a^(k+1) := by
  obtain ⟨n,hn⟩:=MulArchimedean.arch x ha
  have hn':x<a^(n+1):=lt_of_le_of_lt hn (natStep a ha n)
  have h : ∀ k:Nat,(a^k≤x) ∨ ∃ j:Nat,a^j≤x ∧ x<a^(j+1) := by
    intro k
    refine propagate (fun k=>(a^k≤x) ∨ ∃ j:Nat,a^j≤x ∧ x<a^(j+1)) ?_ ?_ k
    · left;rw [pow_zero];exact hx
    · intro k ih
      cases ih with
      | inr h=>exact Or.inr h
      | inl h=>cases le_or_gt (a^(k+1)) x with
        | inl t=>exact Or.inl t
        | inr t=>exact Or.inr ⟨k,h,t⟩
  cases h (n+1) with
  | inl t=>exact False.elim (not_le_of_gt hn' t)
  | inr t=>
    obtain ⟨j,hj,hj'⟩:=t
    refine ⟨(j:Int),?_⟩
    change a^(j:Int)≤x ∧ x<a^((j+1:Nat):Int)
    rw [natCastZPower,natCastZPower]
    exact ⟨hj,hj'⟩
private theorem invOneCF : (1:G)⁻¹=1 := by
  have h:=inv_mul_cancel (1:G)
  rw [mul_one] at h
  exact h
private theorem nearNegative {a:G} (ha:1<a) {x:G} (hx:x<1) :
    ∃ k:Int,a^k≤x ∧ x<a^(k+1) := by
  obtain ⟨n,hn⟩:=MulArchimedean.arch x⁻¹ ha
  have hlow: (a^n)⁻¹≤x:=by
    have t:=inverseLE hn
    rw [inv_inv] at t
    exact t
  have h : ∀ k:Nat,(x<(a^k)⁻¹) ∨ ∃ j:Nat,(a^(j+1))⁻¹≤x ∧ x<(a^j)⁻¹ := by
    intro k
    refine propagate (fun k=>(x<(a^k)⁻¹) ∨ ∃ j:Nat,(a^(j+1))⁻¹≤x ∧ x<(a^j)⁻¹) ?_ ?_ k
    · left;rw [pow_zero,invOneCF];exact hx
    · intro k ih
      cases ih with
      | inr h=>exact Or.inr h
      | inl h=>cases le_or_gt ((a^(k+1))⁻¹) x with
        | inl t=>exact Or.inr ⟨k,t,h⟩
        | inr t=>exact Or.inl t
  cases h n with
  | inl t=>exact False.elim (not_le_of_gt t hlow)
  | inr t=>
    obtain ⟨j,hj,hj'⟩:=t
    refine ⟨Int.negSucc j,?_⟩
    constructor
    · rw [negSuccZPower];exact hj
    · cases j with
      | zero =>
        change x<a^(0:Int)
        rw [zpow_zero]
        rw [pow_zero,invOneCF] at hj'
        exact hj'
      | succ j =>
        change x<a^(Int.negSucc j)
        rw [negSuccZPower];exact hj'

theorem nearMul {a:G} (ha:1<a) (x:G) : ∃! k:Int,a^k≤x ∧ x<a^(k+1) := by
  have ex:∃ k:Int,a^k≤x ∧ x<a^(k+1):=by
    cases le_or_gt (1:G) x with
    | inl hx=>exact nearPositive ha hx
    | inr hx=>exact nearNegative ha hx
  obtain ⟨k,hk⟩:=ex
  refine ⟨k,hk,?_⟩
  intro j hj
  rcases intCases j k with e|h|h
  · exact e
  · exact False.elim (not_le_of_gt hj.2 (le_trans (zMonoGap a ha h) hk.1))
  · exact False.elim (not_le_of_gt hk.2 (le_trans (zMonoGap a ha h) hj.1))
end Peanlib.CloudSignedArch
