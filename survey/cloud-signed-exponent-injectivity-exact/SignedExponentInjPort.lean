import GroupZeroPowerPort
import ZeroPower
import Mathlib.Algebra.Order.GroupWithZero.Basic
namespace Peanlib.CloudSignedExponentInj
open Peanlib.CloudGroupPower Peanlib.CloudGroupZeroPower
universe u
set_option linter.unusedSectionVars false
variable {G:Type u} [g:GroupWithZero G] [o:LinearOrder G]
local instance (priority:=4000) cleanM : Monoid G := g.toMonoidWithZero.toMonoid
local instance (priority:=4000) cleanMWZ : MonoidWithZero G := g.toMonoidWithZero
local instance (priority:=4000) cleanOne : One G := cleanM.toMulOneClass.toOne
local instance (priority:=4000) cleanZero : Zero G := g.toMonoidWithZero.toMulZeroOneClass.toMulZeroClass.toZero
local instance (priority:=4000) cleanInv : Inv G := g.toDivInvMonoid.toInv
local instance (priority:=4000) cleanZpow : ZPow G := g.toDivInvMonoid.toZPow
local instance (priority:=4000) cleanD : DivInvMonoid G := g.toDivInvMonoid
local instance (priority:=4000) cleanDiv : Div G := cleanD.toDiv
local instance (priority:=4000) cleanPO : PartialOrder G := o.toPartialOrder
private theorem oneNZ : (1:G)≠0 := by
  intro e
  obtain ⟨x,y,hxy⟩:=g.toNontrivial.exists_pair_ne
  have e0 (z:G):z=0:=by
    calc z=z*1:=(mul_one z).symm
      _=z*0:=congrArg (fun u:G=>z*u) e
      _=0:=mul_zero z
  exact hxy ((e0 x).trans (e0 y).symm)
private theorem invNZ {a:G} (ha:a≠0) : a⁻¹≠0 := by
  intro e
  apply oneNZ (G:=G)
  exact (g.mul_inv_cancel a ha).symm.trans ((congrArg (fun z:G=>a*z) e).trans (mul_zero a))
private theorem invInvNZ {a:G} (ha:a≠0) : (a⁻¹)⁻¹=a := by
  have e:=g.mul_inv_cancel a⁻¹ (invNZ ha)
  calc
    (a⁻¹)⁻¹=(a*a⁻¹)*(a⁻¹)⁻¹:=(by rw [g.mul_inv_cancel a ha,one_mul])
    _=a*(a⁻¹*(a⁻¹)⁻¹):=mul_assoc _ _ _
    _=a:=by rw [e,mul_one]
private theorem invOne : (1:G)⁻¹=1 := by
  have e:=g.mul_inv_cancel 1 (oneNZ (G:=G))
  rwa [one_mul] at e

private theorem subZeroEq (m n:Int) (h:Int.sub m n = Int.ofNat 0) : m=n := by
  open Peanlib.SignedEncoding in
  let x:=encode m
  let y:=encode n
  let z:=rawAdd x (rawNeg y)
  have hd:decode z=Int.ofNat 0 := (add_correct x (rawNeg y) (decode_encode m) (neg_correct y (decode_encode n))).trans h
  have eq : Eqv z (natCode 0) := (eqBridge z (natCode 0) hd (natCode_correct 0)).mpr rfl
  change (x.pos+y.neg)+0=(x.neg+y.pos)+0 at eq
  rw [Nat.add_zero,Nat.add_zero] at eq
  exact (eqBridge x y (decode_encode m) (decode_encode n)).mp eq

variable {a:G} {m n:Int} [PosMulStrictMono G] [ZeroLEOneClass G]
private theorem natNonOne (ha:0<a) (h1:a≠1) (k:Nat) (hk:0<k) : a^k≠1 := by
  intro h
  rcases o.le_total a 1 with e|e
  · have lt:a<1:=lt_of_le_of_ne e h1
    have q:=Peanlib.CloudZeroPower.antiLt ha lt hk
    change a^k<a^0 at q
    rw [pow_zero,h] at q;exact lt_irrefl _ q
  · have lt:1<a:=lt_of_le_of_ne e (fun e=>h1 e.symm)
    have q:=Peanlib.CloudZeroPower.exponentLt lt hk
    change a^0<a^k at q
    rw [pow_zero,h] at q;exact lt_irrefl _ q

private theorem powNonOne (ha:0<a) (h1:a≠1) {k:Int} (hk:k≠0) : a^k≠1 := by
  cases k with
  | ofNat k=>
    change a^(k:Int)≠1
    rw [natCastZPower]
    exact natNonOne ha h1 k (Nat.pos_of_ne_zero (fun e=>hk (congrArg Int.ofNat e)))
  | negSucc k=>
    intro h
    rw [negSuccZPower] at h
    have hnz:a^(k+1:Nat)≠0 := by
      have e:=signedNZ (Int.ofNat (k+1)) (ne_of_gt ha)
      change a^((k+1:Nat):Int)≠0 at e
      rw [natCastZPower] at e;exact e
    have eq:= congrArg Inv.inv h
    rw [invInvNZ hnz,invOne] at eq
    exact natNonOne ha h1 (k+1) (Nat.succ_pos _) eq

theorem exponentInjective (ha:0<a) (h1:a≠1) : Function.Injective (fun k:Int=>a^k) := by
  intro m n h
  change a^m=a^n at h
  have e:=signedSub (ne_of_gt ha) m n
  rw [h,g.toDivInvMonoid.div_eq_mul_inv,g.mul_inv_cancel _ (signedNZ n (ne_of_gt ha))] at e
  have z:m-n=0:=Decidable.byContradiction (fun h=>powNonOne ha h1 h e)
  exact subZeroEq m n z
theorem exponentInj (ha:0<a) (h1:a≠1) : a^m=a^n ↔ m=n :=
  ⟨fun e=>exponentInjective ha h1 e, fun e=>congrArg (fun k:Int=>a^k) e⟩
theorem exponentOneIff (ha:0≤a) (h1:a≠1) {n:Int} : a^n=1 ↔ n=0 := by
  constructor
  · intro h
    by_cases h0:a=0
    · subst a
      apply Decidable.byContradiction
      intro hn
      exact oneNZ ((zeroSigned n hn).symm.trans h |>.symm)
    · have pos:0<a:=lt_of_le_of_ne ha (fun h=>h0 h.symm)
      have e:a^n=a^(0:Int):=h.trans (DivInvMonoid.zpow_zero' a).symm
      exact exponentInjective pos h1 e
  · intro e;subst n;exact DivInvMonoid.zpow_zero' a
end Peanlib.CloudSignedExponentInj
