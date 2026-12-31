import GroupZeroPowerPort
import ZeroPower
import Mathlib.Algebra.Order.GroupWithZero.Basic
namespace Peanlib.CloudSignedBase
open Peanlib.CloudGroupPower
universe u
set_option linter.unusedSectionVars false
variable {G:Type u} [g:GroupWithZero G]
local instance (priority:=4000) cleanM : Monoid G := g.toMonoidWithZero.toMonoid
local instance (priority:=4000) cleanMWZ : MonoidWithZero G := g.toMonoidWithZero
local instance (priority:=4000) cleanOne : One G := cleanM.toMulOneClass.toOne
local instance (priority:=4000) cleanZero : Zero G := g.toMonoidWithZero.toMulZeroOneClass.toMulZeroClass.toZero
local instance (priority:=4000) cleanInv : Inv G := g.toDivInvMonoid.toInv
local instance (priority:=4000) cleanZpow : ZPow G := g.toDivInvMonoid.toZPow
local instance (priority:=4000) cleanD : DivInvMonoid G := g.toDivInvMonoid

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
private theorem invCancel {a:G} (ha:a≠0) : a⁻¹*a=1 := by
  have e:=g.mul_inv_cancel a⁻¹ (invNZ ha)
  rw [invInvNZ ha] at e;exact e

section Reflect
variable [PartialOrder G] [PosMulReflectLT G]
private theorem invPositive {a:G} (ha:0<a) : 0<a⁻¹ := by
  have h1:a*0<a*(a*a⁻¹) := by rw [mul_zero,g.mul_inv_cancel a (ne_of_gt ha),mul_one];exact ha
  have h2:0<a*a⁻¹ := lt_of_mul_lt_mul_left h1 (le_of_lt ha)
  exact lt_of_mul_lt_mul_left (a:=a) (by rw [mul_zero];exact h2) (le_of_lt ha)
private theorem prodStrict {a b c:G} (ha:0<a) (h:b<c) : a*b<a*c := by
  apply lt_of_mul_lt_mul_left (a:=a⁻¹) _ (le_of_lt (invPositive ha))
  rw [←mul_assoc,←mul_assoc,invCancel (ne_of_gt ha),one_mul,one_mul]
  exact h
local instance (priority:=4000) strictLeft : PosMulStrictMono G where
  mul_lt_mul_of_pos_left a ha b c hbc := prodStrict ha hbc

variable {a b:G} [MulPosMono G]
theorem strictBase {n:Int} (hn:Int.lt (Int.ofNat 0) n) : StrictMonoOn (fun a:G=>a^n) {a|0≤a} := by
  intro a ha b hb hab
  cases n with
  | ofNat k=>
    cases k with
    | zero=>
      change Int.le (Int.ofNat 1) (Int.ofNat 0) at hn
      nomatch hn
    | succ k=>
      change a^((k+1:Nat):Int)<b^((k+1:Nat):Int)
      rw [natCastZPower,natCastZPower]
      exact Peanlib.CloudZeroPower.baseLt hab ha (fun h=>Nat.noConfusion h)
  | negSucc k=>
    change Int.le (Int.ofNat 1) (Int.negSucc k) at hn
    nomatch hn
theorem baseLt {n:Int} (hn:Int.lt (Int.ofNat 0) n) (ha:0≤a) (h:a<b) : a^n<b^n :=
  strictBase hn ha (le_trans ha (le_of_lt h)) h
end Reflect
section Linear
variable [o:LinearOrder G]
local instance (priority:=4000) cleanPO : PartialOrder G := o.toPartialOrder
private theorem splitLe {a b:G} (h:a≤b) : a=b ∨ a<b := by
  by_cases e:a=b
  · exact Or.inl e
  · exact Or.inr (lt_of_le_of_ne h e)

section Reflect
variable {a b:G} {n:Int} [PosMulReflectLT G] [MulPosMono G]
theorem baseLeIff (ha:0≤a) (hb:0≤b) (hn:Int.lt (Int.ofNat 0) n) : a^n≤b^n ↔ a≤b := by
  constructor
  · intro h
    rcases o.le_total a b with e|e
    · exact e
    · rcases splitLe e with q|q
      · exact q.symm ▸ le_refl a
      · exact False.elim (not_lt_of_ge h (strictBase hn hb ha q))
  · intro h
    rcases splitLe h with e|e
    · exact e ▸ le_refl _
    · exact le_of_lt (strictBase hn ha hb e)
theorem baseLtIff (ha:0≤a) (hb:0≤b) (hn:Int.lt (Int.ofNat 0) n) : a^n<b^n ↔ a<b := by
  constructor
  · intro h
    rcases o.le_total a b with e|e
    · rcases splitLe e with q|q
      · subst b;exact False.elim (lt_irrefl _ h)
      · exact q
    · exact False.elim (not_lt_of_ge ((baseLeIff hb ha hn).mpr e) h)
  · exact strictBase hn ha hb
end Reflect

private theorem invInv (a:G) : (a⁻¹)⁻¹=a := by
  by_cases h:a=0
  · subst a;rw [g.inv_zero,g.inv_zero]
  · exact invInvNZ h
private theorem invInject {a b:G} (e:a⁻¹=b⁻¹) : a=b :=
  (invInv a).symm.trans ((congrArg Inv.inv e).trans (invInv b))

section Strict
variable {a b:G} {n:Int} [PosMulStrictMono G] [MulPosMono G]
private theorem naturalInj {a b:G} (ha:0≤a) (hb:0≤b) {n:Nat} (hn:n≠0)
    (h:a^n=b^n) : a=b := by
  rcases o.le_total a b with e|e
  · rcases splitLe e with q|q
    · exact q
    · exact False.elim (lt_irrefl _ (h ▸ Peanlib.CloudZeroPower.baseLt q ha hn))
  · rcases splitLe e with q|q
    · exact q.symm
    · exact False.elim (lt_irrefl _ (h.symm ▸ Peanlib.CloudZeroPower.baseLt q hb hn))
theorem baseInjOn : ∀ {n:Int}, n≠0 → {a:G|0≤a}.InjOn (fun a:G=>a^n) := by
  intro n hn a ha b hb h
  cases n with
  | ofNat k=>
    cases k with
    | zero=>exact False.elim (hn rfl)
    | succ k=>
      change a^((k+1:Nat):Int)=b^((k+1:Nat):Int) at h
      rw [natCastZPower,natCastZPower] at h
      exact naturalInj ha hb (fun e=>Nat.noConfusion e) h
  | negSucc k=>
    change a^(Int.negSucc k)=b^(Int.negSucc k) at h
    rw [negSuccZPower,negSuccZPower] at h
    exact naturalInj ha hb (fun e=>Nat.noConfusion e) (invInject h)
theorem baseInj (ha:0≤a) (hb:0≤b) (hn:n≠0) : a^n=b^n ↔ a=b :=
  ⟨fun e=>baseInjOn hn ha hb e, fun e=>congrArg (fun a:G=>a^n) e⟩
end Strict
end Linear
end Peanlib.CloudSignedBase
