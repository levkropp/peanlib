import WordPort
import GraphHost
import GroupPowerPort
import Mathlib.Data.Int.GCD
namespace Peanlib.CloudGcdPower
open Peanlib.CloudNatCastMapPrime Peanlib.Compare
universe u
set_option linter.unusedSectionVars false
private theorem gcdZero (b:Nat) : Nat.gcd 0 b=b := ((greatestIff 0 b b).mp ⟨dvdToZero _,dvdSelf _,fun _ _ h=>h⟩).symm
private theorem gcdStep (a b:Nat) (ha:0<a) : Nat.gcd a b=Nat.gcd (b%a) a :=
  ((greatestIff a b (Nat.gcd (b%a) a)).mp (stepGreatest ha (gcdGreatest (b%a) a))).symm
section Mono
variable {M:Type u} [Monoid M] {a:M} {m n:Nat}
private theorem modPower (hm:0<m) (ha:a^m=1) (hb:a^n=1) : a^(n%m)=1 := by
  have e:=congrArg (fun k:Nat=>a^k) (splitNat hm n)
  rw [pow_add,pow_mul,ha,one_pow,one_mul,hb] at e
  exact e
private theorem gcdBackward (a:M) (m n:Nat) (hm:a^m=1) (hn:a^n=1) : a^(Nat.gcd m n)=1 := by
  have h:∀ b:Nat,∀ m≤b,∀ n:Nat,a^m=1→a^n=1→a^(Nat.gcd m n)=1 := by
    refine propagate (fun b=>∀ m≤b,∀ n:Nat,a^m=1→a^n=1→a^(Nat.gcd m n)=1) ?_ ?_
    · intro m hm n _ hn
      have e:=Nat.le_antisymm hm (Nat.zero_le m)
      rw [e,gcdZero];exact hn
    · intro b ih m hm n h1 h2
      cases Nat.lt_or_ge m (b+1) with
      | inl hlt=>exact ih m (Nat.le_of_lt_succ hlt) n h1 h2
      | inr hge=>
        have e:=Nat.le_antisymm hm hge
        subst m
        rw [gcdStep _ _ (Nat.succ_pos b)]
        exact ih _ (Nat.le_of_lt_succ (Nat.mod_lt n (Nat.succ_pos b))) (b+1) (modPower (Nat.succ_pos b) h1 h2) h1
  exact h m m (Nat.le_refl m) n hm hn
theorem gcdPower : a^(Nat.gcd m n)=1 ↔ a^m=1 ∧ a^n=1 := by
  constructor
  · intro h
    have hg:=gcdGreatest m n
    obtain ⟨u,hu⟩:=hg.1
    obtain ⟨v,hv⟩:=hg.2.1
    exact ⟨by rw [hu,pow_mul,h,one_pow],by rw [hv,pow_mul,h,one_pow]⟩
  · intro ⟨hm,hn⟩;exact gcdBackward a m n hm hn
theorem coprimePower (h:Nat.Coprime m n) : a^m=1 ∧ a^n=1 ↔ a=1 := by
  have e:Nat.gcd m n=1:=h
  have f:=gcdPower (a:=a) (m:=m) (n:=n)
  rw [e,pow_one] at f
  exact f.symm
end Mono
section Add
variable {M:Type u} [AddMonoid M] {a:M} {m n:Nat}
private theorem modScalar (hm:0<m) (ha:m•a=0) (hb:n•a=0) : (n%m)•a=0 := by
  have e:=congrArg (fun k:Nat=>k•a) (splitNat hm n)
  rw [add_nsmul,mul_nsmul,ha,nsmul_zero,zero_add,hb] at e
  exact e
private theorem gcdScalarBackward (a:M) (m n:Nat) (hm:m•a=0) (hn:n•a=0) : (Nat.gcd m n)•a=0 := by
  have h:∀ b:Nat,∀ m≤b,∀ n:Nat,m•a=0→n•a=0→(Nat.gcd m n)•a=0 := by
    refine propagate (fun b=>∀ m≤b,∀ n:Nat,m•a=0→n•a=0→(Nat.gcd m n)•a=0) ?_ ?_
    · intro m hm n _ hn
      have e:=Nat.le_antisymm hm (Nat.zero_le m)
      rw [e,gcdZero];exact hn
    · intro b ih m hm n h1 h2
      cases Nat.lt_or_ge m (b+1) with
      | inl hlt=>exact ih m (Nat.le_of_lt_succ hlt) n h1 h2
      | inr hge=>
        have e:=Nat.le_antisymm hm hge
        subst m
        rw [gcdStep _ _ (Nat.succ_pos b)]
        exact ih _ (Nat.le_of_lt_succ (Nat.mod_lt n (Nat.succ_pos b))) (b+1) (modScalar (Nat.succ_pos b) h1 h2) h1
  exact h m m (Nat.le_refl m) n hm hn
theorem coprimeScalar (h:Nat.Coprime m n) : m•a=0 ∧ n•a=0 ↔ a=0 := by
  constructor
  · intro ⟨hm,hn⟩
    have e:Nat.gcd m n=1:=h
    have r:=gcdScalarBackward a m n hm hn
    rw [e,one_nsmul] at r;exact r
  · intro ha;rw [ha,nsmul_zero,nsmul_zero];exact ⟨rfl,rfl⟩
end Add
section Group
variable {M:Type u} [g:Group M] {a:M} {m n:Int}
local instance cleanD : DivInvMonoid M := g.toDivInvMonoid
local instance cleanM : Monoid M := cleanD.toMonoid
local instance cleanInv : Inv M := cleanD.toInv
local instance cleanOne : One M := cleanM.toMulOneClass.toOne
private theorem invEqOne (x:M) : x⁻¹=1↔x=1 := by
  constructor
  · intro h;have e:=g.inv_mul_cancel x;rw [h,one_mul] at e;exact e
  · intro h;rw [h];have e:=g.inv_mul_cancel (1:M);rw [mul_one] at e;exact e
private theorem signedPowerEq (a:M) (k:Int) : a^k=1 ↔ a^k.natAbs=1 := by
  cases k with
  | ofNat t=>
    change a^(t:Int)=1↔a^t=1
    rw [Peanlib.CloudGroupPower.natCastZPower]
  | negSucc t=>rw [Peanlib.CloudGroupPower.negSuccZPower];exact invEqOne _
theorem intGcdPower : a^(Int.gcd m n)=1 ↔ a^m=1 ∧ a^n=1 := by
  change a^(Nat.gcd m.natAbs n.natAbs)=1 ↔ a^m=1 ∧ a^n=1
  constructor
  · intro h;obtain ⟨hm,hn⟩:=gcdPower.mp h;exact ⟨(signedPowerEq a m).mpr hm,(signedPowerEq a n).mpr hn⟩
  · intro ⟨hm,hn⟩;exact gcdPower.mpr ⟨(signedPowerEq a m).mp hm,(signedPowerEq a n).mp hn⟩
end Group
end Peanlib.CloudGcdPower
