import WordPort
import Mathlib.Algebra.GroupWithZero.Associated
namespace Peanlib.CloudPrimePower
open Peanlib.CloudNatCastMapPrime
universe u
set_option linter.unusedSectionVars false
section Comm
variable {M:Type u} [CommMonoid M]
private theorem invPow (a:Mˣ) (n:Nat) : a.val^n*a.inv^n=1 := by
  refine propagate (fun n=>a.val^n*a.inv^n=1) ?_ ?_ n
  · rw [pow_zero,pow_zero,mul_one]
  · intro k ih
    rw [pow_succ,pow_succ]
    calc
      (a.val^k*a.val)*(a.inv^k*a.inv) = (a.val^k*a.inv^k)*(a.val*a.inv) := by
        rw [mul_assoc,←mul_assoc a.val (a.inv^k) a.inv,mul_comm a.val (a.inv^k),mul_assoc (a.inv^k) a.val a.inv,←mul_assoc]
      _ = 1 := by rw [ih,a.val_inv,mul_one]
private theorem prodPow (a b:M) (n:Nat) : (a*b)^n=a^n*b^n := by
  refine propagate (fun n=>(a*b)^n=a^n*b^n) ?_ ?_ n
  · rw [pow_zero,pow_zero,pow_zero,mul_one]
  · intro k ih
    rw [pow_succ,pow_succ,pow_succ,ih,mul_assoc,←mul_assoc (b^k) a b,mul_comm (b^k) a,mul_assoc a (b^k) b,←mul_assoc]
theorem assocPow {a b:M} {n:Nat} (h:Associated a b) : Associated (a^n) (b^n) := by
  obtain ⟨u,hu⟩:=h
  let v:Mˣ:=⟨u.val^n,u.inv^n,invPow u n,(mul_comm _ _).trans (invPow u n)⟩
  refine ⟨v,?_⟩
  change a^n*u.val^n=b^n
  exact (prodPow a u.val n).symm.trans (congrArg (fun z:M=>z^n) hu)
end Comm
section Zero
variable {M:Type u} [CommMonoidWithZero M]
private theorem noDvdOne {p:M} (hp:Prime p) : ¬p∣1 := by
  intro ⟨c,hc⟩
  exact hp.not_isUnit ⟨⟨p,c,hc.symm,(mul_comm c p).trans hc.symm⟩,rfl⟩
theorem dvdOfPow {p:M} (hp:Prime p) {a:M} {n:Nat} (h:p∣a^n) : p∣a := by
  have step:=propagate (fun n=>p∣a^n→p∣a) (by intro h;rw [pow_zero] at h;exact False.elim (noDvdOne hp h)) (by
    intro k ih h;rw [pow_succ] at h
    cases hp.dvd_or_dvd h with
    | inl h=>exact ih h
    | inr h=>exact h) n
  exact step h
private theorem dvdPowForward {p a:M} (h:p∣a) (n:Nat) : p∣a^(n+1) := by
  refine propagate (fun n=>p∣a^(n+1)) ?_ ?_ n
  · rw [pow_one];exact h
  · intro k ih;rw [pow_succ];exact dvd_mul_of_dvd_left ih _
theorem dvdPowIff {p:M} (hp:Prime p) {a:M} {n:Nat} (hn:n≠0) : p∣a^n↔p∣a := by
  constructor
  · exact dvdOfPow hp
  · intro h;cases n with
    | zero=>exact False.elim (hn rfl)
    | succ k=>exact dvdPowForward h k
section Cancel
variable [IsCancelMulZero M]
private theorem primeAssoc {p q:M} (hp:Prime p) (hq:Prime q) (h:p∣q) : Associated p q := by
  obtain ⟨c,hc⟩:=h
  have hprod:q∣p*c:=⟨1,by rw [mul_one,←hc]⟩
  cases hq.dvd_or_dvd hprod with
  | inl hqp=>
    obtain ⟨d,hd⟩:=hqp
    have hcd:c*d=1:=mul_left_cancel₀ hp.ne_zero (by rw [mul_one,←mul_assoc,←hc,←hd])
    exact ⟨⟨c,d,hcd,(mul_comm d c).trans hcd⟩,hc.symm⟩
  | inr hqc=>
    obtain ⟨d,hd⟩:=hqc
    have hpd:p*d=1:=mul_left_cancel₀ hq.ne_zero (by rw [mul_one,←mul_assoc,mul_comm q p,mul_assoc,←hd,←hc])
    exact False.elim (hp.not_isUnit ⟨⟨p,d,hpd,(mul_comm d p).trans hpd⟩,rfl⟩)
theorem assocOfPow {p₁ p₂:M} {k₁ k₂:Nat} (hp₁:Prime p₁) (hp₂:Prime p₂) (hk₁:0<k₁) (h:Associated (p₁^k₁) (p₂^k₂)) : Associated p₁ p₂ := by
  obtain ⟨u,hu⟩:=h
  have hd:p₁∣p₁^k₁:=by cases k₁ with
    | zero=>exact False.elim (Nat.not_lt_zero _ hk₁)
    | succ n=>exact dvdPowForward ⟨1,(mul_one p₁).symm⟩ n
  have he:p₁∣p₂^k₂:=hu▸dvd_mul_of_dvd_left hd u.val
  exact primeAssoc hp₁ hp₂ (dvdOfPow hp₁ he)
theorem assocOfPowRev {p₁ p₂:M} {k₁ k₂:Nat} (hp₁:Prime p₁) (hp₂:Prime p₂) (hk₂:0<k₂) (h:Associated (p₁^k₁) (p₂^k₂)) : Associated p₁ p₂ :=
  (assocOfPow hp₂ hp₁ hk₂ h.symm).symm
private theorem unitPower {p:M} (u:Mˣ) (hu:u.val=p) (n:Nat) : IsUnit (p^n) := by
  let v:Mˣ:=⟨u.val^n,u.inv^n,invPow u n,(mul_comm _ _).trans (invPow u n)⟩
  exact ⟨v,congrArg (fun x:M=>x^n) hu⟩
theorem primePowIff {p:M} {n:Nat} : Prime (p^n) ↔ Prime p ∧ n=1 := by
  constructor
  · intro hp
    cases n with
    | zero=>
      rw [pow_zero] at hp
      exact False.elim (hp.not_isUnit ⟨1,rfl⟩)
    | succ n=>
      cases n with
      | zero=>rw [pow_one] at hp;exact ⟨hp,rfl⟩
      | succ k=>
        have ht:p^(k+2)≠0:=hp.ne_zero
        have hq:p^(k+1)≠0:=by
          intro e;apply ht;rw [pow_succ,e,zero_mul]
        have hp0:p≠0:=by
          intro e;apply ht;rw [pow_succ,e,mul_zero]
        have hd:p^(k+2)∣p^(k+1)*p:=⟨1,by rw [mul_one];exact (pow_succ p (k+1)).symm⟩
        have he:∃ c:M,p*c=1:=by
          cases hp.dvd_or_dvd hd with
          | inl h=>
            obtain ⟨c,hc⟩:=h
            refine ⟨c,mul_left_cancel₀ hq ?_⟩
            rw [mul_one,←mul_assoc,←pow_succ,←hc]
          | inr h=>
            obtain ⟨c,hc⟩:=h
            refine ⟨p^k*c,mul_left_cancel₀ hp0 ?_⟩
            calc
              p*(p*(p^k*c)) = p*(p^k*(p*c)) := congrArg (fun z:M=>p*z) (mul_left_comm p (p^k) c)
              _ = (p*p^k)*(p*c) := (mul_assoc p (p^k) (p*c)).symm
              _ = ((p^k*p)*p)*c := by rw [mul_comm p (p^k)];exact (mul_assoc (p^k*p) p c).symm
              _ = p^(k+2)*c := by rw [←pow_succ,←pow_succ]
              _ = p*1 := hc.symm.trans (mul_one p).symm
        obtain ⟨c,hc⟩:=he
        let u:Mˣ:=⟨p,c,hc,(mul_comm c p).trans hc⟩
        exact False.elim (hp.not_isUnit (unitPower u rfl (k+2)))
  · intro ⟨hp,e⟩;rw [e,pow_one];exact hp
theorem divisorsPrimePow {p q:M} (hp:Prime p) (n:Nat) : q∣p^n ↔ ∃ i≤n, Associated q (p^i) := by
  have f:∀ n:Nat,∀ q:M,q∣p^n→∃ i≤n,Associated q (p^i) := by
    refine propagate (fun n=>∀ q:M,q∣p^n→∃ i≤n,Associated q (p^i)) ?_ ?_
    · intro q ⟨d,hd⟩
      rw [pow_zero] at hd
      refine ⟨0,Nat.le_refl 0,⟨d,q,(mul_comm d q).trans hd.symm,hd.symm⟩,?_⟩
      rw [pow_zero];exact hd.symm
    · intro n ih q ⟨d,hd⟩
      have hpd:p∣q*d:=⟨p^n,hd.symm.trans ((pow_succ p n).trans (mul_comm (p^n) p))⟩
      cases hp.dvd_or_dvd hpd with
      | inl hq=>
        obtain ⟨r,hr⟩:=hq
        have e:p^n=r*d:=mul_left_cancel₀ hp.ne_zero (by
          calc
            p*p^n=p^(n+1):=(mul_comm p (p^n)).trans (pow_succ p n).symm
            _=q*d:=hd
            _=p*(r*d):=by rw [hr,mul_assoc])
        obtain ⟨i,hi,u,hu⟩:=ih r ⟨d,e⟩
        refine ⟨i+1,Nat.succ_le_succ hi,u,?_⟩
        rw [hr,mul_assoc,hu,pow_succ,mul_comm p]
      | inr hq=>
        obtain ⟨r,hr⟩:=hq
        have e:p^n=q*r:=mul_left_cancel₀ hp.ne_zero (by
          calc
            p*p^n=p^(n+1):=(mul_comm p (p^n)).trans (pow_succ p n).symm
            _=q*d:=hd
            _=p*(q*r):=by rw [hr,mul_left_comm])
        obtain ⟨i,hi,h⟩:=ih q ⟨r,e⟩
        exact ⟨i,hi.trans (Nat.le_succ n),h⟩
  refine ⟨f n q,?_⟩
  intro ⟨i,hi,u,hu⟩
  obtain ⟨k,hk⟩:=Nat.le.dest hi
  refine ⟨u.val*p^k,?_⟩
  rw [←mul_assoc,hu,←hk,pow_add]
variable [Subsingleton Mˣ]
private theorem assocEq {a b:M} (h:Associated a b) : a=b := by
  obtain ⟨u,hu⟩:=h
  have e:u=(1:Mˣ):=Subsingleton.elim _ _
  have ec:u.val=1:=congrArg Units.val e
  exact (mul_one a).symm.trans ((congrArg (fun z:M=>a*z) ec.symm).trans hu)
theorem eqPrimePow {p₁ p₂:M} {k₁ k₂:Nat} (hp₁:Prime p₁) (hp₂:Prime p₂) (hk₁:0<k₁) (h:p₁^k₁=p₂^k₂) : p₁=p₂ :=
  assocEq (assocOfPow hp₁ hp₂ hk₁ ⟨1,(mul_one _).trans h⟩)
theorem eqPrimePowRev {p₁ p₂:M} {k₁ k₂:Nat} (hp₁:Prime p₁) (hp₂:Prime p₂) (hk₂:0<k₂) (h:p₁^k₁=p₂^k₂) : p₁=p₂ :=
  assocEq (assocOfPowRev hp₁ hp₂ hk₂ ⟨1,(mul_one _).trans h⟩)
end Cancel
end Zero
end Peanlib.CloudPrimePower
