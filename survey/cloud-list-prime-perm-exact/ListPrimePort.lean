import WordPort
import Mathlib.Data.List.Prime
namespace Peanlib.CloudListPrime
open Peanlib.CloudNatCastMapPrime
universe u
set_option linter.unusedSectionVars false
variable {M:Type u} [CommMonoidWithZero M]
private theorem noDvdOne {p:M} (hp:Prime p) : ¬p∣1 := by
  intro ⟨c,hc⟩
  exact hp.not_isUnit ⟨⟨p,c,hc.symm,(mul_comm c p).trans hc.symm⟩,rfl⟩
theorem dvdProd {p:M} {L:List M} (hp:Prime p) : p∣L.prod ↔ ∃ a∈L,p∣a := by
  have h : ∀ n:Nat, ∀ l:List M,l.length=n → (p∣l.prod↔∃ a∈l,p∣a) := by
    refine propagate (fun n=>∀ l:List M,l.length=n → (p∣l.prod↔∃ a∈l,p∣a)) ?_ ?_
    · intro l hl
      cases l with
      | nil =>
        constructor
        · intro h;exact False.elim (noDvdOne hp h)
        · intro ⟨x,hm,_⟩;exact False.elim (List.not_mem_nil hm)
      | cons a t=>exact False.elim (Nat.noConfusion hl)
    · intro n ih l hl
      cases l with
      | nil=>exact False.elim (Nat.noConfusion hl)
      | cons a t=>
        have ht:=ih t (Nat.succ.inj hl)
        rw [List.prod_cons]
        constructor
        · intro h
          cases hp.dvd_or_dvd h with
          | inl e=>exact ⟨a,List.mem_cons_self,e⟩
          | inr e=>obtain ⟨b,hb,hd⟩:=ht.mp e;exact ⟨b,List.mem_cons_of_mem a hb,hd⟩
        · intro ⟨b,hb,hd⟩
          cases hb with
          | head=>exact dvd_mul_of_dvd_left hd t.prod
          | tail _ e=>exact dvd_mul_of_dvd_right (ht.mpr ⟨b,e,hd⟩) a
  exact h L.length L rfl
theorem notDvdProd {p:M} {L:List M} (hp:Prime p) (hL:∀ a∈L,¬p∣a) : ¬p∣L.prod := by
  intro h;obtain ⟨x,hx,hd⟩:=(dvdProd hp).mp h;exact hL x hx hd
section Unique
variable [IsCancelMulZero M] [Subsingleton Mˣ]
private theorem primeDvdEq {p q:M} (hp:Prime p) (hq:Prime q) (h:p∣q) : p=q := by
  obtain ⟨c,hc⟩:=h
  have hprod:q∣p*c:=⟨1,by rw [mul_one,←hc]⟩
  cases hq.dvd_or_dvd hprod with
  | inl hqp=>
    obtain ⟨d,hd⟩:=hqp
    have hcd:c*d=1:=mul_left_cancel₀ hp.ne_zero (by rw [mul_one,←mul_assoc,←hc,←hd])
    let u:Mˣ:=⟨c,d,hcd,(mul_comm d c).trans hcd⟩
    have e:u=(1:Mˣ):=Subsingleton.elim _ _
    have ec:c=1:=congrArg Units.val e
    exact (hc.trans (by rw [ec,mul_one])).symm
  | inr hqc=>
    obtain ⟨d,hd⟩:=hqc
    have hpd:p*d=1:=mul_left_cancel₀ hq.ne_zero (by rw [mul_one,←mul_assoc,mul_comm q p,mul_assoc,←hd,←hc])
    exact False.elim (hp.not_isUnit ⟨⟨p,d,hpd,(mul_comm d p).trans hpd⟩,rfl⟩)
theorem primeMem {p:M} (hp:Prime p) {L:List M} (hL:∀ q∈L,Prime q) (hpL:p∣L.prod) : p∈L := by
  obtain ⟨x,hx,hd⟩:=(dvdProd hp).mp hpL
  exact (primeDvdEq hp (hL x hx) hd).symm ▸ hx
private theorem splitMem {a:M} {l:List M} (h:a∈l) :
    ∃ t:List M, l.Perm (a::t) ∧ (∀ x∈t,x∈l) := by
  induction l with
  | nil=>exact False.elim (List.not_mem_nil h)
  | cons b l ih=>
    cases h with
    | head=>exact ⟨l,List.Perm.refl _,fun x hx=>List.mem_cons_of_mem a hx⟩
    | tail _ hm=>
      obtain ⟨t,ht,hm⟩:=ih hm
      refine ⟨b::t,(ht.cons b).trans (List.Perm.swap a b t),?_⟩
      intro x hx
      cases hx with
      | head=>exact List.mem_cons_self
      | tail _ e=>exact List.mem_cons_of_mem b (hm x e)
private theorem permProd {l t:List M} (h:l.Perm t) : l.prod=t.prod := by
  induction h with
  | nil=>rfl
  | cons x h ih=>rw [List.prod_cons,List.prod_cons,ih]
  | swap x y l=>rw [List.prod_cons,List.prod_cons,List.prod_cons,List.prod_cons,mul_left_comm]
  | trans _ _ h j=>exact h.trans j
theorem primePerm : ∀ {l₁ l₂:List M},l₁.prod=l₂.prod → (∀ p∈l₁,Prime p) → (∀ p∈l₂,Prime p) → List.Perm l₁ l₂ := by
  have h : ∀ n:Nat, ∀ (l t:List M),l.length=n → l.prod=t.prod → (∀ p∈l,Prime p) → (∀ p∈t,Prime p) → l.Perm t := by
    refine propagate (fun n=>∀ (l t:List M),l.length=n → l.prod=t.prod → (∀ p∈l,Prime p) → (∀ p∈t,Prime p) → l.Perm t) ?_ ?_
    · intro l t hn e hl ht
      cases l with
      | cons a l=>exact False.elim (Nat.noConfusion hn)
      | nil=>
        cases t with
        | nil=>exact List.Perm.nil
        | cons a t=>
          rw [List.prod_nil,List.prod_cons] at e
          have hd:a∣(1:M):=⟨t.prod,e⟩
          exact False.elim (noDvdOne (ht a List.mem_cons_self) hd)
    · intro n ih l t hn e hl ht
      cases l with
      | nil=>exact False.elim (Nat.noConfusion hn)
      | cons a l=>
        have ha:=hl a List.mem_cons_self
        have hd:a∣t.prod:=⟨l.prod,e.symm.trans List.prod_cons⟩
        obtain ⟨u,hu,hum⟩:=splitMem (primeMem ha ht hd)
        have eq:=e.trans (permProd hu)
        rw [List.prod_cons,List.prod_cons] at eq
        have el:l.prod=u.prod:=mul_left_cancel₀ ha.ne_zero eq
        have hp:=ih l u (Nat.succ.inj hn) el (fun x hx=>hl x (List.mem_cons_of_mem a hx)) (fun x hx=>ht x (hum x hx))
        exact (hp.cons a).trans hu.symm
  intro l t e hl ht
  exact h l.length l t rfl e hl ht
end Unique
end Peanlib.CloudListPrime
