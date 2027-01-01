import ZModUniversalCast
namespace Peanlib.CloudZModCastInjective
open Peanlib.CloudZModUniversalCast Peanlib.CloudNatCastMapPrime Peanlib.CloudIntCastArithmetic Peanlib.Compare
universe u
theorem smallDvdZero {m v:Nat} (h:v<m) (d:m∣v) : v=0 := by
  obtain ⟨k,hk⟩:=d
  refine (splitUnique (m:=m) (a:=0) (b:=k) h (Nat.lt_of_le_of_lt (Nat.zero_le _) h) ?_).2
  rw [Nat.mul_zero,Nat.zero_add,Nat.add_zero]
  exact hk
theorem castNatBoundInjective {n:Nat} {R:Type u} [Ring R] [CharP R n] {a b:Nat}
    (ha:n=0 ∨ a<n) (hb:n=0 ∨ b<n) (e:(a:R)=(b:R)) : a=b := by
  have ordered (x y:Nat) (h:x≤y) (hy:n=0 ∨ y<n) (eq:(x:R)=(y:R)) : x=y := by
    have z:((y-x:Nat):R)=0 := (nSub (R:=R) h).trans (by rw [← eq,sub_eq_add_neg,add_neg_cancel])
    have hd : n ∣ y-x := (CharP.cast_eq_zero_iff R n (y-x)).mp z
    have dz:y-x=0 := by
      cases hy with
      | inl hn =>
        obtain ⟨q,hq⟩:=hd
        exact hq.trans (congrArg (fun k=> k*q) hn |>.trans (Nat.zero_mul q))
      | inr hy => exact smallDvdZero (Nat.lt_of_le_of_lt (Nat.sub_le y x) hy) hd
    exact (congrArg (fun k=>x+k) dz).symm.trans (addSub h) |>.trans rfl
  cases Nat.le_total a b with
  | inl h=>exact ordered a b h hb e
  | inr h=>exact (ordered b a h ha e.symm).symm
theorem castInjective {n:Nat} (R:Type u) [Ring R] [CharP R n] :
    Function.Injective (zcastC n : ZMod n→R) := by
  intro a b hab
  cases n with
  | zero =>
    let : CharZero R := ⟨fun _ _ eq=>castNatBoundInjective (.inl rfl) (.inl rfl) eq⟩
    exact iInjective hab
  | succ n =>
    apply Fin.ext
    exact castNatBoundInjective (.inr a.isLt) (.inr b.isLt) hab
end Peanlib.CloudZModCastInjective
#print axioms Peanlib.CloudZModCastInjective.castNatBoundInjective
#print axioms Peanlib.CloudZModCastInjective.castInjective
