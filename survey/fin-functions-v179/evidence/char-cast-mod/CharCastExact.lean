import CharCastPA
import Mathlib.Algebra.CharP.Basic
namespace Peanlib.CharCastExact
open Peanlib.Compare Peanlib.CharCastMod
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem castAddCF {R:Type u}[AddMonoidWithOne R](a b:Nat) : ((a+b:Nat):R)=(a:R)+(b:R) := by
  induction b with
  | zero=>exact (add_zero (a:R)).symm.trans (congrArg ((a:R)+·) Nat.cast_zero.symm)
  | succ b ih=>exact (AddMonoidWithOne.natCast_succ (a+b)).trans ((congrArg (·+1) ih).trans ((add_assoc _ _ _).trans (congrArg ((a:R)+·) (AddMonoidWithOne.natCast_succ b).symm)))
theorem toCast {R:Type u}[AddMonoidWithOne R](p:Nat)[CharP R p]{a b x:Nat}(h:a+x=b)(hd:p∣x) : (a:R)=(b:R) := by
  have hz:(x:R)=0:=(CharP.cast_eq_zero_iff R p x).mpr hd
  exact ((add_zero (a:R)).symm.trans (congrArg ((a:R)+·) hz.symm)).trans ((castAddCF a x).symm.trans (congrArg (fun n:Nat=>(n:R)) h))
theorem exact_natCast_eq_natCast' (R:Type u)[AddMonoidWithOne R](p:Nat)[CharP R p]{a b:Nat} : a%p=b%p→(a:R)=(b:R) := by
  intro h
  cases Nat.le_total a b with
  | inl hab=>obtain ⟨x,e⟩:=Nat.le.dest hab;exact toCast p e ((gapPA e).mp h)
  | inr hba=>obtain ⟨x,e⟩:=Nat.le.dest hba;exact (toCast p e ((gapPA e).mp h.symm)).symm

theorem exact_cast_eq_mod (R:Type u)[AddMonoidWithOne R](p:Nat)[CharP R p](a:Nat) : (a:R)=(a%p:R) := by
  apply exact_natCast_eq_natCast' R p
  cases p with
  | zero=>exact congrArg (·%0) (modZero a).symm
  | succ p=>exact (congrArg (·%p.succ) (splitNat (Nat.succ_pos p) a).symm).trans (shiftPA p.succ (a/p.succ) (a%p.succ))
theorem exact_natCast_eq_natCast_mod (R:Type u)[AddMonoidWithOne R](p:Nat)[CharP R p](a:Nat) : (a:R)=(a%p:R) := exact_cast_eq_mod R p a

theorem fromCastRight {R:Type u}[AddMonoidWithOne R][IsRightCancelAdd R](p:Nat)[CharP R p]{a b x:Nat}(e:a+x=b)(h:(a:R)=(b:R)) : p∣x := by
  apply (CharP.cast_eq_zero_iff R p x).mp
  apply add_right_cancel (b:=(a:R))
  exact ((castAddCF x a).symm.trans ((congrArg (fun n:Nat=>(n:R)) ((Nat.add_comm x a).trans e)).trans h.symm)).trans (zero_add (a:R)).symm

theorem exact_natCast_eq_natCast (R:Type u)[AddMonoidWithOne R](p:Nat)[CharP R p]{a b:Nat}[IsRightCancelAdd R] : (a:R)=(b:R) ↔ a%p=b%p := by
  constructor
  · intro h
    cases Nat.le_total a b with
    | inl hab=>obtain ⟨x,e⟩:=Nat.le.dest hab;exact (gapPA e).mpr (fromCastRight p e h)
    | inr hba=>obtain ⟨x,e⟩:=Nat.le.dest hba;exact ((gapPA e).mpr (fromCastRight p e h.symm)).symm
  · exact exact_natCast_eq_natCast' R p

theorem fromCastLeft {R:Type u}[AddMonoidWithOne R][IsLeftCancelAdd R](p:Nat)[CharP R p]{a b x:Nat}(e:a+x=b)(h:(a:R)=(b:R)) : p∣x := by
  apply (CharP.cast_eq_zero_iff R p x).mp
  apply add_left_cancel (a:=(a:R))
  exact ((castAddCF a x).symm.trans ((congrArg (fun n:Nat=>(n:R)) e).trans h.symm)).trans (add_zero (a:R)).symm

theorem exact_cast_eq_iff_mod_eq (R:Type u)[AddMonoidWithOne R](p:Nat)[CharP R p]{a b:Nat}[IsLeftCancelAdd R] : (a:R)=(b:R) ↔ a%p=b%p := by
  constructor
  · intro h
    cases Nat.le_total a b with
    | inl hab=>obtain ⟨x,e⟩:=Nat.le.dest hab;exact (gapPA e).mpr (fromCastLeft p e h)
    | inr hba=>obtain ⟨x,e⟩:=Nat.le.dest hba;exact ((gapPA e).mpr (fromCastLeft p e h.symm)).symm
  · exact exact_natCast_eq_natCast' R p

theorem exact_natCast_injOn_Iio (R:Type u)[AddMonoidWithOne R](p:Nat)[CharP R p][IsRightCancelAdd R] : ∀ ⦃a:Nat⦄,a<p→∀ ⦃b:Nat⦄,b<p→(a:R)=(b:R)→a=b :=
  fun {a} ha {b} hb hab=>boundPA ((exact_natCast_eq_natCast R p).mp hab) ha hb

theorem exact_eq (R:Type u)[AddMonoidWithOne R]{p q:Nat}(hp:CharP R p)(hq:CharP R q) : p=q := by
  have hp0 : (p:R)=0:=(@CharP.cast_eq_zero_iff R _ p hp p).mpr ⟨1,(Nat.mul_one p).symm⟩
  have hq0 : (q:R)=0:=(@CharP.cast_eq_zero_iff R _ q hq q).mpr ⟨1,(Nat.mul_one q).symm⟩
  exact antiPA ((@CharP.cast_eq_zero_iff R _ p hp q).mp hq0) ((@CharP.cast_eq_zero_iff R _ q hq p).mp hp0)
theorem exact_ofCharZero (R:Type u)[AddMonoidWithOne R][CharZero R] : CharP R 0 := by
  constructor
  intro x
  constructor
  · intro h
    have e:x=0:=CharZero.cast_injective (h.trans (Nat.cast_zero (R:=R)).symm)
    exact (zeroPA 0 x).mp ((modZero x).trans (e.trans (modZero 0).symm))
  · intro h
    have e:x=0:=(modZero x).symm.trans (((zeroPA 0 x).mpr h).trans (modZero 0))
    exact (congrArg (fun n:Nat=>(n:R)) e).trans Nat.cast_zero

theorem exact_charP_to_charZero (R:Type u)[AddGroupWithOne R][CharP R 0] : CharZero R := by
  constructor
  intro a b h
  exact (modZero a).symm.trans (((exact_natCast_eq_natCast R 0).mp h).trans (modZero b))

theorem exact_charP_zero_iff_charZero (R:Type u)[AddGroupWithOne R] : CharP R 0 ↔ CharZero R :=
  ⟨fun h=>@exact_charP_to_charZero R _ h,fun h=>@exact_ofCharZero R _ h⟩
end Peanlib.CharCastExact
#print axioms Peanlib.CharCastExact.exact_natCast_eq_natCast'
#print axioms Peanlib.CharCastExact.exact_cast_eq_mod
#print axioms Peanlib.CharCastExact.exact_natCast_eq_natCast_mod
#print axioms Peanlib.CharCastExact.exact_natCast_eq_natCast
#print axioms Peanlib.CharCastExact.exact_cast_eq_iff_mod_eq
#print axioms Peanlib.CharCastExact.exact_natCast_injOn_Iio
#print axioms Peanlib.CharCastExact.exact_eq


#print axioms Peanlib.CharCastExact.exact_ofCharZero
#print axioms Peanlib.CharCastExact.exact_charP_to_charZero
#print axioms Peanlib.CharCastExact.exact_charP_zero_iff_charZero

