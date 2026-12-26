import PadicDvdExact
import Mathlib.NumberTheory.Padics.PadicVal.Basic
namespace Peanlib.PadicDvdAliases
abbrev cleanPrime := PadicDvd.MathlibView.prime
abbrev cleanVal := PadicDvd.ValuationView.padicValNat
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384

theorem one_le_padicValNat_of_dvd {p n:Nat} [hp:Fact (cleanPrime p)] (hn:n≠0) (h:p∣n) :
    1≤cleanVal p n :=
  (@PadicDvd.StructuralExtra.exact p hp n 1 hn).mp (Eq.mp (congrArg (fun a:Nat=>a∣n) (Nat.one_mul p).symm) h)

theorem dvd_iff_padicValNat_ne_zero {p n:Nat} [hp:Fact (cleanPrime p)] (hn:n≠0) :
    (p∣n) ↔ cleanVal p n≠0 := by
  constructor
  · intro h e
    exact Nat.not_lt_zero _ (Eq.mp (congrArg (fun t:Nat=>1≤t) e) (one_le_padicValNat_of_dvd hn h))
  · intro h
    have v:1≤cleanVal p n:=Nat.pos_of_ne_zero h
    exact Eq.mp (congrArg (fun a:Nat=>a∣n) (Nat.one_mul p)) ((@PadicDvd.StructuralExtra.exact p hp n 1 hn).mpr v)

theorem pow_succ_padicValNat_not_dvd {p n:Nat} [hp:Fact (cleanPrime p)] (hn:n≠0) :
    ¬ Nat.pow p (cleanVal p n+1)∣n := by
  intro h
  exact Nat.not_succ_le_self _ ((@PadicDvd.StructuralExtra.exact p hp n (cleanVal p n+1) hn).mp h)
end Peanlib.PadicDvdAliases
#print axioms Peanlib.PadicDvdAliases.one_le_padicValNat_of_dvd
#print axioms Peanlib.PadicDvdAliases.dvd_iff_padicValNat_ne_zero
#print axioms Peanlib.PadicDvdAliases.pow_succ_padicValNat_not_dvd
