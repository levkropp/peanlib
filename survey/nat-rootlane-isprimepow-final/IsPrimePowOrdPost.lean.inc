namespace Peanlib.Compare
open Peanlib.ValuationView

theorem ordOneAtOne (h : primeNat 2) : (1 : Nat) / Nat.pow 2 (scalarFactor 1 2) = 1 := by
  have spec : PlainJoint 2 1 0 1 := by
    refine ⟨fun _ => rfl,fun _ => rfl,rfl,?_⟩
    intro _ _ hd
    exact (by decide : (1:Nat) % 2 ≠ 0) ((dvdMod 2 1).mp hd)
  have hv : padicValNat 2 1 = 0 := (sameJoint (wholeSpec 2 1) spec).1
  unfold scalarFactor
  rw [if_pos h, hv]

instance ippOrdWitnessStable (n : Nat) :
    Stable (∃ p, primeNat p ∧ n / Nat.pow p (scalarFactor n p) = 1) := by
  by_cases he : n = 1
  · subst n
    let two : primeNat 2 := (nPrimeIff 2).mp Peanlib.Checked.nat_prime_two.exportedNegative
    exact ⟨fun _ => ⟨2,two,ordOneAtOne two⟩⟩
  · apply byBound n.succ
    intro p h
    have hb := Peanlib.Checked.scope_ipp_ordcompl_bound.exportedNegative n p he ((nPrimeIff p).mpr h.1)
      (fun e x q ev pr dv => by
        have ee := (nScalarFactorIff Peanlib.Checked.power_total.exportedNegative n p e).mp ev
        subst e
        have xx := (nPowerIff Peanlib.Checked.power_total.exportedNegative p (scalarFactor n p) x).mp pr
        subst x
        have qq := (ndivIff n (Nat.pow p (scalarFactor n p)) q).mp dv
        exact qq.trans h.2)
    exact ⟨p,Nat.lt_succ_of_le ((nleIff p n).mp hb),h⟩

end Peanlib.Compare
