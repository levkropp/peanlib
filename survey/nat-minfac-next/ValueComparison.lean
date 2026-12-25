import Spec
namespace Peanlib.ValuationView
open Peanlib.Compare

def PlainJoint (p n e q : Nat) : Prop := (p ≤ 1 → e = 0) ∧ (n = 0 → e = 0) ∧
  (p^e*q = n) ∧ (1 < p → n ≠ 0 → ¬p ∣ q)

theorem wholeSpec (p n : Nat) : PlainJoint p n (padicValNat p n) (divMaxPow n p) := by
  unfold padicValNat divMaxPow
  by_cases h : 1 < p ∧ n ≠ 0
  · rw [maxPowDvdDiv.eq_1, dif_pos h]
    have step := goSpec n p h
    exact ⟨fun small => False.elim (Nat.not_lt_of_ge small h.1),fun zero => False.elim (h.2 zero),step.1, fun _ _ => step.2⟩
  · rw [maxPowDvdDiv.eq_1, dif_neg h]
    exact ⟨fun _ => rfl,fun _ => rfl,Nat.one_mul n,fun big nonzero => False.elim (h ⟨big,nonzero⟩)⟩

theorem powAdd (p a b : Nat) : p^(a+b) = p^a*p^b := by
  induction b with
  | zero => exact (Nat.mul_one _).symm
  | succ k ih =>
    rw [Nat.add_succ,Nat.pow_succ,Nat.pow_succ,ih,mulAssoc]

theorem exponentLe {p n e q f r : Nat} (hp : 1 < p)
    (he : p^e*q = n) (hf : p^f*r = n) (hr : ¬p ∣ r) : e ≤ f := by
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨k,hk⟩ := Nat.le.dest h
  have hp0 := Nat.lt_trans Nat.zero_lt_one hp
  have hmul : p^f * (p*(p^k*q)) = p^f*r := calc
    _ = ((p^f*p)*p^k)*q := by rw [mulAssoc (p^f*p) (p^k) q, mulAssoc (p^f) p (p^k*q)]
    _ = p^e*q := by rw [← Nat.pow_succ, ← powAdd, hk]
    _ = n := he
    _ = p^f*r := hf.symm
  exact hr ⟨p^k*q,(mulCancel (Nat.pow_pos hp0) hmul).symm⟩

theorem sameJoint {p n e q f r : Nat} (h : PlainJoint p n e q) (g : PlainJoint p n f r) : e = f ∧ q = r := by
  by_cases small : p ≤ 1
  · have e0 := h.1 small
    have f0 := g.1 small
    subst e; subst f
    exact ⟨rfl, ((Nat.one_mul q).symm.trans (h.2.2.1.trans (g.2.2.1.symm.trans (Nat.one_mul r))))⟩
  · by_cases hn : n = 0
    · have e0 := h.2.1 hn
      have f0 := g.2.1 hn
      subst e; subst f
      exact ⟨rfl, ((Nat.one_mul q).symm.trans (h.2.2.1.trans (g.2.2.1.symm.trans (Nat.one_mul r))))⟩
    · have hp := Nat.lt_of_not_ge small
      have e0 := Nat.le_antisymm (exponentLe hp h.2.2.1 g.2.2.1 (g.2.2.2 hp hn))
        (exponentLe hp g.2.2.1 h.2.2.1 (h.2.2.2 hp hn))
      subst f
      exact ⟨rfl,mulCancel (Nat.pow_pos (Nat.lt_trans Nat.zero_lt_one hp)) (h.2.2.1.trans g.2.2.1.symm)⟩

abbrev nProduct (p n e q : Nat) := nEx fun u => nPair (nTrace (fun _ x => x*p) e u) (u*q=n)
abbrev nJoint (p n e q : Nat) := nPair (nle p 1 → e=0) (nPair (n=0 → e=0)
  (nPair (nProduct p n e q) (nle 2 p → (n=0 → False) → nDvd p q → False)))
abbrev nVal (p n e : Nat) := nEx fun q => nJoint p n e q
abbrev nStrip (n p q : Nat) := nEx fun e => nJoint p n e q

theorem nProductIff (total : ∀ a n, nEx (nTrace (fun _ x => x*a) n)) (p n e q : Nat) : nProduct p n e q ↔ p^e*q=n := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro no
    apply h
    intro u hu
    apply hu
    intro htrace he
    have eq := (nPowerIff total _ _ _).mp htrace
    exact no (eq ▸ he)
  · intro he no
    apply no (p^e)
    intro k
    exact k ((nPowerIff total _ _ _).mpr rfl) he

theorem nJointIff (total : ∀ a n, nEx (nTrace (fun _ x => x*a) n)) (p n e q : Nat) : nJoint p n e q ↔ PlainJoint p n e q :=
  nAndIff (imp_congr (nleIff p 1) Iff.rfl) (nAndIff Iff.rfl
    (nAndIff (nProductIff total p n e q) (imp_congr (nltIff 1 p) (imp_congr Iff.rfl (imp_congr (nDvdIff p q) Iff.rfl)))))

theorem nValIff (total : ∀ a n, nEx (nTrace (fun _ x => x*a) n)) (p n e : Nat) : nVal p n e ↔ e = padicValNat p n := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro no
    apply h
    intro q hq
    exact no (sameJoint ((nJointIff total p n e q).mp hq) (wholeSpec p n)).1
  · intro eq no
    subst e
    exact no (divMaxPow n p) ((nJointIff total _ _ _ _).mpr (wholeSpec p n))

theorem nStripIff (total : ∀ a n, nEx (nTrace (fun _ x => x*a) n)) (n p q : Nat) : nStrip n p q ↔ q = divMaxPow n p := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro no
    apply h
    intro e he
    exact no (sameJoint ((nJointIff total p n e q).mp he) (wholeSpec p n)).2
  · intro eq no
    subst q
    exact no (padicValNat p n) ((nJointIff total _ _ _ _).mpr (wholeSpec p n))

end Peanlib.ValuationView
#print axioms Peanlib.ValuationView.wholeSpec
#print axioms Peanlib.ValuationView.sameJoint
#print axioms Peanlib.ValuationView.nValIff
#print axioms Peanlib.ValuationView.nStripIff
