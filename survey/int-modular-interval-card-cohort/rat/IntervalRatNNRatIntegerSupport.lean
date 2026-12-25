/- Axiom-free algebra for the difference of two naturals. The endpoint is
   Lean's Int with its usual addition, multiplication, order and natAbs. -/
namespace Peanis.Analysis.IntervalRatDifference
set_option backward.match.sparseCases false

abbrev value := Int.subNatNat

theorem pos (a : Nat) : value a 0 = Int.ofNat a :=
  Int.subNatNat_of_sub_eq_zero (Nat.zero_sub a)

theorem neg (a : Nat) : value 0 (a+1) = Int.negSucc a :=
  Int.subNatNat_of_sub_eq_succ rfl

theorem negative (a : Nat) : value 0 a = Int.negOfNat a := by
  cases a with
  | zero => rfl
  | succ n => exact neg n

theorem as_sub (a b : Nat) : value a b = (a : Int) - (b : Int) := by
  cases b with
  | zero => exact pos a
  | succ _ => rfl

theorem cancel (a b : Nat) : value (a+1) (b+1) = value a b := by
  unfold value Int.subNatNat
  rw [Nat.succ_sub_succ, Nat.succ_sub_succ]

theorem cancel_right (a b c : Nat) : value (a+c) (b+c) = value a b := by
  induction c with
  | zero => rfl
  | succ c ih => exact (cancel (a+c) (b+c)).trans ih

private theorem balance {P : Nat → Nat → Prop}
    (positive : ∀ a, P a 0) (negative : ∀ b, P 0 (b+1))
    (step : ∀ a b, P a b → P (a+1) (b+1)) : ∀ a b, P a b := by
  intro a
  induction a with
  | zero => intro b; cases b with
    | zero => exact positive 0
    | succ b => exact negative b
  | succ a ih => intro b; cases b with
    | zero => exact positive _
    | succ b => exact step _ _ (ih b)

theorem flip : ∀ a b, value b a = -value a b := by
  refine balance ?_ ?_ ?_
  · intro a
    rw [pos,negative]
    rfl
  · intro b
    rw [pos,neg]
    rfl
  · intro a b h
    rw [cancel,cancel,h]

private theorem addNat (c : Nat) : ∀ a b,
    value (a+c) b = value a b + Int.ofNat c := by
  refine balance ?_ ?_ ?_
  · intro a
    rw [pos,pos]
    rfl
  · intro b
    rw [neg,Nat.zero_add]
    rfl
  · intro a b h
    rw [Nat.succ_add,cancel,cancel,h]

private theorem subSucc (d : Nat) : ∀ a b,
    value a (b+(d+1)) = value a b + Int.negSucc d := by
  refine balance ?_ ?_ ?_
  · intro a
    rw [pos,Nat.zero_add]
    rfl
  · intro b
    rw [neg,Nat.succ_add,neg]
    rfl
  · intro a b h
    rw [Nat.succ_add,cancel,cancel,h]

theorem add (a b : Nat) : ∀ c d,
    value (a+c) (b+d) = value a b + value c d := by
  refine balance ?_ ?_ ?_
  · intro c
    rw [pos]
    exact addNat c a b
  · intro d
    rw [neg]
    exact subSucc d a b
  · intro c d h
    rw [Nat.add_succ,Nat.add_succ,cancel,cancel,h]

theorem scale (k : Nat) : ∀ a b,
    value (a*k) (b*k) = value a b * Int.ofNat k := by
  refine balance ?_ ?_ ?_
  · intro a
    rw [Nat.zero_mul,pos,pos]
    rfl
  · intro b
    rw [Nat.zero_mul,neg,negative]
    rfl
  · intro a b h
    rw [Nat.succ_mul,Nat.succ_mul,cancel_right,cancel,h]

private theorem mulNeg (d : Nat) : ∀ a b,
    value (b*(d+1)) (a*(d+1)) = value a b * Int.negSucc d := by
  refine balance ?_ ?_ ?_
  · intro a
    rw [Nat.zero_mul,pos,negative]
    rfl
  · intro b
    rw [Nat.zero_mul,neg,pos]
    rfl
  · intro a b h
    rw [Nat.succ_mul,Nat.succ_mul,cancel_right,cancel,h]

theorem mul (a b : Nat) : ∀ c d,
    value (a*c + b*d) (b*c + a*d) = value a b * value c d := by
  refine balance ?_ ?_ ?_
  · intro c
    rw [pos,Nat.mul_zero,Nat.mul_zero]
    exact scale c a b
  · intro d
    rw [neg,Nat.mul_zero,Nat.mul_zero,Nat.zero_add,Nat.zero_add]
    exact mulNeg d a b
  · intro c d h
    rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_succ,Nat.mul_succ,
      Nat.add_add_add_comm (a*c) a, Nat.add_add_add_comm (b*c) b,
      Nat.add_comm b a,cancel_right,cancel,h]

theorem nonneg : ∀ a b, (value a b).NonNeg ↔ b ≤ a := by
  refine balance ?_ ?_ ?_
  · intro a
    rw [pos]
    exact ⟨fun _ => Nat.zero_le _,fun _ => Int.NonNeg.mk a⟩
  · intro b
    rw [neg]
    exact ⟨(fun h => nomatch h),fun h => False.elim (Nat.not_succ_le_zero _ h)⟩
  · intro a b h
    rw [cancel]
    exact h.trans Nat.succ_le_succ_iff.symm

theorem le (a b c d : Nat) : value a b ≤ value c d ↔ a+d ≤ b+c := by
  change (value c d + -value a b).NonNeg ↔ _
  rw [← flip,← add,Nat.add_comm d a,Nat.add_comm c b]
  exact nonneg _ _

theorem eq (a b c d : Nat) : value a b = value c d ↔ a+d = b+c := by
  constructor
  · intro h
    have h₀ : value a b ≤ value a b := (le a b a b).mpr (Nat.le_of_eq (Nat.add_comm _ _))
    have hl : value a b ≤ value c d := h ▸ h₀
    have hr : value c d ≤ value a b := h ▸ h₀
    apply Nat.le_antisymm ((le _ _ _ _).mp hl)
    rw [Nat.add_comm b c,Nat.add_comm a d]
    exact (le _ _ _ _).mp hr
  · intro h
    have e := congrArg (fun u => value u (b+d)) h
    change value (a+d) (b+d) = value (b+c) (b+d) at e
    rw [cancel_right, Nat.add_comm b c, Nat.add_comm b d, cancel_right] at e
    exact e

theorem abs_le (r : Nat) : ∀ a b,
    (value a b).natAbs ≤ r ↔ a ≤ b+r ∧ b ≤ a+r := by
  refine balance ?_ ?_ ?_
  · intro a
    rw [pos,Nat.zero_add]
    exact ⟨fun h => ⟨h,Nat.zero_le _⟩,fun h => h.1⟩
  · intro b
    rw [neg,Nat.zero_add]
    exact ⟨fun h => ⟨Nat.zero_le _,h⟩,fun h => h.2⟩
  · intro a b h
    rw [cancel,Nat.succ_add,Nat.succ_add]
    exact h.trans (and_congr Nat.succ_le_succ_iff.symm Nat.succ_le_succ_iff.symm)

theorem abs_scale (x : Int) (t : Nat) : (x * (t : Int)).natAbs = x.natAbs * t := by
  cases x with
  | ofNat a => rfl
  | negSucc a =>
    change (-Int.ofNat ((a+1)*t)).natAbs = (a+1)*t
    exact Int.natAbs_neg _

end Peanis.Analysis.IntervalRatDifference

#print axioms Peanis.Analysis.IntervalRatDifference.pos
#print axioms Peanis.Analysis.IntervalRatDifference.neg
#print axioms Peanis.Analysis.IntervalRatDifference.add
#print axioms Peanis.Analysis.IntervalRatDifference.le
#print axioms Peanis.Analysis.IntervalRatDifference.scale
