namespace Peanlib.Compare

def sizeMeasure (n : Nat) : Nat := if n=0 then 0 else n.log2.succ
abbrev nSize (n z : Nat) :=
  nPair (n=0 → z=0) ((n=0 → False) → ∀ w : Nat, nLog2 n w → z=w.succ)

theorem nSizeIff (total : ∀ a n, nEx (nTrace (fun _ x => x*a) n))
    (n z : Nat) : nSize n z ↔ z=sizeMeasure n := by
  have interp : nSize n z ↔ ((n=0 → z=0) ∧ ((n=0 → False) → ∀ w : Nat,w=Nat.log2 n → z=w.succ)) :=
    nAndIff (imp_congr Iff.rfl Iff.rfl)
      (imp_congr Iff.rfl (forall_congr' fun w => imp_congr (nLog2Iff total n w) Iff.rfl))
  constructor
  · intro h
    have hh := interp.mp h
    by_cases e:n=0
    · unfold sizeMeasure; rw [if_pos e]; exact hh.1 e
    · unfold sizeMeasure; rw [if_neg e]; exact hh.2 e _ rfl
  · intro h
    apply interp.mpr
    constructor
    · intro e
      unfold sizeMeasure at h; rw [if_pos e] at h; exact h
    · intro e w hw
      unfold sizeMeasure at h; rw [if_neg e] at h; exact h.trans (congrArg Nat.succ hw.symm)

end Peanlib.Compare
