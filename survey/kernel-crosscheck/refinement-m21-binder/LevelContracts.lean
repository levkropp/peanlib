import LevelBridge
import ConversionSource
open Lean4Lean RestrictedDependent
namespace SleanLevelContracts
variable {env : VEnv} {U : Nat} {G : List VExpr}
/-- The pinned upstream source-linked normalization model's successful
level_equiv preserves all universe evaluations, lowered by ordered
universe parameter position. No imported admitted uniqueness theorem. -/
theorem levelEq_sound (h : KernelLevels.levelEquiv (lower a) (lower b) = true) :
    a ≈ b := by
  apply VLevel.equiv_def.mpr
  intro ns
  rw [← eval_lower a ns,← eval_lower b ns]
  exact KernelLevels.levelEquiv_right (vals ns) h

theorem sort_sound (h : KernelLevels.levelEquiv (lower a) (lower b) = true)
    (ha : a.WF U) (hb : b.WF U) :
    env.IsDefEq U G (.sort a) (.sort b) (.sort (.succ a)) :=
  .sortDF ha hb (levelEq_sound h)

theorem prop_guard_sound (h : KernelLevels.normalizesToZero (lower a) = true) :
    a ≈ .zero := by
  apply VLevel.equiv_def.mpr
  intro ns
  rw [← eval_lower a ns]
  exact KernelLevels.normalizesToZero_right (vals ns) h

def levelsEq (as bs : List VLevel) : Bool :=
  SleanConv.pairs (fun a b => KernelLevels.levelEquiv (lower a) (lower b)) as bs

theorem levelsEq_sound (h : levelsEq as bs = true) :
    List.Forall₂ (fun a b : VLevel => a ≈ b) as bs := by
  have hp := (SleanConv.pairs_iff _ as bs).mp h
  clear h
  induction hp with
  | nil => exact .nil
  | cons hh _ ih => exact .cons (levelEq_sound hh) ih

theorem constant_sound (h : levelsEq as bs = true)
    (hc : env.constants c = some ci)
    (ha : ∀ l ∈ as, VLevel.WF U l) (hb : ∀ l ∈ bs, VLevel.WF U l)
    (arity : as.length = ci.uvars) :
    env.IsDefEq U G (.const c as) (.const c bs) (ci.type.instL as) :=
  .constDF hc ha hb arity (levelsEq_sound h)

#print axioms levelEq_sound
#print axioms sort_sound
#print axioms prop_guard_sound
#print axioms levelsEq_sound
#print axioms constant_sound
/-- Actual Rust comparison orders universe parameter Names structurally,
not by positions in a declaration. Choose its rank encoding and translate
valuations back via a left inverse. The proof does not assume the position
order coincides with the Name order. This also supports exact source
normalizer comparison where keys use rank. -/
def lowerRank (rank : Nat → Nat) : VLevel → KernelLevels.Level
  | .zero => .zero
  | .succ l => .succ (lowerRank rank l)
  | .max a b => .max (lowerRank rank a) (lowerRank rank b)
  | .imax a b => .imax (lowerRank rank a) (lowerRank rank b)
  | .param i => .param (rank i)

def rankedValues (unrank : Nat → Nat) (ns : List Nat) : KernelLevels.Values :=
  ⟨fun i => ns.getD (unrank i) 0, fun _ => 0⟩

theorem ranked_eval (rank unrank : Nat → Nat) (hInv : ∀ i < U, unrank (rank i) = i)
    (ns : List Nat) (l : VLevel) (h : l.WF U) :
    (lowerRank rank l).eval (rankedValues unrank ns) = l.eval ns := by
  induction l with
  | zero => rfl
  | param i => simp [lowerRank,rankedValues,KernelLevels.Level.eval,VLevel.eval,hInv i h]
  | succ a ih => simp [lowerRank,KernelLevels.Level.eval,VLevel.eval,ih h]
  | max a b ih1 ih2 => simp [lowerRank,KernelLevels.Level.eval,VLevel.eval,ih1 h.1,ih2 h.2]
  | imax a b ih1 ih2 =>
    simp [lowerRank,KernelLevels.Level.eval,VLevel.eval,Lean.Nat.imax,ih1 h.1,ih2 h.2]

theorem rankEq_sound (rank unrank : Nat → Nat) (hInv : ∀ i < U, unrank (rank i) = i)
    (ha : a.WF U) (hb : b.WF U)
    (h : KernelLevels.levelEquiv (lowerRank rank a) (lowerRank rank b) = true) : a ≈ b := by
  apply VLevel.equiv_def.mpr
  intro ns
  rw [← ranked_eval rank unrank hInv ns a ha,← ranked_eval rank unrank hInv ns b hb]
  exact KernelLevels.levelEquiv_right (rankedValues unrank ns) h

theorem rankedSort_sound (rank unrank : Nat → Nat) (hInv : ∀ i < U, unrank (rank i) = i)
    (ha : a.WF U) (hb : b.WF U)
    (h : KernelLevels.levelEquiv (lowerRank rank a) (lowerRank rank b) = true) :
    env.IsDefEq U G (.sort a) (.sort b) (.sort (.succ a)) :=
  .sortDF ha hb (rankEq_sound rank unrank hInv ha hb h)

#print axioms ranked_eval
#print axioms rankEq_sound
#print axioms rankedSort_sound
def rankedLevelsEq (rank : Nat → Nat) (as bs : List VLevel) : Bool :=
  SleanConv.pairs (fun a b => KernelLevels.levelEquiv (lowerRank rank a) (lowerRank rank b)) as bs

theorem rankLevelsEq_sound (rank unrank : Nat → Nat) (hInv : ∀ i < U, unrank (rank i) = i)
    (ha : ∀ l ∈ as, l.WF U) (hb : ∀ l ∈ bs, l.WF U)
    (h : rankedLevelsEq rank as bs = true) :
    List.Forall₂ (fun a b : VLevel => a ≈ b) as bs := by
  have hp := (SleanConv.pairs_iff _ as bs).mp h
  clear h
  induction hp with
  | nil => exact .nil
  | cons hh _ ih =>
    exact .cons (rankEq_sound rank unrank hInv (ha _ (by simp)) (hb _ (by simp)) hh)
      (ih (fun l hl => ha l (by simp [hl])) (fun l hl => hb l (by simp [hl])))

theorem rankedConstant_sound (rank unrank : Nat → Nat) (hInv : ∀ i < U, unrank (rank i) = i)
    (ha : ∀ l ∈ as, l.WF U) (hb : ∀ l ∈ bs, l.WF U)
    (h : rankedLevelsEq rank as bs = true) (hc : env.constants c = some ci)
    (arity : as.length = ci.uvars) :
    env.IsDefEq U G (.const c as) (.const c bs) (ci.type.instL as) :=
  .constDF hc ha hb arity (rankLevelsEq_sound rank unrank hInv ha hb h)

#print axioms rankLevelsEq_sound
#print axioms rankedConstant_sound
end SleanLevelContracts