import Lean.Util.CollectAxioms
import Mathlib.Data.Ordmap.Invariants
import Replay
namespace Peanlib.Compare
set_option genInjectivity false

def delta (x y : Nat) : Nat := x - y + (y - x)
def below (a b : Nat) : Prop := ∃ k : Nat, a + k = b
def gap (a b z : Nat) : Prop := (a + z = b → False) → b + z = a

theorem leIff (x y : Nat) : below x y ↔ x ≤ y :=
  ⟨fun ⟨_, e⟩ => Nat.le.intro e, Nat.le.dest⟩

theorem ltIff (x y : Nat) : below x.succ y ↔ x < y :=
  leIff _ _

theorem dvdIff (x y : Nat) : (∃ z : Nat, x * z = y) ↔ x ∣ y :=
  ⟨fun ⟨z,e⟩ => ⟨z,e.symm⟩, fun ⟨z,e⟩ => ⟨z,e.symm⟩⟩

theorem biIff {P Q R S : Prop} (h : P ↔ R) (k : Q ↔ S) :
    ((P → Q) ∧ (Q → P)) ↔ (R ↔ S) :=
  ⟨fun f => ⟨(imp_congr h k).mp f.1, (imp_congr k h).mp f.2⟩,
   fun f => ⟨(imp_congr h k).mpr f.mp, (imp_congr k h).mpr f.mpr⟩⟩

theorem orIff (em : ∀ P : Prop, P ∨ ¬P) {P Q R S : Prop} (h : P ↔ R) (k : Q ↔ S) :
    ((P → False) → Q) ↔ (R ∨ S) :=
  ⟨fun f => (em P).elim (fun p => .inl (h.mp p)) (fun n => .inr (k.mp (f n))),
   fun f n => f.elim (fun r => False.elim (n (h.mpr r))) k.mpr⟩

-- Prove these calculations from the recursion equations to avoid
-- importing extensionality through simplification lemmas.
theorem subZero {x y : Nat} (h : x ≤ y) : x - y = 0 := by
  induction x generalizing y with
  | zero => exact Nat.zero_sub _
  | succ x ih =>
    cases y with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ y => exact (Nat.succ_sub_succ x y).trans (ih (Nat.le_of_succ_le_succ h))

theorem undo (x z : Nat) : x + z - x = z := by
  induction x with
  | zero => exact Nat.zero_add z
  | succ x ih =>
    exact (congrArg (fun a => a - x.succ) (Nat.succ_add x z)).trans
      ((Nat.succ_sub_succ (x + z) x).trans ih)

theorem readSub {x y z : Nat} (h : x + z = y) : z = y - x :=
  (undo x z).symm.trans (congrArg (fun a => a - x) h)

theorem addSub {x y : Nat} (h : x ≤ y) : x + (y - x) = y :=
  let ⟨_,h⟩ := Nat.le.dest h
  (congrArg (fun a => x + a) (readSub h)).symm.trans h

theorem subIff (x y z : Nat) :
    ((below y x → y + z = x) ∧ (below x y → z = 0)) ↔ z = x - y := by
  constructor
  · intro h
    exact (Nat.le_total y x).elim
      (fun g => readSub (h.1 (Nat.le.dest g)))
      (fun g => (h.2 (Nat.le.dest g)).trans (subZero g).symm)
  · intro h
    subst z
    exact ⟨fun g => addSub ((leIff _ _).mp g), fun g => subZero ((leIff _ _).mp g)⟩

theorem distIff (x y z : Nat) : gap x y z ↔ z = delta x y := by
  constructor
  · intro h
    by_cases f : x + z = y
    · have e := subZero (Nat.le.intro f)
      exact (readSub f).trans ((Nat.zero_add _).symm.trans
        (congrArg (fun a => a + (y - x)) e.symm))
    · have g := h f
      exact (readSub g).trans (congrArg (fun a => (x - y) + a) (subZero (Nat.le.intro g)).symm)
  · intro h
    subst z
    intro f
    cases Nat.le_total x y with
    | inl le =>
      have e : delta x y = y - x :=
        (congrArg (fun a => a + (y - x)) (subZero le)).trans (Nat.zero_add _)
      exact False.elim (f ((congrArg (fun a => x + a) e).trans (addSub le)))
    | inr le =>
      have e : delta x y = x - y := congrArg (fun a => (x - y) + a) (subZero le)
      exact (congrArg (fun a => y + a) e).trans (addSub le)

theorem minRight {x y : Nat} (g : y ≤ x) : min x y = y := by
  by_cases h : x ≤ y
  · exact (Nat.min_eq_left h).trans (Nat.le_antisymm h g)
  · exact if_neg h

theorem maxLeft {x y : Nat} (g : y ≤ x) : max x y = x := by
  by_cases h : x ≤ y
  · exact (Nat.max_eq_right h).trans (Nat.le_antisymm g h)
  · exact if_neg h

theorem minIff (x y z : Nat) :
    ((below x y → z = x) ∧ (below y x → z = y)) ↔ z = min x y := by
  constructor
  · intro h
    exact (Nat.le_total x y).elim
      (fun g => (h.1 (Nat.le.dest g)).trans (Nat.min_eq_left g).symm)
      (fun g => (h.2 (Nat.le.dest g)).trans (minRight g).symm)
  · intro h
    exact ⟨fun g => h.trans (Nat.min_eq_left ((leIff _ _).mp g)),
           fun g => h.trans (minRight ((leIff _ _).mp g))⟩

theorem maxIff (x y z : Nat) :
    ((below x y → z = y) ∧ (below y x → z = x)) ↔ z = max x y := by
  constructor
  · intro h
    exact (Nat.le_total x y).elim
      (fun g => (h.1 (Nat.le.dest g)).trans (Nat.max_eq_right g).symm)
      (fun g => (h.2 (Nat.le.dest g)).trans (maxLeft g).symm)
  · intro h
    exact ⟨fun g => h.trans (Nat.max_eq_right ((leIff _ _).mp g)),
           fun g => h.trans (maxLeft ((leIff _ _).mp g))⟩

-- These statements use the unconditional negative export. Recover only
-- the specific decidable facts needed for this arithmetic fragment.
def nle (x y : Nat) : Prop := (∀ k : Nat, x + k = y → False) → False

theorem nleIff (x y : Nat) : nle x y ↔ x ≤ y :=
  ⟨fun h => Decidable.byContradiction (fun bad => h (fun _ e => bad (Nat.le.intro e))),
   fun h bad => let ⟨k,e⟩ := Nat.le.dest h; bad k e⟩

theorem nltIff (x y : Nat) : nle x.succ y ↔ x < y := nleIff _ _

theorem nside (x y a b c d : Nat) :
    (((nle x y → a = b) → (nle y x → c = d) → False) → False) ↔
      ((below x y → a = b) ∧ (below y x → c = d)) := by
  have xy := (nleIff x y).trans (leIff x y).symm
  have yx := (nleIff y x).trans (leIff y x).symm
  exact ⟨fun k => ⟨fun h => Decidable.byContradiction (fun f => k (fun p _ => f (p (xy.mpr h)))),
                    fun h => Decidable.byContradiction (fun f => k (fun _ q => f (q (yx.mpr h))))⟩,
         fun k f => f (fun h => k.1 (xy.mp h)) (fun h => k.2 (yx.mp h))⟩

theorem nsubIff (x y z : Nat) :
    (((nle y x → y + z = x) → (nle x y → z = 0) → False) → False) ↔ z = x - y :=
  (nside _ _ _ _ _ _).trans (subIff x y z)

theorem nminIff (x y z : Nat) :
    (((nle x y → z = x) → (nle y x → z = y) → False) → False) ↔ z = min x y :=
  (nside _ _ _ _ _ _).trans (minIff x y z)

theorem nmaxIff (x y z : Nat) :
    (((nle x y → z = y) → (nle y x → z = x) → False) → False) ↔ z = max x y :=
  (nside _ _ _ _ _ _).trans (maxIff x y z)

-- Quotients and remainders. The fuel arguments in the two Lean
-- definitions decrease in lockstep, so we can reason about both at once.
theorem splitFuel (m : Nat) (hm : 0 < m) (fuel n : Nat) (hn : n < fuel) :
    m * Nat.div.go m hm fuel n hn + Nat.modCore.go m hm fuel n hn = n := by
  induction fuel generalizing n with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ k ih =>
    rw [Nat.div.go, Nat.modCore.go]
    by_cases h : m ≤ n
    · rw [dif_pos h, dif_pos h, Nat.mul_succ, Nat.add_comm (_ * _), Nat.add_assoc]
      exact (congrArg (fun r => m + r) (ih _ (Nat.div_rec_fuel_lemma hm h hn))).trans (addSub h)
    · rw [dif_neg h, dif_neg h]
      exact Nat.zero_add _

theorem splitCore {m : Nat} (hm : 0 < m) (n : Nat) :
    m * (n / m) + Nat.modCore n m = n := by
  change m * Nat.div n m + Nat.modCore n m = n
  unfold Nat.div Nat.modCore
  rw [dif_pos hm, dif_pos hm]
  exact splitFuel m hm _ n _

theorem remSmall {m n : Nat} (h : n < m) : Nat.modCore n m = n := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le n) h
  unfold Nat.modCore
  rw [dif_pos hm, Nat.modCore.go, dif_neg (Nat.not_le_of_lt h)]

theorem splitNat {m : Nat} (hm : 0 < m) (n : Nat) :
    m * (n / m) + n % m = n := by
  have e : n % m = Nat.modCore n m := by
    cases n with
    | zero => exact (remSmall hm).symm
    | succ n =>
      change (if m ≤ n.succ then Nat.modCore n.succ m else n.succ) = _
      by_cases h : m ≤ n.succ
      · exact if_pos h
      · exact (if_neg h).trans (remSmall (Nat.lt_of_not_ge h)).symm
  exact (congrArg (fun r => m * (n / m) + r) e).trans (splitCore hm n)

theorem byZero (n : Nat) : n / 0 = 0 := by
  change Nat.div n 0 = _
  unfold Nat.div
  exact dif_neg (Nat.not_lt_zero _)

theorem modZero (n : Nat) : n % 0 = n := by
  cases n with
  | zero => rfl
  | succ n =>
    change (if 0 ≤ n.succ then Nat.modCore n.succ 0 else n.succ) = n.succ
    unfold Nat.modCore
    rw [if_pos (Nat.zero_le _), dif_neg (Nat.not_lt_zero _)]

theorem smaller {m a b r s : Nat} (hlt : a < b) (h : r < m) :
    m * a + r < m * b + s :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left h (m * a))
    (Nat.le_trans (Nat.mul_le_mul_left m hlt) (Nat.le_add_right _ _))

theorem splitUnique {m a b r s : Nat} (hr : r < m) (hs : s < m)
    (he : m * a + r = m * b + s) : a = b ∧ r = s := by
  have eq : a = b := by
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge (Nat.le_of_eq he) (smaller h hs))
    · exact Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge (Nat.le_of_eq he.symm) (smaller h hr))
  subst b
  exact ⟨rfl,(readSub he).trans (undo _ _)⟩
-- Decide divisibility via the remainder, without an axiom-dependent
-- decision instance. The zero-divisor case is included.
theorem dvdMod (m n : Nat) : m ∣ n ↔ n % m = 0 := by
  constructor
  · rintro ⟨q,hq⟩
    cases m with
    | zero => exact (modZero n).trans (hq.trans (Nat.zero_mul q))
    | succ m =>
      have h := Nat.succ_pos m
      exact (splitUnique (Nat.mod_lt n h) h ((splitNat h n).trans hq)).2
  · intro e
    cases m with
    | zero => exact ⟨0,(modZero n).symm.trans e⟩
    | succ m =>
      exact ⟨n / m.succ,(splitNat (Nat.succ_pos m) n).symm.trans (congrArg (_ + ·) e)⟩

class Stable (P : Prop) : Prop where
  take : (¬¬P) → P

instance eqStable (a b : Nat) : Stable (a = b) := ⟨Decidable.byContradiction⟩
instance ltStable (a b : Nat) : Stable (a < b) := ⟨Decidable.byContradiction⟩
instance leStable (a b : Nat) : Stable (a ≤ b) := ⟨Decidable.byContradiction⟩
instance notStable (p : Prop) : Stable (¬p) := ⟨fun h p => h (fun no => no p)⟩
instance falseStable : Stable False := ⟨fun h => h id⟩
instance dvdStable (a b : Nat) : Stable (a ∣ b) :=
  ⟨fun h => (dvdMod a b).mpr (Decidable.byContradiction fun k => h (fun p => k ((dvdMod _ _).mp p)))⟩
instance impStable {P Q : Prop} [Stable Q] : Stable (P → Q) :=
  ⟨fun h p => Stable.take fun f => h (fun k => f (k p))⟩
instance allStable {P : Nat → Prop} [∀ n, Stable (P n)] : Stable (∀ n, P n) :=
  ⟨fun h n => Stable.take fun f => h (fun k => f (k n))⟩
instance andStable {P Q : Prop} [Stable P] [Stable Q] : Stable (P ∧ Q) :=
  ⟨fun h => ⟨Stable.take fun f => h fun t => f t.1, Stable.take fun f => h fun t => f t.2⟩⟩
instance iffStable {P Q : Prop} [Stable P] [Stable Q] : Stable (P ↔ Q) :=
  ⟨fun h => ⟨fun p => Stable.take fun f => h fun t => f (t.mp p),
              fun q => Stable.take fun f => h fun t => f (t.mpr q)⟩⟩

theorem nDvdIff (a b : Nat) :
    ((∀ k : Nat, a * k = b → False) → False) ↔ a ∣ b :=
  ⟨fun k => Stable.take (fun f => k fun t h => f ⟨t,h.symm⟩),
   fun ⟨t,h⟩ k => k t h.symm⟩

theorem nAndIff {P Q R S : Prop} [Stable R] [Stable S] (a : P ↔ R) (b : Q ↔ S) :
    ((P → Q → False) → False) ↔ R ∧ S :=
  ⟨fun h => ⟨Stable.take fun k => h fun p _ => k (a.mp p),
             Stable.take fun k => h fun _ q => k (b.mp q)⟩,
   fun h k => k (a.mpr h.1) (b.mpr h.2)⟩

theorem nBiIff {P Q R S : Prop} [Stable R] [Stable S] (a : P ↔ R) (b : Q ↔ S) :
    (((P → Q) → (Q → P) → False) → False) ↔ (R ↔ S) :=
  (nAndIff (imp_congr a b) (imp_congr b a)).trans
    ⟨fun ⟨r,s⟩ => ⟨r,s⟩,fun h => ⟨h.mp,h.mpr⟩⟩

class Splits (P : Prop) : Prop where
  split : P ∨ ¬P

instance splitEq (a b : Nat) : Splits (a = b) := ⟨Decidable.em _⟩
instance splitLt (a b : Nat) : Splits (a < b) := ⟨Decidable.em _⟩
instance splitLe (a b : Nat) : Splits (a ≤ b) := ⟨Decidable.em _⟩
instance splitDvd (a b : Nat) : Splits (a ∣ b) :=
  ⟨(Decidable.em (b % a = 0)).elim
    (fun e => Or.inl ((dvdMod a b).mpr e))
    (fun e => Or.inr (fun h => e ((dvdMod a b).mp h)))⟩
instance orStable {P Q : Prop} [Splits P] [Stable Q] : Stable (P ∨ Q) :=
  ⟨fun h => Splits.split.elim Or.inl
    (fun f => Or.inr (Stable.take fun k => h (fun x => x.elim f k)))⟩

theorem nOrIff {P Q R S : Prop} [Splits R] (a : P ↔ R) (b : Q ↔ S) :
    ((P → False) → Q) ↔ (R ∨ S) :=
  ⟨fun h => Splits.split.elim Or.inl (fun e => Or.inr (b.mp (h fun p => e (a.mp p)))),
   fun h f => h.elim (fun r => False.elim (f (a.mpr r))) b.mpr⟩

theorem shifted {m : Nat} (h : 0 < m) (n u : Nat) :
    m * (u + n / m) + n % m = n + m * u :=
  (congrArg (· + n % m) (Nat.mul_add m u (n / m))).trans
    ((Nat.add_assoc _ _ _).trans ((congrArg (m*u + ·) (splitNat h n)).trans (Nat.add_comm _ _)))

theorem readBalanced {m a b u v : Nat} (h : a + m * u = b + m * v) :
    a % m = b % m := by
  cases m with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_mul] at h
    exact (modZero a).trans (h.trans (modZero b).symm)
  | succ m =>
    have p := Nat.succ_pos m
    exact (splitUnique (Nat.mod_lt a p) (Nat.mod_lt b p)
      ((shifted p a u).trans (h.trans (shifted p b v).symm))).2

theorem writeBalanced {m a b : Nat} (h : a % m = b % m) :
    a + m * (b / m) = b + m * (a / m) := by
  cases m with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_mul]
    exact (modZero a).symm.trans (h.trans (modZero b))
  | succ m =>
    have p := Nat.succ_pos m
    rw [← shifted p a, ← shifted p b, Nat.add_comm (b / m.succ), h]

abbrev sameMod (m a b : Nat) := a % m = b % m

theorem nModEqIff (m a b : Nat) :
    ((∀ u : Nat, ((∀ v : Nat, a + m * u = b + m * v → False) → False) → False) → False)
       ↔ a % m = b % m :=
  ⟨fun h => Decidable.byContradiction (fun bad => h fun _ k => k fun _ e => bad (readBalanced e)),
   fun e bad => bad (b / m) (fun k => k (a / m) (writeBalanced e))⟩

def nRem (a m r : Nat) : Prop :=
  ((m = 0 → r = a) →
    (nle 1 m → ((nle r.succ m → ((∀ q : Nat, m * q + r = a → False) → False) → False) → False)) →
    False) → False

theorem nmodIff (a m r : Nat) : nRem a m r ↔ r = a % m := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro bad
    apply h
    intro hz hp
    cases m with
    | zero => exact bad ((hz rfl).trans (modZero a).symm)
    | succ m =>
      have p := Nat.succ_pos m
      apply hp ((nltIff _ _).mpr p)
      intro hr ex
      apply ex
      intro q e
      exact bad (splitUnique ((nltIff _ _).mp hr) (Nat.mod_lt a p) (e.trans (splitNat p a).symm)).2
  · intro h
    subst r
    intro k
    apply k
    · intro e; subst m; exact modZero a
    · intro hm deny
      have p := (nltIff 0 m).mp hm
      exact deny ((nltIff _ _).mpr (Nat.mod_lt a p)) (fun no => no (a / m) (splitNat p a))

def nQuot (a m q : Nat) : Prop :=
  ((m = 0 → q = 0) →
    (nle 1 m → ((∀ r : Nat, ((nle r.succ m → m * q + r = a → False) → False) → False) → False)) →
    False) → False

theorem ndivIff (a m q : Nat) : nQuot a m q ↔ q = a / m := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro bad
    apply h
    intro hz hp
    cases m with
    | zero => exact bad ((hz rfl).trans (byZero a).symm)
    | succ m =>
      have p := Nat.succ_pos m
      apply hp ((nltIff _ _).mpr p)
      intro r hr
      apply hr
      intro lt e
      exact bad (splitUnique ((nltIff _ _).mp lt) (Nat.mod_lt a p) (e.trans (splitNat p a).symm)).1
  · intro h
    subst q
    intro k
    apply k
    · intro e; subst m; exact byZero a
    · intro hm deny
      have p := (nltIff 0 m).mp hm
      exact deny (a % m) (fun no => no ((nltIff _ _).mpr (Nat.mod_lt a p)) (splitNat p a))

theorem mulAssoc (a b c : Nat) : a * b * c = a * (b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ b, Nat.mul_add, ih]

end Peanlib.Compare

namespace Peanlib.OrdnodePA
open Peanlib.Compare Ordnode
universe u
abbrev Cert := (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (n0 + n1))) → False)) → False))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → (((∀ n1 : Nat, (((n0 + n1) = ((Nat.succ (Nat.succ (Nat.succ 0))) * 0)) → False)) → False) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)) + n2) = n0) → False)) → False) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((n0 + n1) + n3) = (Nat.succ 0)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (n0 + n2)) → False)) → False) → ((∀ n3 : Nat, (((n0 + n3) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((n0 + n3) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)) → False)) → False) → ((∀ n3 : Nat, (((n0 + n3) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((n0 + n2) + n3) = (Nat.succ 0)) → False)) → False) → ((∀ n3 : Nat, ((((n0 + n1) + n3) = (Nat.succ 0)) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((n2 + n3) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n0)) → False)) → False) → ((∀ n3 : Nat, (((n1 + n3) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n0)) → False)) → False)))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((n0 + 0) + n1) = (Nat.succ 0)) → False)) → False) → ((∀ n1 : Nat, (((n0 + n1) = (Nat.succ 0)) → False)) → False))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 + n1) = ((Nat.succ (Nat.succ (Nat.succ 0))) * 0)) → False)) → False) → ((∀ n1 : Nat, (((n0 + n1) = (Nat.succ 0)) → False)) → False))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 + n1) = (Nat.succ 0)) → False)) → False) → ((∀ n1 : Nat, ((((n0 + 0) + n1) = (Nat.succ 0)) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((n0 = (Nat.succ (n1 + n2))) → ((n1 = n3) → ((n2 = n4) → (n0 = (Nat.succ (n3 + n4))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((Nat.succ ((Nat.succ (n0 + n1)) + n2)) = (((n0 + n1) + n2) + (Nat.succ (Nat.succ 0))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((Nat.succ (n0 + (Nat.succ (n1 + n2)))) = (((n0 + n1) + n2) + (Nat.succ (Nat.succ 0))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((n2 = (Nat.succ (n3 + n4))) → ((Nat.succ ((Nat.succ (n0 + n3)) + (Nat.succ (n4 + n1)))) = (((n0 + n2) + n1) + (Nat.succ (Nat.succ 0)))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)
theorem positive (c:Cert) (l r:Nat) : 0<l+r+1 := (nltIff _ _).mp (fun no=>c (fun law _=>law l r no))
theorem notZero (c:Cert) (s:Nat) (h:1≤s) (g:s≤3*0) : False := c (fun _ rest=>rest (fun law _=>law s ((nleIff _ _).mpr h) ((nleIff _ _).mpr g)))
theorem deltaBad (c:Cert) (a b:Nat) (h:3*a<b) (g:3*b<a) : False := c (fun _ rest=>rest (fun _ rest=>rest (fun law _=>law a b ((nltIff _ _).mpr h) ((nltIff _ _).mpr g))))
theorem upSmall (c:Cert) (l r₁ r₂:Nat) (h:r₁≤r₂) (g:l+r₁≤1) (k:1<l+r₂) : l≤3*r₂ := (nleIff _ _).mp (fun no=>c (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun law _=>law l r₁ r₂ ((nleIff _ _).mpr h) ((nleIff _ _).mpr g) ((nltIff _ _).mpr k) no)))))
theorem upLarge (c:Cert) (l r₁ r₂:Nat) (h:r₁≤r₂) (g:l≤3*r₁) : l≤3*r₂ := (nleIff _ _).mp (fun no=>c (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun law _=>law l r₁ r₂ ((nleIff _ _).mpr h) ((nleIff _ _).mpr g) no))))))
theorem downSmall (c:Cert) (l r₁ r₂:Nat) (h:r₁≤r₂) (g:l+r₂≤1) : l+r₁≤1 := (nleIff _ _).mp (fun no=>c (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun law _=>law l r₁ r₂ ((nleIff _ _).mpr h) ((nleIff _ _).mpr g) no)))))))
theorem downLarge (c:Cert) (l r₁ r₂:Nat) (h:r₁≤r₂) (g:r₂≤3*l) : r₁≤3*l := (nleIff _ _).mp (fun no=>c (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun law _=>law l r₁ r₂ ((nleIff _ _).mpr h) ((nleIff _ _).mpr g) no))))))))
theorem zeroSmall (c:Cert) (l:Nat) (h:l+0≤1) : l≤1 := (nleIff _ _).mp (fun no=>c (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun law _=>law l ((nleIff _ _).mpr h) no)))))))))
theorem zeroLarge (c:Cert) (l:Nat) (h:l≤3*0) : l≤1 := (nleIff _ _).mp (fun no=>c (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun law _=>law l ((nleIff _ _).mpr h) no))))))))))
theorem zeroBack (c:Cert) (l:Nat) (h:l≤1) : l+0≤1 := (nleIff _ _).mp (fun no=>c (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun law _=>law l ((nleIff _ _).mpr h) no)))))))))))
theorem sumComm (c:Cert) (l r:Nat) : l+r=r+l := Decidable.byContradiction (fun no=>c (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun law _=>no (law l r)))))))))))))
theorem cacheTransport (c:Cert) (s l r a b:Nat) (h:s=l+r+1) (e:l=a) (g:r=b) : s=a+b+1 := Decidable.byContradiction (fun no=>c (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun law _=>no (law s l r a b h e g))))))))))))))
theorem leftSize (c:Cert) (l m r:Nat) : (l+m+1)+r+1=l+m+r+2 := Decidable.byContradiction (fun no=>c (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun law _=>no (law l m r)))))))))))))))
theorem rightSize (c:Cert) (l m r:Nat) : l+(m+r+1)+1=l+m+r+2 := Decidable.byContradiction (fun no=>c (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun law _=>no (law l m r))))))))))))))))
theorem doubleSize (c:Cert) (l r m ml mr:Nat) (h:m=ml+mr+1) : (l+ml+1)+(mr+r+1)+1=l+m+r+2 := Decidable.byContradiction (fun no=>c (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ law=>no (law l r m ml mr h))))))))))))))))
end Peanlib.OrdnodePA

namespace Peanlib.OrdnodePA
open Peanlib.Compare Ordnode
universe u

theorem balancedSymPA (c:Cert) {l r:Nat} (h:Ordnode.BalancedSz l r) : Ordnode.BalancedSz r l := by
  rcases h with h|⟨h,g⟩
  · exact Or.inl ((sumComm c l r) ▸ h)
  · exact Or.inr ⟨g,h⟩

theorem balancedZeroPA (c:Cert) (l:Nat) : Ordnode.BalancedSz l 0↔l≤1 :=
  ⟨fun h=>h.elim (zeroSmall c l) (fun h=>zeroLarge c l h.1),fun h=>Or.inl (zeroBack c l h)⟩

theorem balancedUpPA (c:Cert) {l r₁ r₂:Nat} (h₁:r₁≤r₂) (h₂:l+r₂≤1∨r₂≤Ordnode.delta*l) (h:Ordnode.BalancedSz l r₁) : Ordnode.BalancedSz l r₂ := by
  rcases h₂ with small|upper
  · exact Or.inl small
  · by_cases small:l+r₂≤1
    · exact Or.inl small
    · have large:1<l+r₂:=Nat.lt_of_not_ge small
      rcases h with hs|⟨hl,hr⟩
      · exact Or.inr ⟨upSmall c l r₁ r₂ h₁ hs large,upper⟩
      · exact Or.inr ⟨upLarge c l r₁ r₂ h₁ hl,upper⟩

theorem balancedDownPA (c:Cert) {l r₁ r₂:Nat} (h₁:r₁≤r₂) (h₂:l+r₂≤1∨l≤Ordnode.delta*r₁) (h:Ordnode.BalancedSz l r₂) : Ordnode.BalancedSz l r₁ := by
  rcases h with small|⟨hl,hr⟩
  · exact Or.inl (downSmall c l r₁ r₂ h₁ small)
  · rcases h₂ with small|lower
    · exact Or.inl (downSmall c l r₁ r₂ h₁ small)
    · exact Or.inr ⟨lower,downLarge c l r₁ r₂ h₁ hr⟩

theorem sizeDualCF {α:Type u} (t:Ordnode α) : (Ordnode.dual t).size=t.size := by cases t <;> rfl

theorem dualTwiceCF {α:Type u} (t:Ordnode α) : Ordnode.dual (Ordnode.dual t)=t := by
  induction t with
  | nil=>rfl
  | node s l x r ihl ihr=>change Ordnode.node s (Ordnode.dual (Ordnode.dual l)) x (Ordnode.dual (Ordnode.dual r))=Ordnode.node s l x r;rw [ihl,ihr]

theorem makeSizedPA (c:Cert) {α:Type u} {l r:Ordnode α} {x:α} (hl:l.Sized) (hr:r.Sized) : (Ordnode.node' l x r).Sized :=
  ⟨cacheTransport c (l.size+r.size+1) l.size r.size l.size r.size rfl rfl rfl,hl,hr⟩

theorem sizeRealPA (c:Cert) {α:Type u} (t:Ordnode α) (h:t.Sized) : t.size=t.realSize := by
  induction t with
  | nil=>rfl
  | node s l x r ihl ihr=>exact cacheTransport c s l.size r.size l.realSize r.realSize h.1 (ihl h.2.1) (ihr h.2.2)

theorem sizedPosPA (c:Cert) {α:Type u} {s:Nat} {l r:Ordnode α} {x:α} (h:(Ordnode.node s l x r).Sized) : 0<s := h.1.symm ▸ positive c l.size r.size

theorem sizeZeroPA (c:Cert) {α:Type u} (t:Ordnode α) (h:t.Sized) : t.size=0 ↔ t=Ordnode.nil := by
  cases t with
  | nil=>exact ⟨fun _=>rfl,fun _=>rfl⟩
  | node s l x r=>
    constructor
    · intro e;have hp:=sizedPosPA c h;change s=0 at e;have hbad:0<0:=e ▸ hp;exact False.elim (Nat.not_lt_zero 0 hbad)
    · intro e;nomatch e

theorem sizedDualPA (c:Cert) {α:Type u} (t:Ordnode α) (h:t.Sized) : (Ordnode.dual t).Sized := by
  induction t with
  | nil=>exact ⟨⟩
  | node s l x r ihl ihr=>
    refine ⟨?_,ihr h.2.2,ihl h.2.1⟩
    rw [sizeDualCF,sizeDualCF]
    exact h.1.trans (congrArg (·+1) (sumComm c l.size r.size))

theorem sizedDualIffPA (c:Cert) {α:Type u} (t:Ordnode α) : (Ordnode.dual t).Sized ↔ t.Sized :=
  ⟨fun h=>dualTwiceCF t ▸ sizedDualPA c _ h, sizedDualPA c t⟩

theorem balancedDualPA (c:Cert) {α:Type u} (t:Ordnode α) (h:t.Balanced) : (Ordnode.dual t).Balanced := by
  induction t with
  | nil=>exact ⟨⟩
  | node s l x r ihl ihr=>refine ⟨?_,ihr h.2.2,ihl h.2.1⟩;rw [sizeDualCF,sizeDualCF];exact balancedSymPA c h.1

theorem dualNodePA (c:Cert) {α:Type u} (l:Ordnode α) (x:α) (r:Ordnode α) : Ordnode.dual (Ordnode.node' l x r)=Ordnode.node' (Ordnode.dual r) x (Ordnode.dual l) := by
  change Ordnode.node (l.size+r.size+1) _ _ _=Ordnode.node ((Ordnode.dual r).size+(Ordnode.dual l).size+1) _ _ _
  rw [sizeDualCF,sizeDualCF,sumComm c l.size r.size]

theorem dualNode3LPA (c:Cert) {α:Type u} (l:Ordnode α) (x:α) (m:Ordnode α) (y:α) (r:Ordnode α) : Ordnode.dual (Ordnode.node3L l x m y r)=Ordnode.node3R (Ordnode.dual r) y (Ordnode.dual m) x (Ordnode.dual l) := by
  unfold Ordnode.node3L Ordnode.node3R;rw [dualNodePA c,dualNodePA c]

theorem dualNode3RPA (c:Cert) {α:Type u} (l:Ordnode α) (x:α) (m:Ordnode α) (y:α) (r:Ordnode α) : Ordnode.dual (Ordnode.node3R l x m y r)=Ordnode.node3L (Ordnode.dual r) y (Ordnode.dual m) x (Ordnode.dual l) := by
  unfold Ordnode.node3L Ordnode.node3R;rw [dualNodePA c,dualNodePA c]

theorem dualNode4LPA (c:Cert) {α:Type u} (l:Ordnode α) (x:α) (m:Ordnode α) (y:α) (r:Ordnode α) : Ordnode.dual (Ordnode.node4L l x m y r)=Ordnode.node4R (Ordnode.dual r) y (Ordnode.dual m) x (Ordnode.dual l) := by
  cases m with
  | nil=>exact dualNode3LPA c l x Ordnode.nil y r
  | node sz ml z mr=>change Ordnode.dual (Ordnode.node' (Ordnode.node' l x ml) z (Ordnode.node' mr y r))=Ordnode.node' (Ordnode.node' (Ordnode.dual r) y (Ordnode.dual mr)) z (Ordnode.node' (Ordnode.dual ml) x (Ordnode.dual l));rw [dualNodePA c,dualNodePA c,dualNodePA c]

theorem dualNode4RPA (c:Cert) {α:Type u} (l:Ordnode α) (x:α) (m:Ordnode α) (y:α) (r:Ordnode α) : Ordnode.dual (Ordnode.node4R l x m y r)=Ordnode.node4L (Ordnode.dual r) y (Ordnode.dual m) x (Ordnode.dual l) := by
  cases m with
  | nil=>exact dualNode3RPA c l x Ordnode.nil y r
  | node sz ml z mr=>change Ordnode.dual (Ordnode.node' (Ordnode.node' l x ml) z (Ordnode.node' mr y r))=Ordnode.node' (Ordnode.node' (Ordnode.dual r) y (Ordnode.dual mr)) z (Ordnode.node' (Ordnode.dual ml) x (Ordnode.dual l));rw [dualNodePA c,dualNodePA c,dualNodePA c]

theorem node3LSizePA (c:Cert) {α:Type u} {l m r:Ordnode α} {x y:α} : (Ordnode.node3L l x m y r).size=l.size+m.size+r.size+2 := leftSize c l.size m.size r.size

theorem node3RSizePA (c:Cert) {α:Type u} {l m r:Ordnode α} {x y:α} : (Ordnode.node3R l x m y r).size=l.size+m.size+r.size+2 := rightSize c l.size m.size r.size

theorem node4LSizePA (c:Cert) {α:Type u} {l m r:Ordnode α} {x y:α} (hm:m.Sized) : (Ordnode.node4L l x m y r).size=l.size+m.size+r.size+2 := by
  cases m with
  | nil=>exact node3LSizePA c
  | node sz ml z mr=>exact doubleSize c l.size r.size sz ml.size mr.size hm.1
end Peanlib.OrdnodePA

namespace Peanlib.OrdnodePA
open Ordnode
universe u

theorem sizedNode3LPA (c:Cert) {α:Type u} {l m r:Ordnode α} {x y:α} (hl:l.Sized) (hm:m.Sized) (hr:r.Sized) : (Ordnode.node3L l x m y r).Sized :=
  makeSizedPA c (makeSizedPA c hl hm) hr

theorem sizedNode3RPA (c:Cert) {α:Type u} {l m r:Ordnode α} {x y:α} (hl:l.Sized) (hm:m.Sized) (hr:r.Sized) : (Ordnode.node3R l x m y r).Sized :=
  makeSizedPA c hl (makeSizedPA c hm hr)

theorem sizedNode4LPA (c:Cert) {α:Type u} {l m r:Ordnode α} {x y:α} (hl:l.Sized) (hm:m.Sized) (hr:r.Sized) : (Ordnode.node4L l x m y r).Sized := by
  cases m with
  | nil=>exact sizedNode3LPA c hl hm hr
  | node sz ml z mr=>exact makeSizedPA c (makeSizedPA c hl hm.2.1) (makeSizedPA c hm.2.2 hr)

theorem dualRotateLPA (c:Cert) {α:Type u} (l:Ordnode α) (x:α) (r:Ordnode α) : Ordnode.dual (Ordnode.rotateL l x r)=Ordnode.rotateR (Ordnode.dual r) x (Ordnode.dual l) := by
  cases r with
  | nil=>exact dualNodePA c l x Ordnode.nil
  | node sz m y r=>
    change Ordnode.dual (if m.size<Ordnode.ratio*r.size then Ordnode.node3L l x m y r else Ordnode.node4L l x m y r)=
      (if (Ordnode.dual m).size<Ordnode.ratio*(Ordnode.dual r).size then Ordnode.node3R (Ordnode.dual r) y (Ordnode.dual m) x (Ordnode.dual l) else Ordnode.node4R (Ordnode.dual r) y (Ordnode.dual m) x (Ordnode.dual l))
    rw [sizeDualCF,sizeDualCF]
    split_ifs
    · exact dualNode3LPA c l x m y r
    · exact dualNode4LPA c l x m y r

theorem dualRotateRPA (c:Cert) {α:Type u} (l:Ordnode α) (x:α) (r:Ordnode α) : Ordnode.dual (Ordnode.rotateR l x r)=Ordnode.rotateL (Ordnode.dual r) x (Ordnode.dual l) := by
  have e:=dualRotateLPA c (Ordnode.dual r) x (Ordnode.dual l)
  rw [dualTwiceCF,dualTwiceCF] at e
  exact (congrArg Ordnode.dual e).symm.trans (dualTwiceCF _)

theorem sizedRotateLPA (c:Cert) {α:Type u} {l r:Ordnode α} {x:α} (hl:l.Sized) (hr:r.Sized) : (Ordnode.rotateL l x r).Sized := by
  cases r with
  | nil=>exact makeSizedPA c hl hr
  | node sz m y r=>
    change (if m.size<Ordnode.ratio*r.size then Ordnode.node3L l x m y r else Ordnode.node4L l x m y r).Sized
    split_ifs
    · exact sizedNode3LPA c hl hr.2.1 hr.2.2
    · exact sizedNode4LPA c hl hr.2.1 hr.2.2

theorem sizedRotateRPA (c:Cert) {α:Type u} {l r:Ordnode α} {x:α} (hl:l.Sized) (hr:r.Sized) : (Ordnode.rotateR l x r).Sized := by
  apply (sizedDualIffPA c _).mp
  rw [dualRotateRPA c]
  exact sizedRotateLPA c (sizedDualPA c r hr) (sizedDualPA c l hl)

theorem rotateLSizePA (c:Cert) {α:Type u} {l r:Ordnode α} {x:α} (hr:r.Sized) : (Ordnode.rotateL l x r).size=l.size+r.size+1 := by
  cases r with
  | nil=>rfl
  | node sz m y r=>
    change (if m.size<Ordnode.ratio*r.size then Ordnode.node3L l x m y r else Ordnode.node4L l x m y r).size=l.size+sz+1
    split_ifs
    · exact (node3LSizePA c).trans ((rightSize c l.size m.size r.size).symm.trans (congrArg (fun k=>l.size+k+1) hr.1.symm))
    · exact (node4LSizePA c hr.2.1).trans ((rightSize c l.size m.size r.size).symm.trans (congrArg (fun k=>l.size+k+1) hr.1.symm))

theorem rotateRSizePA (c:Cert) {α:Type u} {l r:Ordnode α} {x:α} (hl:l.Sized) : (Ordnode.rotateR l x r).size=l.size+r.size+1 := by
  rw [← sizeDualCF (Ordnode.rotateR l x r),dualRotateRPA c,rotateLSizePA c (sizedDualPA c l hl),sizeDualCF,sizeDualCF,sumComm c r.size l.size]

theorem dualBalancePA (c:Cert) {α:Type u} (l:Ordnode α) (x:α) (r:Ordnode α) : Ordnode.dual (Ordnode.balance' l x r)=Ordnode.balance' (Ordnode.dual r) x (Ordnode.dual l) := by
  unfold Ordnode.balance';rw [sizeDualCF,sizeDualCF,sumComm c r.size l.size]
  by_cases h:l.size+r.size≤1
  · rw [if_pos h,if_pos h];exact dualNodePA c l x r
  · rw [if_neg h,if_neg h]
    by_cases hL:Ordnode.delta*r.size<l.size
    · rw [if_pos hL]
      have hR:¬Ordnode.delta*l.size<r.size:=fun g=>deltaBad c l.size r.size g hL
      rw [if_neg hR,if_pos hL];exact dualRotateRPA c l x r
    · rw [if_neg hL]
      by_cases hR:Ordnode.delta*l.size<r.size
      · rw [if_pos hR,if_neg hL,if_pos hR];exact dualRotateLPA c l x r
      · rw [if_neg hR,if_neg hR,if_neg hL];exact dualNodePA c l x r

theorem sizedBalancePA (c:Cert) {α:Type u} {l r:Ordnode α} {x:α} (hl:l.Sized) (hr:r.Sized) : (Ordnode.balance' l x r).Sized := by
  unfold Ordnode.balance';split_ifs
  · exact makeSizedPA c hl hr
  · exact sizedRotateLPA c hl hr
  · exact sizedRotateRPA c hl hr
  · exact makeSizedPA c hl hr

theorem sizeBalancePA (c:Cert) {α:Type u} {l r:Ordnode α} {x:α} (hl:l.Sized) (hr:r.Sized) : (Ordnode.balance' l x r).size=l.size+r.size+1 := by
  unfold Ordnode.balance';split_ifs
  · rfl
  · exact rotateLSizePA c hr
  · exact rotateRSizePA c hl
  · rfl
end Peanlib.OrdnodePA

namespace Peanlib.OrdnodePA
open Ordnode
universe u

set_option linter.unusedSimpArgs false in
theorem dualBalanceLPA (c:Cert) {α:Type u} (l:Ordnode α) (x:α) (r:Ordnode α) : Ordnode.dual (Ordnode.balanceL l x r)=Ordnode.balanceR (Ordnode.dual r) x (Ordnode.dual l) := by
  unfold Ordnode.balanceL Ordnode.balanceR
  cases r with
  | nil=>
    cases l with
    | nil=>rfl
    | node ls ll lx lr=>
      cases ll <;> cases lr <;> dsimp only [Ordnode.dual,id] <;> try rfl
      split_ifs <;> simp (config := {failIfUnchanged := false}) only [sizeDualCF,Ordnode.dual,sumComm c,-eq_self] <;> rfl
  | node rs rl rx rr=>
    cases l with
    | nil=>rfl
    | node ls ll lx lr=>
      dsimp only [Ordnode.dual,id]
      split_ifs
      · cases ll <;> cases lr <;> try rfl
        dsimp only [Ordnode.dual,id]
        split_ifs <;> simp (config := {failIfUnchanged := false}) only [sizeDualCF,Ordnode.dual,sumComm c,-eq_self] <;> rfl
      · simp (config := {failIfUnchanged := false}) only [sizeDualCF,Ordnode.dual,sumComm c,-eq_self];rfl

theorem dualBalanceRPA (c:Cert) {α:Type u} (l:Ordnode α) (x:α) (r:Ordnode α) : Ordnode.dual (Ordnode.balanceR l x r)=Ordnode.balanceL (Ordnode.dual r) x (Ordnode.dual l) := by
  have e:=dualBalanceLPA c (Ordnode.dual r) x (Ordnode.dual l)
  rw [dualTwiceCF,dualTwiceCF] at e
  exact (congrArg Ordnode.dual e).symm.trans (dualTwiceCF _)
end Peanlib.OrdnodePA

namespace Peanlib.OrdnodePA
open Ordnode Peanlib.Compare
universe u
abbrev OptCert := type_of% Replay.exportedNegative

theorem optBase (c:OptCert) : Cert := fun h=>c (fun b _=>b h)

theorem smallLeftZero (c:OptCert) (a b:Nat) (h:a+b+1≤1) : a=0 :=
  Decidable.byContradiction (fun no=>c (fun _ r=>r (fun law _=>no (law a b ((nleIff _ _).mpr h)))))
theorem smallRightZero (c:OptCert) (a b:Nat) (h:a+b+1≤1) : b=0 :=
  Decidable.byContradiction (fun no=>c (fun _ r=>r (fun _ r=>r (fun law _=>no (law a b ((nleIff _ _).mpr h))))))
theorem bothPositive (c:OptCert) (a b:Nat) (ha:0<a) (hb:0<b) : 1<a+b :=
  (nltIff _ _).mp (fun no=>c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun law _=>law a b ((nltIff _ _).mpr ha) ((nltIff _ _).mpr hb) no)))))
theorem parentPositive (c:OptCert) (a b:Nat) (ha:0<a) (hb:0<b) : 1<a+b+1 :=
  (nltIff _ _).mp (fun no=>c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun law _=>law a b ((nltIff _ _).mpr ha) ((nltIff _ _).mpr hb) no))))))
theorem heavyBad (c:OptCert) (a b:Nat) (ha:0<a) (hb:b≤1) (h:3*a<b+1) : False :=
  c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ law=>law a b ((nltIff _ _).mpr ha) ((nleIff _ _).mpr hb) ((nltIff _ _).mpr h))))))

theorem zeroAddPA (c:OptCert) (n:Nat) : 0+n=n := sumComm (optBase c) 0 n

theorem smallNodeFieldsPA (c:OptCert) {α:Type u} {s:Nat} {l r:Ordnode α} {x:α} (h:(Ordnode.node s l x r).Sized) (hs:s≤1) : s=1∧l=Ordnode.nil∧r=Ordnode.nil := by
  have hb:l.size+r.size+1≤1:=h.1 ▸ hs
  have hl0:=smallLeftZero c l.size r.size hb
  have hr0:=smallRightZero c l.size r.size hb
  have hs1:s=1:=h.1.trans (congrArg₂ (fun a b=>a+b+1) hl0 hr0)
  exact ⟨hs1,(sizeZeroPA (optBase c) l h.2.1).mp hl0,(sizeZeroPA (optBase c) r h.2.2).mp hr0⟩

def replaceRootCF {α:Type u} (n:Nat) : Ordnode α→Ordnode α
  | .nil=>.nil
  | .node _ l x r=>.node n l x r

theorem restoreRootCF {α:Type u} (t:Ordnode α) (n:Nat) (h:t.size=n) : replaceRootCF n t=t := by cases t with | nil=>rfl | node s l x r=>cases h;rfl

theorem chooseBalanceLPA (_c:OptCert) {α:Type u} (l:Ordnode α) (x:α) (r:Ordnode α) (hsmall:¬l.size+r.size≤1) (hheavy:Ordnode.delta*l.size<r.size) : Ordnode.balance' l x r=Ordnode.rotateL l x r := by
  unfold Ordnode.balance';rw [if_neg hsmall,if_pos hheavy]

theorem chooseBalanceRPA (c:OptCert) {α:Type u} (l:Ordnode α) (x:α) (r:Ordnode α) (hsmall:¬l.size+r.size≤1) (hheavy:Ordnode.delta*r.size<l.size) : Ordnode.balance' l x r=Ordnode.rotateR l x r := by
  have no:¬Ordnode.delta*l.size<r.size:=fun h=>deltaBad (optBase c) _ _ h hheavy
  unfold Ordnode.balance';rw [if_neg hsmall,if_neg no,if_pos hheavy]

theorem chooseBalanceNonePA (_c:OptCert) {α:Type u} (l:Ordnode α) (x:α) (r:Ordnode α) (hsmall:¬l.size+r.size≤1) (hl:¬Ordnode.delta*l.size<r.size) (hr:¬Ordnode.delta*r.size<l.size) : Ordnode.balance' l x r=Ordnode.node' l x r := by
  unfold Ordnode.balance';rw [if_neg hsmall,if_neg hl,if_neg hr]
end Peanlib.OrdnodePA

namespace Peanlib.OrdnodePA
open Ordnode
universe u

set_option linter.unusedSimpArgs false in
set_option linter.unnecessarySeqFocus false in
theorem balanceNilLeftPA (c:OptCert) {α:Type u} (x:α) (r:Ordnode α) (hr:r.Balanced) (sr:r.Sized) :
    Ordnode.balance Ordnode.nil x r=Ordnode.balance' Ordnode.nil x r := by
  cases r with
  | nil=>rfl
  | node rs rl y rr=>
    cases rl with
    | nil=>
      cases rr with
      | nil=>
        have e:rs=1:=sr.1;subst rs;rfl
      | node rrs rrl z rrr=>
        have hb:rrs≤1:=(balancedZeroPA (optBase c) rrs).mp (balancedSymPA (optBase c) hr.1)
        obtain ⟨e,el,er⟩:=smallNodeFieldsPA c sr.2.2 hb
        subst rrs;subst rrl;subst rrr
        have eq:rs=2:=sr.1;subst rs;rfl
    | node rls rll z rlr=>
      cases rr with
      | nil=>
        have hb:rls≤1:=(balancedZeroPA (optBase c) rls).mp hr.1
        obtain ⟨e,el,er⟩:=smallNodeFieldsPA c sr.2.1 hb
        subst rls;subst rll;subst rlr
        have eq:rs=2:=sr.1;subst rs;rfl
      | node rrs rrl w rrr=>
        let rl:Ordnode α:=Ordnode.node rls rll z rlr
        let rr:Ordnode α:=Ordnode.node rrs rrl w rrr
        let r:Ordnode α:=Ordnode.node rs rl y rr
        have large:1<rs:=sr.1.symm ▸ parentPositive c rls rrs (sizedPosPA (optBase c) sr.2.1) (sizedPosPA (optBase c) sr.2.2)
        have notSmall:¬(Ordnode.nil:Ordnode α).size+r.size≤1:=by
          intro h;change 0+rs≤1 at h;rw [zeroAddPA c rs] at h;exact Nat.not_le_of_gt large h
        have heavy:Ordnode.delta*(Ordnode.nil:Ordnode α).size<r.size:=sizedPosPA (optBase c) sr
        rw [chooseBalanceLPA c Ordnode.nil x r notSmall heavy]
        have rt: (Ordnode.rotateL Ordnode.nil x r).size=rs+1:=by
          have h:=rotateLSizePA (optBase c) (l:=Ordnode.nil) (x:=x) sr
          change (Ordnode.rotateL Ordnode.nil x r).size=0+rs+1 at h
          rw [zeroAddPA c rs] at h;exact h
        apply Eq.trans _ (restoreRootCF _ _ rt)
        change (if rls<Ordnode.ratio*rrs then Ordnode.node (rs+1) (Ordnode.node (rls+1) Ordnode.nil x rl) y rr else
          Ordnode.node (rs+1) (Ordnode.node (rll.size+1) Ordnode.nil x rll) z (Ordnode.node (rlr.size+rrs+1) rlr y rr)) =
          replaceRootCF (rs+1) (if rls<Ordnode.ratio*rrs then Ordnode.node3L Ordnode.nil x rl y rr else Ordnode.node4L Ordnode.nil x rl y rr)
        split_ifs
        · change Ordnode.node (rs+1) (Ordnode.node (rls+1) Ordnode.nil x rl) y rr =Ordnode.node (rs+1) (Ordnode.node (0+rls+1) Ordnode.nil x rl) y rr
          rw [zeroAddPA c]
        · change Ordnode.node (rs+1) (Ordnode.node (rll.size+1) Ordnode.nil x rll) z (Ordnode.node (rlr.size+rrs+1) rlr y rr)=
            Ordnode.node (rs+1) (Ordnode.node (0+rll.size+1) Ordnode.nil x rll) z (Ordnode.node (rlr.size+rrs+1) rlr y rr)
          rw [zeroAddPA c]

theorem balanceNilRightPA (c:OptCert) {α:Type u} (l:Ordnode α) (x:α) (hl:l.Balanced) (sl:l.Sized) :
    Ordnode.balance l x Ordnode.nil=Ordnode.balance' l x Ordnode.nil := by
  have e₁:Ordnode.balance l x Ordnode.nil=Ordnode.balanceL l x Ordnode.nil:=rfl
  have e₂aux:∀ t:Ordnode α,Ordnode.balanceR Ordnode.nil x t=Ordnode.balance Ordnode.nil x t:=by
    intro t;cases t with
    | nil=>rfl
    | node sz tl y tr=>cases tl <;> cases tr <;> rfl
  have e₂:=e₂aux (Ordnode.dual l)
  have e:Ordnode.dual (Ordnode.balance l x Ordnode.nil)=Ordnode.balance' Ordnode.nil x (Ordnode.dual l):=
    (congrArg Ordnode.dual e₁).trans ((dualBalanceLPA (optBase c) l x Ordnode.nil).trans (e₂.trans (balanceNilLeftPA c x (Ordnode.dual l) (balancedDualPA (optBase c) l hl) (sizedDualPA (optBase c) l sl))))
  have z:Ordnode.dual (Ordnode.balance l x Ordnode.nil)=Ordnode.dual (Ordnode.balance' l x Ordnode.nil):=
    e.trans (dualBalancePA (optBase c) l x Ordnode.nil).symm
  exact (dualTwiceCF _).symm.trans ((congrArg Ordnode.dual z).trans (dualTwiceCF _))

theorem balanceFullPA (c:OptCert) {α:Type u} (l:Ordnode α) (x:α) (r:Ordnode α) (hl:l.Balanced) (hr:r.Balanced) (sl:l.Sized) (sr:r.Sized) :
    Ordnode.balance l x r=Ordnode.balance' l x r := by
  cases l with
  | nil=>exact balanceNilLeftPA c x r hr sr
  | node ls ll lx lr=>
    cases r with
    | nil=>exact balanceNilRightPA c (Ordnode.node ls ll lx lr) x hl sl
    | node rs rl rx rr=>
      let l:Ordnode α:=Ordnode.node ls ll lx lr
      let r:Ordnode α:=Ordnode.node rs rl rx rr
      have lp:0<ls:=sizedPosPA (optBase c) sl
      have rp:0<rs:=sizedPosPA (optBase c) sr
      have small:¬l.size+r.size≤1:=Nat.not_le_of_gt (bothPositive c ls rs lp rp)
      by_cases hR:Ordnode.delta*ls<rs
      · rw [chooseBalanceLPA c l x r small hR]
        cases rl with
        | nil=>
          have hb:rr.size≤1:=(balancedZeroPA (optBase c) rr.size).mp (balancedSymPA (optBase c) hr.1)
          change 3*ls<rs at hR
          rw [sr.1] at hR
          change 3*ls<0+rr.size+1 at hR
          rw [zeroAddPA c] at hR
          exact False.elim (heavyBad c ls rr.size lp hb hR)
        | node rls rll rlx rlr=>
          cases rr with
          | nil=>
            have hb:rls≤1:=(balancedZeroPA (optBase c) rls).mp hr.1
            change 3*ls<rs at hR;rw [sr.1] at hR
            exact False.elim (heavyBad c ls rls lp hb hR)
          | node rrs rrl rrx rrr=>
            have rt:(Ordnode.rotateL l x r).size=ls+rs+1:=rotateLSizePA (optBase c) sr
            apply Eq.trans _ (restoreRootCF _ _ rt)
            change Ordnode.balance l x r=replaceRootCF (ls+rs+1) (Ordnode.rotateL l x r)
            unfold l r Ordnode.balance;dsimp only [id]
            rw [if_pos hR]
            change _=replaceRootCF (ls+rs+1) (if rls<Ordnode.ratio*rrs then
              Ordnode.node3L (Ordnode.node ls ll lx lr) x (Ordnode.node rls rll rlx rlr) rx (Ordnode.node rrs rrl rrx rrr) else
              Ordnode.node4L (Ordnode.node ls ll lx lr) x (Ordnode.node rls rll rlx rlr) rx (Ordnode.node rrs rrl rrx rrr))
            split_ifs <;> rfl
      · by_cases hL:Ordnode.delta*rs<ls
        · rw [chooseBalanceRPA c l x r small hL]
          cases ll with
          | nil=>
            have hb:lr.size≤1:=(balancedZeroPA (optBase c) lr.size).mp (balancedSymPA (optBase c) hl.1)
            change 3*rs<ls at hL;rw [sl.1] at hL
            change 3*rs<0+lr.size+1 at hL;rw [zeroAddPA c] at hL
            exact False.elim (heavyBad c rs lr.size rp hb hL)
          | node lls lll llx llr=>
            cases lr with
            | nil=>
              have hb:lls≤1:=(balancedZeroPA (optBase c) lls).mp hl.1
              change 3*rs<ls at hL;rw [sl.1] at hL
              exact False.elim (heavyBad c rs lls rp hb hL)
            | node lrs lrl lrx lrr=>
              have rt:(Ordnode.rotateR l x r).size=ls+rs+1:=rotateRSizePA (optBase c) sl
              apply Eq.trans _ (restoreRootCF _ _ rt)
              change Ordnode.balance l x r=replaceRootCF (ls+rs+1) (Ordnode.rotateR l x r)
              unfold l r Ordnode.balance;dsimp only [id]
              rw [if_neg hR,if_pos hL]
              change _=replaceRootCF (ls+rs+1) (if lrs<Ordnode.ratio*lls then
                Ordnode.node3R (Ordnode.node lls lll llx llr) lx (Ordnode.node lrs lrl lrx lrr) x (Ordnode.node rs rl rx rr) else
                Ordnode.node4R (Ordnode.node lls lll llx llr) lx (Ordnode.node lrs lrl lrx lrr) x (Ordnode.node rs rl rx rr))
              split_ifs <;> rfl
        · rw [chooseBalanceNonePA c l x r small hR hL]
          unfold l r Ordnode.balance;dsimp only [id]
          rw [if_neg hR,if_neg hL]
          rfl
end Peanlib.OrdnodePA

namespace Peanlib.OrdnodePA
open Ordnode
universe u

theorem balanceSzDualPA (c:Cert) {α:Type u} {l r:Ordnode α}
  (h:(∃ l',Ordnode.Raised l.size l'∧Ordnode.BalancedSz l' r.size)∨∃ r',Ordnode.Raised r' r.size∧Ordnode.BalancedSz l.size r') :
  (∃ l',Ordnode.Raised l' (Ordnode.dual r).size∧Ordnode.BalancedSz l' (Ordnode.dual l).size)∨
  ∃ r',Ordnode.Raised (Ordnode.dual l).size r'∧Ordnode.BalancedSz (Ordnode.dual r).size r' := by
  rw [sizeDualCF,sizeDualCF]
  rcases h with ⟨a,hr,hb⟩|⟨a,hr,hb⟩
  · exact Or.inr ⟨a,hr,balancedSymPA c hb⟩
  · exact Or.inl ⟨a,hr,balancedSymPA c hb⟩

theorem dualEraseMinPA (c:Cert) {α:Type u} (t:Ordnode α) : Ordnode.dual (Ordnode.eraseMin t)=Ordnode.eraseMax (Ordnode.dual t) := by
  induction t with
  | nil=>rfl
  | node s l x r ihl _=>
    cases l with
    | nil=>rfl
    | node ls ll y lr=>
      change Ordnode.dual (Ordnode.balanceR (Ordnode.eraseMin (Ordnode.node ls ll y lr)) x r)=Ordnode.balanceL (Ordnode.dual r) x (Ordnode.eraseMax (Ordnode.dual (Ordnode.node ls ll y lr)))
      rw [dualBalanceRPA c,ihl]

theorem dualEraseMaxPA (c:Cert) {α:Type u} (t:Ordnode α) : Ordnode.dual (Ordnode.eraseMax t)=Ordnode.eraseMin (Ordnode.dual t) := by
  have e:=dualEraseMinPA c (Ordnode.dual t)
  rw [dualTwiceCF] at e
  exact (congrArg Ordnode.dual e).symm.trans (dualTwiceCF _)
end Peanlib.OrdnodePA

namespace Peanlib.OrdnodePA
open Ordnode
universe u

theorem balanceLEqPA (c:OptCert) {α:Type u} (l:Ordnode α) (x:α) (r:Ordnode α) (sl:l.Sized) (sr:r.Sized)
  (H1:l.size=0 → r.size≤1) (H2:1≤l.size → 1≤r.size → r.size≤Ordnode.delta*l.size) : Ordnode.balanceL l x r=Ordnode.balance l x r := by
  cases r with
  | nil=>rfl
  | node rs rl rx rr=>
    cases l with
    | nil=>
      obtain ⟨e,el,er⟩:=smallNodeFieldsPA c sr (H1 rfl)
      subst rs;subst rl;subst rr;rfl
    | node ls ll lx lr=>
      have no:¬Ordnode.delta*ls<rs:=Nat.not_lt_of_ge (H2 (sizedPosPA (optBase c) sl) (sizedPosPA (optBase c) sr))
      unfold Ordnode.balanceL Ordnode.balance;dsimp only [id]
      rw [if_neg no]
      by_cases h:Ordnode.delta*rs<ls
      · rw [if_pos h,if_pos h]
        cases ll with
        | nil=>rfl
        | node lls lll llx llr=>
          cases lr with
          | nil=>rfl
          | node lrs lrl lrx lrr=>
            change (if lrs<Ordnode.ratio*lls then Ordnode.node (ls+rs+1) (Ordnode.node lls lll llx llr) lx (Ordnode.node (rs+lrs+1) (Ordnode.node lrs lrl lrx lrr) x (Ordnode.node rs rl rx rr)) else
               Ordnode.node (ls+rs+1) (Ordnode.node (lls+lrl.size+1) (Ordnode.node lls lll llx llr) lx lrl) lrx (Ordnode.node (lrr.size+rs+1) lrr x (Ordnode.node rs rl rx rr))) =
              (if lrs<Ordnode.ratio*lls then Ordnode.node (ls+rs+1) (Ordnode.node lls lll llx llr) lx (Ordnode.node (lrs+rs+1) (Ordnode.node lrs lrl lrx lrr) x (Ordnode.node rs rl rx rr)) else
               Ordnode.node (ls+rs+1) (Ordnode.node (lls+lrl.size+1) (Ordnode.node lls lll llx llr) lx lrl) lrx (Ordnode.node (lrr.size+rs+1) lrr x (Ordnode.node rs rl rx rr)))
            split_ifs
            · rw [sumComm (optBase c) rs lrs]
            · rfl
      · rw [if_neg h,if_neg h]

theorem raisedLeCF {n m:Nat} (h:Ordnode.Raised n m) : n≤m := h.elim (fun e=>e.symm ▸ Nat.le_refl n) (fun e=>e.symm ▸ Nat.le_succ n)

theorem balanceLeftPrimePA (c:OptCert) {α:Type u} (l:Ordnode α) (x:α) (r:Ordnode α) (hl:l.Balanced) (hr:r.Balanced) (sl:l.Sized) (sr:r.Sized)
  (H:(∃ l',Ordnode.Raised l' l.size∧Ordnode.BalancedSz l' r.size)∨∃ r',Ordnode.Raised r.size r'∧Ordnode.BalancedSz l.size r') : Ordnode.balanceL l x r=Ordnode.balance' l x r := by
  apply Eq.trans _ (balanceFullPA c l x r hl hr sl sr)
  apply balanceLEqPA c l x r sl sr
  · intro l0
    rcases H with ⟨a,e,hb⟩|⟨b,e,hb⟩
    · have az:a=0:=Nat.eq_zero_of_le_zero (l0 ▸ raisedLeCF e)
      have hz:Ordnode.BalancedSz 0 r.size:=az ▸ hb
      exact (balancedZeroPA (optBase c) r.size).mp (balancedSymPA (optBase c) hz)
    · have hb':Ordnode.BalancedSz 0 b:=l0 ▸ hb
      exact Nat.le_trans (raisedLeCF e) ((balancedZeroPA (optBase c) b).mp (balancedSymPA (optBase c) hb'))
  · intro lp _
    have p:1≤Ordnode.delta*l.size:=Nat.le_trans (by decide : 1≤3) (Nat.mul_le_mul_left 3 lp)
    rcases H with ⟨a,e,hb⟩|⟨b,e,hb⟩
    · rcases hb with small|hbal
      · exact Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) small) p
      · exact Nat.le_trans hbal.2 (Nat.mul_le_mul_left _ (raisedLeCF e))
    · rcases hb with small|hbal
      · exact Nat.le_trans (raisedLeCF e) (Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) small) p)
      · exact Nat.le_trans (raisedLeCF e) hbal.2

theorem balanceRightPrimePA (c:OptCert) {α:Type u} (l:Ordnode α) (x:α) (r:Ordnode α) (hl:l.Balanced) (hr:r.Balanced) (sl:l.Sized) (sr:r.Sized)
  (H:(∃ l',Ordnode.Raised l.size l'∧Ordnode.BalancedSz l' r.size)∨∃ r',Ordnode.Raised r' r.size∧Ordnode.BalancedSz l.size r') : Ordnode.balanceR l x r=Ordnode.balance' l x r := by
  have e:=balanceLeftPrimePA c (Ordnode.dual r) x (Ordnode.dual l) (balancedDualPA (optBase c) r hr) (balancedDualPA (optBase c) l hl)
    (sizedDualPA (optBase c) r sr) (sizedDualPA (optBase c) l sl) (balanceSzDualPA (optBase c) H)
  have d:Ordnode.dual (Ordnode.balanceR l x r)=Ordnode.dual (Ordnode.balance' l x r):=
    (dualBalanceRPA (optBase c) l x r).trans (e.trans (dualBalancePA (optBase c) l x r).symm)
  exact (dualTwiceCF _).symm.trans ((congrArg Ordnode.dual d).trans (dualTwiceCF _))

theorem sizeBalanceLeftPA (c:OptCert) {α:Type u} (l:Ordnode α) (x:α) (r:Ordnode α) (hl:l.Balanced) (hr:r.Balanced) (sl:l.Sized) (sr:r.Sized)
  (H:(∃ l',Ordnode.Raised l' l.size∧Ordnode.BalancedSz l' r.size)∨∃ r',Ordnode.Raised r.size r'∧Ordnode.BalancedSz l.size r') : (Ordnode.balanceL l x r).size=l.size+r.size+1 :=
  (congrArg Ordnode.size (balanceLeftPrimePA c l x r hl hr sl sr H)).trans (sizeBalancePA (optBase c) sl sr)

theorem sizeBalanceRightPA (c:OptCert) {α:Type u} (l:Ordnode α) (x:α) (r:Ordnode α) (hl:l.Balanced) (hr:r.Balanced) (sl:l.Sized) (sr:r.Sized)
  (H:(∃ l',Ordnode.Raised l.size l'∧Ordnode.BalancedSz l' r.size)∨∃ r',Ordnode.Raised r' r.size∧Ordnode.BalancedSz l.size r') : (Ordnode.balanceR l x r).size=l.size+r.size+1 :=
  (congrArg Ordnode.size (balanceRightPrimePA c l x r hl hr sl sr H)).trans (sizeBalancePA (optBase c) sl sr)
end Peanlib.OrdnodePA

open Peanlib.OrdnodePA

namespace Peanlib.ScopeListSum
theorem scopeExact_ordnode_balance_left_eq : type_of% @Ordnode.balanceL_eq_balance := by
  intro α l x r sl sr H1 H2
  exact balanceLEqPA Replay.exportedNegative l x r sl sr H1 H2

theorem scopeExact_ordnode_balance_left_prime : type_of% @Ordnode.balanceL_eq_balance' := by
  intro α l x r hl hr sl sr H
  exact balanceLeftPrimePA Replay.exportedNegative l x r hl hr sl sr H

theorem scopeExact_ordnode_balance_right_prime : type_of% @Ordnode.balanceR_eq_balance' := by
  intro α l x r hl hr sl sr H
  exact balanceRightPrimePA Replay.exportedNegative l x r hl hr sl sr H

theorem scopeExact_ordnode_size_balanceL : type_of% @Ordnode.size_balanceL := by
  intro α l x r hl hr sl sr H
  exact sizeBalanceLeftPA Replay.exportedNegative l x r hl hr sl sr H

theorem scopeExact_ordnode_size_balanceR : type_of% @Ordnode.size_balanceR := by
  intro α l x r hl hr sl sr H
  exact sizeBalanceRightPA Replay.exportedNegative l x r hl hr sl sr H

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_balance_left_eq
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_balance_left_prime
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_balance_right_prime
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_size_balanceL
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_size_balanceR

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Ordnode.balanceL_eq_balance
  let proof := `Peanlib.ScopeListSum.scopeExact_ordnode_balance_left_eq
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_balance_left_eq

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Ordnode.balanceL_eq_balance'
  let proof := `Peanlib.ScopeListSum.scopeExact_ordnode_balance_left_prime
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_balance_left_prime

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Ordnode.balanceR_eq_balance'
  let proof := `Peanlib.ScopeListSum.scopeExact_ordnode_balance_right_prime
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_balance_right_prime

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Ordnode.size_balanceL
  let proof := `Peanlib.ScopeListSum.scopeExact_ordnode_size_balanceL
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_size_balanceL

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Ordnode.size_balanceR
  let proof := `Peanlib.ScopeListSum.scopeExact_ordnode_size_balanceR
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_size_balanceR
