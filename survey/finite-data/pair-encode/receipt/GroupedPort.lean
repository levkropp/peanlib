import Lean.Util.CollectAxioms
import Mathlib.Logic.Equiv.List
import Replay



/- Lemmas used for comparing an exported theorem to a familiar Lean
   statement. There is no import of Mathlib and no reference to a theorem
   being ported. The independent PA derivation needs none of this file. -/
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
-- Only recover an existential when its specific witness problem is
-- stable. An arbitrary double negated existential is insufficient.
theorem nExistsIff {P Q : Nat → Prop} [Stable (∃ n, Q n)] (h : ∀ n, P n ↔ Q n) :
    ((∀ n, P n → False) → False) ↔ ∃ n, Q n :=
  ⟨fun f => Stable.take fun no => f fun n p => no ⟨n,(h n).mp p⟩,
   fun ⟨n,q⟩ f => f n ((h n).mpr q)⟩

instance stableAddMul (a b c : Nat) : Stable (∃ n : Nat, c = b + a * n) :=
  ⟨fun h => by
    have le : b ≤ c := Stable.take (fun no => h (fun ⟨_,e⟩ => no (Nat.le.intro e.symm)))
    have dv : a ∣ c - b :=
      Stable.take (fun no => h (fun ⟨n,e⟩ => no ⟨n,(readSub e.symm).symm⟩))
    obtain ⟨n,t⟩ := dv
    exact ⟨n, (addSub le).symm.trans (congrArg (b + ·) t)⟩⟩
-- Parity can be decided by division even in the absence of a general
-- witness extraction principle.
abbrev twiceNat (a : Nat) := ∃ k : Nat, a = k + k

theorem double (n : Nat) : 2 * n = n + n := by
  rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_succ, Nat.mul_zero, Nat.zero_add]

theorem evenDvd (n : Nat) : twiceNat n ↔ 2 ∣ n :=
  ⟨fun ⟨k,h⟩ => ⟨k,h.trans (double k).symm⟩,
   fun ⟨k,h⟩ => ⟨k,h.trans (double k)⟩⟩

instance splitEven (a : Nat) : Splits (twiceNat a) :=
  ⟨(Splits.split (P := 2 ∣ a)).elim
    (fun h => Or.inl ((evenDvd a).mpr h))
    (fun h => Or.inr fun e => h ((evenDvd a).mp e))⟩

instance stableEven (a : Nat) : Stable (twiceNat a) :=
  ⟨fun h => (evenDvd a).mpr (Stable.take (fun no => h fun e => no ((evenDvd a).mp e)))⟩

theorem nEvenIff (a : Nat) :
    ((∀ k : Nat, a = k + k → False) → False) ↔ twiceNat a :=
  ⟨fun h => Stable.take (fun f => h fun k hk => f ⟨k,hk⟩),
   fun ⟨k,h⟩ no => no k h⟩
-- Work directly with the fuel used by Init's gcd implementation.
-- Its general recursion equation uses function extensionality. For
-- this step the recursive function is applied to just one smaller pair.
abbrev GKey := (_ : Nat) ×' Nat
abbrev measureG (p : GKey) : Nat := PSigma.casesOn p fun a _ => a
abbrev stepG : (p : GKey) → ((q : GKey) → measureG q < measureG p → Nat) → Nat :=
  fun p => PSigma.casesOn
    (motive := fun p => ((q : GKey) → measureG q < measureG p → Nat) → Nat) p
    (fun a b rec => if e : a = 0 then b else
      rec ⟨b % a,a⟩ (Nat.mod_lt b (Nat.pos_of_ne_zero e)))

abbrev runG (fuel a b : Nat) (h : a < fuel) : Nat :=
  WellFounded.Nat.fix.go (motive := fun _ => Nat) measureG stepG fuel ⟨a,b⟩ h

theorem gcdFuel (a b : Nat) :
    Nat.gcd a b = runG (WellFounded.Nat.eager (a + 1)) a b
      (by rw [WellFounded.Nat.eager_eq]; exact Nat.lt_succ_self _) := by
  delta Nat.gcd Nat.gcd._unary
  rfl

theorem mulAssoc (a b c : Nat) : a * b * c = a * (b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ b, Nat.mul_add, ih]

theorem dvdToZero (a : Nat) : a ∣ 0 := ⟨0,rfl⟩
theorem dvdSelf (a : Nat) : a ∣ a := ⟨1,(Nat.mul_one a).symm⟩
theorem dvdComposes {a b c : Nat} (h : a ∣ b) (k : b ∣ c) : a ∣ c := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨p*q,hq.trans ((congrArg (· * q) hp).trans (mulAssoc _ _ _))⟩

theorem dvdSmaller {a b : Nat} (d : a ∣ b) (ne : b ≠ 0) : a ≤ b := by
  obtain ⟨k,e⟩ := d
  cases k with
  | zero => exact False.elim (ne e)
  | succ k => rw [e, Nat.mul_succ]; exact Nat.le_add_left _ _

theorem dvdEqual {a b : Nat} (d : a ∣ b) (e : b ∣ a) : a = b := by
  by_cases ha : a = 0
  · subst a
    obtain ⟨k,h⟩ := d
    exact (h.trans (Nat.zero_mul k)).symm
  by_cases hb : b = 0
  · subst b
    obtain ⟨k,h⟩ := e
    exact h.trans (Nat.zero_mul k)
  exact Nat.le_antisymm (dvdSmaller d hb) (dvdSmaller e ha)

theorem dvdModStep {a d : Nat} (b : Nat) (ha : 0 < a) (hd : d ∣ a) :
    d ∣ b % a ↔ d ∣ b := by
  obtain ⟨k,hk⟩ := hd
  have balanced : b % a + d * (k * (b / a)) = b + d * 0 := by
    rw [← mulAssoc, ← hk, Nat.add_comm]
    exact splitNat ha b
  exact (dvdMod d _).trans ((iff_of_eq (congrArg (· = 0) (readBalanced balanced))).trans (dvdMod d b).symm)

def greatest (a b g : Nat) := g ∣ a ∧ g ∣ b ∧ ∀ d : Nat, d ∣ a → d ∣ b → d ∣ g

theorem stepGreatest {a b g : Nat} (ha : 0 < a) (h : greatest (b % a) a g) :
    greatest a b g :=
  ⟨h.2.1,(dvdModStep b ha h.2.1).mp h.1,
    fun d x y => h.2.2 d ((dvdModStep b ha x).mpr y) x⟩

theorem runGreatest (fuel a b : Nat) (h : a < fuel) :
    greatest a b (runG fuel a b h) := by
  induction fuel generalizing a b with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ fuel ih =>
    cases a with
    | zero => exact ⟨dvdToZero b, dvdSelf b, fun _ _ y => y⟩
    | succ a =>
      have p := Nat.succ_pos a
      exact stepGreatest p (ih (b % a.succ) a.succ
        (Nat.lt_of_lt_of_le (Nat.mod_lt b p) (Nat.le_of_lt_succ h)))

theorem gcdGreatest (a b : Nat) : greatest a b (Nat.gcd a b) := by
  rw [gcdFuel]
  exact runGreatest _ _ _ _

theorem greatestIff (a b g : Nat) : greatest a b g ↔ g = Nat.gcd a b := by
  have c := gcdGreatest a b
  exact ⟨fun h => dvdEqual (c.2.2 g h.1 h.2.1) (h.2.2 _ c.1 c.2.1),
    fun e => e.symm ▸ c⟩

abbrev nPair (P Q : Prop) := (P → Q → False) → False
abbrev nDvd (a b : Nat) := (∀ k : Nat, a * k = b → False) → False

theorem nGcdIff (a b g : Nat) :
    nPair (nDvd g a) (nPair (nDvd g b) (∀ d, nDvd d a → nDvd d b → nDvd d g)) ↔
    g = Nat.gcd a b :=
  (nAndIff (nDvdIff _ _) (nAndIff (nDvdIff _ _)
    (forall_congr' fun d : Nat =>
      imp_congr (nDvdIff d a) (imp_congr (nDvdIff d b) (nDvdIff d g))))).trans (greatestIff a b g)

theorem nCoprimeIff (a b : Nat) :
    (∀ d, nDvd d a → nDvd d b → d = 1) ↔ Nat.Coprime a b := by
  have c := gcdGreatest a b
  constructor
  · intro h
    exact h _ ((nDvdIff _ _).mpr c.1) ((nDvdIff _ _).mpr c.2.1)
  · intro e d da db
    have k := c.2.2 d ((nDvdIff _ _).mp da) ((nDvdIff _ _).mp db)
    change Nat.gcd a b = 1 at e
    rw [e] at k
    exact dvdEqual k ⟨d,(Nat.one_mul _).symm⟩

instance stableTrue : Stable True := ⟨fun _ => True.intro⟩
theorem nTrueIff : (False → False) ↔ True := ⟨fun _ => True.intro, fun _ h => h⟩
-- Scaling and removing a common factor use cancellation only at a
-- positive factor. Treat the zero cases by the defining equations.
theorem mulCancel {k x y : Nat} (p : 0 < k) (e : k*x = k*y) : x = y :=
  (splitUnique p p (a := x) (b := y) e).1

theorem mulSwap (x y z : Nat) : x * (y*z) = y * (x*z) :=
  (mulAssoc _ _ _).symm.trans ((congrArg (· * z) (Nat.mul_comm x y)).trans (mulAssoc _ _ _))

theorem cancelDvd {a b k : Nat} (p : 0 < k) (h : k*a ∣ k*b) : a ∣ b := by
  obtain ⟨t,e⟩ := h
  exact ⟨t,mulCancel p (e.trans (mulAssoc _ _ _))⟩

theorem scaledCommon {a b d k : Nat} (x : d ∣ k*a) (y : d ∣ k*b) :
    d ∣ k * Nat.gcd a b := by
  by_cases hk : k = 0
  · rw [hk, Nat.zero_mul]
    exact dvdToZero d
  have h := gcdGreatest (k*a) (k*b)
  have kg := h.2.2 k ⟨a,rfl⟩ ⟨b,rfl⟩
  apply dvdComposes (h.2.2 d x y)
  obtain ⟨g,eg⟩ := kg
  have ga := h.1
  have gb := h.2.1
  rw [eg] at ga gb ⊢
  have pk := Nat.pos_of_ne_zero hk
  obtain ⟨q,hq⟩ := (gcdGreatest a b).2.2 g (cancelDvd pk ga) (cancelDvd pk gb)
  exact ⟨q,(congrArg (k * ·) hq).trans (mulAssoc _ _ _).symm⟩

theorem mulQuot {k a : Nat} (h : k ∣ a) : k * (a / k) = a := by
  by_cases hk : k = 0
  · subst k
    obtain ⟨t,e⟩ := h
    exact (Nat.zero_mul _).trans (e.trans (Nat.zero_mul t)).symm
  have e := splitNat (Nat.pos_of_ne_zero hk) a
  rw [(dvdMod k a).mp h] at e
  exact e

theorem lcmIdentity (a b : Nat) : Nat.gcd a b * Nat.lcm a b = a * b :=
  mulQuot (dvdComposes (gcdGreatest a b).1 ⟨b,rfl⟩)

def leastCommon (a b l : Nat) := a ∣ l ∧ b ∣ l ∧ ∀ n : Nat, a ∣ n → b ∣ n → l ∣ n

theorem lcmLeast (a b : Nat) : leastCommon a b (Nat.lcm a b) := by
  have g := gcdGreatest a b
  have e := lcmIdentity a b
  by_cases hz : Nat.gcd a b = 0
  · have z : Nat.lcm a b = 0 := by
      change a*b / Nat.gcd a b = 0
      rw [hz,byZero]
    rw [z]
    refine ⟨dvdToZero _,dvdToZero _,fun _ h _ => ?_⟩
    rw [hz] at g
    exact dvdComposes g.1 h
  have p := Nat.pos_of_ne_zero hz
  refine ⟨?_,?_,?_⟩
  · obtain ⟨q,t⟩ := g.2.1
    exact ⟨q,mulCancel p (e.trans ((congrArg (a * ·) t).trans (mulSwap _ _ _)))⟩
  · obtain ⟨q,t⟩ := g.1
    exact ⟨q,mulCancel p (e.trans ((Nat.mul_comm a b).trans
      ((congrArg (b * ·) t).trans (mulSwap _ _ _))))⟩
  · intro n h j
    obtain ⟨t,f⟩ := h
    have x : b ∣ t*a := by rw [Nat.mul_comm, ← f]; exact j
    have y : b ∣ t*b := ⟨t,Nat.mul_comm _ _⟩
    obtain ⟨q,hq⟩ := scaledCommon x y
    refine ⟨q,mulCancel p ?_⟩
    rw [f, mulSwap, Nat.mul_comm (Nat.gcd a b) t, hq, ← mulAssoc, ← e, mulAssoc]

theorem nLcmIff (a b l : Nat) :
    nPair (nDvd a l) (nPair (nDvd b l) (∀ d, nDvd a d → nDvd b d → nDvd l d)) ↔
    l = Nat.lcm a b := by
  have c := lcmLeast a b
  have h : leastCommon a b l ↔ l = Nat.lcm a b :=
    ⟨fun k => dvdEqual (k.2.2 _ c.1 c.2.1) (c.2.2 _ k.1 k.2.1), fun e => e.symm ▸ c⟩
  exact (nAndIff (nDvdIff _ _) (nAndIff (nDvdIff _ _)
    (forall_congr' fun d : Nat =>
      imp_congr (nDvdIff a d) (imp_congr (nDvdIff b d) (nDvdIff l d))))).trans h

instance splitPair {P Q : Prop} [Splits P] [Splits Q] : Splits (P ∧ Q) :=
  ⟨(Splits.split (P := P)).elim
    (fun hp => (Splits.split (P := Q)).elim
      (fun hq => Or.inl ⟨hp,hq⟩) (fun hq => Or.inr fun h => hq h.2))
    (fun hp => Or.inr fun h => hp h.1)⟩

-- Negative interpretations of beta-table computations. No choice of
-- representative is necessary. Graph totality is itself a PA theorem.
abbrev nEx (P : Nat → Prop) := (∀ x, P x → False) → False
abbrev cellMod (b i : Nat) := (i.succ * b).succ
abbrev nCell (a b i x : Nat) :=
  nPair (nle x.succ (cellMod b i)) (nEx fun q => a = q * cellMod b i + x)
abbrev nTrace (step : Nat → Nat → Nat) (n z : Nat) :=
  nEx fun a => nEx fun b => nPair (nCell a b 0 1)
    (nPair (∀ i x, nle i.succ n → nCell a b i x → nCell a b i.succ (step i x))
      (nCell a b n z))

theorem singleCell {a b i x y : Nat} (p : nCell a b i x) (q : nCell a b i y) :
    x = y := by
  apply Decidable.byContradiction
  intro ne
  apply p
  intro hx ex
  apply q
  intro hy ey
  apply ex
  intro u eu
  apply ey
  intro v ev
  have e : cellMod b i * u + x = cellMod b i * v + y := by
    rw [Nat.mul_comm (cellMod b i) u, Nat.mul_comm (cellMod b i) v]
    exact eu.symm.trans ev
  exact ne (splitUnique ((nltIff _ _).mp hx) ((nltIff _ _).mp hy) e).2

theorem readTrace {step : Nat → Nat → Nat} {f : Nat → Nat}
    (init : f 0 = 1) (next : ∀ i, f i.succ = step i (f i))
    {n z : Nat} (trace : nTrace step n z) : z = f n := by
  apply Decidable.byContradiction
  intro bad
  apply trace
  intro a row
  apply row
  intro b cells
  apply cells
  intro first rest
  apply rest
  intro advance last
  have atIndex (i : Nat) (hi : i ≤ n) : nCell a b i (f i) := by
    induction i with
    | zero => rw [init]; exact first
    | succ i ih =>
      rw [next]
      exact advance i _ ((nltIff i n).mpr hi) (ih (Nat.le_of_lt hi))
  exact bad (singleCell last (atIndex n (Nat.le_refl n)))

theorem traceIff {step : Nat → Nat → Nat} {f : Nat → Nat}
    (init : f 0 = 1) (next : ∀ i, f i.succ = step i (f i))
    (n z : Nat) (total : nEx (nTrace step n)) : nTrace step n z ↔ z = f n :=
  ⟨readTrace init next, fun e no => total fun k h =>
    have eq : k = z := (readTrace init next h).trans e.symm
    (eq ▸ h : nTrace step n z) no⟩

def facNat : Nat → Nat
  | 0 => 1
  | Nat.succ n => Nat.succ n * facNat n

theorem nPowerIff
    (total : ∀ a n, nEx (nTrace (fun _ x => x*a) n))
    (a n z : Nat) : nTrace (fun _ x => x*a) n z ↔ z = a ^ n :=
  traceIff (f := fun i => a ^ i) rfl (fun _ => rfl) n z (total a n)
theorem nFactorialIff
    (total : ∀ n, nEx (nTrace (fun i x => i.succ*x) n))
    (n z : Nat) : nTrace (fun i x => i.succ*x) n z ↔ z = facNat n :=
  traceIff (f := facNat) rfl (fun _ => rfl) n z (total n)

-- Bounds on floor division, the binary logarithm and Newton's method.
-- We use the defining recursions and elementary arithmetic throughout.
theorem cancelAdd {a b c : Nat} (h : a + b ≤ a + c) : b ≤ c :=
  Nat.le_of_not_gt fun lt => Nat.not_lt_of_ge h (Nat.add_lt_add_left lt a)

theorem divLower (n k : Nat) : k * (n / k) ≤ n := by
  cases k with
  | zero => rw [Nat.zero_mul]; exact Nat.zero_le _
  | succ k =>
    exact Nat.le.intro (splitNat (Nat.succ_pos k) n)

theorem divUpper (n : Nat) {k : Nat} (hk : 0 < k) : n < k * (n / k + 1) := by
  have e := Nat.add_lt_add_left (Nat.mod_lt n hk) (k * (n / k))
  rw [splitNat hk n] at e
  rw [Nat.mul_succ]
  exact e

theorem halfBounds {n : Nat} (h : 2 ≤ n) : 0 < n / 2 ∧ n / 2 < n := by
  have p : 0 < n / 2 := by
    apply Nat.pos_of_ne_zero
    intro e
    have t := divUpper n (Nat.succ_pos 1)
    rw [e] at t
    exact Nat.not_lt_of_ge h t
  have t := Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ Nat.zero_lt_one) p
  rw [Nat.one_mul] at t
  exact ⟨p,Nat.lt_of_lt_of_le t (divLower n 2)⟩

noncomputable abbrev logFuel (fuel n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ f t => (Nat.ble 2 t).rec 0 (f (t / 2)).succ) fuel n

def logSpec (n l : Nat) :=
  n < 2 ^ l.succ ∧ (0 < n → 2 ^ l ≤ n) ∧ (n = 0 → l = 0)

theorem logNext {n l : Nat} (p : 2 ≤ n) (h : logSpec (n / 2) l) :
    logSpec n l.succ := by
  have e (u : Nat) : 2 ^ u.succ = 2 * 2 ^ u := Nat.mul_comm _ _
  refine ⟨?_,fun _ => ?_,fun eq => ?_⟩
  · rw [e]
    exact Nat.lt_of_lt_of_le (divUpper n (Nat.succ_pos 1)) (Nat.mul_le_mul_left 2 h.1)
  · rw [e]
    exact Nat.le_trans (Nat.mul_le_mul_left 2 (h.2.1 (halfBounds p).1)) (divLower n 2)
  · subst n
    exact False.elim (Nat.not_lt_zero _ p)

theorem logZero : logSpec 0 0 :=
  ⟨Nat.succ_pos 1, fun p => p,fun _ => rfl⟩

theorem logBounds (fuel n : Nat) (p : n ≤ fuel) : logSpec n (logFuel fuel n) := by
  induction fuel generalizing n with
  | zero => cases p; exact logZero
  | succ k ih =>
    cases n with
    | zero => exact logZero
    | succ n =>
      cases n with
      | zero => exact ⟨Nat.lt_succ_self _,fun _ => Nat.le_refl _,fun e => nomatch e⟩
      | succ n =>
        have h : 2 ≤ n.succ.succ := Nat.succ_le_succ (Nat.succ_pos _)
        exact logNext h (ih _ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (halfBounds h).2 p)))

theorem binaryLogSpec (n : Nat) : logSpec n n.log2 :=
  logBounds n n (Nat.le_refl n)

theorem twoMono {m n : Nat} (e : m ≤ n) : 2 ^ m ≤ 2 ^ n := by
  induction e with
  | refl => exact Nat.le_refl _
  | @step n _ ih =>
    exact Nat.le_trans ih (Nat.le.intro (congrArg (· + 2^n) (Nat.mul_one (2^n)).symm))

theorem twoAdd (a b : Nat) : 2 ^ (a+b) = 2^a * 2^b := by
  induction b with
  | zero => exact (Nat.mul_one _).symm
  | succ b ih =>
    exact (congrArg (· * 2) ih).trans (mulAssoc _ _ _)

theorem shiftNat (v n : Nat) : v <<< n = v * 2^n := by
  induction n generalizing v with
  | zero => exact (Nat.mul_one _).symm
  | succ i ih =>
    change (2*v) <<< i = v * (2^i * 2)
    rw [ih, mulAssoc, Nat.mul_comm 2, mulAssoc]

theorem shiftBound (n : Nat) :
    n < (1 <<< (n.log2 / 2 + 1)) * (1 <<< (n.log2 / 2 + 1)) := by
  have h := divUpper n.log2 (Nat.succ_pos 1)
  have l := (binaryLogSpec n).1
  have v := Nat.lt_of_lt_of_le l (twoMono h)
  rw [double,twoAdd] at v
  rw [shiftNat,Nat.one_mul]
  exact v

theorem halfAM {a b t : Nat} (ha : a ≤ t) (h : a + b ≤ t + t) : a*b ≤ t*t := by
  obtain ⟨u,e⟩ := Nat.le.dest ha
  have hb : b ≤ t + u := by
    apply cancelAdd (a := a)
    rw [Nat.add_comm t u, ← Nat.add_assoc, e]
    exact h
  apply Nat.le_trans (Nat.mul_le_mul_left a hb)
  rw [Nat.mul_add, Nat.mul_comm a t]
  have v := Nat.add_le_add_left (Nat.mul_le_mul_right u ha) (t*a)
  rw [← Nat.mul_add, e] at v
  exact v

theorem productBound {a b t : Nat} (h : a + b ≤ t + t) : a*b ≤ t*t := by
  by_cases ha : a ≤ t
  · exact halfAM ha h
  have hb : b ≤ t := Nat.le_of_not_gt fun e =>
    Nat.not_lt_of_ge h (Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left e t) (Nat.add_le_add_right (Nat.le_of_lt (Nat.lt_of_not_ge ha)) b))
  rw [Nat.mul_comm,Nat.add_comm a b] at *
  exact halfAM hb h

abbrev newGuess (n k : Nat) := (k + n/k)/2
def safe (n k : Nat) := n < k.succ * k.succ
theorem guessSafe {n k : Nat} (p : 0 < k) : safe n (newGuess n k) := by
  have e := divUpper (k + n/k) (Nat.succ_pos 1)
  rw [double] at e
  exact Nat.lt_of_lt_of_le (divUpper n p)
    (productBound (a := k) (b := n/k + 1) (t := (newGuess n k).succ) e)

theorem guessStops {n k : Nat} (h : ¬newGuess n k < k) : k*k ≤ n := by
  have v := Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_of_not_gt h))
    (divLower (k + n/k) 2)
  rw [double] at v
  exact Nat.le_trans (Nat.mul_le_mul_left k (cancelAdd v)) (divLower n k)

abbrev rootStep (n k : Nat) (cont : (j : Nat) → j < k → Nat) :=
  if e : newGuess n k < k then cont (newGuess n k) e else k

abbrev rootRun (n fuel k : Nat) (h : k < fuel) : Nat :=
  WellFounded.Nat.fix.go (motive := fun _ => Nat) (fun x => x) (rootStep n) fuel k h

theorem rootFuel (n k : Nat) : Nat.sqrt.iter n k =
    rootRun n (WellFounded.Nat.eager (k+1)) k (by rw [WellFounded.Nat.eager_eq]; exact Nat.lt_succ_self _) := by
  delta Nat.sqrt.iter
  rfl

abbrev rootSpec (n k : Nat) := k*k ≤ n ∧ n < k.succ*k.succ

theorem runRootSpec (n fuel k : Nat) (h : k < fuel) (upper : safe n k) :
    rootSpec n (rootRun n fuel k h) := by
  induction fuel generalizing k with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ f ih =>
    have dec (e : newGuess n k < k) : newGuess n k < f :=
      Nat.lt_of_lt_of_le e (Nat.le_of_lt_succ h)
    change rootSpec n (if e : newGuess n k < k then rootRun n f _ (dec e) else k)
    by_cases e : newGuess n k < k
    · rw [dif_pos e]
      exact ih _ _ (guessSafe (Nat.lt_of_le_of_lt (Nat.zero_le _) e))
    · rw [dif_neg e]
      exact ⟨guessStops e, upper⟩

theorem rootCorrect (n : Nat) : rootSpec n n.sqrt := by
  unfold Nat.sqrt
  by_cases small : n ≤ 1
  · rw [if_pos small]
    cases n with
    | zero => exact ⟨Nat.le_refl _,Nat.zero_lt_one⟩
    | succ n =>
      cases Nat.le_of_succ_le_succ small
      exact ⟨Nat.le_refl _,Nat.succ_le_succ (Nat.succ_pos _)⟩
  · rw [if_neg small, rootFuel]
    exact runRootSpec n _ _ _ (Nat.lt_of_lt_of_le (shiftBound n)
      (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)))

theorem rootOnly {n r s : Nat} (a : rootSpec n r) (b : rootSpec n s) : r = s :=
  Nat.le_antisymm
    (Nat.le_of_not_gt fun h => Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul h h) a.1) b.2)
    (Nat.le_of_not_gt fun h => Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul h h) b.1) a.2)

theorem nSqrtIff (n r : Nat) :
    nPair (nle (r*r) n) (nle n.succ (r.succ*r.succ)) ↔ r = n.sqrt :=
  (nAndIff (nleIff _ _) (nltIff _ _)).trans
    ⟨fun h => rootOnly h (rootCorrect n), fun e => e.symm ▸ rootCorrect n⟩


end Peanlib.Compare

namespace Peanlib.PairView
open Peanlib.Compare
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

def cleanPair (a b : Nat) : Nat := if a<b then b*b+a else a*a+a+b

def cleanUnpair (n : Nat) : Nat × Nat :=
  let s := Nat.sqrt n
  if n-s*s<s then (n-s*s,s) else (s,n-s*s-s)

def PairPA (a b n : Nat) : Prop := nPair (nle a.succ b → n=b*b+a) (nle b a → n=a*a+a+b)

def UnpairCodePA (n a b s r : Nat) : Prop :=
  nPair (nPair (nle (s*s) n) (nle n.succ (s.succ*s.succ)))
    (nPair (s*s+r=n)
      (nPair (nle r.succ s → nPair (a=r) (b=s))
        (nle s r → nPair (a=s) (s+b=r))))

theorem pairGraph (a b : Nat) : PairPA a b (cleanPair a b) := by
  unfold PairPA
  intro no; apply no
  · intro h; unfold cleanPair; rw [if_pos ((nltIff _ _).mp h)]
  · intro h; unfold cleanPair; rw [if_neg (Nat.not_lt_of_ge ((nleIff _ _).mp h))]

theorem unpairCode (n : Nat) : UnpairCodePA n (cleanUnpair n).1 (cleanUnpair n).2 (Nat.sqrt n) (n-Nat.sqrt n*Nat.sqrt n) := by
  let s := Nat.sqrt n
  let r := n-s*s
  unfold UnpairCodePA
  intro no; apply no ((nSqrtIff n s).mpr rfl)
  intro no; apply no (addSub (rootCorrect n).1)
  intro no; apply no
  · intro H
    have hr := (nltIff r s).mp H
    intro no; apply no
    · change (if r<s then (r,s) else (s,r-s)).1=r; rw [if_pos hr]
    · change (if r<s then (r,s) else (s,r-s)).2=s; rw [if_pos hr]
  · intro H
    have hr := (nleIff s r).mp H
    intro no; apply no
    · change (if r<s then (r,s) else (s,r-s)).1=s;rw [if_neg (Nat.not_lt_of_ge hr)]
    · change s+(if r<s then (r,s) else (s,r-s)).2=r;rw [if_neg (Nat.not_lt_of_ge hr)];exact addSub hr
end Peanlib.PairView

namespace Peanlib.ListEncodeGraph
open Peanlib.PairView Peanlib.Compare
universe u v
abbrev LEInv := ∀ a b n c d s r:Nat, PairPA a b n → UnpairCodePA n c d s r → nPair (c=a) (d=b)
abbrev LERecode := ∀ n a b s r k:Nat, UnpairCodePA n a b s r → PairPA a b k → k=n
abbrev LEUnpairBounds := ∀ n a b s r:Nat, UnpairCodePA n a b s r → nPair (nle a n) (nPair (nle b n) (nPair (nle (a+b) n) (nPair (¬n=0 → nle a.succ n) (n=0 → nPair (a=0) (b=0)))))
abbrev LEPairBounds := ∀ a b n:Nat, PairPA a b n → nPair (nle a n) (nPair (nle b n) (nle (a+b) n))
abbrev LECert := nPair LEInv (nPair LERecode (nPair LEUnpairBounds LEPairBounds))
theorem leUnpairPairPA (c:LECert) (a b:Nat) : cleanUnpair (cleanPair a b)=(a,b) := by
  let n:=cleanPair a b
  let p:=cleanUnpair n
  have h:nPair (p.1=a) (p.2=b):=fun no=>c (fun law _=>law a b n p.1 p.2 (Nat.sqrt n) (n-Nat.sqrt n*Nat.sqrt n) (pairGraph a b) (unpairCode n) no)
  exact Prod.ext (Decidable.byContradiction (fun no=>h (fun e _=>no e))) (Decidable.byContradiction (fun no=>h (fun _ e=>no e)))
theorem lePairUnpairPA (c:LECert) (n:Nat) : cleanPair (cleanUnpair n).1 (cleanUnpair n).2=n := by
  apply Decidable.byContradiction
  intro no
  exact c (fun _ rest=>rest (fun law _=>no (law n (cleanUnpair n).1 (cleanUnpair n).2 (Nat.sqrt n) (n-Nat.sqrt n*Nat.sqrt n) (cleanPair (cleanUnpair n).1 (cleanUnpair n).2) (unpairCode n) (pairGraph _ _))))
theorem leUnpairRightPA (c:LECert) (n:Nat) : (cleanUnpair n).2≤n := (nleIff _ _).mp (fun no=>c (fun _ rest=>rest (fun _ rest=>rest (fun law _=>law n (cleanUnpair n).1 (cleanUnpair n).2 (Nat.sqrt n) (n-Nat.sqrt n*Nat.sqrt n) (unpairCode n) (fun _ re=>re (fun r _=>r no))))))
theorem lePairRightPA (c:LECert) (a b:Nat) : b≤cleanPair a b := (nleIff _ _).mp (fun no=>c (fun _ rest=>rest (fun _ rest=>rest (fun _ law=>law a b (cleanPair a b) (pairGraph a b) (fun _ re=>re (fun r _=>r no))))))
def leDecodeStepCF (c:LECert) {α:Type u} [Encodable α] (v:Nat) (rec:∀ k:Nat,InvImage (fun x y=>x<y) (fun x:Nat=>x) k v → Option (List α)) : Option (List α) :=
  Nat.casesOn (motive:=fun v:Nat=>(∀ k:Nat,InvImage (fun x y=>x<y) (fun x:Nat=>x) k v → Option (List α)) → Option (List α)) v
    (fun _=>some [])
    (fun v rec=>Prod.casesOn (motive:=fun p:Nat×Nat=>p.2≤v → Option (List α)) (cleanUnpair v)
      (fun a b h=>(fun a l=>a::l) <$> Encodable.decode a <*> rec b (Nat.lt_succ_of_le h)) (leUnpairRightPA c v)) rec
noncomputable def leDecodeCF (c:LECert) {α:Type u} [Encodable α] (v:Nat) : Option (List α) :=
  WellFounded.Nat.fix (fun x:Nat=>x) (leDecodeStepCF c) v
theorem leDecodeFuelStable (c:LECert) {α:Type u} [Encodable α] (fuel:Nat) : ∀ (k:Nat) (hk:k<fuel) (g:Nat) (hg:k<g),
    WellFounded.Nat.fix.go (fun x:Nat=>x) (leDecodeStepCF c (α:=α)) fuel k hk=WellFounded.Nat.fix.go (fun x:Nat=>x) (leDecodeStepCF c) g k hg := by
  induction fuel with
  | zero=>intro k hk;exact False.elim (Nat.not_lt_zero _ hk)
  | succ f ih=>
    intro k hk g hg
    cases g with
    | zero=>exact False.elim (Nat.not_lt_zero _ hg)
    | succ g=>
      cases k with
      | zero=>rfl
      | succ k=>
        let p:=cleanUnpair k
        have h1:p.2<f:=Nat.lt_of_le_of_lt (leUnpairRightPA c k) (Nat.lt_of_succ_lt_succ hk)
        have h2:p.2<g:=Nat.lt_of_le_of_lt (leUnpairRightPA c k) (Nat.lt_of_succ_lt_succ hg)
        exact congrArg (fun q=>(fun a l=>a::l) <$> Encodable.decode p.1 <*> q) (ih p.2 h1 g h2)
theorem leEagerCF (n:Nat) : WellFounded.Nat.eager n=n := by unfold WellFounded.Nat.eager;split <;> rfl
theorem leGoFuelEqCF {α:Type u} {motive:α→Sort v} (h:α→Nat) (F:∀ x,(∀ y,InvImage (fun x y=>x<y) h y x → motive y) → motive x) (a b:Nat) (x:α) (ha:h x<a) (hb:h x<b) (e:a=b) :
    WellFounded.Nat.fix.go h F a x ha=WellFounded.Nat.fix.go h F b x hb := by cases e;rfl
theorem leDecodeSuccPA (c:LECert) {α:Type u} [Encodable α] (v:Nat) : leDecodeCF c (α:=α) v.succ=(fun a l=>a::l) <$> Encodable.decode (α:=α) (cleanUnpair v).1 <*> leDecodeCF c (α:=α) (cleanUnpair v).2 := by
  let p:=cleanUnpair v
  let F:=leDecodeStepCF c (α:=α)
  let h:=fun x:Nat=>x
  have h1:v.succ<v+2:=Nat.lt_succ_self _
  have hb:p.2<v+1:=Nat.lt_succ_of_le (leUnpairRightPA c v)
  have h2:p.2<p.2+1:=Nat.lt_succ_self _
  have e1:leDecodeCF c v.succ=WellFounded.Nat.fix.go h F (v+2) v.succ h1:=leGoFuelEqCF h F _ _ _ _ _ (leEagerCF _)
  have e2:leDecodeCF c p.2=WellFounded.Nat.fix.go h F (p.2+1) p.2 h2:=leGoFuelEqCF h F _ _ _ _ _ (leEagerCF _)
  change leDecodeCF c v.succ=(fun a l=>a::l) <$> Encodable.decode p.1 <*> leDecodeCF c p.2
  rw [e1,e2]
  exact congrArg (fun q=>(fun a l=>a::l) <$> Encodable.decode p.1 <*> q) (leDecodeFuelStable c (v+1) p.2 hb (p.2+1) h2)
theorem leDecodeEncodePA (c:LECert) {α:Type u} [Encodable α] (l:List α) : leDecodeCF c (Encodable.encodeList l)=some l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change leDecodeCF c ((cleanPair (Encodable.encode a) (Encodable.encodeList l)).succ)=some (a::l)
    rw [leDecodeSuccPA c,leUnpairPairPA c (Encodable.encode a) (Encodable.encodeList l),Encodable.encodek,ih]
    rfl
@[instance_reducible] noncomputable def leEncodableCF (c:LECert) (α:Type u) [Encodable α] : Encodable (List α) := ⟨Encodable.encodeList,leDecodeCF c,leDecodeEncodePA c⟩
theorem leLengthBoundPA (c:LECert) {α:Type u} [Encodable α] (l:List α) : l.length≤Encodable.encodeList l := by
  induction l with
  | nil=>exact Nat.zero_le _
  | cons a l ih=>exact Nat.succ_le_succ (Nat.le_trans ih (lePairRightPA c (Encodable.encode a) (Encodable.encodeList l)))
theorem leDenumerableInvPA (c:LECert) {α:Type u} [Denumerable α] (n:Nat) : ∃ l:List α,l∈leDecodeCF c n ∧ Encodable.encodeList l=n := by
  induction n using Nat.strongRecOn with
  | ind n ih=>
    cases n with
    | zero=>exact ⟨[],rfl,rfl⟩
    | succ v=>
      let p:=cleanUnpair v
      have hb:p.2<v+1:=Nat.lt_succ_of_le (leUnpairRightPA c v)
      obtain ⟨a,ha,ea⟩:=Denumerable.decode_inv (α:=α) p.1
      obtain ⟨l,hl,el⟩:=ih p.2 hb
      refine ⟨a::l,?_,?_⟩
      · change leDecodeCF c v.succ=some (a::l)
        rw [leDecodeSuccPA c]
        change (fun a l=>a::l) <$> Encodable.decode p.1 <*> leDecodeCF c p.2=some (a::l)
        change Encodable.decode p.1=some a at ha
        change leDecodeCF c p.2=some l at hl
        rw [ha,hl]
        rfl
      · change (cleanPair (Encodable.encode a) (Encodable.encodeList l)).succ=v.succ
        rw [ea,el]
        exact congrArg Nat.succ (lePairUnpairPA c v)
end Peanlib.ListEncodeGraph

namespace Peanlib.ListEncodeGraph
open Peanlib.PairView Peanlib.Compare
universe u
theorem lePairUniquePA (c:LECert) (a b n:Nat) (h:PairPA a b n) : n=cleanPair a b := by
  let p:=cleanUnpair n
  have hc:nPair (p.1=a) (p.2=b):=fun no=>c (fun law _=>law a b n p.1 p.2 (Nat.sqrt n) (n-Nat.sqrt n*Nat.sqrt n) h (unpairCode n) no)
  have ha:p.1=a:=Decidable.byContradiction (fun no=>hc (fun e _=>no e))
  have hb:p.2=b:=Decidable.byContradiction (fun no=>hc (fun _ e=>no e))
  exact (lePairUnpairPA c n).symm.trans ((congrArg (fun x=>cleanPair x p.2) ha).trans (congrArg (cleanPair a) hb))
theorem leEncodeConsPA (c:LECert) {α:Type u} [Encodable α] (a:α) (l:List α) : Encodable.encodeList (a::l)=(cleanPair (Encodable.encode a) (Encodable.encodeList l)).succ := by
  change (Nat.pair (Encodable.encode a) (Encodable.encodeList l)).succ=_
  exact congrArg Nat.succ (lePairUniquePA c _ _ _ (pairGraph _ _))
theorem leDecodeZeroPA (c:LECert) {α:Type u} [Encodable α] : leDecodeCF c (α:=α) 0=some [] := by
  let F:=leDecodeStepCF c (α:=α)
  have h:0<2:=Nat.zero_lt_succ _
  have he:leDecodeCF c (α:=α) 0=WellFounded.Nat.fix.go (fun x:Nat=>x) F 1 0 (Nat.zero_lt_succ 0):=leGoFuelEqCF (fun x:Nat=>x) F _ _ 0 (by rw [leEagerCF];exact Nat.zero_lt_succ 0) (Nat.zero_lt_succ 0) (leEagerCF 1)
  exact he.trans (leDecodeFuelStable c 1 0 (Nat.zero_lt_succ 0) 2 h)
theorem leSomeGetCF {α:Type u} (o:Option α) (h:o.isSome) : some (o.get h)=o := by
  cases o with
  | none=>exact False.elim (Bool.noConfusion h)
  | some _=>rfl
theorem leElemSomePA {α:Type u} [Denumerable α] (n:Nat) : (Encodable.decode (α:=α) n).isSome := by
  obtain ⟨a,h,_⟩:=Denumerable.decode_inv (α:=α) n
  change Encodable.decode n=some a at h
  exact h.symm ▸ rfl
def leElemOfNatCF {α:Type u} [Denumerable α] (n:Nat) : α := (Encodable.decode n).get (leElemSomePA n)
theorem leListSomePA (c:LECert) {α:Type u} [Denumerable α] (n:Nat) : (leDecodeCF c (α:=α) n).isSome := by
  obtain ⟨l,h,_⟩:=leDenumerableInvPA c (α:=α) n
  change leDecodeCF c n=some l at h
  exact h.symm ▸ rfl
noncomputable def leListOfNatCF (c:LECert) {α:Type u} [Denumerable α] (n:Nat) : List α := (leDecodeCF c n).get (leListSomePA c n)
theorem leListOfNatZeroPA (c:LECert) {α:Type u} [Denumerable α] : leListOfNatCF c (α:=α) 0=[] := Option.some.inj ((leSomeGetCF _ _).trans (leDecodeZeroPA c))
theorem leListOfNatSuccPA (c:LECert) {α:Type u} [Denumerable α] (v:Nat) : leListOfNatCF c (α:=α) v.succ=leElemOfNatCF (cleanUnpair v).1::leListOfNatCF c (cleanUnpair v).2 := by
  apply Option.some.inj
  calc
    some (leListOfNatCF c v.succ)=leDecodeCF c v.succ:=leSomeGetCF _ _
    _=(fun a l=>a::l) <$> Encodable.decode (cleanUnpair v).1 <*> leDecodeCF c (cleanUnpair v).2:=leDecodeSuccPA c v
    _=(fun a l=>a::l) <$> some (leElemOfNatCF (cleanUnpair v).1) <*> some (leListOfNatCF c (cleanUnpair v).2):=by
      have e1:some (leElemOfNatCF (α:=α) (cleanUnpair v).1)=Encodable.decode (cleanUnpair v).1:=leSomeGetCF _ _
      have e2:some (leListOfNatCF c (α:=α) (cleanUnpair v).2)=leDecodeCF c (cleanUnpair v).2:=leSomeGetCF _ _
      rw [e1,e2]
    _=some (leElemOfNatCF (cleanUnpair v).1::leListOfNatCF c (cleanUnpair v).2):=rfl
end Peanlib.ListEncodeGraph

namespace Peanlib.ListEncodeGraph
open Peanlib.PairView Peanlib.Compare
universe u v
def sigmaDecodeCF {α:Type u} {β:α→Type v} [Encodable α] [∀ a,Encodable (β a)] (n:Nat) : Option (Sigma β) :=
  (Encodable.decode (cleanUnpair n).1).bind fun a=> (Encodable.decode (cleanUnpair n).2).map (Sigma.mk a)
def sigmaEncodeCF {α:Type u} {β:α→Type v} [Encodable α] [∀ a,Encodable (β a)] (p:Sigma β) : Nat := cleanPair (Encodable.encode p.1) (Encodable.encode p.2)
theorem sigmaDecodeAtPairPA (c:LECert) {α:Type u} {β:α→Type v} [Encodable α] [∀ a,Encodable (β a)] (a b:Nat) :
    sigmaDecodeCF (β:=β) (cleanPair a b)=(Encodable.decode a).bind fun x=>(Encodable.decode b).map (Sigma.mk x) := by
  unfold sigmaDecodeCF
  rw [leUnpairPairPA c a b]
theorem sigmaDecodePA (c:LECert) {α:Type u} {β:α→Type v} [Encodable α] [∀ a,Encodable (β a)] (n:Nat) :
    sigmaDecodeCF (β:=β) n=(Encodable.decode (cleanUnpair n).1).bind fun a=>(Encodable.decode (cleanUnpair n).2).map (Sigma.mk a) :=
  (congrArg (sigmaDecodeCF (β:=β)) (lePairUnpairPA c n)).symm.trans (sigmaDecodeAtPairPA c (cleanUnpair n).1 (cleanUnpair n).2)
theorem sigmaInversePA (c:LECert) {α:Type u} {β:α→Type v} [Encodable α] [∀ a,Encodable (β a)] (p:Sigma β) : sigmaDecodeCF (β:=β) (sigmaEncodeCF p)=some p := by
  cases p with
  | mk a b=>
    unfold sigmaEncodeCF
    rw [sigmaDecodeAtPairPA c,Encodable.encodek]
    change (Encodable.decode (Encodable.encode b)).map (Sigma.mk a)=some (Sigma.mk a b)
    rw [Encodable.encodek]
    rfl
@[instance_reducible] def sigmaEncodableCF (c:LECert) (α:Type u) (β:α→Type v) [Encodable α] [∀ a,Encodable (β a)] : Encodable (Sigma β) := ⟨sigmaEncodeCF,sigmaDecodeCF,sigmaInversePA c⟩
def productDecodeCF {α:Type u} {β:Type v} [Encodable α] [Encodable β] (n:Nat) : Option (α×β) :=
    (sigmaDecodeCF (β:=fun _:α=>β) n).map fun p=>(p.1,p.2)
def productEncodeCF {α:Type u} {β:Type v} [Encodable α] [Encodable β] (p:α×β) : Nat := cleanPair (Encodable.encode p.1) (Encodable.encode p.2)
theorem prodDecodeAtPairPA (c:LECert) {α:Type u} {β:Type v} [Encodable α] [Encodable β] (a b:Nat) :
    productDecodeCF (α:=α) (β:=β) (cleanPair a b)=(Encodable.decode a).bind fun x=>(Encodable.decode b).map (Prod.mk x) := by
  unfold productDecodeCF
  rw [sigmaDecodeAtPairPA c]
  cases Encodable.decode (α:=α) a with
  | none=>rfl
  | some a=>cases Encodable.decode (α:=β) b <;> rfl
theorem prodDecodePA (c:LECert) {α:Type u} {β:Type v} [Encodable α] [Encodable β] (n:Nat) :
    productDecodeCF (α:=α) (β:=β) n=(Encodable.decode (cleanUnpair n).1).bind fun a=>(Encodable.decode (cleanUnpair n).2).map (Prod.mk a) :=
  (congrArg (productDecodeCF (α:=α) (β:=β)) (lePairUnpairPA c n)).symm.trans (prodDecodeAtPairPA c (cleanUnpair n).1 (cleanUnpair n).2)
theorem productInversePA (c:LECert) {α:Type u} {β:Type v} [Encodable α] [Encodable β] (p:α×β) : productDecodeCF (α:=α) (β:=β) (productEncodeCF p)=some p := by
  cases p with
  | mk a b=>unfold productEncodeCF;rw [prodDecodeAtPairPA c,Encodable.encodek];change (Encodable.decode (Encodable.encode b)).map (Prod.mk a)=some (a,b);rw [Encodable.encodek];rfl
@[instance_reducible] def productEncodableCF (c:LECert) (α:Type u) (β:Type v) [Encodable α] [Encodable β] : Encodable (α×β) := ⟨productEncodeCF,productDecodeCF,productInversePA c⟩
theorem sigmaDecodeOfNatPA (c:LECert) {α:Type u} {β:α→Type v} [Denumerable α] [∀ a,Denumerable (β a)] (n:Nat) :
    sigmaDecodeCF (β:=β) n=some (Sigma.mk (leElemOfNatCF (α:=α) (cleanUnpair n).1) (leElemOfNatCF (cleanUnpair n).2)) := by
  rw [sigmaDecodePA c]
  have e1:Encodable.decode (cleanUnpair n).1=some (leElemOfNatCF (α:=α) (cleanUnpair n).1):=(leSomeGetCF _ _).symm
  rw [e1]
  change (Encodable.decode (cleanUnpair n).2).map (Sigma.mk (leElemOfNatCF (α:=α) (cleanUnpair n).1))=some ⟨_,_⟩
  have e2:Encodable.decode (cleanUnpair n).2=some (leElemOfNatCF (α:=β (leElemOfNatCF (cleanUnpair n).1)) (cleanUnpair n).2):=(leSomeGetCF _ _).symm
  rw [e2]
  rfl
theorem prodDecodeOfNatPA (c:LECert) {α:Type u} {β:Type v} [Denumerable α] [Denumerable β] (n:Nat) :
    productDecodeCF (α:=α) (β:=β) n=some (leElemOfNatCF (α:=α) (cleanUnpair n).1,leElemOfNatCF (α:=β) (cleanUnpair n).2) := by
  rw [prodDecodePA c]
  have e1:Encodable.decode (cleanUnpair n).1=some (leElemOfNatCF (α:=α) (cleanUnpair n).1):=(leSomeGetCF _ _).symm
  have e2:Encodable.decode (cleanUnpair n).2=some (leElemOfNatCF (α:=β) (cleanUnpair n).2):=(leSomeGetCF _ _).symm
  rw [e1,e2]
  rfl
def sigmaOfNatCF (c:LECert) {α:Type u} {β:α→Type v} [Denumerable α] [∀ a,Denumerable (β a)] (n:Nat) : Sigma β :=
    (sigmaDecodeCF (β:=β) n).get ((sigmaDecodeOfNatPA c (β:=β) n).symm ▸ rfl)
def productOfNatCF (c:LECert) {α:Type u} {β:Type v} [Denumerable α] [Denumerable β] (n:Nat) : α×β :=
    (productDecodeCF (α:=α) (β:=β) n).get ((prodDecodeOfNatPA c (α:=α) (β:=β) n).symm ▸ rfl)
theorem sigmaOfNatPA (c:LECert) {α:Type u} {β:α→Type v} [Denumerable α] [∀ a,Denumerable (β a)] (n:Nat) :
    sigmaOfNatCF c (β:=β) n=Sigma.mk (leElemOfNatCF (α:=α) (cleanUnpair n).1) (leElemOfNatCF (cleanUnpair n).2) :=
  Option.some.inj ((leSomeGetCF _ _).trans (sigmaDecodeOfNatPA c n))
theorem productOfNatPA (c:LECert) {α:Type u} {β:Type v} [Denumerable α] [Denumerable β] (n:Nat) :
    productOfNatCF c (α:=α) (β:=β) n=(leElemOfNatCF (cleanUnpair n).1,leElemOfNatCF (cleanUnpair n).2) :=
  Option.some.inj ((leSomeGetCF _ _).trans (prodDecodeOfNatPA c n))
end Peanlib.ListEncodeGraph

universe u v
open Peanlib.PairView Peanlib.ListEncodeGraph

namespace Peanlib.ScopeListSum
theorem scopeExact_pair_encode_9150d1b72a9a63a8 : ∀ {α:Type u} {β:α → Type v} [Encodable α] [∀ a,Encodable (β a)] (a:α) (b:β a),sigmaEncodeCF (Sigma.mk a b)=cleanPair (Encodable.encode a) (Encodable.encode b) := by
  intro α β inst1 inst2 a b
  have cert : LECert := Replay.exportedNegative
  exact lePairUniquePA cert _ _ _ (pairGraph _ _)

theorem scopeExact_pair_encode_fc65e79d03daba72 : ∀ {α:Type u} {β:α → Type v} [Encodable α] [∀ a,Encodable (β a)] (n:Nat),sigmaDecodeCF (β:=β) n=(Encodable.decode (cleanUnpair n).1).bind fun a=>(Encodable.decode (cleanUnpair n).2).map (Sigma.mk a) := by
  intro α β inst1 inst2 n
  have cert : LECert := Replay.exportedNegative
  exact sigmaDecodePA cert n

theorem scopeExact_pair_encode_e6b66773d79b2d47 : ∀ {α:Type u} {β:Type v} [Encodable α] [Encodable β] (a:α) (b:β),productEncodeCF (a,b)=cleanPair (Encodable.encode a) (Encodable.encode b) := by
  intro α β inst1 inst2 a b
  have cert : LECert := Replay.exportedNegative
  exact lePairUniquePA cert _ _ _ (pairGraph _ _)

theorem scopeExact_pair_encode_516546e475ca24de : ∀ {α:Type u} {β:Type v} [Encodable α] [Encodable β] (n:Nat),productDecodeCF (α:=α) (β:=β) n=(Encodable.decode (cleanUnpair n).1).bind fun a=>(Encodable.decode (cleanUnpair n).2).map (Prod.mk a) := by
  intro α β inst1 inst2 n
  have cert : LECert := Replay.exportedNegative
  exact prodDecodePA cert n

theorem scopeExact_pair_encode_e2fe4fab46dba934 : ∀ {α:Type u} [Denumerable α] {β:α → Type v} [∀ a,Denumerable (β a)] (n:Nat),sigmaOfNatCF Replay.exportedNegative (β:=β) n=Sigma.mk (leElemOfNatCF (α:=α) (cleanUnpair n).1) (leElemOfNatCF (cleanUnpair n).2) := by
  intro α inst1 β inst2 n
  have cert : LECert := Replay.exportedNegative
  exact sigmaOfNatPA cert n

theorem scopeExact_pair_encode_902416f5f0115413 : ∀ {α:Type u} {β:Type v} [Denumerable α] [Denumerable β] (n:Nat),productOfNatCF Replay.exportedNegative (α:=α) (β:=β) n=(leElemOfNatCF (cleanUnpair n).1,leElemOfNatCF (cleanUnpair n).2) := by
  intro α β inst1 inst2 n
  have cert : LECert := Replay.exportedNegative
  exact productOfNatPA cert n

theorem scopeExact_pair_encode_122962901c9e7eff : productOfNatCF Replay.exportedNegative (α:=Nat) (β:=Nat)=cleanUnpair := by
  have cert : LECert := Replay.exportedNegative
  rfl

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_pair_encode_9150d1b72a9a63a8
#print axioms Peanlib.ScopeListSum.scopeExact_pair_encode_fc65e79d03daba72
#print axioms Peanlib.ScopeListSum.scopeExact_pair_encode_e6b66773d79b2d47
#print axioms Peanlib.ScopeListSum.scopeExact_pair_encode_516546e475ca24de
#print axioms Peanlib.ScopeListSum.scopeExact_pair_encode_e2fe4fab46dba934
#print axioms Peanlib.ScopeListSum.scopeExact_pair_encode_902416f5f0115413
#print axioms Peanlib.ScopeListSum.scopeExact_pair_encode_122962901c9e7eff

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Encodable.encode_sigma_val
  let proof := `Peanlib.ScopeListSum.scopeExact_pair_encode_9150d1b72a9a63a8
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
#print axioms Peanlib.ScopeListSum.scopeExact_pair_encode_9150d1b72a9a63a8

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Encodable.decode_sigma_val
  let proof := `Peanlib.ScopeListSum.scopeExact_pair_encode_fc65e79d03daba72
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
#print axioms Peanlib.ScopeListSum.scopeExact_pair_encode_fc65e79d03daba72

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Encodable.encode_prod_val
  let proof := `Peanlib.ScopeListSum.scopeExact_pair_encode_e6b66773d79b2d47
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
#print axioms Peanlib.ScopeListSum.scopeExact_pair_encode_e6b66773d79b2d47

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Encodable.decode_prod_val
  let proof := `Peanlib.ScopeListSum.scopeExact_pair_encode_516546e475ca24de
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
#print axioms Peanlib.ScopeListSum.scopeExact_pair_encode_516546e475ca24de

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Denumerable.sigma_ofNat_val
  let proof := `Peanlib.ScopeListSum.scopeExact_pair_encode_e2fe4fab46dba934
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
#print axioms Peanlib.ScopeListSum.scopeExact_pair_encode_e2fe4fab46dba934

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Denumerable.prod_ofNat_val
  let proof := `Peanlib.ScopeListSum.scopeExact_pair_encode_902416f5f0115413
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
#print axioms Peanlib.ScopeListSum.scopeExact_pair_encode_902416f5f0115413

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Denumerable.prod_nat_ofNat
  let proof := `Peanlib.ScopeListSum.scopeExact_pair_encode_122962901c9e7eff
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
#print axioms Peanlib.ScopeListSum.scopeExact_pair_encode_122962901c9e7eff
