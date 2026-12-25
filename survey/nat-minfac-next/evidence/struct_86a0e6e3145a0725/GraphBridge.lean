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

-- A square witness, if there is one, must be the integer square root.
theorem rootOfSquare {n r : Nat} (e : r*r = n) : n.sqrt = r := by
  subst n
  exact rootOnly (rootCorrect _) ⟨Nat.le_refl _, Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left r (Nat.le_succ _))
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self r) (Nat.succ_pos r))⟩

instance stableSquare (n : Nat) : Stable (∃ r : Nat, r*r = n) :=
  ⟨fun h => ⟨n.sqrt,Decidable.byContradiction fun bad => h fun ⟨_,e⟩ =>
    bad ((congrArg (fun x => x*x) (rootOfSquare e)).trans e)⟩⟩

theorem squarePow (r : Nat) : r ^ 2 = r*r :=
  congrArg (· * r) (Nat.one_mul r)

instance stableSquarePow (n : Nat) : Stable (∃ r : Nat, r ^ 2 = n) :=
  ⟨fun h => by
    have f : ∃ r : Nat, r*r = n :=
      Stable.take fun no => h fun ⟨r,e⟩ => no ⟨r,(squarePow r).symm.trans e⟩
    exact ⟨n.sqrt, (squarePow _).trans (by
      obtain ⟨r,e⟩ := f
      exact (congrArg (fun x => x*x) (rootOfSquare e)).trans e)⟩⟩

theorem binaryLogOnly {n r : Nat} (hn : 0 < n) (lo : 2 ^ r ≤ n)
    (hi : n < 2 ^ r.succ) : r = n.log2 :=
  Nat.le_antisymm
    (Nat.le_of_not_gt fun h => Nat.not_lt_of_ge (Nat.le_trans (twoMono h) lo) (binaryLogSpec n).1)
    (Nat.le_of_not_gt fun h =>
      Nat.not_lt_of_ge (Nat.le_trans (twoMono h) ((binaryLogSpec n).2.1 hn)) hi)

abbrev nLog2 (n z : Nat) := nPair (nle 2 1 → z = 0)
  (nPair (n = 0 → z = 0) (nle 2 2 → nle 1 n →
    nEx fun t => nPair (nTrace (fun _ x => x * 2) z t)
      (nPair (nle t n) (nle n.succ (t * 2)))))

theorem nLog2Iff (total : ∀ a n, nEx (nTrace (fun _ x => x*a) n))
    (n z : Nat) : nLog2 n z ↔ z = n.log2 := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro no
    apply h
    intro _ rest
    apply rest
    intro atZero atPos
    by_cases e : n = 0
    · exact no ((atZero e).trans ((binaryLogSpec n).2.2 e).symm)
    have p := Nat.pos_of_ne_zero e
    apply atPos ((nleIff 2 2).mpr (Nat.le_refl _)) ((nltIff _ _).mpr p)
    intro t ht
    apply ht
    intro hp size
    have eq := (nPowerIff total _ _ _).mp hp
    subst t
    apply size
    intro lo hi
    exact no (binaryLogOnly p ((nleIff _ _).mp lo) ((nltIff _ _).mp hi))
  · intro h
    subst z
    intro f
    apply f
    · intro h
      exact False.elim (Nat.not_lt_of_ge (Nat.le_refl 1) ((nleIff 2 1).mp h))
    · intro g
      apply g (binaryLogSpec n).2.2
      intro _ hn deny
      apply deny (2 ^ n.log2)
      intro k
      apply k ((nPowerIff total _ _ _).mpr rfl)
      intro j
      exact j ((nleIff _ _).mpr ((binaryLogSpec n).2.1 ((nltIff _ _).mp hn)))
        ((nltIff _ _).mpr (binaryLogSpec n).1)

-- Integer logarithms. The auxiliary computations deliberately mirror the
-- kernel definitions at the pinned revision. Reprove their specifications
-- here using only Nat arithmetic in stock Lean.
def floorAux (n : Nat) : Nat → Nat → Nat × Nat
  | _, 0 => (n, 0)
  | b, k+1 =>
    if n < b then (n, 0) else
      let (q, e) := floorAux n (b*b) k
      if q < b then (q, 2*e) else (q/b, 2*e+1)

def floorLog (b n : Nat) :=
  if b ≤ 1 then 0 else (floorAux n b n).2

def ceilAux (n : Nat) : Nat → Nat → Nat × Nat
  | b, 0 => (b/n, 0)
  | b, k+1 =>
    if n ≤ b then (b/n, 0) else
      let (q, e) := ceilAux n (b*b) k
      if q < b then (q, 2*e+1) else (q/b, 2*e)

def ceilLog (b n : Nat) :=
  if 1 < b ∧ 1 < n then (ceilAux n b n).2 + 1 else 0

theorem powDouble (b e : Nat) : b^(2*e) = (b*b)^e := by
  induction e with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ]
    exact (mulAssoc (b^(2*k)) b b).trans (congrArg (· * (b*b)) ih)

theorem nextFuel {n b k : Nat} (hb : 1 < b)
    (fuel : n < b^k.succ) (enough : b ≤ n) : n < (b*b)^k := by
  cases k with
  | zero =>
    have e : b^1 = b := Nat.one_mul b
    exact False.elim (Nat.not_lt_of_ge enough (e ▸ fuel))
  | succ k =>
    rw [← powDouble]
    have h : k.succ.succ ≤ 2*k.succ := by
      rw [Nat.mul_succ, Nat.mul_comm 2 k, Nat.mul_succ k 1, Nat.mul_one]
      exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.le_add_right _ _))
    exact Nat.lt_of_lt_of_le fuel (Nat.pow_le_pow_right (Nat.lt_trans Nat.zero_lt_one hb) h)

theorem baseGrow {b : Nat} (hb : 1 < b) : b < b*b := by
  have h := Nat.mul_lt_mul_of_pos_right hb (Nat.lt_trans Nat.zero_lt_one hb)
  rw [Nat.one_mul] at h
  exact h

theorem fuelBound {b : Nat} (hb : 1 < b) (n : Nat) : n < b^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have h := Nat.mul_lt_mul_of_pos_right hb (Nat.lt_of_le_of_lt (Nat.zero_le _) ih)
    rw [Nat.one_mul, Nat.mul_comm] at h
    exact Nat.lt_of_le_of_lt ih h

theorem quotPositive {q b : Nat} (hb : 0 < b) (hq : b ≤ q) : 0 < q/b := by
  apply Nat.pos_of_ne_zero
  intro eq
  have t := divUpper q hb
  rw [eq, Nat.mul_one] at t
  exact Nat.not_lt_of_ge hq t

theorem quotBelow {q b : Nat} (hq : q < b*b) : q/b < b := by
  apply Nat.lt_of_not_ge
  intro e
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left _ e) (divLower _ _)) hq

def floorRange (n b : Nat) (r : Nat × Nat) : Prop :=
  0 < r.1 ∧ r.1 < b ∧ b^r.2*r.1 ≤ n ∧ n < b^r.2*r.1.succ

theorem floorRangeNext {n b q e : Nat} (hb : 1 < b)
    (h : floorRange n (b*b) (q,e)) :
    floorRange n b (if q < b then (q, 2*e) else (q/b, 2*e+1)) := by
  have bp := Nat.lt_trans Nat.zero_lt_one hb
  obtain ⟨p,size,left,right⟩ := h
  by_cases small : q < b
  · rw [if_pos small]
    refine ⟨p,small,?_,?_⟩
    · change b^(2*e)*q ≤ n
      rw [powDouble]
      exact left
    · change n < b^(2*e)*q.succ
      rw [powDouble]
      exact right
  · rw [if_neg small]
    refine ⟨quotPositive bp (Nat.le_of_not_lt small),quotBelow size,?_,?_⟩
    · change b^(2*e)*b*(q/b) ≤ n
      rw [powDouble, mulAssoc]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (divLower _ _)) left
    · change n < b^(2*e)*b*(q/b).succ
      rw [powDouble, mulAssoc]
      exact Nat.lt_of_lt_of_le right (Nat.mul_le_mul_left _ (divUpper _ bp))

theorem floorRangeProof {b n : Nat} (hb : 1 < b)
    (hn : 0 < n) (k : Nat) (fuel : n < b^k) : floorRange n b (floorAux n b k) := by
  induction k generalizing b with
  | zero => exact False.elim (Nat.not_lt_of_ge hn fuel)
  | succ k ih =>
    rw [floorAux]
    by_cases small : n < b
    · rw [if_pos small]
      refine ⟨hn,small,?_,?_⟩
      · change 1*n ≤ n
        rw [Nat.one_mul]
        exact Nat.le_refl _
      · change n < 1*n.succ
        rw [Nat.one_mul]
        exact Nat.lt_succ_self _
    · rw [if_neg small]
      have t := ih (Nat.lt_trans hb (baseGrow hb)) (nextFuel hb fuel (Nat.le_of_not_lt small))
      cases h : floorAux n (b*b) k with
      | mk q e =>
        rw [h] at t
        exact floorRangeNext hb t

theorem floorRangeBounds {n b : Nat} {r : Nat × Nat} (h : floorRange n b r) :
    b^r.2 ≤ n ∧ n < b^r.2.succ := by
  refine ⟨?_,Nat.lt_of_lt_of_le h.2.2.2 (Nat.mul_le_mul_left _ h.2.1)⟩
  have p := Nat.mul_le_mul_left (b^r.2) h.1
  rw [Nat.mul_one] at p
  exact Nat.le_trans p h.2.2.1

theorem floorBounds {n b : Nat} (hb : 1 < b) (hn : 0 < n) :
    b^(floorLog b n) ≤ n ∧ n < b^(floorLog b n).succ := by
  rw [floorLog, if_neg (Nat.not_le_of_lt hb)]
  exact floorRangeBounds (floorRangeProof hb hn n (fuelBound hb n))

theorem floorSmall {b : Nat} (hb : b ≤ 1) (n : Nat) : floorLog b n = 0 := by
  rw [floorLog, if_pos hb]

theorem floorZero (b : Nat) : floorLog b 0 = 0 := by
  by_cases hb : b ≤ 1
  · exact floorSmall hb _
  · rw [floorLog, if_neg hb]
    rfl

theorem floorOnly {b n z : Nat} (hb : 1 < b) (hn : 0 < n)
    (lo : b^z ≤ n) (hi : n < b^z.succ) : z = floorLog b n := by
  have bp := Nat.lt_trans Nat.zero_lt_one hb
  obtain ⟨low,high⟩ := floorBounds hb hn
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt fun e =>
      Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_right bp e) lo) high
  · exact Nat.le_of_not_gt fun e =>
      Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_right bp e) low) hi

abbrev nLog (b n z : Nat) := nPair (nle b 1 → z = 0)
  (nPair (n = 0 → z = 0) (nle 2 b → nle 1 n →
    nEx fun t => nPair (nTrace (fun _ x => x * b) z t)
      (nPair (nle t n) (nle n.succ (t * b)))))

theorem nLogIff (total : ∀ a n, nEx (nTrace (fun _ x => x*a) n))
    (b n z : Nat) : nLog b n z ↔ z = floorLog b n := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro no
    apply h
    intro small rest
    by_cases hb : b ≤ 1
    · exact no ((small ((nleIff _ _).mpr hb)).trans (floorSmall hb n).symm)
    have big := Nat.lt_of_not_ge hb
    apply rest
    intro zero positive
    by_cases hn : n = 0
    · subst n
      exact no ((zero rfl).trans (floorZero b).symm)
    have p := Nat.pos_of_ne_zero hn
    apply positive ((nltIff _ _).mpr big) ((nltIff _ _).mpr p)
    intro t ht
    apply ht
    intro trace size
    have eq := (nPowerIff total _ _ _).mp trace
    subst t
    apply size
    intro lo hi
    exact no (floorOnly big p ((nleIff _ _).mp lo) ((nltIff _ _).mp hi))
  · intro h
    subst z
    intro f
    apply f
    · intro hb
      exact floorSmall ((nleIff _ _).mp hb) n
    · intro g
      apply g
      · intro e
        subst n
        exact floorZero b
      · intro hb hn deny
        have h := floorBounds ((nltIff _ _).mp hb) ((nltIff _ _).mp hn)
        apply deny (b ^ floorLog b n)
        intro k
        apply k ((nPowerIff total _ _ _).mpr rfl)
        intro j
        exact j ((nleIff _ _).mpr h.1) ((nltIff _ _).mpr h.2)

-- For a ceiling logarithm the accumulated quotient runs in the other
-- direction. The exponent stored by ceilAux is the predecessor.
def ceilRange (n b : Nat) (r : Nat × Nat) : Prop :=
  0 < r.1 ∧ r.1 < b ∧ n*r.1 ≤ b^r.2.succ ∧ b^r.2.succ < n*r.1.succ

theorem ceilStart {b n : Nat} (hn : 1 < n) (h : n ≤ b) :
    ceilRange n b (b/n, 0) := by
  have np := Nat.lt_trans Nat.zero_lt_one hn
  refine ⟨quotPositive np h,?_,?_,?_⟩
  · apply Nat.lt_of_not_ge
    intro g
    have less := Nat.mul_lt_mul_of_pos_right hn (Nat.lt_of_lt_of_le np h)
    rw [Nat.one_mul] at less
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left n g) (divLower _ _)) less
  · change n*(b/n) ≤ 1*b
    rw [Nat.one_mul]
    exact divLower _ _
  · change 1*b < n*(b/n).succ
    rw [Nat.one_mul]
    exact divUpper _ np

theorem powLift (b e : Nat) : b^(2*e+1)*b = (b*b)^e.succ := by
  exact (mulAssoc (b^(2*e)) b b).trans (congrArg (· * (b*b)) (powDouble b e))

theorem ceilRangeNext {n b q e : Nat} (hb : 1 < b)
    (h : ceilRange n (b*b) (q,e)) :
    ceilRange n b (if q < b then (q,2*e+1) else (q/b,2*e)) := by
  have bp := Nat.lt_trans Nat.zero_lt_one hb
  obtain ⟨p,size,left,right⟩ := h
  by_cases small : q < b
  · rw [if_pos small]
    refine ⟨p,small,?_,?_⟩
    · change n*q ≤ b^(2*e+1)*b
      rw [powLift]
      exact left
    · change b^(2*e+1)*b < n*q.succ
      rw [powLift]
      exact right
  · rw [if_neg small]
    refine ⟨quotPositive bp (Nat.le_of_not_lt small),quotBelow size,?_,?_⟩
    · change n*(q/b) ≤ b^(2*e+1)
      apply Nat.le_of_not_gt
      intro lt
      have less := Nat.mul_lt_mul_of_pos_right lt bp
      rw [powLift, mulAssoc, Nat.mul_comm (q/b)] at less
      exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left _ (divLower _ _)) left) less
    · change b^(2*e+1) < n*(q/b).succ
      apply Nat.lt_of_not_ge
      intro ge
      have upper := Nat.mul_le_mul_right b ge
      rw [powLift, mulAssoc, Nat.mul_comm (q/b).succ] at upper
      exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left _ (divUpper _ bp)) upper) right

theorem ceilRangeProof {b n : Nat} (hb : 1 < b)
    (hn : 1 < n) (k : Nat) (fuel : n < b^k) : ceilRange n b (ceilAux n b k) := by
  induction k generalizing b with
  | zero => exact False.elim (Nat.not_lt_of_ge (Nat.le_of_lt hn) fuel)
  | succ k ih =>
    rw [ceilAux]
    by_cases small : n ≤ b
    · rw [if_pos small]
      exact ceilStart hn small
    · rw [if_neg small]
      have t := ih (Nat.lt_trans hb (baseGrow hb)) (nextFuel hb fuel
        (Nat.le_of_lt (Nat.lt_of_not_ge small)))
      cases h : ceilAux n (b*b) k with
      | mk q e =>
        rw [h] at t
        exact ceilRangeNext hb t

theorem ceilRangeBounds {n b : Nat} {r : Nat × Nat} (h : ceilRange n b r) :
    b^r.2 < n ∧ n ≤ b^r.2.succ := by
  constructor
  · apply Nat.lt_of_not_ge
    intro ge
    exact Nat.not_lt_of_ge (Nat.mul_le_mul ge h.2.1) h.2.2.2
  · have p := Nat.mul_le_mul_left n h.1
    rw [Nat.mul_one] at p
    exact Nat.le_trans p h.2.2.1

theorem ceilBounds {n b : Nat} (hb : 1 < b) (hn : 1 < n) :
    ∃ r, r.succ = ceilLog b n ∧ b^r < n ∧ n ≤ b^r.succ := by
  rw [ceilLog, if_pos (And.intro hb hn)]
  exact ⟨_,rfl,ceilRangeBounds (ceilRangeProof hb hn n (fuelBound hb n))⟩

theorem ceilOnly {n b r : Nat} (hb : 1 < b) (hn : 1 < n)
    (lo : b^r < n) (hi : n ≤ b^r.succ) : r.succ = ceilLog b n := by
  obtain ⟨k,e,low,high⟩ := ceilBounds hb hn
  have bp := Nat.lt_trans Nat.zero_lt_one hb
  have eq : r = k := Nat.le_antisymm
    (Nat.le_of_not_gt fun lt =>
      Nat.not_lt_of_ge (Nat.le_trans high (Nat.pow_le_pow_right bp lt)) lo)
    (Nat.le_of_not_gt fun lt =>
      Nat.not_lt_of_ge (Nat.le_trans hi (Nat.pow_le_pow_right bp lt)) low)
  exact (congrArg Nat.succ eq).trans e

theorem ceilSmall {b n : Nat} (h : ¬(1 < b ∧ 1 < n)) : ceilLog b n = 0 := by
  rw [ceilLog, if_neg h]

abbrev nClog (b n z : Nat) := nPair (nle b 1 → z = 0)
  (nPair (nle n 1 → z = 0) (nle 2 b → nle 2 n →
    nEx fun r => nEx fun t => nPair (r.succ = z)
      (nPair (nTrace (fun _ x => x * b) r t)
        (nPair (nle t.succ n) (nle n (t * b))))))

theorem nClogIff (total : ∀ a n, nEx (nTrace (fun _ x => x*a) n))
    (b n z : Nat) : nClog b n z ↔ z = ceilLog b n := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro no
    apply h
    intro small rest
    by_cases hb : b ≤ 1
    · exact no ((small ((nleIff _ _).mpr hb)).trans
        (ceilSmall (fun h => Nat.not_lt_of_ge hb h.1)).symm)
    apply rest
    intro low big
    by_cases hn : n ≤ 1
    · exact no ((low ((nleIff _ _).mpr hn)).trans
        (ceilSmall (fun h => Nat.not_lt_of_ge hn h.2)).symm)
    have a := Nat.lt_of_not_ge hb
    have p := Nat.lt_of_not_ge hn
    apply big ((nltIff _ _).mpr a) ((nltIff _ _).mpr p)
    intro r hr
    apply hr
    intro t ht
    apply ht
    intro e data
    apply data
    intro trace size
    have eq := (nPowerIff total _ _ _).mp trace
    subst t
    apply size
    intro left right
    exact no (e.symm.trans (ceilOnly a p ((nltIff _ _).mp left) ((nleIff _ _).mp right)))
  · intro h
    subst z
    intro f
    apply f
    · intro hb
      exact ceilSmall (fun p => Nat.not_lt_of_ge ((nleIff _ _).mp hb) p.1)
    · intro g
      apply g
      · intro hn
        exact ceilSmall (fun p => Nat.not_lt_of_ge ((nleIff _ _).mp hn) p.2)
      · intro hb hn no
        obtain ⟨r,e,left,right⟩ := ceilBounds ((nltIff _ _).mp hb) ((nltIff _ _).mp hn)
        apply no r
        intro deny
        apply deny (b^r)
        intro k
        apply k e
        intro l
        apply l ((nPowerIff total _ _ _).mpr rfl)
        intro j
        exact j ((nltIff _ _).mpr left) ((nleIff _ _).mpr right)

instance splitNeg {P : Prop} [Splits P] : Splits (¬P) :=
  ⟨(Splits.split (P := P)).elim (fun p => .inr (fun h => h p)) Or.inl⟩

theorem npredIff (n k : Nat) :
    nPair (nle 1 n → 1 + k = n) (nle n 1 → k = 0) ↔ k = n.pred := by
  have e : n.pred = n - 1 := by cases n <;> rfl
  rw [e]
  exact nsubIff n 1 k

-- A Fibonacci table starts with 0 and 1, unlike the one-step
-- recurrences used by powers and factorials.
def iterNat {α : Sort u} (f : α → α) : Nat → α → α
  | 0, a => a
  | k+1, a => iterNat f k (f a)

def fibStep (p : Nat × Nat) : Nat × Nat := (p.2, p.1 + p.2)
def fibNat (n : Nat) := (iterNat fibStep n (0,1)).1

theorem iterateOnce (n : Nat) (p : Nat × Nat) :
    iterNat fibStep n.succ p = fibStep (iterNat fibStep n p) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [iterNat, iterNat.eq_2 fibStep p n]
    exact ih _

theorem fibNext (n : Nat) : fibNat n.succ.succ = fibNat n + fibNat n.succ := by
  unfold fibNat
  rw [iterateOnce n.succ, iterateOnce n]
  rfl

abbrev nFib (n z : Nat) :=
  nEx fun a => nEx fun b => nPair (nCell a b 0 0) (nPair (nCell a b 1 1)
    (nPair (∀ i x y, nle i.succ.succ n → nCell a b i x → nCell a b i.succ y →
      nCell a b i.succ.succ (x+y)) (nCell a b n z)))

theorem fibRead {n z : Nat} (p : nFib n z) : z = fibNat n := by
  apply Decidable.byContradiction
  intro bad
  apply p
  intro a ha
  apply ha
  intro b hb
  apply hb
  intro zero more
  apply more
  intro one rest
  apply rest
  intro next last
  have paired (i : Nat) (hi : i ≤ n) :
      nCell a b i (fibNat i) ∧ (i.succ ≤ n → nCell a b i.succ (fibNat i.succ)) := by
    induction i with
    | zero => exact ⟨zero,fun _ => one⟩
    | succ i ih =>
      obtain ⟨l,r⟩ := ih (Nat.le_of_lt hi)
      refine ⟨r hi,fun h => ?_⟩
      rw [fibNext]
      exact next i _ _ ((nleIff _ _).mpr h) l (r hi)
  exact bad (singleCell last (paired n (Nat.le_refl _)).1)

theorem nFibIff (total : ∀ n, nEx (nFib n)) (n z : Nat) : nFib n z ↔ z = fibNat n :=
  ⟨fibRead, fun e bad => total n fun k h =>
    have eq : k = z := (fibRead h).trans e.symm
    (eq ▸ h : nFib n z) bad⟩

-- The stock recurrence has the same reduction equations as the
-- Peano natural-number binomial coefficient in the pinned source.
def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => chooseNat n k + chooseNat n (k+1)

theorem chooseEmpty {n k : Nat} (h : n < k) : chooseNat n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ k =>
      have a := Nat.lt_of_succ_lt_succ h
      rw [chooseNat, ih a, ih (Nat.lt_succ_of_lt a)]

theorem chooseSelf (n : Nat) : chooseNat n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chooseNat, ih, chooseEmpty (Nat.lt_succ_self _)]

theorem facPos (n : Nat) : 0 < facNat n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [facNat]
    exact Nat.mul_pos (Nat.succ_pos _) ih

theorem facStepProd {n k r : Nat} (sum : k.succ + r.succ = n.succ)
    (h : facNat k * facNat r.succ * chooseNat n k = facNat n)
    (j : facNat k.succ * facNat r * chooseNat n k.succ = facNat n) :
    facNat k.succ * facNat r.succ * chooseNat n.succ k.succ = facNat n.succ := by
  have a : facNat k.succ * facNat r.succ * chooseNat n k = k.succ * facNat n := by
    rw [facNat.eq_2 k, mulAssoc k.succ, mulAssoc k.succ, h]
  have b : facNat k.succ * facNat r.succ * chooseNat n k.succ = r.succ * facNat n := by
    rw [facNat.eq_2 r, mulSwap _ r.succ, mulAssoc r.succ, j]
  rw [chooseNat, Nat.mul_add, a, b, Nat.mul_comm k.succ, Nat.mul_comm r.succ, ← Nat.mul_add, sum,
    Nat.mul_comm, facNat.eq_2 n]

theorem facSplit (n k r : Nat) (sum : k + r = n) :
    facNat k * facNat r * chooseNat n k = facNat n := by
  induction n generalizing k r with
  | zero =>
    cases k with
    | zero =>
      rw [Nat.zero_add] at sum
      subst r
      rfl
    | succ k =>
      rw [Nat.succ_add] at sum
      exact nomatch sum
  | succ n ih =>
    cases k with
    | zero =>
      rw [Nat.zero_add] at sum
      subst r
      rw [facNat.eq_1, Nat.one_mul, chooseNat, Nat.mul_one]
    | succ k =>
      cases r with
      | zero =>
        rw [Nat.add_zero] at sum
        rw [sum, facNat.eq_1, Nat.mul_one, chooseSelf, Nat.mul_one]
      | succ r =>
        have left : k + r.succ = n := Nat.succ.inj ((Nat.succ_add _ _).symm.trans sum)
        have right : k.succ + r = n := Nat.succ.inj ((Nat.add_succ _ _).symm.trans sum)
        exact facStepProd sum (ih _ _ left) (ih _ _ right)

abbrev nFac (n : Nat) := nTrace (fun i x => i.succ*x) n

abbrev nChoose (n k z : Nat) := nPair
  (nle n.succ k → z = 0)
  (nle k n → nEx fun r => nEx fun x => nEx fun y => nEx fun w =>
    nPair (k+r = n) (nPair (nFac n x) (nPair (nFac k y)
      (nPair (nFac r w) (y*w*z = x)))))

theorem nChooseIff (total : ∀ n, nEx (nFac n))
    (n k z : Nat) : nChoose n k z ↔ z = chooseNat n k := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro bad
    apply h
    intro zero pos
    by_cases order : k ≤ n
    · apply pos ((nleIff _ _).mpr order)
      intro r er
      apply er
      intro x ex
      apply ex
      intro y ey
      apply ey
      intro w witnesses
      apply witnesses
      intro e more
      apply more
      intro h₁ rest
      apply rest
      intro h₂ last
      apply last
      intro h₃ value
      have a := (nFactorialIff total _ _).mp h₁
      have b := (nFactorialIff total _ _).mp h₂
      have c := (nFactorialIff total _ _).mp h₃
      rw [a,b,c] at value
      exact bad (mulCancel (Nat.mul_pos (facPos k) (facPos r))
        (value.trans (facSplit n k r e).symm))
    · have lt := Nat.lt_of_not_ge order
      exact bad ((zero ((nltIff _ _).mpr lt)).trans (chooseEmpty lt).symm)
  · intro h
    subst z
    intro f
    apply f
    · exact fun e => chooseEmpty ((nltIff _ _).mp e)
    · intro le no
      obtain ⟨r,e⟩ := Nat.le.dest ((nleIff _ _).mp le)
      apply no r
      intro nx
      apply nx (facNat n)
      intro ny
      apply ny (facNat k)
      intro nw
      apply nw (facNat r)
      intro p
      apply p e
      intro q
      apply q ((nFactorialIff total _ _).mpr rfl)
      intro s
      apply s ((nFactorialIff total _ _).mpr rfl)
      intro t
      exact t ((nFactorialIff total _ _).mpr rfl) (facSplit n k r e)

-- A constructive finite search is enough to recover bounded witnesses
-- from the negative interpretation. No choice of a global witness function.
theorem splitWindow (P : Nat → Prop) [∀ k, Splits (P k)] (n : Nat) :
    (∃ k, k < n ∧ P k) ∨ ¬ (∃ k, k < n ∧ P k) := by
  induction n with
  | zero => exact .inr (fun ⟨_,h,_⟩ => Nat.not_lt_zero _ h)
  | succ n ih =>
    cases ih with
    | inl f =>
      obtain ⟨k,h,p⟩ := f
      exact .inl ⟨k,Nat.lt_succ_of_lt h,p⟩
    | inr no =>
      cases Splits.split (P := P n) with
      | inl hn => exact .inl ⟨n,Nat.lt_succ_self n,hn⟩
      | inr hn =>
        exact .inr fun ⟨k,h,p⟩ =>
          (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h)).elim
            (fun e => no ⟨k,e,p⟩) (fun e => hn (e ▸ p))

instance boundedStable (P : Nat → Prop) [∀ k, Splits (P k)] (n : Nat) :
    Stable (∃ k, k < n ∧ P k) :=
  ⟨fun h => (splitWindow P n).elim id (fun no => False.elim (h no))⟩

theorem splitReduced (P : Nat → Prop) [∀ k, Splits (P k)] (n : Nat)
    (shrink : ∀ i, P i → ∃ j, j < n ∧ P j) : (∃ k, P k) ∨ ¬ (∃ k, P k) :=
  (splitWindow P n).elim (fun ⟨i,_,p⟩ => .inl ⟨i,p⟩)
    (fun no => .inr (fun ⟨i,p⟩ => no (shrink i p)))

theorem reduceFactor {x a c : Nat} (le : x * a ≤ c) :
    ∃ y, y < c.succ ∧ y * a = x * a := by
  cases a with
  | zero => exact ⟨0,Nat.succ_pos _,rfl⟩
  | succ a =>
    exact ⟨x,Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_left _ _) le),rfl⟩

instance splitLinearTail (t b c : Nat) : Splits (∃ y : Nat, t + y*b = c) :=
  ⟨splitReduced (fun y => t + y*b = c) c.succ (fun y h => by
    obtain ⟨z,lt,e⟩ := reduceFactor (show y*b ≤ c from h ▸ Nat.le_add_left _ _)
    exact ⟨z,lt,(congrArg (t + ·) e).trans h⟩)⟩

instance linearTailStable (t b c : Nat) : Stable (∃ y : Nat, t + y*b = c) :=
  ⟨fun h => Splits.split.elim id (fun no => False.elim (h no))⟩

instance linearPairStable (a b c : Nat) : Stable (∃ x y : Nat, x*a + y*b = c) :=
  ⟨fun h => (splitReduced (fun x => ∃ y : Nat, x*a + y*b = c) c.succ (fun x ⟨y,w⟩ => by
    obtain ⟨z,lt,e⟩ := reduceFactor (show x*a ≤ c from Nat.le.intro w)
    exact ⟨z,lt,y,(congrArg (· + y*b) e).trans w⟩)).elim id (fun no => False.elim (h no))⟩

instance splitsOr {P Q : Prop} [Splits P] [Splits Q] : Splits (P ∨ Q) :=
  ⟨(Splits.split (P := P)).elim (fun p => .inl (.inl p))
    (fun f => (Splits.split (P := Q)).elim (fun q => .inl (.inr q))
      (fun g => .inr (fun h => h.elim f g)))⟩

instance stableDoubleChoice (a : Nat) : Stable (∃ k : Nat, a = 2*k ∨ a = 2*k+1) :=
  ⟨fun h => (splitReduced (fun k => a = 2*k ∨ a = 2*k+1) a.succ (fun k p => by
    have le : 2*k ≤ a := p.elim (fun e => Nat.le_of_eq e.symm) (fun e => Nat.le.intro e.symm)
    have sm : k ≤ 2*k := Nat.mul_comm k 2 ▸ (show k ≤ k*2 from Nat.le_add_left _ _)
    exact ⟨k,Nat.lt_succ_of_le (Nat.le_trans sm le),p⟩)).elim id (fun no => False.elim (h no))⟩

-- The arithmetic definitions here are independent of the algebraic
-- structures behind the Mathlib spelling. All logic is constructive.
abbrev oddNat (n : Nat) : Prop := ∃ a : Nat, n = 2*a + 1

instance splitOdd (n : Nat) : Splits (oddNat n) :=
  ⟨splitReduced (fun a => n = 2*a + 1) n.succ (fun a e => by
    have small : a ≤ 2*a := (double a).symm ▸ Nat.le_add_left a a
    exact ⟨a,Nat.lt_succ_of_le (Nat.le_trans small (Nat.le.intro e.symm)),e⟩)⟩

instance stableOdd (n : Nat) : Stable (oddNat n) :=
  ⟨fun f => Splits.split.elim id (fun no => False.elim (f no))⟩

theorem nOddIff (n : Nat) :
    ((∀ a : Nat, n = 2*a + 1 → False) → False) ↔ oddNat n :=
  ⟨fun h => Stable.take (fun no => h fun a e => no ⟨a,e⟩),
   fun ⟨a,e⟩ f => f a e⟩

def primeNat (n : Nat) : Prop := 1 < n ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n

theorem nPrimeIff (n : Nat) :
    ((nle 2 n → (∀ d : Nat, nDvd d n → (d = 1 → False) → d = n) → False) → False) ↔
      primeNat n :=
  nAndIff (nltIff 1 n) (forall_congr' fun d : Nat =>
    imp_congr (nDvdIff d n) (nOrIff Iff.rfl Iff.rfl))

instance splitNot {P : Prop} [Splits P] : Splits (¬P) :=
  ⟨Splits.split.elim (fun p => Or.inr fun f => f p) Or.inl⟩

instance splitCoprime (a b : Nat) : Splits (Nat.Coprime a b) :=
  splitEq (Nat.gcd a b) 1

instance splitPrime (n : Nat) : Splits (primeNat n) := by
  constructor
  by_cases h : 1 < n
  · have nz : n ≠ 0 := Nat.ne_of_gt (Nat.lt_trans (Nat.succ_pos 0) h)
    cases splitWindow (fun d => d ∣ n ∧ ¬(d = 1 ∨ d = n)) n.succ with
    | inl bad =>
      obtain ⟨d,_,w,no⟩ := bad
      exact .inr fun p => no (p.2 d w)
    | inr good =>
      refine .inl ⟨h,fun d hd => ?_⟩
      exact Stable.take fun no => good ⟨d,Nat.lt_succ_of_le (dvdSmaller hd nz),hd,no⟩
  · exact .inr fun p => h p.1

instance stablePrime (n : Nat) : Stable (primeNat n) :=
  ⟨fun f => Splits.split.elim id (fun no => False.elim (f no))⟩

-- Recovering an existential needs a valid search bound, not just a
-- decision for each numeral. Include the unbounded divisors of zero.
theorem smallFactor (p : Nat) (lo : 1 < p) (hi : p ≤ 3) : primeNat p := by
  refine ⟨lo,fun d h => ?_⟩
  have nz : p ≠ 0 := Nat.ne_of_gt (Nat.lt_trans (Nat.succ_pos 0) lo)
  have le := dvdSmaller h nz
  match d with
  | 0 =>
    obtain ⟨k,e⟩ := h
    exact False.elim (nz (e.trans (Nat.zero_mul _)))
  | 1 => exact .inl rfl
  | 2 =>
    cases Nat.lt_or_eq_of_le (show 2 ≤ p from lo) with
    | inr e => exact .inr e
    | inl hlt =>
      have e := Nat.le_antisymm hi (show 3 ≤ p from hlt)
      have f : 2 ∣ 3 := e ▸ h
      exact False.elim (Nat.noConfusion ((dvdMod 2 3).mp f))
  | Nat.succ (Nat.succ (Nat.succ k)) =>
    exact .inr (Nat.le_antisymm le (Nat.le_trans hi
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))))))

theorem byBound {P : Nat → Prop} [∀ i, Splits (P i)] (n : Nat)
    (cut : ∀ i, P i → ∃ j, j < n ∧ P j) : Stable (∃ i, P i) :=
  ⟨fun h => (splitReduced P n cut).elim id (fun no => False.elim (h no))⟩

instance boundedFactors (n : Nat) : Stable (∃ p, primeNat p ∧ p ∣ n) := by
  cases n with
  | zero =>
    exact ⟨fun _ => ⟨2,smallFactor 2 (Nat.le_refl _) (Nat.le_succ _),dvdToZero 2⟩⟩
  | succ k =>
    exact byBound (P := fun p => primeNat p ∧ p ∣ k.succ) k.succ.succ fun p h =>
      ⟨p,Nat.lt_succ_of_le (dvdSmaller h.2 (Nat.ne_of_gt (Nat.succ_pos _))),h⟩

instance boundedOddFactors (n : Nat) : Stable (∃ p, primeNat p ∧ p ∣ n ∧ oddNat p) := by
  cases n with
  | zero =>
    exact ⟨fun _ => ⟨3,smallFactor 3 (Nat.le_succ _) (Nat.le_refl _),dvdToZero 3,1,rfl⟩⟩
  | succ k =>
    exact byBound (P := fun p => primeNat p ∧ p ∣ k.succ ∧ oddNat p) k.succ.succ fun p h =>
      ⟨p,Nat.lt_succ_of_le (dvdSmaller h.2.1 (Nat.ne_of_gt (Nat.succ_pos _))),h⟩

instance boundedCommon (a b : Nat) : Stable (∃ p, primeNat p ∧ p ∣ a ∧ p ∣ b) := by
  by_cases x : a = 0
  · by_cases y : b = 0
    · subst a; subst b
      exact ⟨fun _ => ⟨2,smallFactor 2 (Nat.le_refl _) (Nat.le_succ _),dvdToZero 2,dvdToZero 2⟩⟩
    · exact byBound (P := fun p => primeNat p ∧ p ∣ a ∧ p ∣ b) b.succ fun p h =>
        ⟨p,Nat.lt_succ_of_le (dvdSmaller h.2.2 y),h⟩
  · exact byBound (P := fun p => primeNat p ∧ p ∣ a ∧ p ∣ b) a.succ fun p h =>
      ⟨p,Nat.lt_succ_of_le (dvdSmaller h.2.1 x),h⟩

instance boundedProper (n : Nat) : Stable (∃ d : Nat, d ∣ n ∧ d ≠ 1 ∧ d ≠ n) := by
  by_cases x : n = 0
  · subst n
    exact ⟨fun _ => ⟨2,dvdToZero 2,fun h => Nat.noConfusion (Nat.succ.inj h),Nat.ne_of_gt (Nat.succ_pos _)⟩⟩
  · exact byBound (P := fun d => d ∣ n ∧ d ≠ 1 ∧ d ≠ n) n.succ fun d h =>
      ⟨d,Nat.lt_succ_of_le (dvdSmaller h.1 x),h⟩

instance boundedProperLt (n : Nat) : Stable (∃ d : Nat, d ∣ n ∧ 2 ≤ d ∧ d < n) :=
  byBound (P := fun d => d ∣ n ∧ 2 ≤ d ∧ d < n) n fun d h => ⟨d,h.2.2,h⟩

instance boundedInterval (a b : Nat) : Stable (∃ p : Nat, primeNat p ∧ a < p ∧ p ≤ b) :=
  byBound (P := fun p => primeNat p ∧ a < p ∧ p ≤ b) b.succ fun p h => ⟨p,Nat.lt_succ_of_le h.2.2,h⟩

instance splitFactorPair (n d : Nat) : Splits (∃ e, d < n ∧ e < n ∧ d*e = n) :=
  ⟨splitReduced (fun e => d < n ∧ e < n ∧ d*e = n) n fun e h => ⟨e,h.2.1,h⟩⟩

instance stablePairInner (n d : Nat) : Stable (∃ e, d < n ∧ e < n ∧ d*e = n) :=
  ⟨fun h => (splitFactorPair n d).split.elim id fun no => False.elim (h no)⟩

instance stableFactors (n : Nat) : Stable (∃ d e, d < n ∧ e < n ∧ d*e = n) :=
  byBound (P := fun d => ∃ e, d < n ∧ e < n ∧ d*e = n) n
    fun d h => ⟨d,h.elim (fun _ q => q.1),h⟩
-- From a witness, isolate a least one by finite search below that
-- witness. The later PA bound on this least element never presupposes
-- that a prime above the threshold exists.
theorem leastGiven (P : Nat → Prop) [∀ i, Splits (P i)] {m : Nat} (h : P m) :
    ∃ p, P p ∧ ∀ i, P i → p ≤ i := by
  suffices ∀ n : Nat, (∃ i, i < n ∧ P i) → ∃ p, P p ∧ ∀ i, P i → p ≤ i from
    this m.succ ⟨m,Nat.lt_succ_self m,h⟩
  intro n
  induction n with
  | zero => exact fun ⟨i,lt,_⟩ => False.elim (Nat.not_lt_zero i lt)
  | succ n ih =>
    intro e
    cases splitWindow P n with
    | inl f => exact ih f
    | inr small =>
      obtain ⟨i,lt,p⟩ := e
      exact ⟨i,p,fun k q => Nat.le_trans (Nat.le_of_lt_succ lt)
        (Nat.le_of_not_gt (fun hk => small ⟨k,hk,q⟩))⟩

abbrev nPrime (p : Nat) : Prop :=
  (nle 2 p → (∀ d : Nat, nDvd d p → (d = 1 → False) → d = p) → False) → False

theorem primeWindowIff
    (total : ∀ n, nEx (nTrace (fun i x => i.succ*x) n))
    (limit : ∀ n p x, nPrime p → nle n p →
      (∀ q, nPrime q → nle n q → nle p q) →
      nTrace (fun i x => i.succ*x) n x → nle p (x+1)) :
    (∀ n, nEx (fun p => nPair (nle n p) (nPrime p))) ↔
      ∀ n, ∃ p, n ≤ p ∧ primeNat p := by
  refine forall_congr' fun n => ?_
  let P := fun p => n ≤ p ∧ primeNat p
  have cut : ∀ i, P i → ∃ p, p < (facNat n + 1).succ ∧ P p := by
    intro i given
    obtain ⟨p,hp,least⟩ := leastGiven P given
    have bound := limit n p (facNat n) ((nPrimeIff _).mpr hp.2) ((nleIff _ _).mpr hp.1)
      (fun q hq ge => (nleIff _ _).mpr
        (least q ⟨(nleIff _ _).mp ge,(nPrimeIff _).mp hq⟩))
      ((nFactorialIff total n _).mpr rfl)
    exact ⟨p,Nat.lt_succ_of_le ((nleIff _ _).mp bound),hp⟩
  letI : Stable (∃ p, n ≤ p ∧ primeNat p) := byBound (P := P) _ cut
  exact nExistsIff fun p => nAndIff (nleIff n p) (nPrimeIff p)

-- Finset.card of a filtered range reduces to this list computation.
-- Work directly with it so theorems depend only on natural arithmetic.
def coprimeTest (n i : Nat) : Bool := decide (Nat.gcd n i = 1)
def phiNat (n : Nat) : Nat := ((List.range n).filter (coprimeTest n)).length

def tally (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i+1 => if p i then (tally p i).succ else tally p i

theorem filteredHead (p : Nat → Bool) (n : Nat) (xs : List Nat) :
    (n :: xs).filter p = if p n then n :: xs.filter p else xs.filter p := by
  have e : (n :: xs).filter p =
      (match p n with | true => n :: xs.filter p | false => xs.filter p) := rfl
  rw [e]
  cases p n <;> rfl

theorem tallyLength (p : Nat → Bool) (n : Nat) (xs : List Nat) :
    ((List.range.loop n xs).filter p).length = tally p n + (xs.filter p).length := by
  induction n generalizing xs with
  | zero => exact (Nat.zero_add _).symm
  | succ n ih =>
    change ((List.range.loop n (n :: xs)).filter p).length = _
    rw [ih, filteredHead, tally]
    by_cases h : p n = true
    · rw [if_pos h,if_pos h,List.length_cons,Nat.succ_add,Nat.add_succ]
    · rw [if_neg h,if_neg h]

theorem phiValue (n : Nat) : phiNat n = tally (coprimeTest n) n :=
  tallyLength (coprimeTest n) n []

abbrev nCop (n i : Nat) := ∀ d : Nat, nDvd d n → nDvd d i → d = 1

abbrev nCount (n k z : Nat) :=
  nEx fun a => nEx fun b => nPair (nCell a b 0 0)
    (nPair (∀ i x, nle i.succ k → nCell a b i x →
      nPair (nCop n i → nCell a b i.succ x.succ)
        ((nCop n i → False) → nCell a b i.succ x))
      (nCell a b k z))

theorem readCount {n k z : Nat} (trace : nCount n k z) : z = tally (coprimeTest n) k := by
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
  have atIndex (i : Nat) (hi : i ≤ k) : nCell a b i (tally (coprimeTest n) i) := by
    induction i with
    | zero => exact first
    | succ i ih =>
      have step := advance i _ ((nltIff i k).mpr hi) (ih (Nat.le_of_lt hi))
      rw [tally]
      intro reject
      apply step
      intro yes no
      by_cases h : Nat.gcd n i = 1
      · rw [if_pos (show coprimeTest n i = true from decide_eq_true h)] at reject
        exact yes ((nCoprimeIff _ _).mpr h) reject
      · have miss : ¬ coprimeTest n i = true := fun e => h (of_decide_eq_true e)
        rw [if_neg miss] at reject
        exact no (fun c => h ((nCoprimeIff _ _).mp c)) reject
  exact bad (singleCell last (atIndex k (Nat.le_refl k)))

theorem nTotientIff (total : ∀ n, nEx (nCount n n)) (n z : Nat) :
    nCount n n z ↔ z = phiNat n :=
  ⟨fun h => (readCount h).trans (phiValue n).symm, fun e no => total n fun x h =>
    have eq : x = z := (readCount h).trans ((phiValue n).symm.trans e.symm)
    (eq ▸ h : nCount n n z) no⟩

-- The lexicographic recursion is made explicit so each equation uses
-- only WellFounded.fix_eq and the two elementary predecessor steps.
abbrev spot := (_ : Nat) ×' Nat
abbrev steps : WellFoundedRelation spot :=
  invImage (fun x => PSigma.casesOn x (fun a b => (a, b))) Prod.instWellFoundedRelation

def multiBody (x : spot) : ((y : spot) → steps.rel y x → Nat) → Nat :=
  PSigma.casesOn (motive := fun x => ((y : spot) → steps.rel y x → Nat) → Nat)
    x fun a b go =>
      (match (motive := (a b : Nat) → ((y : spot) → steps.rel y ⟨a,b⟩ → Nat) → Nat) a,b with
        | _, 0 => fun _ => 1
        | 0, _+1 => fun _ => 0
        | n+1, k+1 => fun f =>
          f ⟨n,k+1⟩ (Prod.Lex.left _ _ (Nat.lt_succ_self _)) +
          f ⟨n+1,k⟩ (Prod.Lex.right _ (Nat.lt_succ_self _))) go

def multiNat (m n : Nat) : Nat := steps.wf.fix (C := fun _ => Nat) multiBody ⟨m,n⟩

theorem multiZero (m : Nat) : multiNat m 0 = 1 := by
  unfold multiNat
  rw [WellFounded.fix_eq]
  rfl

theorem multiEmpty (n : Nat) : multiNat 0 (n+1) = 0 := by
  unfold multiNat
  rw [WellFounded.fix_eq]
  rfl

theorem multiAdd (m n : Nat) :
    multiNat (m+1) (n+1) = multiNat m (n+1) + multiNat (m+1) n := by
  unfold multiNat
  rw [WellFounded.fix_eq]
  rfl

theorem multiValue (m n : Nat) : multiNat m n = chooseNat (m+n-1) n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => exact multiZero 0
    | succ n =>
      rw [multiEmpty, Nat.zero_add]
      exact (chooseEmpty (Nat.lt_succ_self n)).symm
  | succ m ih =>
    induction n with
    | zero => rw [multiZero, chooseNat]
    | succ n inner =>
      rw [multiAdd, ih, inner]
      change chooseNat (m+n.succ-1) n.succ + chooseNat (m.succ+n-1) n =
        chooseNat (m.succ+n.succ-1) n.succ
      rw [Nat.succ_add m n, Nat.succ_add m n.succ, Nat.add_succ m n]
      change chooseNat (m+n) n.succ + chooseNat (m+n) n =
        chooseNat (m+n).succ n.succ
      rw [chooseNat, Nat.add_comm]

def ascend (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => (n+k) * ascend n k
def descend (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => (n-k) * descend n k

theorem ascendSplit (r k : Nat) :
    facNat r * ascend (r+1) k = facNat (r+k) := by
  induction k with
  | zero => rw [ascend, Nat.mul_one, Nat.add_zero]
  | succ k ih =>
    rw [ascend, Nat.succ_add, mulSwap, ih, Nat.add_succ, facNat]

theorem descendSplit (n k r : Nat) (gap : k+r = n) :
    facNat r * descend n k = facNat n := by
  induction k generalizing r with
  | zero =>
    rw [Nat.zero_add] at gap
    subst r
    rw [descend, Nat.mul_one]
  | succ k ih =>
    have step : k + r.succ = n := (Nat.add_succ _ _).trans ((Nat.succ_add _ _).symm.trans gap)
    have e : n - k = r.succ := (readSub step).symm
    rw [descend, e, ← mulAssoc, Nat.mul_comm _ r.succ, ← facNat.eq_2, ih r.succ step]

theorem descendEmpty {n k : Nat} (h : n < k) : descend n k = 0 := by
  induction k with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ k ih =>
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl e => subst n; rw [descend, Nat.sub_self, Nat.zero_mul]
    | inr lt => rw [descend, ih lt, Nat.mul_zero]

theorem descendValue (n k : Nat) : descend n k = facNat k * chooseNat n k := by
  by_cases h : k ≤ n
  · obtain ⟨r,e⟩ := Nat.le.dest h
    apply mulCancel (facPos r)
    rw [descendSplit _ _ _ e, ← mulAssoc, Nat.mul_comm (facNat r), facSplit _ _ _ e]
  · have lt := Nat.lt_of_not_ge h
    rw [descendEmpty lt, chooseEmpty lt, Nat.mul_zero]

theorem ascendValue (n k : Nat) : ascend n k = facNat k * multiNat n k := by
  cases n with
  | zero =>
    induction k with
    | zero => rw [ascend, multiZero, facNat.eq_1, Nat.mul_one]
    | succ k ih =>
      rw [ascend, ih, multiEmpty, Nat.mul_zero]
      cases k with
      | zero => rw [Nat.zero_add, Nat.zero_mul]
      | succ k => rw [multiEmpty, Nat.mul_zero, Nat.mul_zero]
  | succ n =>
    rw [multiValue, Nat.succ_add]
    change ascend n.succ k = facNat k * chooseNat (n+k) k
    apply mulCancel (facPos n)
    rw [ascendSplit, ← mulAssoc, Nat.mul_comm (facNat n), facSplit _ _ _ (Nat.add_comm k n)]

abbrev nMulti (n k z : Nat) := nEx fun row => nPair
  (nPair (nle 1 (n+k) → 1+row = n+k) (nle (n+k) 1 → row = 0))
  (nChoose row k z)

theorem nMultiIff (total : ∀ n, nEx (nFac n)) (n k z : Nat) :
    nMulti n k z ↔ z = multiNat n k := by
  rw [multiValue]
  constructor
  · intro h
    apply Decidable.byContradiction
    intro bad
    apply h
    intro row pair
    apply pair
    intro sub chosen
    have e := (nsubIff (n+k) 1 row).mp sub
    subst row
    exact bad ((nChooseIff total _ _ _).mp chosen)
  · intro e reject
    exact reject (n+k-1) (fun f => f ((nsubIff _ _ _).mpr rfl) ((nChooseIff total _ _ _).mpr e))

def centralNat (n : Nat) := chooseNat (2*n) n

theorem nCentralIff (total : ∀ n, nEx (nFac n)) (n z : Nat) :
    nChoose (2*n) n z ↔ z = centralNat n :=
  nChooseIff total _ _ _

abbrev nOrdered (P : Nat → Prop) (k z : Nat) :=
  nEx fun f => nEx fun y => nPair (nFac k f) (nPair (P y) (z = f*y))

theorem nOrderedIff (total : ∀ n, nEx (nFac n)) {P : Nat → Prop}
    {x : Nat} (read : ∀ y, P y ↔ y = x) (k z : Nat) :
    nOrdered P k z ↔ z = facNat k * x := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro bad
    apply h
    intro f next
    apply next
    intro y row
    apply row
    intro fac last
    apply last
    intro chosen e
    have hf := (nFactorialIff total _ _).mp fac
    have hy := (read _).mp chosen
    subst f
    subst y
    exact bad e
  · intro e reject
    exact reject (facNat k) fun more =>
      more x (fun f => f ((nFactorialIff total _ _).mpr rfl) fun g => g ((read _).mpr rfl) e)

theorem nAscIff (total : ∀ n, nEx (nFac n)) (n k z : Nat) :
    nOrdered (nMulti n k) k z ↔ z = ascend n k := by
  rw [ascendValue]
  exact nOrderedIff total (nMultiIff total _ _) _ _

theorem nDescIff (total : ∀ n, nEx (nFac n)) (n k z : Nat) :
    nOrdered (nChoose n k) k z ↔ z = descend n k := by
  rw [descendValue]
  exact nOrderedIff total (nChooseIff total _ _) _ _

end Peanlib.Compare

open Lean in
run_cmd do
  let env ← getEnv
  let mut checked := 0
  for (n, d) in env.constants.map₂.toList do
    if (Name.isPrefixOf `Peanlib.Compare n) && d.isTheorem then
      checked := checked + 1
      let deps ← collectAxioms n
      unless deps.isEmpty do throwError "unexpected axioms in {n} = {deps}"
  unless checked ≥ 15 do throwError "incomplete comparison audit"
  IO.println s!"Checked {checked} comparison lemmas with zero axioms."


namespace Peanlib.ValuationView
open Peanlib.Compare

def maxPowDvdDiv (p n : Nat) : Nat × Nat :=
  if H : 1 < p ∧ n ≠ 0 then
    go p H
  else
    (0, n)
  where
  go (p : Nat) (hp : 1 < p ∧ n ≠ 0) :=
    if hmod : n % p = 0 then
      let (e, q) := go (p * p) ⟨Nat.lt_of_lt_of_le hp.1 (by
        have h := Nat.mul_le_mul_left p (Nat.le_of_lt hp.1)
        rw [Nat.mul_one] at h
        exact h), hp.2⟩
      if q % p = 0 then (2 * e + 1, q / p) else (2 * e, q)
    else
      (0, n)
  termination_by n / p
  decreasing_by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp.1
    have he : p * (n / p) = n := by
      have h := splitNat hp0 n
      rw [hmod, Nat.add_zero] at h
      exact h
    have hmul : p * (p * (n / (p*p))) ≤ p * (n / p) := by
      rw [← mulAssoc, he]
      exact divLower n (p*p)
    have hprle : p * (n / (p*p)) ≤ n / p :=
      Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge hmul (Nat.mul_lt_mul_of_pos_left h hp0))
    have qpos : 0 < n / p := Nat.zero_lt_of_ne_zero (fun hq => hp.2 (by
      rw [hq, Nat.mul_zero] at he
      exact he.symm))
    by_cases hr : n / (p*p) = 0
    · rw [hr]; exact qpos
    · have hlt := Nat.mul_lt_mul_of_pos_right hp.1 (Nat.zero_lt_of_ne_zero hr)
      rw [Nat.one_mul] at hlt
      exact Nat.lt_of_lt_of_le hlt hprle

def padicValNat (p n : Nat) : Nat := (maxPowDvdDiv p n).1
def divMaxPow (n p : Nat) : Nat := (maxPowDvdDiv p n).2

end Peanlib.ValuationView





namespace Peanlib.ValuationView
open Peanlib.Compare

abbrev Args (n : Nat) := (p : Nat) ×' 1 < p ∧ n ≠ 0
abbrev measure (n : Nat) (x : Args n) := n / x.1

theorem bigSq {n p : Nat} (hp : 1 < p ∧ n ≠ 0) : 1 < p*p ∧ n ≠ 0 := ⟨Nat.lt_of_lt_of_le hp.1 (by
  have h := Nat.mul_le_mul_left p (Nat.le_of_lt hp.1)
  rw [Nat.mul_one] at h
  exact h), hp.2⟩

theorem decreasing {n p : Nat} (hp : 1 < p ∧ n ≠ 0) (hmod : n % p = 0) : n / (p*p) < n / p := by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp.1
    have he : p * (n / p) = n := by
      have h := splitNat hp0 n
      rw [hmod, Nat.add_zero] at h
      exact h
    have hmul : p * (p * (n / (p*p))) ≤ p * (n / p) := by
      rw [← mulAssoc, he]
      exact divLower n (p*p)
    have hprle : p * (n / (p*p)) ≤ n / p :=
      Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge hmul (Nat.mul_lt_mul_of_pos_left h hp0))
    have qpos : 0 < n / p := Nat.zero_lt_of_ne_zero (fun hq => hp.2 (by
      rw [hq, Nat.mul_zero] at he
      exact he.symm))
    by_cases hr : n / (p*p) = 0
    · rw [hr]; exact qpos
    · have hlt := Nat.mul_lt_mul_of_pos_right hp.1 (Nat.zero_lt_of_ne_zero hr)
      rw [Nat.one_mul] at hlt
      exact Nat.lt_of_lt_of_le hlt hprle

def step (n : Nat) (x : Args n) (rec : (y : Args n) → InvImage (fun a b : Nat => a < b) (measure n) y x → Nat × Nat) : Nat × Nat :=
  match x with
  | ⟨p,hp⟩ => if hmod : n % p = 0 then
      let (e,q) := rec ⟨p*p,bigSq hp⟩ (decreasing hp hmod)
      if q % p = 0 then (2*e+1,q/p) else (2*e,q)
    else (0,n)

abbrev fuel (n f : Nat) (x : Args n) (h : measure n x < f) : Nat × Nat :=
  WellFounded.Nat.fix.go (measure n) (step n) f x h

def Spec (n p : Nat) (r : Nat × Nat) : Prop := p^r.1 * r.2 = n ∧ ¬ p ∣ r.2

theorem stepSpec {n : Nat} (x : Args n)
    (rec : (y : Args n) → InvImage (fun a b : Nat => a < b) (measure n) y x → Nat × Nat)
    (ih : ∀ y h, Spec n y.1 (rec y h)) : Spec n x.1 (step n x rec) := by
  cases x with
  | mk p hp =>
    change Spec n p (if hmod : n % p = 0 then
      match rec ⟨p*p,bigSq hp⟩ (decreasing hp hmod) with
      | (e,q) => if q % p = 0 then (2*e+1,q/p) else (2*e,q)
      else (0,n))
    by_cases hmod : n % p = 0
    · rw [dif_pos hmod]
      let z : Args n := ⟨p*p,bigSq hp⟩
      have ih' := ih z (decreasing hp hmod)
      cases hq : rec z (decreasing hp hmod) with
      | mk e q =>
        change Spec n (p*p) (rec z (decreasing hp hmod)) at ih'
        rw [hq] at ih'
        change (p*p)^e * q = n ∧ ¬ (p*p) ∣ q at ih'
        change Spec n p (if q % p = 0 then (2*e+1,q/p) else (2*e,q))
        by_cases hqp : q % p = 0
        · rw [if_pos hqp]
          have hsplit := splitNat (Nat.lt_trans Nat.zero_lt_one hp.1) q
          rw [hqp,Nat.add_zero] at hsplit
          constructor
          · change p^(2*e+1)*(q/p)=n
            rw [Nat.pow_succ,powDouble,mulAssoc,hsplit]
            exact ih'.1
          · intro h
            obtain ⟨t,ht⟩ := h
            apply ih'.2
            refine ⟨t, ?_⟩
            change q / p = p * t at ht
            rw [← hsplit,ht,← mulAssoc]
        · rw [if_neg hqp]
          constructor
          · change p^(2*e)*q = n
            rw [powDouble]
            exact ih'.1
          · exact fun h => hqp ((dvdMod p q).mp h)
    · rw [dif_neg hmod]
      exact ⟨Nat.one_mul _, fun h => hmod ((dvdMod p n).mp h)⟩

theorem fuelSpec (n f : Nat) (x : Args n) (h : measure n x < f) : Spec n x.1 (fuel n f x h) := by
  induction f generalizing x with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ k ih =>
    change Spec n x.1 (step n x (fun y hy => fuel n k y (Nat.lt_of_lt_of_le hy (Nat.le_of_lt_succ h))))
    exact stepSpec x _ (fun y hy => ih y _)

theorem goSpec (n p : Nat) (hp : 1 < p ∧ n ≠ 0) : Spec n p (maxPowDvdDiv.go n p hp) := by
  let x : Args n := ⟨p,hp⟩
  delta maxPowDvdDiv.go maxPowDvdDiv.go._unary
  change Spec n p (WellFounded.Nat.fix (measure n) (step n) x)
  change Spec n p (fuel n (WellFounded.Nat.eager (measure n x+1)) x _)
  exact fuelSpec n _ x _

end Peanlib.ValuationView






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






namespace Peanlib.ValuationView
open Peanlib.Compare

def PrimeBound (p : Nat) := 2 ≤ p ∧ ∀ m : Nat, 2 ≤ m → m < p → ¬ m ∣ p

theorem primeBoundIff (p : Nat) : primeNat p ↔ PrimeBound p := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro m hm ml md
    cases h.2 m md with
    | inl e =>
      rw [e] at hm
      exact Nat.not_lt_of_ge hm (show 1 < 2 from Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 0)))
    | inr e => exact Nat.not_lt_of_ge (Nat.le_of_eq e.symm) ml
  · intro h
    refine ⟨h.1, ?_⟩
    intro d hd
    by_cases h1 : d = 1
    · exact Or.inl h1
    · apply Or.inr
      apply Nat.le_antisymm (dvdSmaller hd (Nat.ne_of_gt (Nat.lt_of_succ_lt h.1)))
      apply Nat.le_of_not_gt
      intro dl
      have d0 : d ≠ 0 := fun e => by
        obtain ⟨k,hk⟩ := hd
        rw [e,Nat.zero_mul] at hk
        exact Nat.not_lt_of_ge (Nat.le_of_eq hk) (Nat.lt_of_succ_lt h.1)
      have d2 : 2 ≤ d := Nat.lt_of_le_of_ne (Nat.zero_lt_of_ne_zero d0) (fun h => h1 h.symm)
      exact h.2 d d2 dl hd

theorem loHiIff (lo hi : Nat) (P : Nat → Prop) :
    (∀ x, hi > x → lo ≤ x → P x) ↔ (∀ x, x < hi-lo → P (lo+x)) := by
  constructor
  · intro h x hx
    by_cases hl : lo ≤ hi
    · apply h (lo+x)
      · have t := Nat.add_lt_add_left hx lo
        rw [addSub hl] at t
        exact t
      · exact Nat.le_add_right _ _
    · have e := subZero (Nat.le_of_not_ge hl)
      rw [e] at hx
      exact False.elim (Nat.not_lt_zero _ hx)
  · intro h x hx hl
    have hlhi := Nat.le_trans hl (Nat.le_of_lt hx)
    have t : lo+(x-lo) < lo+(hi-lo) := by rw [addSub hl,addSub hlhi]; exact hx
    have u := h (x-lo) (Nat.lt_of_add_lt_add_left t)
    rw [addSub hl] at u
    exact u

theorem loHiIff' (lo hi : Nat) (P : Nat → Prop) :
    (∀ x, lo ≤ x → x < hi → P x) ↔ (∀ x, x < hi-lo → P (lo+x)) :=
  ⟨fun h => (loHiIff lo hi P).mp (fun x a b => h x b a),fun h x a b => (loHiIff lo hi P).mpr h x b a⟩

def cleanDvd (a n : Nat) : Decidable (a ∣ n) :=
  @decidable_of_decidable_of_iff (n%a=0) (a∣n) (instDecidableEqNat _ _) (dvdMod a n).symm

def cleanLoHi (lo hi : Nat) (P : Nat → Prop) [d : DecidablePred P] : Decidable (∀ x, lo ≤ x → x < hi → P x) :=
  @decidable_of_iff _ _ (loHiIff' lo hi P).symm (@Nat.decidableBallLT (hi-lo) (fun x _ => P (lo+x)) (fun n _ => d (lo+n)))

def boundDecision (p : Nat) : Decidable (PrimeBound p) :=
  @instDecidableAnd _ _ (Nat.decLe 2 p) (@cleanLoHi 2 p (fun m => ¬m ∣ p) (fun a => @instDecidableNot _ (cleanDvd a p)))

def primeDecision (p : Nat) : Decidable (primeNat p) := @decidable_of_iff' _ _ (primeBoundIff p) (boundDecision p)

def scalarFactor (n p : Nat) : Nat := @ite Nat (primeNat p) (primeDecision p) (padicValNat p n) 0

end Peanlib.ValuationView








namespace Peanlib.ValuationView
open Peanlib.Compare
abbrev nPr (p:Nat) := nPair (nle 2 p) (∀ d : Nat, nDvd d p → (d=1 → False) → d=p)
abbrev nScalarFactor (n p e : Nat) := nPair (nPr p → nVal p n e) ((nPr p → False) → e=0)

theorem nScalarFactorIff (total : ∀ a n, nEx (nTrace (fun _ x => x*a) n)) (n p e : Nat) :
    nScalarFactor n p e ↔ e = scalarFactor n p := by
  have interpretation : nScalarFactor n p e ↔ ((primeNat p → e = padicValNat p n) ∧ ((primeNat p → False) → e = 0)) := nAndIff (imp_congr (nPrimeIff p) (nValIff total p n e))
    (imp_congr (imp_congr (nPrimeIff p) Iff.rfl) Iff.rfl)
  constructor
  · intro h
    have h' := interpretation.mp h
    cases primeDecision p with
    | isTrue hp => unfold scalarFactor; rw [if_pos hp]; exact h'.1 hp
    | isFalse hp => unfold scalarFactor; rw [if_neg hp]; exact h'.2 hp
  · intro h
    apply interpretation.mpr
    constructor
    · intro hp; unfold scalarFactor at h; rw [if_pos hp] at h; exact h
    · intro hp; unfold scalarFactor at h; rw [if_neg hp] at h; exact h
end Peanlib.ValuationView


namespace Peanlib.ScopeListSum

abbrev NEx (P : Nat → Prop) := (∀ x, P x → False) → False
abbrev NPair (P Q : Prop) := (P → Q → False) → False
abbrev NLe (x y : Nat) := NEx (fun k => x+k=y)
abbrev NLt (x y : Nat) := NLe x.succ y
abbrev modulus (b i : Nat) := (i.succ*b).succ
abbrev Cell (a b i x : Nat) := NPair (NLt x (modulus b i)) (NEx fun q => a=q*modulus b i+x)
abbrev Table (a b n : Nat) (f : Nat → Nat) := ∀ i, NLt i n → Cell a b i (f i)
abbrev AppendLaw := ∀ a b n y : Nat, NEx fun c => NEx fun d => NPair (Cell c d n y)
    (∀ i x, NLt i n → Cell a b i x → Cell c d i x)

theorem nLeIff (x y : Nat) : NLe x y ↔ x≤y := by
  constructor
  · intro h
    exact Decidable.byContradiction (fun no => h (fun _ e => no (Nat.le.intro e)))
  · intro h no
    let ⟨k,e⟩ := Nat.le.dest h
    exact no k e

theorem nLtIff (x y : Nat) : NLt x y ↔ x<y := nLeIff _ _

theorem undo (x z : Nat) : x+z-x=z := by
  induction x with
  | zero => exact Nat.zero_add z
  | succ x ih => exact (congrArg (fun a => a-x.succ) (Nat.succ_add x z)).trans ((Nat.succ_sub_succ (x+z) x).trans ih)

theorem readSub {a b z : Nat} (h : a+z=b) : z=b-a := (undo a z).symm.trans (congrArg (fun w => w-a) h)

theorem smaller {m a b r s : Nat} (hlt : a < b) (h : r < m) : m*a+r < m*b+s :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left h (m*a))
    (Nat.le_trans (Nat.mul_le_mul_left m hlt) (Nat.le_add_right _ _))

theorem splitUnique {m a b r s : Nat} (hr : r<m) (hs : s<m) (he : m*a+r=m*b+s) : a=b ∧ r=s := by
  have e : a=b := by
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge (Nat.le_of_eq he) (smaller h hs))
    · exact Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge (Nat.le_of_eq he.symm) (smaller h hr))
  subst b
  exact ⟨rfl,(readSub he).trans (undo _ _)⟩


theorem addSub {x y : Nat} (h : x≤y) : x+(y-x)=y := by
  obtain ⟨z,e⟩ := Nat.le.dest h
  exact (congrArg (fun v => x+v) (readSub e)).symm.trans e

-- These division facts are proved directly from the pinned core recursion,
-- not its extensionality-bearing convenience lemmas.
theorem splitFuel (m : Nat) (hm : 0<m) (fuel n : Nat) (hn : n<fuel) :
    m * Nat.div.go m hm fuel n hn + Nat.modCore.go m hm fuel n hn = n := by
  induction fuel generalizing n with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ k ih =>
    rw [Nat.div.go,Nat.modCore.go]
    by_cases h : m≤n
    · rw [dif_pos h,dif_pos h,Nat.mul_succ,Nat.add_comm (_ * _),Nat.add_assoc]
      exact (congrArg (fun r => m+r) (ih _ (Nat.div_rec_fuel_lemma hm h hn))).trans (addSub h)
    · rw [dif_neg h,dif_neg h]; exact Nat.zero_add _

theorem splitCore {m : Nat} (hm : 0<m) (n : Nat) : m*(n/m)+Nat.modCore n m=n := by
  change m*Nat.div n m+Nat.modCore n m=n
  unfold Nat.div Nat.modCore
  rw [dif_pos hm,dif_pos hm]
  exact splitFuel m hm _ n _

theorem remSmall {m n : Nat} (h : n<m) : Nat.modCore n m=n := by
  have hm : 0<m := Nat.lt_of_le_of_lt (Nat.zero_le n) h
  unfold Nat.modCore
  rw [dif_pos hm,Nat.modCore.go,dif_neg (Nat.not_le_of_lt h)]

theorem splitNat {m : Nat} (hm : 0<m) (n : Nat) : m*(n/m)+n%m=n := by
  have e : n%m=Nat.modCore n m := by
    cases n with
    | zero => exact (remSmall hm).symm
    | succ n =>
      change (if m≤n.succ then Nat.modCore n.succ m else n.succ)=_
      by_cases h : m≤n.succ
      · exact if_pos h
      · exact (if_neg h).trans (remSmall (Nat.lt_of_not_ge h)).symm
  exact (congrArg (fun r => m*(n/m)+r) e).trans (splitCore hm n)

theorem remZero (n : Nat) : n%0=n := by
  cases n with
  | zero => rfl
  | succ n =>
    change (if 0≤n.succ then Nat.modCore n.succ 0 else n.succ)=n.succ
    unfold Nat.modCore
    rw [if_pos (Nat.zero_le _),dif_neg (Nat.not_lt_zero _)]


theorem mulAssoc (a b c : Nat) : a*b*c=a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ,Nat.mul_succ b,Nat.mul_add,ih]

end Peanlib.ScopeListSum
namespace Peanlib.ScopeListSum.MinFacRoot

open Peanlib.ScopeListSum

theorem doubleClean (n : Nat) : 2*n=n+n :=
  (Nat.succ_mul 1 n).trans (congrArg (fun x=>x+n) (Nat.one_mul n))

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
  n < Nat.pow 2 l.succ ∧ (0 < n → Nat.pow 2 l ≤ n) ∧ (n = 0 → l = 0)

theorem logNext {n l : Nat} (p : 2 ≤ n) (h : logSpec (n / 2) l) :
    logSpec n l.succ := by
  have e (u : Nat) : Nat.pow 2 u.succ = 2 * Nat.pow 2 u := Nat.mul_comm _ _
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

theorem twoMono {m n : Nat} (e : m ≤ n) : Nat.pow 2 m ≤ Nat.pow 2 n := by
  induction e with
  | refl => exact Nat.le_refl _
  | @step n _ ih =>
    exact Nat.le_trans ih (Nat.le.intro (congrArg (· + Nat.pow 2 n) (Nat.mul_one (Nat.pow 2 n)).symm))

theorem twoAdd (a b : Nat) : Nat.pow 2 (a+b) = Nat.pow 2 a * Nat.pow 2 b := by
  induction b with
  | zero => exact (Nat.mul_one _).symm
  | succ b ih =>
    exact (congrArg (· * 2) ih).trans (mulAssoc _ _ _)

theorem shiftNat (v n : Nat) : v <<< n = v * Nat.pow 2 n := by
  induction n generalizing v with
  | zero => exact (Nat.mul_one _).symm
  | succ i ih =>
    change (2*v) <<< i = v * (Nat.pow 2 i * 2)
    rw [ih, mulAssoc, Nat.mul_comm 2, mulAssoc]

theorem shiftBound (n : Nat) :
    n < (1 <<< (n.log2 / 2 + 1)) * (1 <<< (n.log2 / 2 + 1)) := by
  have h := divUpper n.log2 (Nat.succ_pos 1)
  have l := (binaryLogSpec n).1
  have v := Nat.lt_of_lt_of_le l (twoMono h)
  rw [doubleClean,twoAdd] at v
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
  rw [doubleClean] at e
  exact Nat.lt_of_lt_of_le (divUpper n p)
    (productBound (a := k) (b := n/k + 1) (t := (newGuess n k).succ) e)

theorem guessStops {n k : Nat} (h : ¬newGuess n k < k) : k*k ≤ n := by
  have v := Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_of_not_gt h))
    (divLower (k + n/k) 2)
  rw [doubleClean] at v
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


end Peanlib.ScopeListSum.MinFacRoot
namespace Peanlib.ScopeListSum

theorem dvdModClean (m n : Nat) : m∣n ↔ n%m=0 := by
  constructor
  · rintro ⟨q,hq⟩
    cases m with
    | zero => exact (remZero n).trans (hq.trans (Nat.zero_mul q))
    | succ m =>
      have h := Nat.succ_pos m
      exact (splitUnique (Nat.mod_lt n h) h ((splitNat h n).trans hq)).2
  · intro e
    cases m with
    | zero => exact ⟨0,(remZero n).symm.trans e⟩
    | succ m => exact ⟨n/m.succ,(splitNat (Nat.succ_pos m) n).symm.trans (congrArg (_+·) e)⟩

def cleanDvdDec (m n : Nat) : Decidable (m∣n) :=
  decidable_of_decidable_of_iff (dvdModClean m n).symm

def minFacMeasure (n k : Nat) : Nat := n.sqrt+2-k

theorem minFacMeasureDecrease (n k : Nat) (h : ¬ n<k*k) :
    minFacMeasure n (k+2)<minFacMeasure n k := by
  have hsq := Nat.le_of_not_gt h
  have root := MinFacRoot.rootCorrect n
  have hk : k≤n.sqrt := Nat.le_of_not_gt (fun q=>Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul q q) hsq) root.2)
  let limit := n.sqrt+2
  let d := limit-(k+2)
  have hk2 : k+2≤limit := Nat.add_le_add_right hk 2
  have sum := addSub hk2
  have e : k+(d+2)=limit :=
    ((Nat.add_assoc k 2 d).trans (congrArg (k+·) (Nat.add_comm 2 d))).symm.trans sum
  exact Eq.mp (congrArg (Nat.lt d) (readSub e)) (Nat.lt_trans (Nat.lt_succ_self d) (Nat.lt_succ_self (d+1)))

def cleanMinFacStep (n k : Nat)
    (rec : (y : Nat) → InvImage (fun x y : Nat=>x<y) (minFacMeasure n) y k → Nat) : Nat :=
  if h : n<k*k then n else
    @dite Nat (k∣n) (cleanDvdDec k n) (fun _=>k) (fun _=>rec (k+2) (minFacMeasureDecrease n k h))

def cleanMinFacAux (n : Nat) : Nat → Nat := WellFounded.Nat.fix (minFacMeasure n) (cleanMinFacStep n)

def cleanMinFac (n : Nat) : Nat := @ite Nat (2∣n) (cleanDvdDec 2 n) 2 (cleanMinFacAux n 3)

theorem minFacGoLower (n k f : Nat) (h : minFacMeasure n k<f) (hn : 2≤n) (hk : 2≤k) :
    2≤WellFounded.Nat.fix.go (minFacMeasure n) (cleanMinFacStep n) f k h := by
  induction f generalizing k with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ f ih =>
    change 2≤(if h1 : n<k*k then n else @dite Nat (k∣n) (cleanDvdDec k n) (fun _=>k)
      (fun _=>WellFounded.Nat.fix.go (minFacMeasure n) (cleanMinFacStep n) f (k+2) (Nat.lt_of_lt_of_le (minFacMeasureDecrease n k h1) (Nat.le_of_lt_succ h))))
    by_cases h1 : n<k*k
    · rw [dif_pos h1]; exact hn
    · rw [dif_neg h1]
      let : Decidable (k∣n) := cleanDvdDec k n
      by_cases h2 : k∣n
      · rw [dif_pos h2]; exact hk
      · rw [dif_neg h2]
        exact ih _ _ (Nat.le_trans hk (Nat.le_add_right k 2))

theorem cleanMinFacLower (n : Nat) (hn : 2≤n) : 2≤cleanMinFac n := by
  unfold cleanMinFac
  let : Decidable (2∣n) := cleanDvdDec 2 n
  by_cases h : 2∣n
  · exact Eq.mpr (congrArg (Nat.le 2) (if_pos h)) (Nat.le_refl 2)
  · rw [if_neg h]
    unfold cleanMinFacAux WellFounded.Nat.fix
    exact minFacGoLower n 3 _ _ hn (Nat.le_succ _)


end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
abbrev DvdGraphPA (m n : Nat) := NEx fun q=>m*q=n

theorem dvdGraphPA {m n : Nat} (h : m∣n) : DvdGraphPA m n := by
  intro no
  obtain ⟨q,e⟩ := h
  exact no q e.symm

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

abbrev NoSmallPA (n k : Nat) := ∀ d : Nat, NLt 1 d → NLt d k → DvdGraphPA d n → False
abbrev LeastFactorPA (n m : Nat) := NPair (NLt 1 m) (NPair (DvdGraphPA m n) (NoSmallPA n m))
abbrev PrimePA (p : Nat) := NPair (NLt 1 p) (∀ d : Nat, DvdGraphPA d p → d≠1 → d=p)

abbrev MinBaseLaw := ∀ n : Nat, (DvdGraphPA 2 n → False) → NoSmallPA n 3
abbrev MinEvenLaw := ∀ n : Nat, DvdGraphPA 2 n → LeastFactorPA n 2
abbrev MinAdvanceLaw := ∀ n t : Nat, NoSmallPA n (2*t+1) → (DvdGraphPA (2*t+1) n → False) →
    (DvdGraphPA 2 n → False) → NoSmallPA n ((2*t+1)+2)
abbrev MinTerminalLaw := ∀ n k : Nat, NLt 1 n → NLt 1 k → NLt n (k*k) → NoSmallPA n k → LeastFactorPA n n

theorem noDvdGraph {m n : Nat} (h : ¬ m∣n) : DvdGraphPA m n → False :=
  fun d=>d (fun q e=>h ⟨q,e.symm⟩)

theorem minSearchGoLeast (advance : MinAdvanceLaw) (terminal : MinTerminalLaw)
    (n t fuel : Nat) (h : minFacMeasure n (2*t+1)<fuel) (hn : 2≤n) (hk : 2≤2*t+1)
    (noTwo : ¬ 2∣n) (prior : NoSmallPA n (2*t+1)) :
    LeastFactorPA n (WellFounded.Nat.fix.go (minFacMeasure n) (cleanMinFacStep n) fuel (2*t+1) h) := by
  induction fuel generalizing t with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ f ih =>
    let k := 2*t+1
    change LeastFactorPA n (if h1 : n<k*k then n else
      @dite Nat (k∣n) (cleanDvdDec k n) (fun _=>k)
        (fun _=>WellFounded.Nat.fix.go (minFacMeasure n) (cleanMinFacStep n) f (k+2)
          (Nat.lt_of_lt_of_le (minFacMeasureDecrease n k h1) (Nat.le_of_lt_succ h))))
    by_cases h1 : n<k*k
    · rw [dif_pos h1]
      exact terminal n k ((nLtIff _ _).mpr hn) ((nLtIff _ _).mpr hk) ((nLtIff _ _).mpr h1) prior
    · rw [dif_neg h1]
      let : Decidable (k∣n) := cleanDvdDec k n
      by_cases h2 : k∣n
      · rw [dif_pos h2]
        intro reject
        apply reject ((nLtIff _ _).mpr hk)
        intro reject'
        exact reject' (dvdGraphPA h2) prior
      · rw [dif_neg h2]
        exact ih (t+1) _ (Nat.le_trans hk (Nat.le_add_right k 2))
          (advance n t prior (noDvdGraph h2) (noDvdGraph noTwo))

theorem minFacLeastValue (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw)
    (terminal : MinTerminalLaw) (n : Nat) (hn : 2≤n) : LeastFactorPA n (cleanMinFac n) := by
  unfold cleanMinFac
  let : Decidable (2∣n) := cleanDvdDec 2 n
  by_cases h : 2∣n
  · rw [if_pos h]
    exact evenLaw n (dvdGraphPA h)
  · rw [if_neg h]
    unfold cleanMinFacAux WellFounded.Nat.fix
    exact minSearchGoLeast advance terminal n 1 _ _ hn (Nat.le_succ _) h (base n (noDvdGraph h))


end Peanlib.ScopeListSum





namespace Peanlib.ScopeListSum

abbrev MinPrimeLaw := ∀ n m : Nat, LeastFactorPA n m → PrimePA m
abbrev MinSearchLaws := NPair MinBaseLaw (NPair MinEvenLaw (NPair MinAdvanceLaw (NPair MinTerminalLaw MinPrimeLaw)))
abbrev MinFacGraph (n m : Nat) := NPair (n=1 → m=1) (n≠1 → LeastFactorPA n m)
abbrev MinFacUnique := ∀ n m k : Nat, MinFacGraph n m → MinFacGraph n k → m=k
abbrev MinFacTotal := ∀ n : Nat, NEx fun m => MinFacGraph n m

theorem leastFromSearch (laws : MinSearchLaws) (n : Nat) (hn : 2≤n) : LeastFactorPA n (cleanMinFac n) := by
  intro no
  apply laws
  intro base next
  apply next
  intro even next
  apply next
  intro advance next
  apply next
  intro terminal _prime
  exact minFacLeastValue base even advance terminal n hn no

theorem minFacZeroClean : cleanMinFac 0=2 := rfl
theorem minFacOneClean : cleanMinFac 1=1 := rfl

theorem minfacZeroLeast (laws : MinSearchLaws) : LeastFactorPA 0 2 := by
  intro no
  apply laws
  intro _base next
  apply next
  intro even _next
  exact even 0 (fun no => no 0 rfl) no

theorem minFacGraphValue (laws : MinSearchLaws) (n : Nat) : MinFacGraph n (cleanMinFac n) := by
  intro no
  apply no
  · intro h; cases h; exact minFacOneClean
  · intro hn
    cases n with
    | zero => exact Eq.mpr (congrArg (LeastFactorPA 0) minFacZeroClean) (minfacZeroLeast laws)
    | succ n =>
      cases n with
      | zero => exact False.elim (hn rfl)
      | succ n => exact leastFromSearch laws _ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n)))

theorem nMinFacIff (laws : MinSearchLaws) (unique : MinFacUnique) (n m : Nat) :
    MinFacGraph n m ↔ cleanMinFac n=m := by
  constructor
  · intro h
    exact unique n (cleanMinFac n) m (minFacGraphValue laws n) h
  · intro h
    exact Eq.mp (congrArg (MinFacGraph n) h) (minFacGraphValue laws n)

end Peanlib.ScopeListSum



namespace Peanlib.Checked.power_total
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n6
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
v n7
* 5 49
s 50
+ 51 3
s 23
* 53 32
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 39 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 48 68
imp 29 69
all 70
all 71
s 32
+ 73 3
s 39
* 75 5
s 76
= 74 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 32
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 72 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
imp 102 9
all 103
imp 104 9
all 105
all 106"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "z
v n0
+ 0 1
= 2 1
all 3
v n1
s 5
+ 6 1
+ 5 1
s 8
= 7 9
all 10
all 11
+ 1 5
= 8 13
all 14
all 15
v n2
+ 17 5
+ 18 1
+ 17 8
= 19 20
all 21
all 22
all 23
+ 17 1
+ 25 5
= 19 26
all 27
all 28
all 29
+ 5 25
= 20 31
all 32
all 33
all 34
= 25 8
= 17 5
imp 36 37
all 38
all 39
all 40
+ 1 17
= 42 13
imp 43 37
all 44
all 45
all 46
* 0 1
= 48 0
all 49
s 0
* 1 51
= 52 1
all 53
* 51 1
= 55 1
all 56
* 6 1
* 5 1
+ 59 1
= 58 60
all 61
all 62
* 1 5
= 59 64
all 65
all 66
* 17 8
* 17 5
* 17 1
+ 69 70
= 68 71
all 72
all 73
all 74
* 18 1
+ 70 59
= 76 77
all 78
all 79
all 80
* 69 1
* 17 59
= 82 83
all 84
all 85
all 86
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 169 0
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
v n5
* 5 252
s 253
+ 254 1
s 168
* 256 112
s 257
= 255 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 253
= 127 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 251 271
imp 236 272
all 273
all 274
imp 232 89
imp 275 276
imp 277 89
imp 278 89
imp 232 279
imp 280 89
imp 281 89
all 282
imp 283 89
imp 284 89
all 285
imp 286 89
all 287
+ 51 1
= 289 6
imp 290 89
all 291
imp 292 89
all 293
= 289 17
imp 295 89
all 296
imp 297 89
= 289 5
imp 299 89
all 300
imp 301 89
= 289 69
imp 303 89
all 304
imp 305 89
imp 302 306
imp 298 307
all 308
all 309
* 112 1
= 311 17
imp 312 89
all 313
imp 314 89
= 311 69
imp 316 89
all 317
imp 318 89
imp 315 319
all 320
all 321
all 322
imp 173 108
all 324
all 325
= 25 69
imp 327 89
all 328
imp 329 89
imp 302 330
all 331
all 332
= 8 112
imp 334 89
all 335
imp 336 89
= 59 17
imp 338 89
all 339
imp 340 89
imp 337 341
imp 302 342
all 343
imp 121 89
imp 344 345
imp 346 89
imp 347 89
imp 302 348
imp 349 89
imp 350 89
all 351
imp 352 89
all 353
all 354
s 112
= 7 356
imp 357 89
all 358
imp 359 89
* 356 1
+ 361 5
= 362 17
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 369 89
all 370
imp 371 89
all 372
all 373
* 238 1
+ 375 5
= 376 127
imp 377 89
all 378
imp 379 89
imp 380 89
imp 242 381
imp 382 89
imp 383 251
all 384
all 385
all 386
all 387
imp 251 89
all 389
imp 390 89
all 391
all 392
all 393
imp 302 197
all 395
* 5 5
* 5 397
s 398
= 58 399
imp 400 89
all 401
imp 402 89
imp 302 403
all 404
* 112 17
* 406 59
* 148 70
= 407 408
all 409
all 410
all 411
all 412
= 289 127
imp 414 89
all 415
imp 416 89
= 8 127
imp 418 89
all 419
imp 420 89
= 59 252
imp 422 89
all 423
imp 424 89
imp 421 425
imp 302 426
all 427
= 25 112
imp 429 89
all 430
imp 431 89
= 7 17
imp 433 89
all 434
imp 435 89
* 168 252
s 437
* 438 5
* 356 252
s 440
* 441 1
s 442
= 439 443
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 436 450
imp 432 451
imp 428 452
imp 417 453
all 454
all 455
all 456
all 457
s 70
* 5 459
+ 460 1
* 17 461
s 462
s 69
* 464 459
= 463 465
all 466
all 467
all 468
= 59 112
imp 470 89
all 471
imp 472 89
imp 204 473
imp 302 474
all 475
= 7 112
imp 477 89
all 478
imp 479 89
* 6 127
s 481
* 482 1
* 356 127
s 484
* 485 17
s 486
= 483 487
imp 488 89
all 489
imp 490 89
imp 480 491
all 492
imp 493 89
all 494
imp 495 89
imp 476 496
imp 298 497
all 498
all 499
s 361
+ 406 5
* 501 502
+ 17 503
* 1 502
+ 505 17
* 506 356
+ 507 5
= 504 508
all 509
all 510
all 511
all 512
= 169 485
imp 514 89
all 515
imp 516 89
* 1 485
+ 518 17
= 252 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 517 524
imp 525 89
* 485 1
= 527 5
imp 528 89
all 529
imp 530 89
+ 252 5
= 532 519
imp 533 89
all 534
imp 535 89
imp 536 89
imp 517 537
imp 538 89
imp 531 539
imp 526 540
all 541
all 542
all 543
all 544
all 545
= 289 112
imp 547 89
all 548
imp 549 89
= 59 127
imp 551 89
all 552
imp 553 89
imp 337 554
imp 302 555
all 556
= 5 519
imp 558 89
all 559
imp 560 89
imp 561 89
imp 517 562
imp 563 89
= 169 252
imp 565 89
all 566
imp 567 89
v n6
* 168 569
s 570
= 7 571
imp 572 89
all 573
imp 574 89
v n7
* 1 571
+ 577 5
= 576 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 575 583
imp 584 89
= 112 578
imp 586 89
all 587
imp 588 89
imp 589 89
imp 575 590
imp 591 89
imp 585 592
imp 568 593
all 594
all 595
imp 596 89
imp 564 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 337 602
imp 557 603
imp 550 604
all 605
all 606
all 607
all 608
imp 251 421
all 610
all 611
all 612
all 613
imp 200 436
all 615
all 616
s 127
+ 618 1
s 252
= 619 620
imp 621 89
all 622
imp 623 89
* 618 5
+ 625 112
= 626 252
* 618 1
+ 628 17
= 629 252
imp 630 204
imp 627 631
imp 624 632
all 633
all 634
all 635
all 636
all 637
all 638
= 169 356
imp 640 89
all 641
imp 642 89
+ 361 17
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
= 362 127
imp 652 89
all 653
imp 654 89
imp 655 89
imp 360 656
imp 657 89
imp 658 104
imp 651 659
all 660
all 661
all 662
all 663
imp 251 383
all 665
all 666
all 667
all 668
= 7 485
imp 670 89
all 671
imp 672 89
+ 518 5
= 252 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
imp 681 104
imp 526 682
all 683
all 684
all 685
all 686
all 687
= 128 5
imp 689 89
all 690
imp 691 89
* 168 127
s 693
= 7 694
imp 695 89
all 696
imp 697 89
* 1 694
+ 699 5
= 112 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 698 705
imp 706 89
imp 585 707
imp 568 708
all 709
all 710
imp 711 89
all 712
imp 713 89
imp 692 714
imp 344 715
imp 302 716
all 717
all 718
all 719
all 720
+ 356 1
s 625
= 722 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 112
= 17 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
= 169 569
imp 737 89
all 738
imp 739 89
* 168 576
s 741
= 7 742
imp 743 89
all 744
imp 745 89
v n8
* 1 742
+ 748 5
= 747 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 746 754
imp 755 89
imp 756 251
imp 740 757
all 758
all 759
imp 760 89
imp 736 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 766 89
all 767
imp 768 89
all 769
all 770
all 771
all 772
* 168 747
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n9
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
imp 789 585
imp 568 790
all 791
all 792
= 169 112
imp 794 89
all 795
imp 796 89
= 252 700
imp 798 89
all 799
imp 800 89
imp 801 89
imp 698 802
imp 803 89
imp 804 585
imp 797 805
imp 793 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
* 5 576
s 815
+ 816 1
= 817 258
imp 818 89
all 819
imp 820 89
+ 263 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 251 829
imp 740 830
all 831
all 832
imp 736 89
imp 833 834
imp 835 89
imp 836 89
imp 232 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 569
= 169 846
imp 847 89
all 848
imp 849 89
imp 850 830
all 851
all 852
* 112 252
s 854
+ 855 1
s 618
* 857 5
s 858
= 856 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 854
= 17 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
imp 872 89
imp 853 873
imp 874 89
imp 875 89
imp 232 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 845 884
all 885
all 886
all 887
imp 845 89
all 889
imp 890 89
= 722 859
imp 892 89
all 893
imp 894 89
+ 864 112
= 17 896
imp 897 89
all 898
imp 899 89
imp 900 89
imp 895 901
imp 902 89
imp 903 89
imp 853 904
imp 905 89
imp 906 89
imp 232 907
imp 908 89
imp 909 89
all 910
imp 911 89
imp 912 89
all 913
imp 914 89
imp 915 89
all 916
imp 917 89
imp 891 918
all 919
* 5 569
s 921
+ 922 1
= 923 258
imp 924 89
all 925
imp 926 89
+ 263 921
= 127 928
imp 929 89
all 930
imp 931 89
imp 932 89
imp 927 933
imp 934 89
imp 251 935
imp 236 936
all 937
all 938
= 722 219
imp 940 89
all 941
imp 942 89
+ 224 112
= 17 944
imp 945 89
all 946
imp 947 89
imp 948 89
imp 943 949
imp 950 89
imp 951 89
imp 939 952
imp 953 89
imp 954 89
imp 232 955
imp 956 89
imp 957 89
all 958
imp 959 89
imp 960 89
all 961
imp 962 89
imp 963 89
all 964
imp 965 89
ind 891
hyp
spec 964 51 968
spec 287 1 968
mp 287 969 970
intro 971
mp 966 967 972
s 576
= 169 974
imp 975 89
all 976
imp 977 89
* 5 747
s 979
+ 980 1
= 981 258
imp 982 89
all 983
imp 984 89
+ 263 979
= 127 986
imp 987 89
all 988
imp 989 89
imp 990 89
imp 985 991
imp 992 89
imp 251 993
imp 978 994
all 995
all 996
s 620
* 998 5
s 999
= 722 1000
imp 1001 89
all 1002
imp 1003 89
* 1 1000
+ 1005 112
= 17 1006
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
imp 1004 1011
imp 1012 89
imp 1013 89
imp 997 1014
imp 1015 89
imp 1016 89
imp 232 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
all 1026
imp 1027 89
* 1 17
spec 1026 1029 968
= 169 576
imp 1031 89
all 1032
imp 1033 89
imp 1034 994
all 1035
all 1036
* 620 5
s 1038
= 722 1039
imp 1040 89
all 1041
imp 1042 89
* 1 1039
+ 1044 112
= 17 1045
imp 1046 89
all 1047
imp 1048 89
imp 1049 89
imp 1043 1050
imp 1051 89
imp 1052 89
imp 1037 1053
imp 1054 89
imp 1055 89
imp 232 1056
imp 1057 89
imp 1058 89
all 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
* 112 569
s 1065
+ 1066 1
= 1067 1000
imp 1068 89
all 1069
imp 1070 89
+ 1005 1065
= 17 1072
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
imp 1071 1077
imp 1078 89
imp 1079 89
imp 997 1080
imp 1081 89
imp 1082 89
imp 232 1083
imp 1084 89
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1064 1091
* 5 780
s 1093
+ 1094 1
= 1095 258
imp 1096 89
all 1097
imp 1098 89
+ 263 1093
= 127 1100
imp 1101 89
all 1102
imp 1103 89
imp 1104 89
imp 1099 1105
imp 1106 89
imp 251 1107
imp 740 1108
all 1109
all 1110
imp 1111 834
imp 1112 89
imp 1113 89
imp 232 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
imp 850 1108
all 1123
all 1124
* 112 576
s 1126
+ 1127 1
= 1128 859
imp 1129 89
all 1130
imp 1131 89
+ 864 1126
= 17 1133
imp 1134 89
all 1135
imp 1136 89
imp 1137 89
imp 1132 1138
imp 1139 89
imp 1140 89
imp 1125 1141
imp 1142 89
imp 1143 89
imp 232 1144
imp 1145 89
imp 1146 89
all 1147
imp 1148 89
imp 1149 89
all 1150
imp 1151 89
imp 1122 1152
all 1153
spec 887 17 968
spec 1154 5 1155
spec 1092 1 1156
mp 845 1157 968
mp 884 1030 1158
intro 1159
mp 1028 968 1160
intro 1161
gen 1162
mp 890 968 1163
intro 1164
dne 1165
intro 1166
gen 1167
mp 920 973 1168
gen 1169
intro 1170
* 127 569
s 1172
+ 1173 1
= 1174 1000
imp 1175 89
all 1176
imp 1177 89
+ 1005 1172
= 17 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 89
imp 1178 1184
imp 1185 89
imp 1186 89
imp 997 1187
imp 1188 89
imp 1189 89
imp 232 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
all 1196
imp 1197 89
s 747
= 169 1199
imp 1200 89
all 1201
imp 1202 89
imp 1203 1108
all 1204
all 1205
* 252 576
s 1207
+ 1208 1
s 846
* 1210 5
s 1211
= 1209 1212
imp 1213 89
all 1214
imp 1215 89
* 1 1212
+ 1217 1207
= 17 1218
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
imp 1216 1223
imp 1224 89
imp 1225 89
imp 1206 1226
imp 1227 89
imp 1228 89
imp 232 1229
imp 1230 89
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
all 1235
imp 1236 89
= 7 438
imp 1238 89
all 1239
imp 1240 89
* 1 438
+ 1242 5
= 569 1243
imp 1244 89
all 1245
imp 1246 89
imp 1247 89
imp 1241 1248
imp 1249 89
imp 1250 251
imp 1203 1251
all 1252
all 1253
imp 1254 89
imp 1225 1255
imp 1256 89
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
all 1261
s 974
* 1263 5
s 1264
= 722 1265
imp 1266 89
all 1267
imp 1268 89
* 1 1265
+ 1270 112
= 17 1271
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
imp 1269 1276
imp 1277 89
s 780
= 169 1279
imp 1280 89
all 1281
imp 1282 89
imp 585 251
imp 1283 1284
all 1285
all 1286
imp 1287 89
imp 1278 1288
imp 1289 89
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
all 1294
imp 1295 89
* 17 127
= 780 749
imp 1298 89
all 1299
imp 1300 89
imp 1301 89
imp 746 1302
imp 1303 89
imp 1304 251
imp 740 1305
all 1306
all 1307
imp 1308 89
imp 736 1309
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
all 1317
all 1318
spec 772 5 968
spec 1319 1 1320
spec 770 356 1321
spec 1296 1297 1322
v n10
* 5 1324
s 1325
+ 1326 1
= 1327 258
imp 1328 89
all 1329
imp 1330 89
+ 263 1325
= 127 1332
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
imp 1331 1337
imp 1338 89
imp 251 1339
imp 1283 1340
all 1341
all 1342
* 569 747
s 1344
+ 1345 1
= 1346 1265
imp 1347 89
all 1348
imp 1349 89
+ 1270 1344
= 17 1351
imp 1352 89
all 1353
imp 1354 89
imp 1355 89
imp 1350 1356
imp 1357 89
imp 1358 89
imp 1343 1359
imp 1360 89
imp 1361 89
imp 232 1362
imp 1363 89
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
all 1368
imp 1369 89
s 1324
= 169 1371
imp 1372 89
all 1373
imp 1374 89
v n11
* 5 1376
s 1377
+ 1378 1
= 1379 258
imp 1380 89
all 1381
imp 1382 89
+ 263 1377
= 127 1384
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
imp 1383 1389
imp 1390 89
imp 251 1391
imp 1375 1392
all 1393
all 1394
* 576 780
s 1396
+ 1397 1
s 1199
* 1399 5
s 1400
= 1398 1401
imp 1402 89
all 1403
imp 1404 89
* 1 1401
+ 1406 1396
= 17 1407
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
imp 1405 1412
imp 1413 89
imp 1414 89
imp 1395 1415
imp 1416 89
imp 1417 89
imp 232 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
= 112 225
imp 1427 89
all 1428
imp 1429 89
imp 1430 89
imp 223 1431
imp 1432 89
= 252 244
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
imp 242 1438
imp 1439 89
= 252 1332
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
imp 1331 1445
imp 1446 89
imp 1440 1447
imp 1283 1448
all 1449
all 1450
= 112 1351
imp 1452 89
all 1453
imp 1454 89
imp 1455 89
imp 1350 1456
imp 1457 89
imp 1458 89
imp 1451 1459
imp 1460 89
imp 1461 89
imp 1433 1462
imp 1463 89
imp 1464 89
all 1465
imp 1466 89
spec 1424 5 968
spec 1465 1 968
* 51 112
s 1470
= 217 1471
imp 1472 89
all 1473
imp 1474 89
* 1 1471
+ 1476 51
= 127 1477
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
imp 1475 1482
imp 1483 89
= 289 846
imp 1485 89
all 1486
imp 1487 89
= 289 974
imp 1489 89
all 1490
imp 1491 89
* 51 127
s 1493
= 7 1494
imp 1495 89
all 1496
imp 1497 89
* 1 1494
+ 1499 5
= 252 1500
imp 1501 89
all 1502
imp 1503 89
imp 1504 89
imp 1498 1505
imp 1506 89
* 51 17
s 1508
= 7 1509
imp 1510 89
all 1511
imp 1512 89
* 1 1509
+ 1514 5
= 112 1515
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
imp 1513 1520
imp 1521 89
imp 1507 1522
imp 1492 1523
spec 1253 0 968
spec 1524 51 1525
spec 293 252 968
mp 1488 1526 1527
mp 1484 1528 968
mp 232 968 1529
= 5 576
imp 1531 89
= 169 747
imp 1533 89
all 1534
imp 1535 89
* 256 252
s 1537
= 1095 1538
imp 1539 89
all 1540
imp 1541 89
* 1 1538
+ 1543 1093
= 569 1544
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
imp 1542 1549
imp 1550 89
+ 256 1
= 1552 1199
imp 1553 89
all 1554
imp 1555 89
s 356
+ 1557 1
= 1558 1279
imp 1559 89
all 1560
imp 1561 89
* 1557 569
s 1563
= 7 1564
imp 1565 89
all 1566
imp 1567 89
* 1 1564
+ 1569 5
= 576 1570
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
imp 1568 1575
imp 1576 89
* 1557 127
s 1578
= 7 1579
imp 1580 89
all 1581
imp 1582 89
* 1 1579
+ 1584 5
= 252 1585
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
imp 1583 1590
imp 1591 89
imp 1577 1592
imp 1562 1593
* 1 747
imp 756 1250
imp 1375 1596
all 1597
spec 1598 6 968
spec 1594 1595 1599
= 722 5
imp 1601 89
all 1602
imp 1603 89
= 1558 6
imp 1605 89
all 1606
imp 1607 89
imp 1604 1608
spec 175 6 968
spec 1609 576 1610
mp 1536 1611 968
mp 1556 1600 1612
= 722 780
imp 1614 89
all 1615
imp 1616 89
* 356 569
s 1618
= 7 1619
imp 1620 89
all 1621
imp 1622 89
* 1 1619
+ 1624 5
= 576 1625
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
imp 1623 1630
imp 1631 89
= 1327 1564
imp 1633 89
all 1634
imp 1635 89
+ 1569 1325
= 576 1637
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
imp 1636 1642
imp 1643 89
imp 1632 1644
imp 1617 1645
= 169 1324
imp 1647 89
all 1648
imp 1649 89
* 256 576
s 1651
= 1379 1652
imp 1653 89
all 1654
imp 1655 89
* 1 1652
+ 1657 1377
= 747 1658
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
imp 1656 1663
imp 1664 89
imp 756 1665
imp 1650 1666
all 1667
spec 1668 5 968
spec 1646 1 1669
mp 1536 1670 968
all 1598
s 1376
= 169 1673
imp 1674 89
all 1675
imp 1676 89
imp 1677 790
all 1678
all 1679
= 722 1279
imp 1681 89
all 1682
imp 1683 89
imp 681 1632
imp 1684 1685
imp 1680 1686
v n12
s 1688
= 169 1689
imp 1690 89
all 1691
imp 1692 89
* 168 780
s 1694
= 7 1695
imp 1696 89
all 1697
imp 1698 89
* 1 1695
+ 1700 5
= 1324 1701
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
imp 1699 1706
imp 1707 89
imp 1708 756
imp 1693 1709
all 1710
all 1711
imp 1250 756
imp 1375 1713
imp 1712 1714
all 1715
* 168 1324
s 1717
= 7 1718
imp 1719 89
all 1720
imp 1721 89
* 1 1718
+ 1723 5
= 1376 1724
imp 1725 89
all 1726
imp 1727 89
imp 1728 89
imp 1722 1729
imp 1730 89
imp 1731 789
imp 568 1732
all 1733
all 1734
imp 585 789
imp 797 1736
imp 1735 1737
all 1738
all 1739
* 168 1376
s 1741
= 7 1742
imp 1743 89
all 1744
imp 1745 89
* 1 1742
+ 1747 5
= 1688 1748
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
imp 1746 1753
imp 1754 89
= 1324 578
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
imp 575 1760
imp 1761 89
imp 1755 1762
imp 568 1763
all 1764
all 1765
= 747 700
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
imp 698 1771
imp 1772 89
imp 1773 1708
imp 797 1774
imp 1766 1775
all 1776
all 1777
all 1778
* 168 1688
s 1780
= 7 1781
imp 1782 89
all 1783
imp 1784 89
v n13
* 1 1781
+ 1787 5
= 1786 1788
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
imp 1785 1793
imp 1794 89
imp 1795 585
imp 568 1796
all 1797
all 1798
imp 804 1731
imp 797 1800
imp 1799 1801
all 1802
all 1803
all 1804
all 1805
v n14
= 1807 782
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
imp 779 1812
imp 1813 89
imp 1814 585
imp 568 1815
all 1816
all 1817
= 1688 578
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
imp 575 1823
imp 1824 89
imp 804 1825
imp 797 1826
imp 1818 1827
all 1828
all 1829
all 1830
all 1831
all 1832
spec 813 252 968
spec 1833 127 1834
spec 1806 112 1835
spec 1779 17 1836
spec 1740 974 1837
spec 1716 5 1838
spec 1687 1 1839
mp 1672 1840 968
mp 1203 1841 968
mp 251 1842 968
mp 1250 1671 1843
mp 1551 1613 1844
intro 1845
= 25 747
imp 1847 89
all 1848
imp 1849 89
= 17 1
imp 1851 89
imp 1852 1604
imp 121 1853
spec 210 5 968
spec 1854 576 1855
= 722 6
imp 1857 89
all 1858
imp 1859 89
imp 1860 121
spec 325 5 968
spec 1861 576 1862
mp 1203 1863 968
mp 1850 1856 1864
mp 1532 1865 968
mp 1536 1846 1866
mp 1107 968 1867
intro 1868
* 17 1324
s 1870
+ 1871 1
s 6
* 1873 127
s 1874
= 1872 1875
imp 1876 89
all 1877
imp 1878 89
* 1 1875
+ 1880 1870
= 252 1881
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
imp 1879 1886
imp 1887 89
= 1 17
refl 5
law 1890
subst 1889 5 576 968 1891
s 1279
* 1893 127
s 1894
= 1327 1895
imp 1896 89
all 1897
imp 1898 89
* 1 1895
+ 1900 1325
= 252 1901
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
imp 1899 1906
imp 1907 89
* 1199 112
s 1909
= 7 1910
imp 1911 89
all 1912
imp 1913 89
* 1 1910
+ 1915 5
= 127 1916
imp 1917 89
all 1918
imp 1919 89
imp 1920 89
imp 1914 1921
imp 1922 89
+ 974 1
= 1924 1910
imp 1925 89
all 1926
imp 1927 89
+ 1915 576
= 127 1929
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
imp 1928 1934
imp 1935 89
+ 1199 1
* 1279 127
s 1938
= 1937 1939
imp 1940 89
all 1941
imp 1942 89
* 1 1939
+ 1944 747
= 252 1945
imp 1946 89
all 1947
imp 1948 89
imp 1949 89
imp 1943 1950
imp 1951 89
= 7 1939
imp 1953 89
all 1954
imp 1955 89
+ 1944 5
= 252 1957
imp 1958 89
all 1959
imp 1960 89
imp 1961 89
imp 1956 1962
imp 1963 89
= 576 1
imp 1964 1965
imp 1952 1966
* 1371 252
s 1968
= 169 1969
imp 1970 89
all 1971
imp 1972 89
* 1 1969
+ 1974 17
= 569 1975
imp 1976 89
all 1977
imp 1978 89
imp 1979 89
imp 1973 1980
imp 1981 89
= 7 1969
imp 1983 89
all 1984
imp 1985 89
+ 1974 5
= 569 1987
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
imp 1986 1992
imp 1993 89
imp 1994 104
imp 1982 1995
all 1996
= 169 1619
imp 1998 89
all 1999
imp 2000 89
+ 1624 17
= 576 2002
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
imp 2001 2007
imp 2008 89
imp 1632 104
imp 2009 2010
all 2011
all 2012
= 747 519
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
imp 517 2018
imp 2019 89
= 747 674
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
imp 673 2025
imp 2026 89
imp 2027 104
imp 2020 2028
all 2029
all 2030
all 2031
spec 687 112 968
spec 2032 17 2033
spec 2013 576 2034
spec 1997 569 2035
spec 1967 1 2036
* 1199 252
s 2038
= 1924 2039
imp 2040 89
all 2041
imp 2042 89
* 1 2039
+ 2044 576
= 569 2045
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
imp 2043 2050
imp 2051 89
= 1937 1199
imp 2053 89
all 2054
imp 2055 89
+ 1279 1
= 2057 1279
imp 2058 89
all 2059
imp 2060 89
* 1279 569
s 2062
= 7 2063
imp 2064 89
all 2065
imp 2066 89
* 1 2063
+ 2068 5
= 576 2069
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
imp 2067 2074
imp 2075 89
imp 2076 1964
imp 2061 2077
spec 1598 576 968
spec 2078 569 2079
spec 92 974 968
mp 2056 2080 2081
mp 2052 2082 968
mp 1936 2037 2083
= 169 482
imp 2085 89
all 2086
imp 2087 89
* 1 482
+ 2089 17
= 252 2090
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
imp 2088 2095
imp 2096 89
subst 2097 5 576 968 968
mp 1923 2084 2098
subst 1908 569 1 2099 968
subst 1888 576 5 1892 2100
mp 1107 968 2101
intro 2102
mp 1532 1869 2103
intro 2104
dne 2105
intro 2106
intro 2107
gen 2108
gen 2109
mp 1206 968 2110
mp 1225 2111 968
intro 2112
mp 1228 1530 2113
intro 2114
mp 1231 1469 2115
intro 2116
mp 1467 1468 2117
intro 2118
intro 2119
mp 1254 968 968
intro 2121
intro 2122
mp 1256 968 2123
intro 2124
dne 2125
mp 1254 2120 2126
intro 2127
mp 1225 968 968
intro 2129
intro 2130
mp 1256 968 2131
intro 2132
dne 2133
mp 1225 2128 2134
intro 2135
mp 1257 2136 968
mp 1426 968 2137
intro 2138
gen 2139
mp 1259 968 2140
intro 2141
dne 2142
mp 1370 968 2143
intro 2144
gen 2145
mp 1262 1323 2146
intro 2147
dne 2148
intro 2149
mp 736 968 968
intro 2151
intro 2152
mp 835 968 2153
intro 2154
dne 2155
mp 736 2150 2156
intro 2157
mp 833 968 968
intro 2159
intro 2160
mp 835 968 2161
intro 2162
dne 2163
mp 833 2158 2164
intro 2165
mp 836 968 968
intro 2167
intro 2168
mp 838 968 2169
intro 2170
dne 2171
mp 836 2166 2172
intro 2173
mp 232 968 968
intro 2175
intro 2176
mp 838 968 2177
intro 2178
dne 2179
mp 232 2174 2180
intro 2181
mp 839 2182 968
mp 1237 968 2183
intro 2184
gen 2185
mp 841 968 2186
intro 2187
dne 2188
mp 1198 968 2189
intro 2190
gen 2191
mp 844 968 2192
intro 2193
dne 2194
intro 2195
gen 2196
gen 2197
gen 2198
mp 888 1171 2199
intro 2200
* 356 576
s 2202
= 7 2203
imp 2204 89
all 2205
imp 2206 89
* 1 2203
+ 2208 5
= 747 2209
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
imp 2207 2214
imp 2215 89
imp 2216 89
all 2217
imp 789 89
all 2219
imp 2220 89
= 1324 244
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
imp 242 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
all 2231
spec 393 569 968
spec 2232 252 2233
spec 2221 5 2234
= 169 2203
imp 2236 89
all 2237
imp 2238 89
+ 2208 17
= 747 2240
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
imp 2239 2245
imp 2246 89
* 618 747
s 2248
= 7 2249
imp 2250 89
all 2251
imp 2252 89
* 1 2249
+ 2254 5
= 780 2255
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
imp 2253 2260
imp 2261 89
= 169 441
imp 2263 89
all 2264
imp 2265 89
* 1 441
+ 2267 17
= 569 2268
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
imp 2266 2273
imp 2274 89
= 7 441
imp 2276 89
all 2277
imp 2278 89
+ 2267 5
= 569 2280
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
imp 2279 2285
imp 2286 89
* 618 569
s 2288
= 169 2289
imp 2290 89
all 2291
imp 2292 89
* 1 2289
+ 2294 17
= 576 2295
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
imp 2293 2300
imp 2301 89
= 7 2289
imp 2303 89
all 2304
imp 2305 89
+ 2294 5
= 576 2307
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
imp 2306 2312
imp 2313 89
imp 2314 104
imp 2302 2315
* 620 576
s 2317
= 169 2318
imp 2319 89
all 2320
imp 2321 89
* 1 2318
+ 2323 17
= 747 2324
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
imp 2322 2329
imp 2330 89
= 7 2318
imp 2332 89
all 2333
imp 2334 89
+ 2323 5
= 747 2336
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
imp 2335 2341
imp 2342 89
imp 2343 104
imp 2331 2344
all 2345
* 356 747
s 2347
= 169 2348
imp 2349 89
all 2350
imp 2351 89
* 1 2348
+ 2353 17
= 780 2354
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
imp 2352 2359
imp 2360 89
= 7 2348
imp 2362 89
all 2363
imp 2364 89
+ 2353 5
= 780 2366
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
imp 2365 2371
imp 2372 89
imp 2373 104
imp 2361 2374
all 2375
all 2376
= 1324 519
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
imp 517 2382
imp 2383 89
= 1324 674
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
imp 673 2389
imp 2390 89
imp 2391 104
imp 2384 2392
all 2393
all 2394
all 2395
spec 687 252 968
spec 2396 127 2397
spec 2377 17 2398
spec 2346 1 2399
spec 2316 5 2400
= 722 127
imp 2402 89
all 2403
imp 2404 89
= 619 252
imp 2406 89
all 2407
imp 2408 89
imp 2262 2314
imp 2409 2410
imp 740 1709
all 2412
spec 2413 17 968
spec 2411 1 2414
mp 2405 2415 968
mp 2216 2416 968
mp 2287 2401 2417
mp 2275 2418 968
subst 2262 1 5 2419 968
mp 2247 968 2420
intro 2421
gen 2422
mp 2218 2235 2423
intro 2424
dne 2425
intro 2426
intro 2427
intro 2428
gen 2429
gen 2430
gen 2431
gen 2432
gen 2433
gen 2434
gen 2435
mp 814 2201 2436
intro 2437
imp 421 341
imp 302 2439
all 2440
+ 252 17
+ 2442 1
= 2443 5
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
imp 2441 2448
imp 2449 89
imp 2450 89
imp 302 2451
imp 2452 89
imp 2453 89
all 2454
+ 569 112
+ 2456 1
= 2457 5
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
imp 344 2462
imp 2463 89
imp 2464 89
imp 302 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
spec 354 113 968
spec 2470 5 2471
= 619 1039
imp 2473 89
all 2474
imp 2475 89
+ 1044 127
= 17 2477
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
imp 2476 2482
imp 2483 89
imp 789 251
imp 1034 2485
all 2486
all 2487
imp 2488 89
imp 2484 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 756 707
imp 740 2498
all 2499
all 2500
imp 2501 89
all 2502
+ 252 1
= 2504 5
imp 2505 89
all 2506
imp 2507 89
= 8 252
imp 2509 89
all 2510
imp 2511 89
imp 2512 341
imp 302 2513
all 2514
+ 569 1
= 2516 5
imp 2517 89
all 2518
imp 2519 89
imp 789 707
imp 1034 2521
all 2522
all 2523
imp 2524 89
all 2525
imp 2526 89
imp 2520 2527
imp 2515 2528
imp 302 2529
+ 576 1
= 2531 5
imp 2532 89
all 2533
imp 2534 89
imp 1708 707
imp 568 2536
all 2537
all 2538
imp 2539 89
all 2540
imp 2541 89
imp 2535 2542
imp 344 2543
imp 302 2544
all 2545
+ 747 1
= 2547 5
imp 2548 89
all 2549
imp 2550 89
= 1376 578
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
imp 575 2556
imp 2557 89
imp 2558 707
imp 568 2559
all 2560
all 2561
imp 2562 89
all 2563
imp 2564 89
imp 2551 2565
imp 344 2566
imp 302 2567
all 2568
all 2569
spec 720 127 968
spec 2570 112 2571
spec 2546 17 2572
spec 2530 1 2573
mp 302 2574 968
mp 2441 2575 968
= 2504 2442
imp 2577 89
all 2578
imp 2579 89
= 2516 2456
imp 2581 89
all 2582
imp 2583 89
imp 2461 2520
imp 2584 2585
= 2531 17
imp 2587 89
all 2588
imp 2589 89
imp 108 2535
imp 2590 2591
all 2592
+ 127 5
spec 125 127 968
spec 2593 2594 2595
spec 2586 1 2596
= 2594 2594
spec 2578 5 968
refl 2594
law 2600
mp 2598 2599 2601
intro 2602
mp 2580 2597 2603
mp 2447 2604 968
mp 2508 2576 2605
+ 620 1
* 846 5
s 2608
= 2607 2609
imp 2610 89
all 2611
imp 2612 89
* 1 2609
+ 2614 252
= 17 2615
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
imp 2613 2620
imp 2621 89
imp 1708 251
imp 1536 2623
all 2624
all 2625
imp 2626 89
imp 2622 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
* 620 112
s 2636
= 619 2637
imp 2638 89
all 2639
imp 2640 89
* 1 2637
+ 2642 127
= 5 2643
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
imp 2641 2648
imp 2649 89
= 127 1243
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
imp 1241 2655
imp 2656 89
= 112 1243
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
imp 1241 2662
imp 2663 89
imp 2657 2664
imp 1034 2665
all 2666
all 2667
imp 2668 89
imp 2650 2669
imp 2670 89
imp 2671 89
all 2672
imp 2512 473
imp 302 2674
all 2675
= 8 569
imp 2677 89
all 2678
imp 2679 89
imp 2680 554
imp 302 2681
all 2682
* 846 127
s 2684
= 169 2685
imp 2686 89
all 2687
imp 2688 89
* 1 2685
+ 2690 17
= 5 2691
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
imp 2689 2696
imp 2697 89
= 252 578
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
imp 575 2703
imp 2704 89
imp 2705 592
imp 1536 2706
all 2707
all 2708
imp 2709 89
imp 2698 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
imp 337 2715
imp 2683 2716
imp 550 2717
imp 337 425
imp 302 2719
all 2720
= 5 2268
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
imp 2266 2726
imp 2727 89
= 569 749
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
imp 746 2733
imp 2734 89
= 112 749
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
imp 746 2740
imp 2741 89
imp 2735 2742
imp 568 2743
all 2744
all 2745
imp 2746 89
imp 2728 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 421 2752
imp 2721 2753
imp 417 2754
all 2755
spec 608 1 968
spec 607 5 2757
spec 2756 112 2758
spec 2718 17 2759
mp 298 2760 968
mp 2676 2761 968
= 2457 17
imp 2763 89
all 2764
imp 2765 89
= 113 2456
imp 2767 89
all 2768
imp 2769 89
+ 576 127
= 128 2771
imp 2772 89
all 2773
imp 2774 89
+ 2771 1
= 2776 5
imp 2777 89
all 2778
imp 2779 89
imp 2780 692
imp 2775 2781
= 2504 17
imp 2783 89
all 2784
imp 2785 89
imp 108 2508
imp 2786 2787
all 2788
spec 125 17 968
spec 2789 2442 2790
spec 2782 5 2791
+ 17 252
= 2793 2442
spec 2768 252 968
+ 1 112
= 113 2796
spec 15 17 968
spec 2797 252 2798
mp 2794 2795 2799
intro 2800
mp 2770 2792 2801
mp 2766 2802 968
mp 117 2762 2803
+ 846 1
* 974 5
s 2806
= 2805 2807
imp 2808 89
all 2809
imp 2810 89
* 1 2807
+ 2812 569
= 17 2813
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
imp 2811 2818
imp 2819 89
= 169 780
imp 2821 89
all 2822
imp 2823 89
imp 1731 251
imp 2824 2825
all 2826
all 2827
imp 2828 89
imp 2820 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
spec 2835 1 968
imp 789 2664
imp 1034 2839
all 2840
all 2841
imp 2842 89
imp 2650 2843
imp 2844 89
spec 2630 17 968
mp 2650 968 968
= 722 747
imp 2848 89
all 2849
imp 2850 89
= 252 1625
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
imp 1623 2856
imp 2857 89
= 127 1625
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
imp 1623 2863
imp 2864 89
imp 2858 2865
imp 2851 2866
= 252 749
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
imp 746 2872
imp 2873 89
imp 2735 2874
imp 2824 2875
all 2876
spec 2877 5 968
spec 2867 1 2878
mp 1034 2879 968
* 356 780
s 2881
= 7 2882
imp 2883 89
all 2884
imp 2885 89
* 1 2882
+ 2887 5
= 1324 2888
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
imp 2886 2893
imp 2894 89
imp 2895 2858
imp 2851 2896
imp 1731 2735
imp 2824 2898
all 2899
spec 2900 5 968
spec 2897 1 2901
mp 1034 2902 968
mp 789 2903 968
mp 2657 2880 2904
intro 2905
intro 2906
gen 2907
gen 2908
mp 2842 2847 2909
intro 2910
mp 2845 2846 2911
intro 2912
mp 2632 2838 2913
intro 2914
intro 2915
mp 2668 968 968
intro 2917
intro 2918
mp 2670 968 2919
intro 2920
dne 2921
mp 2668 2916 2922
intro 2923
intro 2847
intro 2925
mp 2670 968 2926
intro 2927
dne 2928
mp 2650 2924 2929
intro 2930
mp 2671 2931 968
mp 2837 968 2932
intro 2933
gen 2934
mp 2673 2804 2935
intro 2936
dne 2937
mp 2635 968 2938
intro 2939
gen 2940
mp 2503 2606 2941
intro 2942
dne 2943
intro 2944
mp 2447 968 968
intro 2946
intro 2947
mp 2449 968 2948
intro 2949
dne 2950
mp 2447 2945 2951
intro 2952
mp 2441 968 968
intro 2954
intro 2955
mp 2449 968 2956
intro 2957
dne 2958
mp 2441 2953 2959
intro 2960
mp 2450 968 968
intro 2962
intro 2963
mp 2452 968 2964
intro 2965
dne 2966
mp 2450 2961 2967
intro 2968
mp 302 968 968
intro 2970
intro 2971
mp 2452 968 2972
intro 2973
dne 2974
mp 302 2969 2975
intro 2976
mp 2453 2977 968
mp 2497 968 2978
intro 2979
gen 2980
mp 2455 2472 2981
intro 2982
dne 2983
gen 2984
gen 2985
gen 2986
gen 2987
mp 773 2438 2988
intro 2989
= 169 127
imp 2991 89
all 2992
imp 2993 89
imp 756 2664
imp 2994 2995
all 2996
all 2997
imp 2998 89
all 2999
imp 3000 89
imp 337 3001
all 3002
= 25 17
imp 3004 89
all 3005
imp 3006 89
spec 3002 5 968
spec 92 5 968
mp 3007 3008 3009
intro 3010
= 169 618
imp 3012 89
all 3013
imp 3014 89
imp 3015 2995
all 3016
all 3017
imp 3018 89
all 3019
imp 3020 89
imp 480 3021
imp 3002 3022
all 3023
= 2 17
imp 3025 89
all 3026
imp 3027 89
imp 236 708
all 3029
all 3030
imp 3031 89
all 3032
imp 3033 89
imp 3028 3034
ind 3002
= 0 244
imp 3037 89
all 3038
imp 3039 89
imp 3040 89
imp 242 3041
imp 3042 89
imp 1250 3043
imp 236 3044
all 3045
all 3046
spec 3032 0 968
= 169 17
imp 3049 89
all 3050
imp 3051 89
spec 181 5 968
= 722 0
imp 3054 89
all 3055
imp 3056 89
imp 97 1604
imp 3057 3058
= 619 17
imp 3060 89
all 3061
imp 3062 89
= 619 5
imp 3064 89
all 3065
imp 3066 89
imp 108 3067
imp 3063 3068
all 3069
spec 125 6 968
spec 3070 0 3071
spec 3059 5 3072
mp 236 3073 968
spec 97 5 968
mp 3028 3074 3075
mp 3052 3053 3076
intro 3077
dne 3078
intro 3079
intro 3080
gen 3081
gen 3082
mp 3047 3048 3083
intro 3084
intro 3085
mp 3035 3036 3086
mp 337 968 968
= 169 620
imp 3089 89
all 3090
imp 3091 89
imp 789 592
imp 3092 3093
all 3094
all 3095
imp 3096 89
all 3097
imp 3098 89
imp 1632 89
all 3100
imp 756 89
all 3102
imp 3103 89
= 780 244
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
imp 242 3109
imp 3110 89
imp 3111 89
all 3112
imp 3113 89
all 3114
spec 393 252 968
spec 3115 127 3116
spec 3104 5 3117
imp 1708 2742
imp 850 3119
all 3120
all 3121
imp 3122 89
all 3123
imp 3124 89
* 618 252
s 3126
= 169 3127
imp 3128 89
all 3129
imp 3130 89
* 1 3127
+ 3132 17
= 5 3133
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
imp 3131 3138
imp 3139 89
imp 2874 2742
imp 740 3141
all 3142
all 3143
imp 3144 89
imp 3140 3145
imp 3146 89
imp 3147 89
all 3148
= 289 252
imp 3150 89
all 3151
imp 3152 89
= 59 569
imp 3154 89
all 3155
imp 3156 89
imp 2512 3157
imp 302 3158
all 3159
* 620 569
s 3161
= 169 3162
imp 3163 89
all 3164
imp 3165 89
* 1 3162
+ 3167 17
= 5 3168
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
imp 3166 3173
imp 3174 89
= 569 782
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
imp 779 3180
imp 3181 89
= 112 782
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
imp 779 3187
imp 3188 89
imp 3182 3189
imp 1034 3190
all 3191
all 3192
imp 3193 89
imp 3175 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 2512 3199
imp 3160 3200
imp 3153 3201
= 289 569
imp 3203 89
all 3204
imp 3205 89
= 59 576
imp 3207 89
all 3208
imp 3209 89
imp 337 3210
imp 302 3211
all 3212
= 5 2240
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
imp 2239 3218
imp 3219 89
= 576 1701
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
imp 1699 3225
imp 3226 89
= 112 1701
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
imp 1699 3232
imp 3233 89
imp 3227 3234
imp 568 3235
all 3236
all 3237
imp 3238 89
imp 3220 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 2680 3244
imp 3213 3245
imp 3206 3246
all 3247
= 747 578
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
imp 575 3253
imp 3254 89
imp 3255 592
imp 568 3256
all 3257
all 3258
imp 3259 89
imp 564 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 337 3265
imp 557 3266
imp 550 3267
all 3268
all 3269
spec 608 5 968
spec 3270 112 3271
spec 3248 17 3272
spec 3202 1 3273
mp 417 3274 968
= 8 576
imp 3276 89
all 3277
imp 3278 89
imp 3279 3157
imp 302 3280
spec 3281 1 968
mp 302 3282 968
= 128 569
imp 3284 89
all 3285
imp 3286 89
= 25 252
imp 3288 89
all 3289
imp 3290 89
imp 2508 108
imp 3291 3292
spec 125 1 968
spec 124 112 3294
spec 3293 252 3295
mp 421 3296 968
mp 3287 3297 968
mp 2680 3283 3298
intro 3299
intro 3300
gen 3301
mp 428 3275 3302
= 2531 127
imp 3304 89
all 3305
imp 3306 89
imp 2551 108
imp 1850 3308
spec 124 569 3294
spec 3309 112 3310
* 618 576
s 3312
= 7 3313
imp 3314 89
all 3315
imp 3316 89
* 1 3313
+ 3318 5
= 747 3319
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
imp 3317 3324
imp 3325 89
= 8 747
imp 3327 89
all 3328
imp 3329 89
imp 3326 3330
= 8 780
imp 3332 89
all 3333
imp 3334 89
imp 789 3335
all 3336
= 8 1324
imp 3338 89
all 3339
imp 3340 89
imp 2228 3341
all 3342
all 3343
spec 613 569 968
spec 3344 252 3345
spec 3337 17 3346
spec 3331 1 3347
mp 1632 3348 968
mp 3279 3311 3349
mp 3307 3350 968
mp 421 3303 3351
imp 1731 3189
imp 978 3353
all 3354
all 3355
imp 3356 89
all 3357
imp 3358 89
spec 3357 1 968
= 5 252
imp 3361 89
= 722 576
imp 3363 89
all 3364
imp 3365 89
= 569 2366
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
imp 2365 3371
imp 3372 89
= 127 2366
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
imp 2365 3378
imp 3379 89
imp 3373 3380
imp 3366 3381
= 252 1701
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
imp 1699 3387
imp 3388 89
imp 3227 3389
imp 1536 3390
all 3391
spec 3392 5 968
spec 3382 1 3393
mp 740 3394 968
* 356 1324
s 3396
= 7 3397
imp 3398 89
all 3399
imp 3400 89
* 1 3397
+ 3402 5
= 1376 3403
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
imp 3401 3408
imp 3409 89
imp 3410 3373
imp 3366 3411
imp 1755 3227
imp 1536 3413
all 3414
spec 3415 5 968
spec 3412 1 3416
mp 740 3417 968
mp 1708 3418 968
mp 2874 3395 3419
intro 3420
= 25 569
imp 3422 89
all 3423
imp 3424 89
spec 1854 252 1855
spec 1861 252 1862
mp 850 3427 968
mp 3425 3426 3428
mp 3362 3429 968
mp 740 3421 3430
mp 2742 968 3431
intro 3432
* 6 747
s 3434
= 169 3435
imp 3436 89
all 3437
imp 3438 89
* 1 3435
+ 3440 17
= 127 3441
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
imp 3439 3446
imp 3447 89
subst 1889 5 252 968 1891
* 846 780
s 3450
= 7 3451
imp 3452 89
all 3453
imp 3454 89
* 1 3451
+ 3456 5
= 1324 3457
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
imp 3455 3462
imp 3463 89
* 974 747
s 3465
= 7 3466
imp 3467 89
all 3468
imp 3469 89
* 1 3466
+ 3471 5
= 127 3472
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
imp 3470 3477
imp 3478 89
= 619 3451
imp 3480 89
all 3481
imp 3482 89
+ 3456 127
= 1324 3484
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
imp 3483 3489
imp 3490 89
* 974 1324
s 3492
= 2607 3493
imp 3494 89
all 3495
imp 3496 89
* 1 3493
+ 3498 252
= 1376 3499
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
imp 3497 3504
imp 3505 89
= 7 3493
imp 3507 89
all 3508
imp 3509 89
+ 3498 5
= 1376 3511
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
imp 3510 3516
imp 3517 89
= 127 1
imp 3518 3519
imp 3506 3520
* 1199 1376
s 3522
= 169 3523
imp 3524 89
all 3525
imp 3526 89
* 1 3523
+ 3528 17
= 1688 3529
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
imp 3527 3534
imp 3535 89
= 7 3523
imp 3537 89
all 3538
imp 3539 89
+ 3528 5
= 1688 3541
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
imp 3540 3546
imp 3547 89
imp 3548 104
imp 3536 3549
all 3550
* 356 1688
s 3552
= 169 3553
imp 3554 89
all 3555
imp 3556 89
* 1 3553
+ 3558 17
= 1786 3559
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
imp 3557 3564
imp 3565 89
= 7 3553
imp 3567 89
all 3568
imp 3569 89
+ 3558 5
= 1786 3571
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
imp 3570 3576
imp 3577 89
imp 3578 104
imp 3566 3579
all 3580
all 3581
= 1807 519
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
imp 517 3587
imp 3588 89
= 1807 674
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
imp 673 3594
imp 3595 89
imp 3596 104
imp 3589 3597
all 3598
all 3599
all 3600
spec 687 780 968
spec 3601 747 3602
spec 3582 252 3603
spec 3551 112 3604
spec 3521 1 3605
mp 3491 3606 968
mp 3464 3607 968
subst 3479 112 1 3608 968
intro 3609
* 6 1324
s 3611
= 169 3612
imp 3613 89
all 3614
imp 3615 89
* 1 3612
+ 3617 17
= 1376 3618
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
imp 3616 3623
imp 3624 89
= 1 569
refl 252
law 3627
subst 3626 252 5 3449 3628
subst 3625 5 252 3629 968
mp 3464 3610 3630
subst 3448 252 5 3449 3631
mp 2742 968 3632
intro 3633
mp 3362 3433 3634
intro 3635
dne 3636
intro 3637
intro 3638
gen 3639
gen 3640
mp 3122 3360 3641
intro 3642
intro 3643
mp 3144 968 968
intro 3645
intro 3646
mp 3146 968 3647
intro 3648
dne 3649
mp 3144 3644 3650
intro 3651
mp 3140 968 968
intro 3653
intro 3654
mp 3146 968 3655
intro 3656
dne 3657
mp 3140 3652 3658
intro 3659
mp 3147 3660 968
mp 3359 968 3661
intro 3662
gen 3663
mp 3149 3352 3664
intro 3665
dne 3666
mp 3125 968 3667
intro 3668
gen 3669
mp 3101 3118 3670
intro 3671
dne 3672
mp 3099 968 3673
intro 3674
gen 3675
mp 3000 3088 3676
intro 3677
dne 3678
intro 3679
= 25 168
imp 3681 89
all 3682
imp 3683 89
imp 186 108
imp 3684 3685
spec 124 193 3294
spec 3686 17 3687
spec 102 1 968
mp 102 3688 3689
mp 480 3690 968
mp 337 3680 3691
intro 3692
intro 3693
gen 3694
mp 3024 3087 3695
mp 3003 3011 3696
intro 3697
intro 3698
intro 3699
gen 3700
gen 3701
gen 3702
gen 3703
mp 721 2990 3704
intro 3705
+ 527 5
= 3707 252
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
imp 673 3712
imp 3713 89
+ 527 17
= 3715 252
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
imp 517 3720
imp 3721 89
= 722 3127
imp 3723 89
all 3724
imp 3725 89
* 3127 1
+ 3727 112
= 3728 569
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
imp 3726 3733
imp 3734 89
= 7 3127
imp 3736 89
all 3737
imp 3738 89
+ 3727 5
= 3740 569
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
imp 3739 3745
imp 3746 89
imp 3747 1851
imp 3735 3748
* 3162 1
+ 3750 17
= 3751 576
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
imp 3166 3756
imp 3757 89
= 7 3162
imp 3759 89
all 3760
imp 3761 89
+ 3750 5
= 3763 576
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
imp 3762 3768
imp 3769 89
imp 3770 104
imp 3758 3771
all 3772
= 644 747
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
imp 643 3778
imp 3779 89
= 362 747
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
imp 360 3785
imp 3786 89
imp 3787 104
imp 3780 3788
all 3789
all 3790
spec 663 127 968
spec 3791 237 3792
spec 3773 5 3793
spec 3749 1 3794
+ 3132 5
= 569 3796
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
imp 3739 3801
imp 3802 89
imp 3803 3747
* 571 1
+ 3805 5
= 3806 576
imp 3807 89
all 3808
imp 3809 89
imp 3810 89
imp 575 3811
imp 3812 89
imp 585 3813
all 3814
= 747 244
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
imp 242 3820
imp 3821 89
= 376 747
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
imp 242 3827
imp 3828 89
imp 3822 3829
all 3830
all 3831
spec 668 127 968
spec 3832 112 3833
spec 3815 17 3834
spec 3804 5 3835
mp 526 3836 968
mp 3722 3795 3837
spec 3804 1 3835
mp 681 3839 968
mp 3714 3838 3840
intro 3841
intro 3842
gen 3843
gen 3844
gen 3845
gen 3846
gen 3847
mp 688 3706 3848
intro 3849
mp 242 968 968
intro 3851
intro 3852
mp 250 968 3853
intro 3854
dne 3855
mp 242 968 3856
mp 248 968 968
intro 3858
intro 3859
mp 250 968 3860
intro 3861
dne 3862
spec 3717 1 968
* 485 5
+ 3865 17
= 3866 1
= 1 252
refl 127
law 3869
subst 3868 127 244 968 3870
= 3866 42
= 527 518
spec 66 238 968
spec 3873 1 3874
refl 376
law 3876
subst 3872 375 243 3875 3877
subst 3867 244 127 3871 3878
mp 377 3864 3879
intro 3880
mp 3719 968 3881
intro 3882
gen 3883
mp 247 3863 3884
intro 3885
dne 3886
mp 380 3857 3887
intro 3888
intro 3889
gen 3890
gen 3891
gen 3892
gen 3893
mp 669 3850 3894
intro 3895
imp 630 89
all 3897
= 112 17
+ 625 17
= 626 3900
+ 1 127
= 3902 2796
= 127 112
imp 3903 3904
+ 1 252
= 3906 13
= 252 5
imp 3907 3908
all 3909
spec 46 112 968
spec 3910 17 3911
spec 3905 625 3912
* 620 17
+ 3914 127
= 3915 1
= 569 1
* 620 1
+ 3918 112
+ 3914 112
= 3919 3920
= 1 5
imp 337 1851
imp 121 3923
spec 214 5 968
spec 3924 1 3925
= 722 620
imp 3927 89
all 3928
imp 3929 89
= 619 846
imp 3931 89
all 3932
imp 3933 89
+ 1038 112
= 3935 569
+ 3918 127
= 3937 569
imp 3938 204
imp 3936 3939
imp 3934 3940
= 2607 974
imp 3942 89
all 3943
imp 3944 89
+ 2608 127
= 3946 576
* 846 1
+ 3948 252
= 3949 576
imp 3950 204
imp 3947 3951
imp 3945 3952
all 3953
= 2805 1199
imp 3955 89
all 3956
imp 3957 89
+ 2806 252
= 3959 747
* 974 1
+ 3961 17
= 3962 747
imp 3963 204
imp 3960 3964
imp 3958 3965
all 3966
all 3967
= 619 1279
imp 3969 89
all 3970
imp 3971 89
* 1199 5
+ 3973 112
= 3974 780
* 1199 1
+ 3976 17
= 3977 780
imp 3978 204
imp 3975 3979
imp 3972 3980
all 3981
all 3982
all 3983
= 626 1324
= 629 1324
imp 3986 204
imp 3985 3987
imp 624 3988
all 3989
all 3990
all 3991
all 3992
spec 638 252 968
spec 3993 127 3994
spec 3984 17 3995
spec 3968 112 3996
spec 3954 1 3997
spec 3941 5 3998
mp 3930 3999 968
mp 630 4000 968
mp 627 4001 968
mp 108 3926 4002
= 2607 846
imp 4004 89
all 4005
imp 4006 89
= 3915 569
= 3919 569
imp 4009 337
imp 4008 4010
imp 4007 4011
= 2805 974
imp 4013 89
all 4014
imp 4015 89
+ 2608 252
= 4017 576
+ 3948 127
= 4019 576
imp 4020 204
imp 4018 4021
imp 4016 4022
all 4023
= 1924 1199
imp 4025 89
all 4026
imp 4027 89
+ 2806 569
= 4029 747
imp 4030 3964
imp 4028 4031
all 4032
all 4033
spec 3984 112 3995
spec 4034 17 4035
spec 4024 5 4036
spec 4012 1 4037
mp 624 4038 968
mp 627 4039 968
mp 630 4040 968
mp 204 4003 4041
subst 1889 5 1 4042 1891
refl 1
law 4044
subst 3922 1 5 4043 4045
refl 3900
law 4047
subst 3921 5 1 4046 4048
= 1 3935
refl 629
law 4051
subst 4050 629 252 968 4052
subst 3917 629 3900 4049 4053
subst 3916 252 3900 4054 968
mp 3901 3913 4055
mp 3899 968 4056
intro 4057
gen 4058
mp 3898 968 4059
intro 4060
dne 4061
mp 37 968 4062
intro 4063
gen 4064
mp 647 968 4065
intro 4066
dne 4067
intro 4068
mp 655 968 968
intro 4070
intro 4071
mp 657 968 4072
intro 4073
dne 4074
mp 655 4069 4075
intro 4076
mp 360 968 968
intro 4078
intro 4079
mp 657 968 4080
intro 4081
dne 4082
mp 360 4077 4083
intro 4084
mp 658 4085 968
intro 4086
mp 648 968 968
intro 4088
intro 4089
mp 650 968 4090
intro 4091
dne 4092
mp 648 4087 4093
intro 4094
mp 643 968 968
intro 4096
intro 4097
mp 650 968 4098
intro 4099
dne 4100
mp 643 4095 4101
intro 4102
mp 651 4103 968
intro 4104
intro 4105
gen 4106
gen 4107
gen 4108
gen 4109
mp 664 3896 4110
intro 4111
s 3915
+ 4113 1
= 4114 3915
imp 4115 89
all 4116
imp 4117 89
spec 181 626 968
+ 3935 1
= 4120 3915
imp 4121 89
all 4122
imp 4123 89
= 4114 3935
imp 4125 89
all 4126
imp 4127 89
* 846 112
+ 4129 252
s 4130
+ 4131 1
* 846 17
+ 4133 127
= 4132 4134
imp 4135 89
all 4136
imp 4137 89
+ 4134 1
= 4139 5
imp 4140 89
all 4141
imp 4142 89
= 4132 5
imp 4144 89
all 4145
imp 4146 89
imp 4143 4147
imp 4138 4148
* 974 127
+ 4150 569
s 4151
+ 4152 1
= 4153 17
imp 4154 89
all 4155
imp 4156 89
= 4153 5
imp 4158 89
all 4159
imp 4160 89
imp 108 4161
imp 4157 4162
all 4163
s 626
spec 125 4165 968
spec 4164 629 4166
spec 4149 626 4167
+ 3914 620
+ 4169 1
= 4170 3935
imp 4171 89
all 4172
imp 4173 89
= 4114 4169
imp 4175 89
all 4176
imp 4177 89
+ 4129 846
= 4132 4179
imp 4180 89
all 4181
imp 4182 89
+ 4179 1
= 4184 5
imp 4185 89
all 4186
imp 4187 89
imp 4188 4147
imp 4183 4189
+ 625 618
spec 4164 4191 4166
spec 4190 629 4192
+ 3914 618
+ 4194 1
= 4195 4169
imp 4196 89
all 4197
imp 4198 89
= 4114 4194
imp 4200 89
all 4201
imp 4202 89
+ 4129 620
= 4132 4204
imp 4205 89
all 4206
imp 4207 89
+ 4204 1
= 4209 5
imp 4210 89
all 4211
imp 4212 89
imp 4213 4147
imp 4208 4214
+ 625 356
spec 4164 4216 4166
spec 4215 4191 4217
= 4165 4216
= 4113 1
imp 4220 4147
spec 110 4165 968
spec 4221 4216 4222
= 1 4194
addS 625 112
law 4225
refl 4216
law 4227
subst 4224 4216 4165 4226 4228
mp 4219 4223 4229
mp 4203 4218 4230
+ 3914 1
= 4232 3914
imp 4233 89
all 4234
imp 4235 89
+ 4129 1
= 4237 4129
imp 4238 89
all 4239
imp 4240 89
= 2607 5
imp 4242 89
all 4243
imp 4244 89
+ 4129 5
= 4209 4246
imp 4247 89
all 4248
imp 4249 89
imp 4245 4250
imp 4241 4251
+ 4150 1
= 4253 4150
imp 4254 89
all 4255
imp 4256 89
+ 4150 17
+ 4258 1
+ 4150 5
= 4259 4260
imp 4261 89
all 4262
imp 4263 89
imp 108 4264
imp 4257 4265
all 4266
+ 2038 1
= 4268 112
imp 4269 89
all 4270
imp 4271 89
+ 2038 17
+ 4273 1
= 4274 135
imp 4275 89
all 4276
imp 4277 89
imp 108 4278
imp 4272 4279
all 4280
all 4281
spec 144 625 968
spec 4282 625 4283
spec 4267 356 4284
spec 4252 618 4285
spec 92 625 968
mp 4236 4286 4287
mp 624 4288 968
mp 4199 4231 4289
mp 4178 4193 4290
+ 1038 1
= 4292 3935
imp 4293 89
all 4294
imp 4295 89
= 4170 1038
imp 4297 89
all 4298
imp 4299 89
= 4184 4133
imp 4301 89
all 4302
imp 4303 89
+ 4133 1
= 4305 5
imp 4306 89
all 4307
imp 4308 89
imp 4309 4188
imp 4304 4310
+ 4150 974
+ 4312 1
= 4313 17
imp 4314 89
all 4315
imp 4316 89
= 4313 5
imp 4318 89
all 4319
imp 4320 89
imp 108 4321
imp 4317 4322
all 4323
spec 125 4191 968
spec 4324 628 4325
spec 4311 629 4326
* 620 168
+ 4328 1
= 4329 1038
imp 4330 89
all 4331
imp 4332 89
= 4170 4328
imp 4334 89
all 4335
imp 4336 89
* 846 356
= 4184 4338
imp 4339 89
all 4340
imp 4341 89
+ 4338 1
= 4343 5
imp 4344 89
all 4345
imp 4346 89
imp 4347 4188
imp 4342 4348
* 618 6
spec 4324 4350 4325
spec 4349 628 4351
= 4191 4350
= 4169 1
imp 4354 4188
spec 110 4191 968
spec 4355 4350 4356
= 1 4328
mulS 618 5
law 4359
refl 4350
law 4361
subst 4358 4350 4191 4360 4362
mp 4353 4357 4363
mp 4337 4352 4364
= 2607 620
imp 4366 89
all 4367
imp 4368 89
= 2805 846
imp 4370 89
all 4371
imp 4372 89
= 4343 2608
imp 4374 89
all 4375
imp 4376 89
imp 1604 4377
imp 4373 4378
= 1924 974
imp 4380 89
all 4381
imp 4382 89
* 974 17
+ 4384 1
= 4385 2806
imp 4386 89
all 4387
imp 4388 89
imp 108 4389
imp 4383 4390
all 4391
= 1937 112
imp 4393 89
all 4394
imp 4395 89
* 1199 17
+ 4397 1
= 4398 148
imp 4399 89
all 4400
imp 4401 89
imp 108 4402
imp 4396 4403
all 4404
all 4405
spec 157 618 968
spec 4406 618 4407
spec 4392 6 4408
spec 4379 1 4409
spec 92 618 968
mp 4369 4410 4411
mp 186 4412 968
mp 4333 4365 4413
mp 4300 4327 4414
= 629 629
spec 4294 17 968
mp 4416 4417 4052
intro 4418
mp 4296 4415 4419
mp 4174 4291 4420
mp 4128 4168 4421
= 629 626
= 3935 1
imp 4424 4143
spec 110 629 968
spec 4425 626 4426
= 1 3915
refl 626
law 4429
subst 4428 626 252 968 4430
subst 4424 252 626 4431 968
mp 4423 4427 4432
mp 4124 4422 4433
mp 4118 4119 4434
intro 4435
imp 204 89
spec 616 1 968
spec 615 5 4438
mp 4437 4439 968
mp 186 4436 4440
intro 4441
dne 4442
intro 4443
intro 4444
intro 4445
gen 4446
gen 4447
gen 4448
gen 4449
gen 4450
gen 4451
mp 639 4112 4452
intro 4453
imp 3922 89
spec 210 1 968
spec 209 5 4456
imp 345 337
spec 206 5 968
spec 4458 1 4459
mp 200 4460 968
mp 204 4457 4461
imp 1851 121
spec 110 5 968
spec 4463 1 4464
subst 3922 1 5 968 4045
mp 104 4465 4466
mp 108 968 4467
intro 4468
mp 4455 4462 4469
intro 4470
gen 4471
gen 4472
mp 617 4454 4473
intro 4474
+ 5 243
= 4476 127
spec 3289 243 968
* 5 485
+ 17 4479
= 4480 1
= 25 42
spec 15 5 968
spec 4482 243 4483
subst 4481 244 127 3871 4484
mp 4477 4478 4485
intro 4486
mp 3291 968 4487
intro 4488
gen 4489
mp 247 3863 4490
intro 4491
dne 4492
intro 4493
gen 4494
gen 4495
gen 4496
gen 4497
mp 614 4475 4498
intro 4499
= 7 127
imp 4501 89
all 4502
imp 4503 89
* 6 252
s 4505
* 4506 1
* 3127 17
s 4508
= 4507 4509
imp 4510 89
all 4511
imp 4512 89
imp 4504 4513
all 4514
imp 4515 89
all 4516
imp 204 425
imp 302 4518
all 4519
* 6 569
s 4521
* 4522 1
* 1619 17
s 4524
= 4523 4525
imp 4526 89
all 4527
imp 4528 89
imp 480 4529
all 4530
imp 4531 89
all 4532
imp 4533 89
imp 4520 4534
imp 417 4535
spec 499 17 968
spec 4536 5 4537
mp 550 4538 968
mp 557 4539 968
+ 3132 112
= 5 4541
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
imp 3726 4546
imp 4547 89
imp 756 2742
imp 740 4549
all 4550
all 4551
imp 4552 89
imp 4548 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
s 3865
* 484 252
+ 4560 17
* 4559 4561
+ 252 4562
= 4563 519
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
imp 517 4568
imp 4569 89
* 3162 112
s 4571
* 3161 576
+ 4573 127
* 4572 4574
+ 576 4575
= 4576 578
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
imp 575 4581
imp 4582 89
imp 585 4583
imp 568 4584
all 4585
all 4586
imp 4587 89
imp 4570 4588
imp 4589 89
s 375
* 237 127
+ 4592 5
* 4591 4593
+ 127 4594
spec 4556 4595 968
= 25 484
imp 4597 89
all 4598
imp 4599 89
imp 121 1860
spec 175 5 968
spec 4601 237 4602
= 128 484
imp 4604 89
all 4605
imp 4606 89
= 25 127
imp 4608 89
all 4609
imp 4610 89
= 113 252
imp 4612 89
all 4613
imp 4614 89
imp 2508 121
imp 4615 4616
= 128 17
imp 4618 89
all 4619
imp 4620 89
imp 108 692
imp 4621 4622
all 4623
spec 125 5 968
spec 4624 112 4625
spec 4617 237 4626
mp 4611 4627 968
+ 1493 1
= 4629 484
imp 4630 89
all 4631
imp 4632 89
= 128 1493
imp 4634 89
all 4635
imp 4636 89
* 51 252
= 2504 4638
imp 4639 89
all 4640
imp 4641 89
+ 4638 1
= 4643 5
imp 4644 89
all 4645
imp 4646 89
imp 4647 2508
imp 4642 4648
= 2516 17
imp 4650 89
all 4651
imp 4652 89
imp 108 2520
imp 4653 4654
all 4655
spec 125 112 968
spec 4656 1470 4657
spec 4649 237 4658
= 112 1470
imp 3519 2508
spec 110 112 968
spec 4661 1470 4662
= 1 1493
spec 56 112 968
refl 1470
law 4666
subst 4664 1470 112 4665 4667
mp 4660 4663 4668
mp 4637 4659 4669
= 128 127
imp 4671 89
all 4672
imp 4673 89
= 289 356
imp 4675 89
all 4676
imp 4677 89
= 289 618
imp 4679 89
all 4680
imp 4681 89
= 4643 625
imp 4683 89
all 4684
imp 4685 89
imp 2508 4686
imp 4682 4687
= 289 620
imp 4689 89
all 4690
imp 4691 89
+ 1508 1
= 4693 1038
imp 4694 89
all 4695
imp 4696 89
imp 108 4697
imp 4692 4698
all 4699
= 4693 148
imp 4701 89
all 4702
imp 4703 89
imp 108 4704
imp 550 4705
all 4706
all 4707
spec 157 51 968
spec 4708 168 4709
spec 4700 112 4710
spec 4688 112 4711
spec 293 17 968
mp 4678 4712 4713
spec 92 112 968
mp 4674 4714 4715
mp 4633 4670 4716
mp 4607 4628 4717
mp 4600 4603 4718
mp 517 968 4719
* 1 4593
+ 4721 127
* 4722 238
+ 4723 5
= 4595 4724
spec 4565 4722 968
s 527
* 4727 4561
+ 252 4728
* 1 4561
+ 4730 252
* 4731 485
+ 4732 17
= 4729 4733
s 3727
* 3126 569
+ 4736 5
* 4735 4737
+ 569 4738
* 1 4737
+ 4740 569
* 4741 3127
+ 4742 5
= 4739 4743
all 4744
s 3750
* 3161 17
+ 4747 5
* 4746 4748
+ 17 4749
* 1 4748
+ 4751 17
* 4752 3162
+ 4753 5
= 4750 4754
all 4755
all 4756
spec 512 237 968
spec 4757 127 4758
spec 4745 5 4759
spec 4734 1 4760
mp 4725 4726 4761
intro 4762
mp 4567 4720 4763
intro 4764
mp 4570 968 4765
= 3805 4575
imp 4767 89
all 4768
imp 4769 89
* 2203 1
= 4771 5
imp 4772 89
all 4773
imp 4774 89
+ 747 5
= 4776 2240
imp 4777 89
all 4778
imp 4779 89
imp 4780 89
imp 2239 4781
imp 4782 89
imp 4775 4783
imp 2247 4784
+ 4736 112
* 4509 4786
= 169 2249
imp 4788 89
all 4789
imp 4790 89
+ 2254 17
= 780 4792
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
imp 4791 4797
imp 4798 89
* 2249 1
= 4800 5
imp 4801 89
all 4802
imp 4803 89
+ 780 5
= 4805 4792
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
imp 4791 4810
imp 4811 89
imp 4804 4812
imp 4799 4813
all 4814
= 169 2882
imp 4816 89
all 4817
imp 4818 89
+ 2887 17
= 1324 4820
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
imp 4819 4825
imp 4826 89
* 2882 1
= 4828 5
imp 4829 89
all 4830
imp 4831 89
+ 1324 5
= 4833 4820
imp 4834 89
all 4835
imp 4836 89
imp 4837 89
imp 4819 4838
imp 4839 89
imp 4832 4840
imp 4827 4841
all 4842
all 4843
= 1376 519
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
imp 517 4849
imp 4850 89
+ 1376 5
= 4852 519
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
imp 517 4857
imp 4858 89
imp 531 4859
imp 4851 4860
all 4861
all 4862
all 4863
spec 545 569 968
spec 4864 252 4865
spec 4844 5 4866
spec 4815 1 4867
spec 4785 4787 4868
mp 585 4869 968
= 3805 4572
imp 4871 89
all 4872
imp 4873 89
* 846 576
s 4875
* 4876 127
s 4877
= 4771 4878
imp 4879 89
all 4880
imp 4881 89
* 4878 5
= 4771 4883
imp 4884 89
all 4885
imp 4886 89
imp 4882 4887
= 4800 17
imp 4889 89
all 4890
imp 4891 89
= 4800 69
imp 4893 89
all 4894
imp 4895 89
imp 4892 4896
all 4897
spec 322 4506 968
spec 4898 4509 4899
spec 4888 4786 4900
= 7 569
imp 4902 89
all 4903
imp 4904 89
* 6 576
s 4906
* 4907 1
= 4908 4878
imp 4909 89
all 4910
imp 4911 89
imp 4905 4912
spec 4913 5 968
mp 568 4914 968
mp 4874 4901 4915
mp 4770 4870 4916
intro 4917
intro 4918
gen 4919
gen 4920
mp 4587 4766 4921
intro 4922
mp 4590 4596 4923
intro 4924
mp 4558 968 4925
intro 4926
gen 4927
mp 4517 4540 4928
intro 4929
dne 4930
intro 4931
intro 4932
intro 4933
gen 4934
gen 4935
gen 4936
gen 4937
mp 609 4500 4938
intro 4939
mp 517 968 968
intro 4941
intro 4942
mp 525 968 4943
intro 4944
dne 4945
mp 517 968 4946
mp 523 968 968
intro 4948
intro 4949
mp 525 968 4950
intro 4951
dne 4952
+ 569 17
= 4954 4541
imp 4955 89
all 4956
imp 4957 89
= 3727 17
imp 4959 89
all 4960
+ 576 112
+ 3167 127
= 4962 4963
imp 4964 89
all 4965
imp 4966 89
* 8 3127
+ 4968 112
= 4954 4969
spec 4965 8 968
* 18 3162
+ 4972 127
= 2796 4973
* 5 3127
+ 4975 112
= 1 576
refl 569
law 4978
subst 4977 569 4976 968 4979
* 17 3162
+ 4981 127
+ 4982 1
= 4983 4973
= 1 112
* 3162 5
= 1 4986
refl 3727
law 4988
subst 4987 3727 17 968 4989
refl 17
law 4991
subst 4985 17 3727 4990 4992
+ 4982 4986
= 4994 1
* 127 252
* 1 4996
* 1 252
* 5 4996
+ 253 112
+ 4999 5000
+ 5 5001
+ 4998 5002
+ 4997 5003
+ 1 5004
= 1 4973
= 4973 1
+ 4999 253
+ 5 5008
+ 4998 5009
+ 4997 5010
+ 1 5011
+ 5012 112
* 252 569
* 5 5014
* 17 5014
* 17 569
+ 5016 5017
+ 17 5018
+ 921 5019
+ 5015 5020
+ 5 5021
+ 5022 127
= 5023 1
+ 5011 112
+ 1 5025
+ 5021 127
+ 5 5027
= 5028 8
= 5027 1
+ 5010 112
+ 4997 5031
+ 5020 127
+ 5015 5033
+ 5015 1
= 5034 5035
= 5033 1
+ 5009 112
+ 4998 5038
+ 5019 127
+ 921 5040
+ 921 1
= 5041 5042
= 5040 1
+ 5008 112
+ 5 5045
+ 5018 127
+ 17 5047
= 5048 25
+ 5018 1
+ 5017 1
+ 5016 5051
= 5050 5052
* 569 576
* 112 5054
+ 5055 5
+ 5056 1
+ 5055 8
= 5057 5058
all 5059
spec 23 4999 968
spec 5060 253 5061
spec 5053 112 5062
refl 5046
law 5064
subst 5049 5045 5001 5063 5065
+ 5019 1
+ 17 5050
= 5067 5068
+ 112 8
= 159 5070
all 5071
spec 23 5 968
spec 5072 5008 5073
spec 5069 112 5074
subst 5044 5046 5002 5066 5075
refl 5039
law 5077
subst 5043 5038 5002 5076 5078
+ 5020 1
+ 921 5067
= 5080 5081
* 17 576
+ 5083 5
+ 5084 1
+ 5083 8
= 5085 5086
all 5087
spec 23 4998 968
spec 5088 5009 5089
spec 5082 112 5090
subst 5037 5039 5003 5079 5091
refl 5032
law 5093
subst 5036 5031 5003 5092 5094
+ 5021 1
+ 5015 5080
= 5096 5097
* 17 5054
+ 5099 5
+ 5100 1
+ 5099 8
= 5101 5102
all 5103
spec 23 4997 968
spec 5104 5010 5105
spec 5098 112 5106
subst 5030 5032 5004 5095 5107
refl 5026
law 5109
subst 5029 5025 5004 5108 5110
+ 5022 1
+ 5 5096
= 5112 5113
spec 23 1 968
spec 22 5011 5115
spec 5114 112 5116
subst 5024 5026 5005 5111 5117
= 4973 3902
= 4972 1
+ 4996 252
+ 51 5121
* 13 5122
+ 5 17
+ 5014 569
+ 51 5125
* 5124 5126
= 5127 1
+ 4997 4998
+ 1 5129
+ 5130 5009
+ 5015 921
+ 5 5132
+ 5133 5019
= 5134 1
+ 5129 5009
+ 1 5136
+ 5132 5019
+ 5 5138
= 5139 8
+ 5132 1
+ 5015 5042
= 5141 5142
spec 5104 4998 5105
spec 5143 5009 5144
refl 5137
law 5146
subst 5140 5136 5011 5145 5147
+ 5133 1
+ 5 5141
= 5149 5150
spec 22 5129 5115
spec 5151 5009 5152
subst 5135 5137 5012 5148 5153
* 1 5122
* 5 5122
+ 5155 5156
* 5 5126
* 17 5126
+ 5158 5159
= 5160 1
+ 5130 5156
+ 5133 5159
= 5163 5149
= 5159 1
* 5 51
* 5 5121
+ 5166 5167
* 17 51
* 17 5125
+ 5169 5170
= 5171 1
+ 5 5167
+ 17 5170
= 5174 25
+ 5014 1
* 17 5176
+ 5016 70
= 5177 5178
* 112 8
+ 148 311
= 5180 5181
all 5182
spec 74 5 968
spec 5183 4996 5184
spec 5179 252 5185
refl 5173
law 5187
subst 5175 5167 5008 5186 5188
+ 1 5170
= 5171 5190
spec 53 5 968
refl 5168
law 5193
subst 5191 5166 5 5192 5194
subst 5172 5173 5009 5189 5195
* 17 289
+ 5169 70
= 5197 5198
spec 5183 51 5184
spec 5199 5121 5200
subst 5165 5168 5009 5196 5201
refl 5162
law 5203
subst 5164 5156 5009 5202 5204
+ 1 5159
= 5160 5206
= 5158 1
* 1 5121
+ 52 5209
* 5 5125
+ 5166 5211
= 5212 1
+ 1 5209
+ 5 5211
= 5215 8
* 5 5176
+ 5015 59
= 5217 5218
spec 74 1 968
spec 73 4996 5220
spec 5219 252 5221
refl 5214
law 5223
subst 5216 5209 5129 5222 5224
+ 1 5211
= 5212 5226
spec 53 1 968
refl 5210
law 5229
subst 5227 52 1 5228 5230
subst 5213 5214 5130 5225 5231
* 5 289
+ 5166 59
= 5233 5234
spec 73 51 5220
spec 5235 5121 5236
subst 5208 5210 5130 5232 5237
refl 5157
law 5239
subst 5207 5155 5130 5238 5240
subst 5161 5162 5131 5205 5241
* 5124 1
+ 59 70
= 5243 5244
spec 80 1 968
spec 79 5 5246
spec 5245 5122 5247
subst 5128 5157 5131 5242 5248
subst 5128 5131 5012 5154 5249
* 13 3127
* 5124 3162
= 5252 5243
= 3162 1
+ 5121 51
+ 5125 51
= 5256 1
+ 51 252
+ 4996 5258
+ 5014 289
+ 51 5176
= 5260 5261
+ 5054 8
+ 5054 1
+ 5 5264
= 5263 5265
all 5266
spec 34 4996 968
spec 5267 51 5268
spec 5262 252 5269
+ 252 51
+ 4996 5271
+ 569 51
+ 5014 5273
= 5274 5176
+ 1 569
= 2516 5276
spec 15 252 968
spec 5277 51 5278
refl 5272
law 5280
subst 5275 5271 5258 5279 5281
+ 5125 1
+ 5014 2516
= 5283 5284
+ 5054 5
+ 5286 1
= 5287 5263
all 5288
spec 23 4996 968
spec 5289 252 5290
spec 5285 51 5291
subst 5257 5272 5259 5282 5292
subst 5257 5259 5122 5270 5293
s 5121
= 1 5256
+ 5121 0
s 5297
+ 5125 0
s 5299
= 5300 193
add0 5121
law 5302
refl 5298
law 5304
subst 5301 5297 5121 5303 5305
addS 5121 0
law 5307
subst 5257 5298 5295 5306 5308
refl 5255
law 5310
subst 5296 5255 5295 5309 5311
= 3162 193
= 3161 1
+ 51 127
* 5315 252
* 5258 569
= 5317 1
+ 252 4996
spec 5277 4996 5278
+ 4638 4996
* 51 569
+ 5322 5014
+ 1 5014
= 5323 5324
spec 56 252 968
refl 5321
law 5327
subst 5325 4638 252 5326 5328
* 5258 1
* 252 1
+ 55 5331
= 5330 5332
+ 51 5
* 5334 1
+ 55 59
= 5335 5336
all 5337
spec 80 51 968
spec 5338 127 5339
spec 5333 252 5340
subst 5318 5321 5319 5329 5341
subst 5318 5319 5121 5320 5342
* 1 569
= 3161 5344
= 620 1
+ 127 51
= 2504 3906
spec 15 127 968
spec 5348 51 5349
= 1 5271
= 5271 1
+ 127 0
s 5353
+ 252 0
s 5355
= 5356 193
add0 127
law 5358
refl 5354
law 5360
subst 5357 5353 127 5359 5361
addS 127 0
law 5363
subst 5352 5354 618 5362 5364
refl 5347
law 5366
subst 5351 5347 618 5365 5367
subst 5346 5347 5315 5350 5368
refl 3126
law 5370
subst 5345 618 5315 5369 5371
subst 5314 5316 5121 5343 5372
refl 3127
law 5374
subst 5313 3126 5121 5373 5375
subst 5254 5295 5255 5312 5376
subst 5254 5255 5122 5294 5377
refl 5251
law 5379
subst 5253 3127 5122 5378 5380
= 4972 3167
spec 4482 1 4483
refl 4968
law 5384
subst 5382 8 13 5383 5385
subst 5120 5251 5123 5381 5386
subst 5120 5123 5012 5250 5387
refl 4969
law 5389
subst 5119 4968 5012 5388 5390
subst 5007 5013 5005 5118 5391
subst 5006 4969 5005 5392 5390
+ 5002 5130
+ 5017 127
+ 5016 5395
+ 17 5396
+ 5397 5133
= 5398 1
+ 4998 5001
+ 4997 5400
+ 1 5401
+ 5 5402
+ 921 5396
+ 5015 5404
+ 5 5405
+ 17 5406
= 5407 1
+ 5 5401
+ 1 5409
+ 17 5405
+ 5 5411
= 5412 8
= 5411 1
+ 5 5400
+ 4997 5415
+ 17 5404
+ 5015 5417
= 5418 5035
+ 17 5042
+ 921 25
= 5420 5421
+ 5 113
= 5070 5423
all 5424
spec 34 5 968
spec 5425 4998 5426
spec 5422 5001 5427
refl 5416
law 5429
subst 5419 5415 5003 5428 5430
+ 17 5035
+ 5015 25
= 5432 5433
spec 5425 4997 5426
spec 5434 5400 5435
subst 5414 5416 5004 5431 5436
refl 5410
law 5438
subst 5413 5409 5004 5437 5439
spec 5425 1 5426
spec 32 5401 5441
subst 5408 5410 5005 5440 5442
+ 5001 5130
+ 5 5444
+ 5396 5133
+ 17 5446
= 5447 25
= 5446 1
+ 4998 5000
+ 4997 5450
+ 1 5451
+ 4999 5452
+ 921 5395
+ 5015 5454
+ 5 5455
+ 5016 5456
= 5457 1
+ 4999 5451
+ 1 5459
+ 5016 5455
+ 5 5461
= 5462 8
= 5461 1
+ 4999 5450
+ 4997 5465
+ 5016 5454
+ 5015 5467
= 5468 5035
+ 5016 5042
+ 5016 1
+ 921 5471
= 5470 5472
+ 5055 1
+ 5 5474
= 5058 5475
all 5476
spec 34 4999 968
spec 5477 4998 5478
spec 5473 5000 5479
refl 5466
law 5481
subst 5469 5465 5400 5480 5482
+ 5016 5035
+ 5015 5471
= 5484 5485
spec 5477 4997 5478
spec 5486 5450 5487
subst 5464 5466 5401 5483 5488
refl 5460
law 5490
subst 5463 5459 5401 5489 5491
+ 5016 8
+ 5 5471
= 5493 5494
spec 5477 1 5478
spec 5495 5451 5496
subst 5458 5460 5402 5492 5497
+ 5000 5130
+ 4999 5499
+ 5395 5133
+ 5016 5501
= 5502 5471
= 5501 1
+ 4998 112
+ 4997 5505
+ 1 5506
+ 253 5507
+ 921 127
+ 5015 5509
+ 5 5510
+ 5017 5511
= 5512 1
+ 253 5506
+ 1 5514
+ 5017 5510
+ 5 5516
= 5517 8
= 5516 1
+ 253 5505
+ 4997 5520
+ 5017 5509
+ 5015 5522
= 5523 5035
+ 5017 5042
+ 921 5051
= 5525 5526
+ 1126 8
+ 1126 1
+ 5 5529
= 5528 5530
all 5531
spec 34 253 968
spec 5532 4998 5533
spec 5527 112 5534
refl 5521
law 5536
subst 5524 5520 5450 5535 5537
+ 5017 5035
+ 5015 5051
= 5539 5540
spec 5532 4997 5533
spec 5541 5505 5542
subst 5519 5521 5451 5538 5543
refl 5515
law 5545
subst 5518 5514 5451 5544 5546
+ 5017 8
+ 5 5051
= 5548 5549
spec 5532 1 5533
spec 5550 5506 5551
subst 5513 5515 5452 5547 5552
+ 112 5130
+ 253 5554
+ 127 5133
+ 5017 5556
= 5557 5051
= 5556 1
+ 112 5129
+ 1 5560
+ 127 5132
+ 5 5562
= 5563 8
= 5562 1
+ 112 4998
+ 4997 5566
+ 127 921
+ 5015 5568
= 5569 5035
= 128 3902
spec 15 112 968
spec 5571 4998 5572
refl 5567
law 5574
subst 5570 5566 5505 5573 5575
+ 127 5035
+ 5015 128
= 5577 5578
+ 252 8
+ 5 2504
= 5580 5581
all 5582
spec 34 112 968
spec 5583 4997 5584
spec 5579 4998 5585
subst 5565 5567 5506 5576 5586
refl 5561
law 5588
subst 5564 5560 5506 5587 5589
+ 127 8
+ 5 128
= 5591 5592
spec 5583 1 5584
spec 5593 5129 5594
subst 5559 5561 5507 5590 5595
refl 5555
law 5597
subst 5558 5554 5507 5596 5598
+ 5395 1
+ 5017 128
= 5600 5601
+ 1126 5
+ 5603 1
= 5604 5528
all 5605
spec 23 253 968
spec 5606 112 5607
spec 5602 5130 5608
subst 5504 5555 5508 5599 5609
subst 5504 5508 5452 5553 5610
refl 5500
law 5612
subst 5503 5499 5452 5611 5613
+ 5396 1
+ 5016 5600
= 5615 5616
spec 5060 5000 5061
spec 5617 5130 5618
subst 5449 5500 5453 5614 5619
subst 5449 5453 5402 5498 5620
refl 5445
law 5622
subst 5448 5444 5402 5621 5623
+ 5397 1
+ 17 5615
= 5625 5626
spec 5072 5001 5073
spec 5627 5130 5628
subst 5399 5445 5403 5624 5629
subst 5399 5403 5005 5443 5630
+ 5002 3727
+ 5397 4986
= 5633 5625
= 4986 1
* 5122 1
* 5126 5
= 5637 1
* 5121 1
+ 55 5639
* 5125 5
+ 218 5641
= 5642 1
+ 1 5639
+ 5 5641
= 5645 8
= 5641 1
* 4996 1
+ 5648 5331
* 5014 5
* 569 5
+ 5650 5651
= 5652 1
+ 4997 5331
+ 5015 5651
= 5655 5035
* 569 1
= 5657 5344
spec 66 252 968
spec 5658 1 5659
refl 5654
law 5661
subst 5656 5331 4998 5660 5662
+ 1 5651
= 5652 5664
= 5650 1
* 127 4998
* 252 921
= 5668 1
* 1 127
* 5670 252
* 253 1
* 5 5331
= 5672 5673
spec 86 1 968
spec 85 127 5675
spec 5674 252 5676
* 127 1
* 5678 252
* 252 5
* 5680 569
= 5681 5344
= 5331 4998
spec 66 127 968
spec 5683 1 5684
refl 5679
law 5686
subst 5682 5678 5670 5685 5687
= 1 5681
* 5680 1
* 252 59
= 5690 5691
* 5651 1
* 569 59
= 5693 5694
all 5695
spec 86 127 968
spec 5696 1 5697
spec 5692 252 5698
subst 5689 5679 5667 5699 5687
subst 5669 5679 5671 5688 5700
subst 5669 5671 4997 5677 5701
* 127 5331
* 252 5651
= 5704 5331
refl 5703
law 5706
subst 5705 5331 4998 5660 5707
* 5014 1
* 252 5657
= 5709 5710
spec 5696 252 5697
spec 5711 1 5712
subst 5666 5703 5667 5708 5713
subst 5666 5667 4997 5702 5714
refl 5649
law 5716
subst 5665 5648 4997 5715 5717
subst 5653 5654 5129 5663 5718
* 5125 1
+ 5709 5657
= 5720 5721
* 5286 1
* 5054 1
+ 5724 59
= 5723 5725
all 5726
spec 80 4996 968
spec 5727 252 5728
spec 5722 1 5729
subst 5647 5649 5129 5719 5730
refl 5644
law 5732
subst 5646 5639 5129 5731 5733
+ 1 5641
= 5642 5735
spec 56 1 968
refl 5640
law 5738
subst 5736 55 1 5737 5739
subst 5643 5644 5130 5734 5740
* 5126 1
+ 55 5720
= 5742 5743
spec 5338 5121 5339
spec 5744 1 5745
subst 5638 5640 5130 5741 5746
= 4986 64
subst 5748 3127 5122 5378 4989
subst 5635 5636 5130 5747 5749
refl 5632
law 5751
subst 5634 3727 5130 5750 5752
+ 1 4986
= 4994 5754
= 4982 1
= 4982 3902
= 4981 1
= 4981 70
refl 4975
law 5760
subst 5759 3127 5122 5378 5761
subst 5758 5156 5009 5202 5762
refl 4976
law 5764
subst 5757 4975 5009 5763 5765
subst 5756 5038 5002 5076 5766
+ 4976 3727
refl 5768
law 5769
subst 5755 4976 5002 5767 5770
subst 4995 5632 5394 5753 5771
subst 4995 5394 5005 5631 5772
subst 4995 5005 4969 5393 5773
subst 4984 3727 17 4993 5774
subst 4974 4976 569 4980 5775
mp 4970 4971 5776
intro 5777
mp 4967 968 5778
intro 5779
gen 5780
mp 4961 968 5781
intro 5782
dne 5783
mp 4958 968 5784
intro 5785
gen 5786
mp 522 4953 5787
intro 5788
dne 5789
mp 536 4947 5790
intro 5791
intro 5792
intro 5793
gen 5794
gen 5795
gen 5796
gen 5797
gen 5798
mp 546 4940 5799
intro 5800
* 127 112
+ 5802 17
* 723 5803
+ 112 5804
= 5805 1
* 5 112
* 1 5807
* 17 112
* 1 5809
* 112 112
* 17 5811
* 1 5812
+ 17 5809
+ 5 5814
+ 5813 5815
+ 5810 5816
+ 5808 5817
+ 64 5818
* 5 5803
+ 5820 112
* 5821 618
+ 5822 17
= 1 5823
= 5823 1
+ 5813 5814
+ 5810 5826
+ 5808 5827
+ 64 5828
+ 5829 5
* 5 17
* 5 1297
* 112 127
* 5 5833
* 127 127
* 112 5835
* 5 5836
+ 112 5833
+ 5837 5838
+ 5834 5839
+ 5832 5840
+ 5831 5841
+ 5842 17
= 5843 1
+ 5828 5
+ 64 5845
+ 5841 17
+ 5831 5847
+ 5831 1
= 5848 5849
= 5847 1
+ 5827 5
+ 5808 5852
+ 5840 17
+ 5832 5854
+ 5832 1
= 5855 5856
= 5854 1
+ 5826 5
+ 5810 5859
+ 5839 17
+ 5834 5861
+ 5834 1
= 5862 5863
= 5861 1
+ 5814 5
+ 5813 5866
+ 5838 17
+ 5837 5868
+ 5837 1
= 5869 5870
= 5868 1
+ 5 5809
+ 17 5873
+ 112 25
+ 17 113
= 5875 5876
all 5593
spec 34 17 968
spec 5878 5 5879
spec 5877 5809 5880
+ 5809 5
+ 17 5882
+ 5833 17
+ 112 5884
= 5885 113
+ 5833 1
+ 1 5833
= 5887 5888
spec 15 5809 968
spec 5889 5 5890
refl 5883
law 5892
subst 5886 5882 5873 5891 5893
+ 5838 1
+ 112 5887
= 5895 5896
+ 2594 1
= 5898 5591
all 5899
spec 23 17 968
spec 5900 5809 5901
spec 5897 5 5902
subst 5872 5883 5874 5894 5903
subst 5872 5874 5815 5881 5904
refl 5867
law 5906
subst 5871 5866 5815 5905 5907
+ 5839 1
+ 5837 5895
= 5909 5910
* 252 252
* 127 5912
* 17 5913
+ 5914 5
+ 5915 1
+ 5914 8
= 5916 5917
all 5918
spec 23 5813 968
spec 5919 5814 5920
spec 5911 5 5921
subst 5865 5867 5816 5908 5922
refl 5860
law 5924
subst 5864 5859 5816 5923 5925
+ 5840 1
+ 5834 5909
= 5927 5928
* 17 4996
+ 5930 5
+ 5931 1
+ 5930 8
= 5932 5933
all 5934
spec 23 5810 968
spec 5935 5826 5936
spec 5929 5 5937
subst 5858 5860 5817 5926 5938
refl 5853
law 5940
subst 5857 5852 5817 5939 5941
+ 5841 1
+ 5832 5927
= 5943 5944
* 17 854
+ 5946 5
+ 5947 1
+ 5946 8
= 5948 5949
all 5950
spec 23 5808 968
spec 5951 5827 5952
spec 5945 5 5953
subst 5851 5853 5818 5942 5954
refl 5846
law 5956
subst 5850 5845 5818 5955 5957
+ 5842 1
+ 5831 5943
= 5959 5960
+ 5882 1
+ 5809 8
= 5962 5963
all 5964
spec 23 64 968
spec 5965 5828 5966
spec 5961 5 5967
subst 5844 5846 5819 5958 5968
= 5823 42
= 5822 1
+ 5810 17
+ 64 5972
+ 51 112
* 5973 5974
+ 5834 112
+ 5831 5976
* 5977 5315
= 5978 1
+ 64 5808
+ 5980 5827
+ 5831 5832
+ 5982 1
+ 5831 5856
= 5983 5984
spec 5965 5808 5966
spec 5985 5827 5986
* 64 5974
* 5972 5974
+ 5988 5989
* 5831 5315
* 5976 5315
+ 5991 5992
= 5993 1
+ 5980 5989
+ 5982 5992
= 5996 5983
= 5992 1
+ 5810 5813
+ 5999 5814
+ 5834 5837
+ 6001 1
+ 5834 5870
= 6002 6003
spec 5935 5813 5936
spec 6004 5814 6005
* 5810 5974
* 17 5974
+ 6007 6008
* 5834 5315
* 112 5315
+ 6010 6011
= 6012 1
+ 5999 6008
+ 6001 6011
= 6015 6002
= 6011 1
+ 5169 5809
* 112 51
+ 6019 5833
= 6020 5888
spec 53 17 968
refl 6018
law 6023
subst 6021 5169 17 6022 6024
* 112 289
+ 6019 311
= 6026 6027
* 127 8
* 127 5
+ 6030 5678
= 6029 6031
all 6032
spec 74 17 968
spec 6033 51 6034
spec 6028 112 6035
subst 6017 6018 5814 6025 6036
refl 6014
law 6038
subst 6016 6008 5814 6037 6039
+ 1 6011
= 6012 6041
= 6010 1
* 5810 51
* 5810 112
+ 6044 6045
* 5834 51
* 5834 127
+ 6047 6048
= 6049 1
+ 5810 6045
+ 5834 6048
= 6052 5863
= 6048 1
* 5809 112
* 1 6055
* 5833 127
* 5 6057
= 6058 59
* 5833 1
* 112 5678
= 6060 6061
* 6030 1
* 127 59
= 6063 6064
all 6065
spec 86 17 968
spec 6066 112 6067
spec 6062 112 6068
refl 6056
law 6070
subst 6059 6055 5812 6069 6071
* 5834 1
* 5 6060
= 6073 6074
spec 85 5809 5675
spec 6075 112 6076
subst 6054 6056 5813 6072 6077
refl 6051
law 6079
subst 6053 6045 5813 6078 6080
+ 1 6048
= 6049 6082
spec 53 5810 968
refl 6046
law 6085
subst 6083 6044 5810 6084 6086
subst 6050 6051 5999 6081 6087
* 5834 289
+ 6047 6073
= 6089 6090
* 5930 8
* 5930 5
* 5930 1
+ 6093 6094
= 6092 6095
all 6096
spec 74 5810 968
spec 6097 51 6098
spec 6091 112 6099
subst 6043 6046 5999 6088 6100
refl 6009
law 6102
subst 6042 6007 5999 6101 6103
subst 6013 6014 6000 6040 6104
* 5976 1
+ 6073 311
= 6106 6107
* 5931 1
+ 6094 59
= 6109 6110
all 6111
spec 80 5810 968
spec 6112 17 6113
spec 6108 5974 6114
subst 5998 6009 6000 6105 6115
subst 5998 6000 5827 6006 6116
refl 5995
law 6118
subst 5997 5989 5827 6117 6119
+ 1 5992
= 5993 6121
= 5991 1
* 64 51
* 64 112
+ 6124 6125
* 5831 51
* 5831 127
+ 6127 6128
= 6129 1
+ 64 6125
+ 5831 6128
= 6132 5849
* 5831 1
* 5 70
= 6134 6135
spec 85 5 5675
spec 6136 112 6137
refl 6131
law 6139
subst 6133 6125 5808 6138 6140
+ 1 6128
= 6129 6142
spec 53 64 968
refl 6126
law 6145
subst 6143 6124 64 6144 6146
subst 6130 6131 5980 6141 6147
* 5831 289
+ 6127 6134
= 6149 6150
* 5809 8
* 5809 5
* 5809 1
+ 6153 6154
= 6152 6155
all 6156
spec 74 64 968
spec 6157 51 6158
spec 6151 112 6159
subst 6123 6126 5980 6148 6160
refl 5990
law 6162
subst 6122 5988 5980 6161 6163
subst 5994 5995 5981 6120 6164
* 5977 1
+ 6134 6106
= 6166 6167
* 5882 1
+ 6154 59
= 6169 6170
all 6171
spec 80 64 968
spec 6172 5972 6173
spec 6168 5974 6174
subst 5979 5990 5981 6165 6175
subst 5979 5981 5829 5987 6176
* 5973 356
* 5977 618
= 6179 6166
= 618 1
+ 112 51
spec 5571 51 5572
= 1 5347
= 5347 1
+ 112 0
s 6186
= 5354 193
add0 112
law 6189
refl 6187
law 6191
subst 6188 6186 112 6190 6192
addS 112 0
law 6194
subst 6185 6187 356 6193 6195
refl 6182
law 6197
subst 6184 6182 356 6196 6198
subst 6181 6182 5974 6183 6199
refl 6178
law 6201
subst 6180 356 5974 6200 6202
* 1 618
= 5822 6204
= 5821 1
+ 64 5810
+ 6207 17
+ 5831 5834
+ 6209 1
+ 5831 5863
= 6210 6211
spec 5965 5810 5966
spec 6212 17 6213
= 5821 2796
= 5820 1
* 1 5873
* 5 25
+ 5831 59
= 6218 6219
spec 73 5 5220
spec 6220 5809 6221
= 5820 59
= 5803 1
= 5803 42
= 5678 5670
spec 66 112 968
spec 6226 17 6227
refl 502
law 6229
subst 6225 406 5809 6228 6230
subst 6224 5882 5873 5891 6231
refl 505
law 6233
subst 6223 502 5873 6232 6234
subst 6216 6217 6207 6222 6235
refl 506
law 6237
subst 6215 505 6207 6236 6238
subst 6206 6208 5973 6214 6239
refl 507
law 6241
subst 6205 506 5973 6240 6242
subst 5971 6178 5975 6203 6243
subst 5971 5975 5829 6177 6244
refl 508
law 6246
subst 5970 507 5829 6245 6247
subst 5825 5830 5819 5969 6248
subst 5824 508 5819 6249 6247
+ 5813 5873
+ 5810 6251
+ 5808 6252
+ 64 6253
+ 17 6254
+ 17 5833
+ 5837 6256
+ 5834 6257
+ 5832 6258
+ 5831 6259
+ 112 6260
= 6261 1
+ 17 6253
+ 64 6263
+ 112 6259
+ 5831 6265
= 6266 5849
= 6265 1
+ 17 6252
+ 5808 6269
+ 112 6258
+ 5832 6271
= 6272 5856
= 6271 1
+ 17 6251
+ 5810 6275
+ 112 6257
+ 5834 6277
= 6278 5863
= 6277 1
+ 5813 5874
+ 112 6256
+ 5837 6282
= 6283 5870
refl 6281
law 6285
subst 6284 5874 5815 5881 6286
+ 112 5870
+ 5837 113
= 6288 6289
spec 5878 5813 5879
spec 6290 5873 6291
subst 6280 6281 5816 6287 6292
refl 6276
law 6294
subst 6279 6275 5816 6293 6295
+ 112 5863
+ 5834 113
= 6297 6298
spec 5878 5810 5879
spec 6299 6251 6300
subst 6274 6276 5817 6296 6301
refl 6270
law 6303
subst 6273 6269 5817 6302 6304
+ 112 5856
+ 5832 113
= 6306 6307
spec 5878 5808 5879
spec 6308 6252 6309
subst 6268 6270 5818 6305 6310
refl 6264
law 6312
subst 6267 6263 5818 6311 6313
+ 112 5849
+ 5831 113
= 6315 6316
spec 5878 64 5879
spec 6317 6253 6318
subst 6262 6264 5819 6314 6319
= 5805 113
= 5804 1
* 1 112
+ 1 6323
+ 51 6324
* 6325 5873
* 5 127
+ 5 6327
+ 51 6328
* 6329 6256
= 6330 1
+ 5808 5999
+ 64 6332
+ 5873 6333
+ 5832 6001
+ 5831 6335
+ 6256 6336
= 6337 1
+ 5813 5809
+ 5810 6339
+ 5808 6340
+ 64 6341
+ 5 6342
+ 5837 5833
+ 5834 6344
+ 5832 6345
+ 5831 6346
+ 17 6347
= 6348 1
+ 5 6341
+ 64 6350
+ 17 6346
+ 5831 6352
= 6353 5849
= 6352 1
+ 5 6340
+ 5808 6356
+ 17 6345
+ 5832 6358
= 6359 5856
= 6358 1
+ 5 6339
+ 5810 6362
+ 17 6344
+ 5834 6364
= 6365 5863
+ 17 5870
+ 5837 25
= 6367 6368
spec 5425 5813 5426
spec 6369 5809 6370
refl 6363
law 6372
subst 6366 6362 6251 6371 6373
+ 17 5863
+ 5834 25
= 6375 6376
spec 5425 5810 5426
spec 6377 6339 6378
subst 6361 6363 6252 6374 6379
refl 6357
law 6381
subst 6360 6356 6252 6380 6382
+ 17 5856
+ 5832 25
= 6384 6385
spec 5425 5808 5426
spec 6386 6340 6387
subst 6355 6357 6253 6383 6388
refl 6351
law 6390
subst 6354 6350 6253 6389 6391
+ 17 5849
+ 5831 25
= 6393 6394
spec 5425 64 5426
spec 6395 6341 6396
subst 6349 6351 6254 6392 6397
+ 5809 6333
+ 5 6399
+ 5833 6336
+ 17 6401
= 6402 25
= 6401 1
+ 5809 6332
+ 64 6405
+ 5833 6335
+ 5831 6407
= 6408 5849
= 6407 1
+ 5809 5999
+ 5808 6411
+ 5833 6001
+ 5832 6413
= 6414 5856
= 6413 1
+ 5809 5813
+ 5810 6417
+ 5833 5837
+ 5834 6419
= 6420 5863
spec 5889 5813 5890
refl 6418
law 6423
subst 6421 6417 6339 6422 6424
+ 5833 5863
+ 5834 5887
= 6426 6427
+ 4996 8
+ 4996 1
+ 5 6430
= 6429 6431
all 6432
spec 34 5809 968
spec 6433 5810 6434
spec 6428 5813 6435
subst 6416 6418 6340 6425 6436
refl 6412
law 6438
subst 6415 6411 6340 6437 6439
+ 5833 5856
+ 5832 5887
= 6441 6442
spec 6433 5808 6434
spec 6443 5999 6444
subst 6410 6412 6341 6440 6445
refl 6406
law 6447
subst 6409 6405 6341 6446 6448
+ 5833 5849
+ 5831 5887
= 6450 6451
spec 6433 64 6434
spec 6452 6332 6453
subst 6404 6406 6342 6449 6454
refl 6400
law 6456
subst 6403 6399 6342 6455 6457
+ 6256 1
+ 17 5887
= 6459 6460
spec 5072 5809 5073
spec 6461 6333 6462
subst 6338 6400 6343 6458 6463
subst 6338 6343 6254 6398 6464
* 51 5873
* 6324 5873
+ 6466 6467
* 51 6256
* 6328 6256
+ 6469 6470
= 6471 1
+ 5873 6467
+ 6256 6470
= 6474 6459
= 6470 1
+ 5808 5813
+ 6207 6477
+ 5832 5837
+ 6209 6479
= 6480 1
+ 5810 6477
+ 64 6482
+ 5834 6479
+ 5831 6484
= 6485 5849
+ 5834 5856
+ 5832 5863
= 6487 6488
+ 5930 1
+ 5 6490
= 5933 6491
all 6492
spec 34 5810 968
spec 6493 5808 6494
spec 6489 5813 6495
refl 6483
law 6497
subst 6486 6482 6332 6496 6498
spec 6212 6477 6213
subst 6481 6483 6333 6499 6500
* 6323 5873
+ 6217 6502
* 5 6256
* 6327 6256
+ 6504 6505
= 6506 1
+ 6207 6502
+ 6209 6505
= 6509 6210
= 6505 1
* 6323 5
* 6323 5809
+ 6512 6513
* 6327 17
* 6327 5833
+ 6515 6516
= 6517 1
+ 5808 6513
+ 5832 6516
= 6520 5856
= 6516 1
* 112 5809
* 1 6523
* 127 5833
* 5 6525
= 6526 59
= 6525 1
* 406 112
* 5802 127
= 6530 5670
refl 6529
law 6532
subst 6531 406 5809 6228 6533
= 1 6530
* 5802 1
* 127 311
= 6536 6537
all 5692
spec 86 112 968
spec 6539 17 6540
spec 6538 112 6541
subst 6535 6529 6523 6542 6533
subst 6528 6529 6055 6534 6543
subst 6528 6055 5812 6069 6544
refl 6524
law 6546
subst 6527 6523 5812 6545 6547
* 6327 1
* 5 5678
= 6549 6550
spec 85 112 5675
spec 6551 5809 6552
subst 6522 6524 5813 6548 6553
refl 6519
law 6555
subst 6521 6513 5813 6554 6556
+ 1 6516
= 6517 6558
= 6515 1
* 1 148
* 5 146
= 6562 59
spec 6226 5 6227
refl 6561
law 6565
subst 6563 148 5807 6564 6566
spec 6551 5 6552
subst 6560 6561 5808 6567 6568
refl 6514
law 6570
subst 6559 6512 5808 6569 6571
subst 6518 6519 6477 6557 6572
* 6327 25
+ 6515 6549
= 6574 6575
* 17 252
* 6577 8
* 6577 5
* 6577 1
+ 6579 6580
= 6578 6581
all 6582
spec 74 6323 968
spec 6583 5 6584
spec 6576 5809 6585
subst 6511 6514 6477 6573 6586
refl 6508
law 6588
subst 6510 6502 6477 6587 6589
+ 1 6505
= 6506 6591
refl 6503
law 6593
subst 6592 6217 6207 6222 6594
subst 6507 6508 6478 6590 6595
* 6328 1
+ 59 6549
= 6597 6598
spec 79 6323 5246
spec 6599 5873 6600
subst 6476 6503 6478 6596 6601
subst 6476 6478 6333 6501 6602
refl 6473
law 6604
subst 6475 6467 6333 6603 6605
+ 1 6470
= 6471 6607
= 6469 1
* 51 5809
+ 218 6610
* 51 5833
+ 1508 6612
= 6613 1
+ 5 6610
+ 17 6612
= 6616 25
spec 56 5809 968
refl 6615
law 6619
subst 6617 6610 5809 6618 6620
+ 1 6612
= 6613 6622
spec 56 5 968
refl 6611
law 6625
subst 6623 218 5 6624 6626
subst 6614 6615 5873 6621 6627
* 51 25
+ 1508 55
= 6629 6630
* 51 8
+ 218 55
= 6632 6633
all 6634
spec 74 51 968
spec 6635 5 6636
spec 6631 5809 6637
subst 6609 6611 5873 6628 6638
refl 6468
law 6640
subst 6608 6466 5873 6639 6641
subst 6472 6473 6334 6606 6642
* 6329 1
+ 55 6597
= 6644 6645
spec 5338 6324 5339
spec 6646 5873 6647
subst 6331 6468 6334 6643 6648
subst 6331 6334 6254 6465 6649
* 6325 502
* 6329 5803
= 6652 6644
refl 6651
law 6654
subst 6653 502 5873 6232 6655
* 1 5803
= 5804 6657
= 723 1
+ 6324 51
+ 6328 51
= 6661 1
+ 51 6323
+ 1 6663
+ 5 289
+ 51 8
= 6665 6666
spec 34 1 968
spec 33 51 6668
spec 6667 6323 6669
+ 6323 51
+ 1 6671
+ 6327 51
+ 5 6673
= 6674 8
+ 6327 1
+ 1 6327
= 6676 6677
spec 15 6323 968
spec 6678 51 6679
refl 6672
law 6681
subst 6675 6671 6663 6680 6682
+ 6328 1
+ 5 6676
= 6684 6685
spec 22 6323 5115
spec 6686 51 6687
subst 6662 6672 6664 6683 6688
subst 6662 6664 6325 6670 6689
s 6324
= 1 6661
+ 6324 0
s 6693
+ 6328 0
s 6695
= 6696 193
add0 6324
law 6698
refl 6694
law 6700
subst 6697 6693 6324 6699 6701
addS 6324 0
law 6703
subst 6662 6694 6691 6702 6704
refl 6660
law 6706
subst 6692 6660 6691 6705 6707
= 723 193
= 625 1
* 5974 1
* 5315 5
= 6712 1
+ 55 311
+ 218 6030
= 6715 1
+ 1 311
+ 5 6030
= 6718 8
spec 6226 1 6227
refl 6717
law 6721
subst 6719 311 6323 6720 6722
+ 1 6030
= 6715 6724
refl 6714
law 6726
subst 6725 55 1 5737 6727
subst 6716 6717 6324 6723 6728
* 5315 1
+ 55 5678
= 6730 6731
spec 5338 112 5339
spec 6732 1 6733
subst 6713 6714 6324 6729 6734
= 625 64
refl 361
law 6737
subst 6736 356 5974 6200 6738
subst 6710 6711 6324 6735 6739
refl 501
law 6741
subst 6709 361 6324 6740 6742
subst 6659 6691 6660 6708 6743
subst 6659 6660 6325 6690 6744
refl 503
law 6746
subst 6658 501 6325 6745 6747
subst 6322 6651 6326 6656 6748
subst 6322 6326 6254 6650 6749
refl 504
law 6751
subst 6321 503 6254 6750 6752
subst 5806 6255 5819 6320 6753
subst 5806 5819 508 6250 6754
gen 6755
gen 6756
gen 6757
gen 6758
mp 513 5801 6759
intro 6760
imp 480 4513
all 6762
imp 6763 89
all 6764
imp 6765 89
imp 204 6766
all 6767
spec 6767 1 968
spec 92 1 968
mp 92 6769 6770
intro 6771
imp 360 4513
all 6773
imp 6774 89
all 6775
imp 6776 89
imp 436 6777
imp 6767 6778
all 6779
= 7 0
imp 6781 89
all 6782
imp 6783 89
imp 6784 491
all 6785
imp 6786 89
all 6787
imp 6788 89
imp 97 6789
ind 6767
* 6 112
s 6792
* 6793 1
* 238 0
s 6795
= 6794 6796
imp 6797 89
all 6798
imp 6799 89
imp 6784 6800
all 6801
spec 6787 0 968
spec 181 1 968
imp 97 186
imp 236 6805
= 722 17
imp 6807 89
all 6808
imp 6809 89
imp 108 1604
imp 6810 6811
all 6812
spec 125 193 968
spec 6813 0 6814
spec 6806 1 6815
mp 6784 6816 968
spec 97 1 968
mp 97 6817 6818
mp 180 6804 6819
intro 6820
dne 6821
intro 6822
gen 6823
mp 6802 6803 6824
intro 6825
intro 6826
mp 6790 6791 6827
spec 3686 5 3687
mp 102 6829 3689
mp 436 6830 968
mp 204 968 6831
= 7 618
imp 6833 89
all 6834
imp 6835 89
* 3162 17
s 6837
= 4523 6838
imp 6839 89
all 6840
imp 6841 89
imp 6836 6842
all 6843
imp 6844 89
all 6845
imp 6846 89
* 441 5
= 6848 4735
imp 6849 89
all 6850
imp 6851 89
imp 6852 89
all 6853
= 113 112
imp 6855 89
all 6856
imp 6857 89
* 571 5
= 6859 4746
imp 6860 89
all 6861
imp 6862 89
imp 6863 89
all 6864
imp 6865 89
imp 4504 6866
imp 4674 6867
imp 3160 6868
imp 3153 6869
imp 2680 3210
imp 302 6871
all 6872
* 742 5
s 4771
= 6874 6875
imp 6876 89
all 6877
imp 6878 89
imp 6879 89
all 6880
imp 6881 89
imp 436 6882
imp 3291 6883
imp 6873 6884
imp 3206 6885
all 6886
= 289 576
imp 6888 89
all 6889
imp 6890 89
= 59 747
imp 6892 89
all 6893
imp 6894 89
imp 421 6895
imp 302 6896
all 6897
* 775 5
* 2348 1
s 6900
= 6899 6901
imp 6902 89
all 6903
imp 6904 89
imp 6905 89
all 6906
imp 6907 89
imp 436 6908
imp 432 6909
imp 6898 6910
imp 6891 6911
all 6912
all 6913
spec 457 112 968
spec 6914 17 6915
spec 6887 17 6916
spec 6870 5 6917
mp 417 6918 968
mp 428 6919 968
spec 92 17 968
mp 6858 6920 6921
mp 797 6922 968
= 7 620
imp 6924 89
all 6925
imp 6926 89
* 4876 17
s 6928
= 4908 6929
imp 6930 89
all 6931
imp 6932 89
imp 6927 6933
all 6934
imp 6935 89
all 6936
imp 6937 89
= 7 846
imp 6939 89
all 6940
imp 6941 89
* 3435 1
* 3466 17
s 6944
= 6943 6945
imp 6946 89
all 6947
imp 6948 89
imp 6942 6949
all 6950
imp 6951 89
all 6952
imp 6953 89
* 127 6929
+ 6955 17
* 4876 6956
s 6957
= 4908 6958
imp 6959 89
all 6960
imp 6961 89
imp 6927 6962
all 6963
* 17 4735
+ 6965 1
spec 6952 6966 968
* 775 1
= 6968 5
imp 6969 89
all 6970
imp 6971 89
s 4986
* 4572 6973
* 112 6973
+ 6975 5
* 3162 6976
s 6977
= 1 6958
* 4876 1
s 6980
* 127 6981
+ 6982 1
* 4876 6983
s 6984
* 4878 6981
= 6985 6986
* 3466 1
s 6988
* 5 6989
+ 6990 1
* 3466 6991
s 6992
* 3466 5
s 6994
* 6995 6989
= 6993 6996
all 6997
spec 468 3162 968
spec 6998 112 6999
spec 6987 5 7000
refl 6978
law 7002
subst 6979 6978 6974 7001 7003
= 1 127
imp 7005 89
* 4878 6929
= 4908 7007
imp 7008 89
all 7009
imp 7010 89
* 3466 252
s 7012
= 6968 7013
imp 7014 89
all 7015
imp 7016 89
* 7013 5
= 6968 7018
imp 7019 89
all 7020
imp 7021 89
imp 7017 7022
= 4828 17
imp 7024 89
all 7025
imp 7026 89
= 4828 69
imp 7028 89
all 7029
imp 7030 89
imp 7027 7031
all 7032
* 193 569
s 7034
spec 322 7035 968
spec 7033 4572 7036
spec 7023 6973 7037
= 7 252
imp 7039 89
all 7040
imp 7041 89
= 6943 7013
imp 7043 89
all 7044
imp 7045 89
imp 4905 7046
spec 7047 1 968
spec 209 127 4456
spec 325 1 968
spec 324 127 7050
mp 6927 7051 968
mp 2512 7049 7052
mp 7006 7053 968
mp 7042 7048 7054
mp 4912 7038 7055
mp 7011 968 7056
intro 7057
* 3466 112
s 7059
* 7013 7060
= 6943 7061
imp 7062 89
all 7063
imp 7064 89
subst 3922 1 127 968 4045
* 846 747
s 7067
* 7068 1
= 7069 5
imp 7070 89
all 7071
imp 7072 89
* 6973 4572
= 1 7007
* 4878 1
* 1 4878
= 7076 7077
spec 66 4572 968
spec 7078 6973 7079
refl 6974
law 7081
subst 7075 6974 7074 7080 7082
* 2318 1
= 7084 6929
imp 7085 89
all 7086
imp 7087 89
= 7069 7060
imp 7089 89
all 7090
imp 7091 89
* 7060 5
= 7069 7093
imp 7094 89
all 7095
imp 7096 89
imp 7092 7097
* 974 780
s 7099
* 7100 1
= 7101 17
imp 7102 89
all 7103
imp 7104 89
= 7101 69
imp 7106 89
all 7107
imp 7108 89
imp 7105 7109
all 7110
spec 322 2289 968
spec 7111 6973 7112
spec 7098 4572 7113
* 2289 17
= 7115 6973
spec 7086 17 968
mp 7116 7117 968
intro 7118
mp 7088 7114 7119
subst 7073 7074 6974 7083 7120
subst 7065 127 1 7066 7121
mp 7011 968 7122
intro 7123
mp 7006 7058 7124
intro 7125
dne 7126
subst 6972 6974 6978 7004 7127
intro 7128
gen 7129
mp 6964 6967 7130
intro 7131
mp 6954 968 7132
intro 7133
gen 7134
mp 6851 968 7135
intro 7136
dne 7137
mp 6938 968 7138
intro 7139
gen 7140
mp 6854 6923 7141
intro 7142
dne 7143
mp 6847 968 7144
intro 7145
gen 7146
mp 6765 6832 7147
intro 7148
dne 7149
intro 7150
intro 7151
gen 7152
mp 6780 6828 7153
mp 6768 6772 7154
intro 7155
intro 7156
gen 7157
gen 7158
mp 500 6761 7159
intro 7160
s 148
* 17 7162
+ 7163 5
* 112 7164
s 7165
= 7166 1
* 17 17
* 5 7168
* 1 7169
+ 1029 5831
+ 7170 7171
+ 51 7172
s 406
* 7174 7162
= 1 7175
= 7175 1
+ 51 5831
+ 51 1029
* 7178 7179
+ 51 5809
+ 51 5807
* 7181 7182
= 7183 1
+ 7170 5831
+ 7179 7185
* 5 5812
+ 7187 5809
+ 7182 7188
= 7189 1
+ 1029 7185
+ 51 7191
+ 5807 7188
+ 51 7193
= 7194 289
+ 7187 1
+ 5807 7196
+ 5807 1
+ 7187 7198
= 7197 7199
+ 1297 8
+ 1297 1
+ 5 7202
= 7201 7203
all 7204
spec 34 1029 968
spec 7205 7170 7206
spec 7200 5831 7207
refl 7192
law 7209
subst 7195 7191 7172 7208 7210
+ 7182 1
+ 51 7198
= 7212 7213
+ 5334 1
= 7215 6666
all 7216
spec 23 51 968
spec 7217 1029 7218
spec 7214 7185 7219
subst 7190 7192 7173 7211 7220
* 51 7179
* 5831 7179
+ 7222 7223
* 51 7182
* 5809 7182
+ 7225 7226
= 7227 1
+ 7179 7223
+ 7182 7226
= 7230 7212
= 7226 1
+ 5831 7170
+ 5809 1
+ 1 5809
= 7234 7235
spec 15 5831 968
spec 7236 7170 7237
* 5831 1029
+ 6127 7239
* 5809 51
* 5809 5807
+ 7241 7242
= 7243 1
+ 5831 7239
+ 5809 7242
= 7246 7234
= 7242 1
* 1 7168
* 5 7249
* 5 5811
* 17 7251
= 7252 1
* 64 7168
spec 6136 7168 6137
* 59 7168
* 69 5811
* 1 5811
= 7257 7258
= 70 1029
spec 66 5 968
spec 7260 1 7261
refl 7256
law 7263
subst 7259 59 64 7262 7264
= 1 7257
* 148 1
* 112 59
= 7267 7268
all 7269
spec 86 5 968
spec 7270 1 7271
spec 84 7168 7272
subst 7266 7256 7250 7273 7264
subst 7253 7256 7254 7265 7274
subst 7253 7254 7170 7255 7275
* 17 1029
* 5 7277
* 112 5807
* 17 7279
= 7280 70
= 7279 1
* 1029 17
* 5807 1
* 5 311
= 7284 7285
spec 85 17 5675
spec 7286 17 7287
* 70 17
* 148 112
= 7290 6323
= 311 6323
spec 66 17 968
spec 7292 1 7293
refl 7289
law 7295
subst 7291 70 1029 7294 7296
= 1 7290
spec 6066 1 6067
spec 7269 17 7299
subst 7298 7289 7277 7300 7296
subst 7282 7289 7283 7297 7301
subst 7282 7283 7249 7288 7302
refl 7278
law 7304
subst 7281 7277 7249 7303 7305
* 17 311
= 6154 7307
spec 7270 17 7271
spec 7308 1029 7309
subst 7248 7278 7250 7306 7310
subst 7248 7250 7170 7276 7311
refl 7245
law 7313
subst 7247 7239 7170 7312 7314
+ 1 7242
= 7243 7316
spec 53 5831 968
refl 7240
law 7319
subst 7317 6127 5831 7318 7320
subst 7244 7245 7233 7315 7321
* 5809 289
+ 7241 6154
= 7323 7324
* 5833 8
* 5833 5
+ 7327 6060
= 7326 7328
all 7329
spec 74 5831 968
spec 7330 51 7331
spec 7325 1029 7332
subst 7232 7240 7233 7322 7333
subst 7232 7233 7185 7238 7334
refl 7229
law 7336
subst 7231 7223 7185 7335 7337
+ 1 7226
= 7227 7339
= 7225 1
* 51 51
* 51 1029
+ 7342 7343
* 51 5807
+ 7342 7345
= 7346 1
+ 51 7343
+ 51 7345
= 7349 289
spec 56 1029 968
refl 7348
law 7352
subst 7350 7343 1029 7351 7353
+ 1 7345
= 7346 7355
spec 56 51 968
refl 7344
law 7358
subst 7356 7342 51 7357 7359
subst 7347 7348 7179 7354 7360
* 51 289
+ 7342 55
= 7362 7363
spec 6635 51 6636
spec 7364 1029 7365
subst 7341 7344 7179 7361 7366
refl 7224
law 7368
subst 7340 7222 7179 7367 7369
subst 7228 7229 7186 7338 7370
* 7181 1
+ 55 6154
= 7372 7373
spec 5338 5831 5339
spec 7374 7179 7375
subst 7184 7224 7186 7371 7376
subst 7184 7186 7173 7221 7377
* 7178 459
* 7181 7162
= 7380 7372
= 7162 1
+ 1029 51
+ 1 5807
= 7198 7384
spec 15 1029 968
spec 7385 51 7386
s 1029
+ 5807 51
= 1 7389
= 7389 1
+ 1029 0
s 7392
+ 5807 0
s 7394
= 7395 193
add0 1029
law 7397
refl 7393
law 7399
subst 7396 7392 1029 7398 7400
addS 1029 0
law 7402
subst 7391 7393 7388 7401 7403
refl 7383
law 7405
subst 7390 7383 7388 7404 7406
= 7162 193
refl 459
law 7409
subst 7408 70 1029 7294 7410
subst 7382 7388 7383 7407 7411
subst 7382 7383 7179 7387 7412
refl 7379
law 7414
subst 7381 459 7179 7413 7415
* 1 7162
= 7175 7417
= 7174 1
+ 5831 51
spec 7236 51 7237
s 5831
+ 5809 51
= 1 7423
= 7423 1
+ 5831 0
s 7426
+ 5809 0
s 7428
= 7429 193
add0 5831
law 7431
refl 7427
law 7433
subst 7430 7426 5831 7432 7434
addS 5831 0
law 7436
subst 7425 7427 7422 7435 7437
refl 7420
law 7439
subst 7424 7420 7422 7438 7440
= 7174 193
spec 7292 5 7293
refl 464
law 7444
subst 7442 69 5831 7443 7445
subst 7419 7422 7420 7441 7446
subst 7419 7420 7178 7421 7447
refl 465
law 7449
subst 7418 464 7178 7448 7450
subst 7177 7379 7180 7416 7451
subst 7177 7180 7173 7378 7452
subst 7176 465 7173 7453 7450
+ 7172 51
+ 5807 5809
+ 7187 7456
+ 7457 51
= 7458 1
+ 51 7171
+ 7170 7460
+ 7187 289
+ 51 7196
= 7462 7463
* 17 5836
+ 7465 8
+ 7465 1
+ 5 7467
= 7466 7468
all 7469
spec 34 7170 968
spec 7470 51 7471
spec 7464 7171 7472
+ 7171 51
+ 7170 7474
+ 7456 51
+ 7187 7476
= 7477 7196
= 7476 1
+ 1029 7178
+ 5807 289
= 7481 7213
spec 7205 51 7206
spec 7482 5831 7483
+ 1029 7420
+ 5807 7423
= 7486 7198
refl 7485
law 7488
subst 7487 7420 7178 7421 7489
+ 7456 1
+ 5807 7234
= 7491 7492
+ 1297 5
+ 7494 1
= 7495 7201
all 7496
spec 23 1029 968
spec 7497 5831 7498
spec 7493 51 7499
subst 7479 7485 7480 7490 7500
subst 7479 7480 7460 7484 7501
refl 7475
law 7503
subst 7478 7474 7460 7502 7504
+ 7457 1
+ 7187 7491
= 7506 7507
+ 7465 5
+ 7509 1
= 7510 7466
all 7511
spec 23 7170 968
spec 7512 7171 7513
spec 7508 51 7514
subst 7459 7475 7461 7505 7515
subst 7459 7461 7173 7473 7516
s 7172
= 1 7458
+ 7172 0
s 7520
+ 7457 0
s 7522
= 7523 193
add0 7172
law 7525
refl 7521
law 7527
subst 7524 7520 7172 7526 7528
addS 7172 0
law 7530
subst 7459 7521 7518 7529 7531
refl 7455
law 7533
subst 7519 7455 7518 7532 7534
= 7166 193
= 7165 1
* 1 5831
+ 7538 5
+ 1 7539
* 17 7540
* 5 5809
+ 7542 17
+ 5 7543
* 112 7544
= 7545 1
* 17 7539
+ 70 7547
* 112 7543
+ 148 7549
= 7550 1
+ 1029 7547
+ 5807 7549
= 7553 7198
= 7549 1
* 17 7538
+ 7556 69
* 112 7542
+ 7558 406
= 7559 1
+ 7170 69
+ 7187 406
= 7562 7196
refl 7561
law 7564
subst 7563 69 5831 7443 7565
+ 1 406
= 7559 7567
= 7558 1
* 17 5831
* 1 7570
* 5 6523
= 7572 59
= 6523 1
* 5831 17
spec 7308 17 7309
* 69 17
= 6529 6323
refl 7577
law 7579
subst 7578 69 5831 7443 7580
= 1 6529
* 406 1
* 112 70
= 7583 7584
spec 6066 5 6067
spec 7585 17 7586
subst 7582 7577 7570 7587 7580
subst 7574 7577 7575 7581 7588
subst 7574 7575 7169 7576 7589
refl 7571
law 7591
subst 7573 7570 7169 7590 7592
* 1029 5831
spec 7286 5831 7287
* 70 5831
* 148 5809
= 7597 5810
refl 7596
law 7599
subst 7598 70 1029 7294 7600
= 1 7597
spec 7269 5831 7299
subst 7602 7596 7556 7603 7600
subst 7569 7596 7594 7601 7604
subst 7569 7594 7571 7595 7605
subst 7569 7571 7170 7593 7606
refl 7557
law 7608
subst 7568 7556 7170 7607 7609
subst 7560 7561 7185 7566 7610
+ 7542 1
* 112 7612
+ 7558 311
= 7613 7614
spec 6033 7538 6034
spec 7615 5 7616
subst 7555 7557 7185 7611 7617
refl 7552
law 7619
subst 7554 7547 7185 7618 7620
+ 1 7549
= 7550 7622
refl 7548
law 7624
subst 7623 70 1029 7294 7625
subst 7551 7552 7191 7621 7626
spec 6033 1 6034
spec 5182 7539 7628
subst 7546 7548 7191 7627 7629
subst 7546 7191 7172 7208 7630
= 7165 311
= 7164 1
+ 7539 1
+ 7543 5
= 7635 1
+ 7538 13
+ 7542 8
+ 5 7612
= 7638 7639
* 17 5833
+ 7641 8
+ 7641 1
+ 5 7643
= 7642 7644
all 7645
spec 34 7538 968
spec 7646 1 7647
spec 7640 5 7648
+ 7538 8
+ 7542 18
= 7651 7612
refl 7650
law 7653
subst 7652 8 13 5383 7654
+ 7543 1
+ 7542 25
= 7656 7657
+ 7641 5
+ 7659 1
= 7660 7642
all 7661
spec 23 7538 968
spec 7662 5 7663
spec 7658 1 7664
subst 7636 7650 7637 7655 7665
subst 7636 7637 7540 7649 7666
= 7164 13
= 7163 1
* 5 7179
* 17 7182
= 7671 1
+ 5 7538
spec 4482 7538 4483
* 5 1029
+ 5166 7675
* 17 5807
+ 5169 7677
= 7678 1
+ 5 7675
+ 17 7677
= 7681 25
= 7677 1
* 64 17
spec 6136 17 6137
* 59 17
* 69 112
= 7687 6323
refl 7686
law 7689
subst 7688 59 64 7262 7690
= 1 7687
spec 84 17 7272
subst 7692 7686 7675 7693 7690
subst 7683 7686 7684 7691 7694
subst 7683 7684 7538 7685 7695
refl 7680
law 7697
subst 7682 7675 7538 7696 7698
+ 1 7677
= 7678 7700
refl 7676
law 7702
subst 7701 5166 5 5192 7703
subst 7679 7680 7673 7699 7704
spec 5199 1029 5200
subst 7672 7676 7673 7705 7706
subst 7672 7673 7539 7674 7707
= 7163 70
refl 460
law 7710
subst 7709 459 7179 7413 7711
subst 7669 7670 7539 7708 7712
refl 461
law 7714
subst 7668 460 7539 7713 7715
subst 7633 7634 7540 7667 7716
refl 462
law 7718
subst 7632 461 7540 7717 7719
subst 7537 7541 7172 7631 7720
refl 463
law 7722
subst 7536 462 7172 7721 7723
subst 7167 7518 7455 7535 7724
subst 7167 7455 7173 7517 7725
subst 7167 7173 465 7454 7726
gen 7727
gen 7728
gen 7729
mp 469 7161 7730
intro 7731
* 1619 5
* 2289 1
s 7734
= 7733 7735
imp 7736 89
all 7737
imp 7738 89
imp 7739 89
all 7740
imp 7741 89
= 58 252
imp 7743 89
all 7744
spec 3159 193 968
spec 293 1 968
mp 293 7746 7747
= 113 127
imp 7749 89
all 7750
imp 7751 89
imp 692 186
imp 2994 7753
spec 6813 17 6814
spec 7754 112 7755
+ 193 5
= 7757 17
spec 478 5 968
+ 6 17
= 7760 1
+ 51 13
+ 168 5
= 1 7763
= 7763 1
+ 51 17
+ 7766 5
= 7767 1
+ 51 18
= 7769 289
refl 6666
law 7771
subst 7770 8 13 5383 7772
+ 7766 1
+ 51 25
= 7774 7775
spec 7217 5 7218
spec 7776 1 7777
subst 7768 6666 7762 7773 7778
= 7763 13
= 168 1
+ 5 51
spec 4482 51 4483
+ 17 51
= 1 7784
= 7784 1
+ 5 0
s 7787
+ 17 0
s 7789
= 7790 193
add0 5
law 7792
refl 7788
law 7794
subst 7791 7787 5 7793 7795
addS 5 0
law 7797
subst 7786 7788 6 7796 7798
refl 7782
law 7800
subst 7785 7782 6 7799 7801
subst 7781 7782 5334 7783 7802
refl 7
law 7804
subst 7780 6 5334 7803 7805
subst 7765 7215 7762 7779 7806
subst 7764 7 7762 7807 7805
+ 289 5
spec 7217 1 7218
spec 7216 5 7810
= 7760 42
= 6 1
+ 1 51
spec 15 1 968
spec 14 51 7815
= 1 7782
= 7782 1
+ 1 0
s 7819
= 7788 193
add0 1
law 7822
refl 7820
law 7824
subst 7821 7819 1 7823 7825
addS 1 0
law 7827
subst 7818 7820 193 7826 7828
refl 7814
law 7830
subst 7817 7814 193 7829 7831
subst 7813 7814 289 7816 7832
refl 7757
law 7834
subst 7812 193 289 7833 7835
subst 7761 7809 7762 7811 7836
subst 7761 7762 7 7808 7837
subst 7761 7 17 968 7838
mp 7758 7759 7839
intro 7840
mp 480 7756 7841
mp 7752 7842 968
mp 4504 7748 7843
* 3313 5
s 7084
= 7845 7846
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
all 7851
imp 7852 89
* 1619 1
* 1618 1618
* 1618 7855
s 7856
= 7854 7857
imp 7858 89
all 7859
= 289 1618
imp 7861 89
all 7862
imp 7863 89
spec 404 437 968
= 289 625
imp 7866 89
all 7867
imp 7868 89
imp 302 7869
imp 4682 7870
spec 309 168 968
spec 7871 252 7872
mp 4678 7873 4713
mp 3206 7874 968
mp 7864 7865 7875
* 620 747
s 7877
* 7878 5
s 7069
= 7879 7880
imp 7881 89
all 7882
imp 7883 89
imp 7884 89
all 7885
imp 7886 89
* 618 17
* 618 3312
* 7888 7889
+ 7890 5
* 3313 7891
= 7892 7846
imp 7893 89
all 7894
imp 7895 89
* 356 5
* 356 1618
* 7897 7898
+ 7899 1
spec 7885 7900 968
* 1619 7900
* 2289 7899
s 7903
= 7902 7904
spec 7894 7899 968
= 7892 1
* 1619 7899
+ 7908 7854
* 3313 7890
+ 7910 7845
= 7911 1
+ 7908 7857
* 3312 3312
* 3312 7914
s 7915
+ 7910 7916
= 7917 1
* 570 7899
s 7919
+ 7908 7920
* 2202 7890
s 7922
+ 7910 7923
= 7924 1
+ 1619 570
* 7926 7899
s 7927
+ 3313 2202
* 7929 7890
s 7930
* 1 7890
s 7932
= 7931 7933
= 1 2318
= 2318 1
+ 356 168
* 7937 569
s 7938
+ 618 356
* 7940 576
s 7941
= 7942 1
+ 1618 570
s 7944
= 1 7929
+ 3313 1
+ 3312 1
s 7948
= 7947 7949
spec 11 1618 968
spec 7950 570 7951
refl 7926
law 7953
subst 7946 7926 7945 7952 7954
= 7942 193
* 7940 1
+ 628 361
= 7957 7958
+ 620 5
* 7960 1
+ 3918 59
= 7961 7962
all 7963
spec 80 356 968
spec 7964 168 7965
spec 7959 569 7966
refl 7939
law 7968
subst 7956 7938 7944 7967 7969
subst 7943 7945 7926 7955 7970
* 1 576
s 7972
= 2318 7973
+ 356 17
s 7975
= 1 7940
addS 356 17
law 7978
refl 7937
law 7980
subst 7977 7937 7976 7979 7981
= 620 193
+ 618 112
= 1 7984
refl 7975
law 7986
subst 7985 7975 127 968 7987
refl 618
law 7989
subst 7983 127 7975 7988 7990
subst 5346 7976 7937 7982 7991
refl 2289
law 7993
subst 7974 618 7937 7992 7994
subst 7936 7939 7926 7971 7995
subst 7935 2289 7926 7996 7994
refl 7928
law 7998
subst 7934 7926 2289 7997 7999
+ 7908 7919
s 8001
+ 7910 7922
s 8003
= 8004 193
= 1 7930
* 7929 1
* 3313 1
* 2202 1
+ 8008 8009
= 8007 8010
+ 7878 5
* 8012 1
* 7878 1
+ 8014 59
= 8013 8015
all 8016
spec 80 1619 968
spec 8017 570 8018
spec 8011 7899 8019
refl 7927
law 8021
subst 8006 7927 8001 8020 8022
refl 8002
law 8024
subst 8005 8001 7927 8023 8025
addS 7908 7919
law 8027
subst 7925 8002 7928 8026 8028
subst 7925 7928 7904 8000 8029
+ 7910 193
= 7917 8031
= 1 7922
= 7922 1
* 168 7897
* 569 7898
* 8035 8036
* 576 7889
* 1 8038
= 8039 7915
* 356 7888
= 1 8041
= 8041 1
* 168 5
* 356 8044
* 356 17
* 618 8046
= 8047 628
refl 8045
law 8049
subst 8048 8044 569 968 8050
+ 7542 5807
+ 5831 8052
+ 5 8053
= 1 8047
= 8047 1
+ 5 5831
* 5974 8057
* 5315 5814
= 8059 1
+ 8057 8052
+ 5814 1
+ 17 7234
= 8062 8063
spec 5072 5831 5073
spec 8064 8052 8065
* 51 8057
* 112 8057
+ 8067 8068
* 51 5814
* 127 5814
+ 8070 8071
= 8072 1
+ 8057 8068
+ 5814 8071
= 8075 8062
= 8071 1
+ 5807 7542
+ 1 1297
= 7202 8079
spec 15 5807 968
spec 8080 7542 8081
* 112 5831
+ 148 8083
* 127 5809
+ 146 8085
= 8086 1
+ 5807 8083
+ 1297 8085
= 8089 7202
= 8085 1
* 5 406
* 17 5802
= 8093 70
refl 8092
law 8095
subst 8094 406 5809 6228 8096
* 5807 17
* 1297 1
* 17 5678
= 8099 8100
spec 7270 112 7271
spec 8101 17 8102
* 148 17
* 146 112
= 8105 6323
refl 8104
law 8107
subst 8106 148 5807 6564 8108
= 1 8105
* 146 1
* 127 70
= 8111 8112
spec 6539 5 6540
spec 8113 17 8114
subst 8110 8104 8083 8115 8108
subst 8091 8104 8098 8109 8116
subst 8091 8098 8092 8103 8117
subst 8091 8092 7542 8097 8118
refl 8088
law 8120
subst 8090 8083 7542 8119 8121
+ 1 8085
= 8086 8123
refl 8084
law 8125
subst 8124 148 5807 6564 8126
subst 8087 8088 8078 8122 8127
* 127 25
+ 146 5678
= 8129 8130
* 252 8
+ 5680 5331
= 8132 8133
all 8134
spec 74 112 968
spec 8135 5 8136
spec 8131 5831 8137
subst 8077 8084 8078 8128 8138
subst 8077 8078 8052 8082 8139
refl 8074
law 8141
subst 8076 8068 8052 8140 8142
+ 1 8071
= 8072 8144
= 8070 1
* 51 5831
+ 218 8147
+ 1508 6610
= 8149 1
+ 5 8147
+ 17 6610
= 8152 25
spec 56 5831 968
refl 8151
law 8155
subst 8153 8147 5831 8154 8156
+ 1 6610
= 8149 8158
refl 8148
law 8160
subst 8159 218 5 6624 8161
subst 8150 8151 8057 8157 8162
spec 6631 5831 6637
subst 8146 8148 8057 8163 8164
refl 8069
law 8166
subst 8145 8067 8057 8165 8167
subst 8073 8074 8061 8143 8168
spec 6732 8057 6733
subst 8060 8069 8061 8169 8170
subst 8060 8061 8054 8066 8171
* 5974 8044
* 5315 8046
= 8174 6730
= 8046 1
* 7766 5
* 5974 17
= 8178 1
+ 218 69
+ 1508 406
= 8181 1
+ 5 69
+ 17 406
= 8184 25
refl 8183
law 8186
subst 8185 69 5831 7443 8187
= 8181 7567
refl 8180
law 8190
subst 8189 218 5 6624 8191
subst 8182 8183 8057 8188 8192
= 6711 6714
spec 5338 17 5339
spec 8194 5 8195
subst 8179 8180 8057 8193 8196
= 8046 1029
= 356 1
spec 2797 51 2798
= 1 6182
= 6182 1
= 6187 193
add0 17
law 8204
refl 7790
law 8206
subst 8203 7789 17 8205 8207
addS 17 0
law 8209
subst 8202 7790 168 8208 8210
refl 7784
law 8212
subst 8201 7784 168 8211 8213
subst 8199 7784 7766 8200 8214
refl 8044
law 8216
subst 8198 168 7766 8215 8217
subst 8176 8177 8057 8197 8218
refl 8173
law 8220
subst 8175 8044 8057 8219 8221
* 1 8046
= 8047 8223
subst 8224 356 5974 6200 8050
subst 8056 8173 8058 8222 8225
subst 8056 8058 8054 8172 8226
subst 8055 8045 8054 8227 8050
+ 5 5807
* 7766 8229
+ 17 1297
* 5974 8231
= 8232 1
+ 5831 7542
+ 8229 8234
+ 5809 7641
+ 8231 8236
= 8237 1
+ 5807 8234
+ 5 8239
+ 1297 8236
+ 17 8241
= 8242 25
= 8241 1
+ 5831 8078
+ 1297 7641
+ 5809 8246
= 8247 7234
refl 8245
law 8249
subst 8248 8078 8052 8082 8250
+ 1297 7234
+ 5809 7202
= 8252 8253
+ 854 8
+ 854 1
+ 5 8256
= 8255 8257
all 8258
spec 34 5807 968
spec 8259 5831 8260
spec 8254 7542 8261
subst 8244 8245 8053 8251 8262
refl 8240
law 8264
subst 8243 8239 8053 8263 8265
+ 8231 1
+ 17 7202
= 8267 8268
spec 5072 5807 5073
spec 8269 8234 8270
subst 8238 8240 8054 8266 8271
* 51 8229
* 17 8229
+ 8273 8274
* 51 8231
* 112 8231
+ 8276 8277
= 8278 1
+ 8229 8274
+ 8231 8277
= 8281 8267
= 8277 1
+ 69 7677
* 112 1297
+ 406 8285
= 8286 1
+ 5831 7677
+ 5809 8285
= 8289 7234
= 8285 1
* 5831 112
spec 7308 112 7309
* 406 127
= 8294 5670
refl 7687
law 8296
subst 8295 69 5831 7443 8297
= 1 8294
spec 7585 112 7586
subst 8299 7687 7677 8300 8297
subst 8291 7687 8292 8298 8301
subst 8291 8292 7542 8293 8302
refl 8288
law 8304
subst 8290 7677 7542 8303 8305
+ 1 8285
= 8286 8307
refl 8284
law 8309
subst 8308 69 5831 7443 8310
subst 8287 8288 8234 8306 8311
* 112 25
+ 406 311
= 8313 8314
spec 6033 5 6034
spec 8315 5807 8316
subst 8283 8284 8234 8312 8317
refl 8280
law 8319
subst 8282 8274 8234 8318 8320
+ 1 8277
= 8278 8322
= 8276 1
+ 218 7345
* 51 1297
+ 1508 8326
= 8327 1
+ 5 7345
+ 17 8326
= 8330 25
spec 56 5807 968
refl 8329
law 8333
subst 8331 7345 5807 8332 8334
+ 1 8326
= 8327 8336
refl 8325
law 8338
subst 8337 218 5 6624 8339
subst 8328 8329 8229 8335 8340
spec 6631 5807 6637
subst 8324 8325 8229 8341 8342
refl 8275
law 8344
subst 8323 8273 8229 8343 8345
subst 8279 8280 8235 8321 8346
spec 8194 8229 8195
subst 8233 8275 8235 8347 8348
subst 8233 8235 8054 8272 8349
* 7766 7897
* 5974 7888
= 8352 6711
= 7888 1
* 5974 5
* 5315 17
= 8356 1
+ 218 148
+ 1508 146
= 8359 1
+ 5 148
+ 17 146
= 8362 25
refl 8361
law 8364
subst 8363 148 5807 6564 8365
+ 1 146
= 8359 8367
refl 8358
law 8369
subst 8368 218 5 6624 8370
subst 8360 8361 8229 8366 8371
spec 6732 5 6733
subst 8357 8358 8229 8372 8373
= 7888 1029
refl 7897
law 8376
subst 8375 356 5974 6200 8377
subst 8354 8355 8229 8374 8378
refl 8351
law 8380
subst 8353 7897 8229 8379 8381
* 1 7888
= 8041 8383
refl 8035
law 8385
subst 8384 168 7766 8215 8386
subst 8043 8351 8230 8382 8387
subst 8043 8230 8054 8350 8388
subst 8043 8054 8045 8228 8389
subst 8043 8045 1618 8051 8390
subst 8042 8035 1618 8391 8386
* 3312 1
= 8393 7915
= 1 8038
= 8038 1
* 569 356
* 8397 1618
* 576 618
* 8399 3312
* 1 3312
= 8400 8401
* 576 1
= 8403 7972
spec 66 569 968
spec 8404 356 8405
refl 8398
law 8407
subst 8402 8397 1618 8406 8408
= 1 8400
* 8399 1
* 576 628
= 8411 8412
* 747 5
* 8414 1
* 747 59
= 8415 8416
all 8417
spec 86 569 968
spec 8418 356 8419
spec 8413 1618 8420
subst 8410 8398 8036 8421 8408
subst 8396 8398 7855 8409 8422
refl 8036
law 8424
subst 8395 8036 7855 8423 8425
refl 7856
law 8427
subst 8394 7855 8036 8426 8428
subst 8040 1618 8035 8392 8429
* 7888 1
* 2202 8431
* 8041 8403
= 8432 8433
* 2248 59
* 747 1
* 625 8436
= 8435 8437
all 8438
* 3914 59
* 1038 70
= 8440 8441
all 8442
all 8443
spec 412 168 968
spec 8444 569 8445
spec 8439 7897 8446
spec 8434 7898 8447
subst 8034 8037 7856 8430 8448
refl 7919
law 8450
subst 8033 7919 7856 8449 8451
refl 7913
law 8453
subst 8032 7856 7919 8452 8454
subst 7918 7921 7904 8030 8455
+ 7910 1
= 7911 8457
refl 7909
law 8459
subst 8458 7854 7857 968 8460
subst 7912 7913 7904 8456 8461
+ 7890 1
* 3313 8463
+ 7910 8008
= 8464 8465
* 7878 8
+ 7879 8014
= 8467 8468
all 8469
spec 74 1619 968
spec 8470 7899 8471
spec 8466 1 8472
subst 7907 7909 7904 8462 8473
mp 7905 7906 8474
intro 8475
mp 7896 7901 8476
intro 8477
mp 7887 968 8478
intro 8479
gen 8480
mp 7860 7876 8481
intro 8482
dne 8483
mp 7853 968 8484
intro 8485
gen 8486
mp 7745 7844 8487
intro 8488
dne 8489
mp 7742 968 8490
intro 8491
gen 8492
mp 435 968 8493
intro 8494
dne 8495
intro 8496
intro 8497
intro 8498
intro 8499
gen 8500
gen 8501
gen 8502
gen 8503
mp 458 7732 8504
intro 8505
* 5802 69
= 8507 1
* 112 83
* 112 69
* 127 8510
= 8511 1
* 112 6135
* 146 148
= 1 8514
spec 8113 70 8114
refl 408
law 8517
subst 8515 408 8513 8516 8518
= 8511 5678
= 8510 1
* 17 148
= 1 8522
= 8522 1
= 8522 70
refl 6135
law 8526
subst 8525 70 1029 7294 8527
subst 8524 7675 7538 7696 8528
subst 8523 6135 7538 8529 8527
* 17 64
= 8083 1
* 1 69
= 8092 59
refl 8533
law 8535
subst 8534 69 5831 7443 8536
* 1029 5
spec 7286 5 7287
* 70 5
= 8104 1029
refl 8540
law 8542
subst 8541 70 1029 7294 8543
= 1 8104
spec 7269 5 7299
subst 8545 8540 8531 8546 8543
subst 8532 8540 8538 8544 8547
subst 8532 8538 8533 8539 8548
subst 8532 8533 7538 8537 8549
= 8510 311
refl 83
law 8552
subst 8551 59 64 7262 8553
subst 8521 8531 7538 8550 8554
subst 8521 7538 6135 8530 8555
refl 8509
law 8557
subst 8520 83 6135 8556 8558
subst 8512 8513 408 8519 8559
spec 6538 59 6541
subst 8508 8509 408 8560 8561
gen 8562
gen 8563
gen 8564
gen 8565
mp 413 8506 8566
intro 8567
spec 395 1 968
mp 302 8569 968
* 168 1
* 17 7168
s 8572
= 8571 8573
imp 8574 89
all 8575
imp 8576 89
s 59
* 6 8578
= 8579 399
spec 8575 8578 968
s 64
* 193 8582
* 1 1
* 1 8584
s 8585
= 8583 8586
subst 1889 5 193 968 1891
* 6 5
s 8589
* 1873 8590
= 8591 1
+ 8584 8585
+ 8584 8593
+ 8584 8594
+ 1 8595
+ 1 8596
+ 1 8597
+ 51 8598
+ 51 8599
* 193 193
* 193 8601
s 8602
* 6 6
* 6 8604
s 8605
= 1 8606
= 8606 1
+ 8599 51
+ 397 398
+ 397 8610
+ 397 8611
+ 5 8612
+ 5 8613
+ 5 8614
+ 51 8615
+ 8616 51
= 8617 1
+ 8598 51
+ 51 8619
+ 8615 51
+ 51 8621
= 8622 289
= 8621 1
+ 51 8597
+ 1 8625
spec 6667 8597 6669
+ 8597 51
+ 1 8628
+ 8614 51
+ 5 8630
= 8631 8
= 8630 1
+ 51 8596
+ 1 8634
spec 6667 8596 6669
+ 8596 51
+ 1 8637
+ 8613 51
+ 5 8639
= 8640 8
= 8639 1
+ 51 8595
+ 1 8643
spec 6667 8595 6669
+ 8595 51
+ 1 8646
+ 8612 51
+ 5 8648
= 8649 8
= 8648 1
+ 51 8594
+ 8584 8652
+ 397 289
+ 397 1
+ 51 8655
= 8654 8656
+ 7168 8
+ 7168 1
+ 5 8659
= 8658 8660
all 8661
spec 34 8584 968
spec 8662 51 8663
spec 8657 8594 8664
+ 8594 51
+ 8584 8666
+ 8611 51
+ 397 8668
= 8669 8655
= 8668 1
+ 51 8593
+ 8584 8672
spec 8657 8593 8664
+ 8593 51
+ 8584 8675
+ 8610 51
+ 397 8677
= 8678 8655
= 8677 1
+ 51 8585
+ 8584 8681
spec 8657 8585 8664
+ 8585 51
+ 8584 8684
+ 398 51
+ 397 8686
= 8687 8655
+ 398 1
+ 1 398
= 8689 8690
spec 15 8585 968
spec 8691 51 8692
refl 8685
law 8694
subst 8688 8684 8681 8693 8695
+ 8610 1
+ 397 8689
= 8697 8698
+ 7168 5
+ 8700 1
= 8701 8658
all 8702
spec 23 8584 968
spec 8703 8585 8704
spec 8699 51 8705
subst 8680 8685 8682 8696 8706
subst 8680 8682 8672 8683 8707
refl 8676
law 8709
subst 8679 8675 8672 8708 8710
+ 8611 1
+ 397 8697
= 8712 8713
spec 8703 8593 8704
spec 8714 51 8715
subst 8671 8676 8673 8711 8716
subst 8671 8673 8652 8674 8717
refl 8667
law 8719
subst 8670 8666 8652 8718 8720
+ 8612 1
+ 397 8712
= 8722 8723
spec 8703 8594 8704
spec 8724 51 8725
subst 8651 8667 8653 8721 8726
subst 8651 8653 8643 8665 8727
refl 8647
law 8729
subst 8650 8646 8643 8728 8730
+ 8613 1
+ 5 8722
= 8732 8733
spec 22 8595 5115
spec 8734 51 8735
subst 8642 8647 8644 8731 8736
subst 8642 8644 8634 8645 8737
refl 8638
law 8739
subst 8641 8637 8634 8738 8740
+ 8614 1
+ 5 8732
= 8742 8743
spec 22 8596 5115
spec 8744 51 8745
subst 8633 8638 8635 8741 8746
subst 8633 8635 8625 8636 8747
refl 8629
law 8749
subst 8632 8628 8625 8748 8750
+ 8615 1
+ 5 8742
= 8752 8753
spec 22 8597 5115
spec 8754 51 8755
subst 8624 8629 8626 8751 8756
subst 8624 8626 8599 8627 8757
refl 8620
law 8759
subst 8623 8619 8599 8758 8760
+ 8616 1
+ 51 8752
= 8762 8763
spec 7217 8598 7218
spec 8764 51 8765
subst 8618 8620 8600 8761 8766
s 8599
= 1 8617
+ 8599 0
s 8770
+ 8616 0
s 8772
= 8773 193
add0 8599
law 8775
refl 8771
law 8777
subst 8774 8770 8599 8776 8778
addS 8599 0
law 8780
subst 8618 8771 8768 8779 8781
refl 8609
law 8783
subst 8769 8609 8768 8782 8784
= 8606 193
= 8605 1
+ 1 8584
+ 1 8788
+ 51 8789
* 289 8790
+ 5 397
+ 5 8792
+ 51 8793
* 5334 8794
= 8795 1
+ 1 8594
+ 8790 8797
+ 5 8611
+ 8794 8799
= 8800 1
+ 8789 8797
+ 51 8802
+ 8793 8799
+ 51 8804
= 8805 289
= 8804 1
+ 8788 8797
+ 1 8808
+ 8792 8799
+ 5 8810
= 8811 8
= 8810 1
+ 8584 8797
+ 1 8814
+ 397 8799
+ 5 8816
= 8817 8
+ 397 8
+ 5 8655
= 8819 8820
spec 8662 1 8663
spec 8821 8594 8822
refl 8815
law 8824
subst 8818 8814 8596 8823 8825
+ 8792 1
= 8827 8820
spec 22 8584 5115
spec 8828 8797 8829
subst 8813 8815 8597 8826 8830
refl 8809
law 8832
subst 8812 8808 8597 8831 8833
+ 8793 1
+ 5 8827
= 8835 8836
spec 22 8788 5115
spec 8837 8797 8838
subst 8807 8809 8598 8834 8839
refl 8803
law 8841
subst 8806 8802 8598 8840 8842
+ 8794 1
+ 51 8835
= 8844 8845
spec 7217 8789 7218
spec 8846 8797 8847
subst 8801 8803 8599 8843 8848
* 51 8790
* 1 8790
+ 8850 8851
* 51 8794
* 5 8794
+ 8853 8854
= 8855 1
+ 8790 8851
+ 8794 8854
= 8858 8844
= 8854 1
* 1 8789
+ 52 8861
* 5 8793
+ 5166 8863
= 8864 1
+ 1 8861
+ 5 8863
= 8867 8
= 8863 1
* 1 8788
+ 8584 8870
* 5 8792
+ 397 8872
= 8873 8655
* 5 8
+ 397 59
= 8875 8876
spec 73 1 5220
spec 8877 8584 8878
refl 8871
law 8880
subst 8874 8870 8593 8879 8881
spec 8877 8788 8878
subst 8869 8871 8594 8882 8883
refl 8866
law 8885
subst 8868 8861 8594 8884 8886
+ 1 8863
= 8864 8888
refl 8862
law 8890
subst 8889 52 1 5228 8891
subst 8865 8866 8797 8887 8892
spec 5235 8789 5236
subst 8860 8862 8797 8893 8894
refl 8857
law 8896
subst 8859 8851 8797 8895 8897
+ 1 8854
= 8855 8899
= 8853 1
* 51 8789
+ 7342 8902
* 51 8793
+ 7342 8904
= 8905 1
+ 51 8902
+ 51 8904
= 8908 289
= 8904 1
* 51 8788
+ 55 8911
* 51 8792
+ 218 8913
= 8914 1
+ 1 8911
+ 5 8913
= 8917 8
= 8913 1
* 51 8584
+ 55 8920
* 51 397
+ 218 8922
= 8923 1
+ 1 8920
+ 5 8922
= 8926 8
spec 56 8584 968
refl 8925
law 8929
subst 8927 8920 8584 8928 8930
+ 1 8922
= 8923 8932
refl 8921
law 8934
subst 8933 55 1 5737 8935
subst 8924 8925 8788 8931 8936
spec 6635 1 6636
spec 6634 8584 8938
subst 8919 8921 8788 8937 8939
refl 8916
law 8941
subst 8918 8911 8788 8940 8942
+ 1 8913
= 8914 8944
refl 8912
law 8946
subst 8945 55 1 5737 8947
subst 8915 8916 8789 8943 8948
spec 6634 8788 8938
subst 8910 8912 8789 8949 8950
refl 8907
law 8952
subst 8909 8902 8789 8951 8953
+ 1 8904
= 8905 8955
refl 8903
law 8957
subst 8956 7342 51 7357 8958
subst 8906 8907 8790 8954 8959
spec 7364 8789 7365
subst 8901 8903 8790 8960 8961
refl 8852
law 8963
subst 8900 8850 8790 8962 8964
subst 8856 8857 8798 8898 8965
spec 5338 1 5339
spec 5337 8790 8967
subst 8796 8852 8798 8966 8968
subst 8796 8798 8599 8849 8969
* 289 8601
* 5334 8604
= 8972 5335
= 8604 1
* 289 289
* 5334 5334
= 8976 1
+ 289 8788
spec 7216 8788 7810
* 1 289
+ 7362 8980
* 51 5334
* 5 5334
+ 8982 8983
= 8984 1
+ 289 8980
+ 5334 8983
= 8987 7215
= 8983 1
+ 52 8584
+ 5166 397
+ 1 397
= 8991 8992
refl 8990
law 8994
subst 8993 52 1 5228 8995
spec 5235 1 5236
subst 8989 8990 8788 8996 8997
refl 8986
law 8999
subst 8988 8980 8788 8998 9000
+ 1 8983
= 8984 9002
= 8982 1
+ 7342 218
= 9005 1
+ 51 55
+ 51 218
= 9008 289
refl 9007
law 9010
subst 9009 55 1 5737 9011
+ 1 218
= 9005 9013
refl 7363
law 9015
subst 9014 7342 51 7357 9016
subst 9006 9007 289 9012 9017
spec 7364 1 7365
subst 9004 7363 289 9018 9019
refl 8981
law 9021
subst 9003 7362 289 9020 9022
subst 8985 8986 8978 9001 9023
spec 5337 289 8967
subst 8977 8981 8978 9024 9025
subst 8977 8978 8790 8979 9026
* 289 193
* 5334 6
= 9029 5335
refl 9028
law 9031
subst 9030 193 289 7833 9032
* 1 6
= 8604 9034
refl 8601
law 9036
subst 9035 193 289 7833 9037
subst 8974 9028 8975 9033 9038
subst 8974 8975 8790 9027 9039
refl 8971
law 9041
subst 8973 8601 8790 9040 9042
* 1 8604
= 8605 9044
refl 8602
law 9046
subst 9045 193 289 7833 9047
subst 8787 8971 8791 9043 9048
subst 8787 8791 8599 8970 9049
refl 8603
law 9051
subst 8786 8602 8599 9050 9052
subst 8608 8768 8609 8785 9053
subst 8608 8609 8600 8767 9054
subst 8607 8603 8600 9055 9052
+ 51 289
+ 51 8788
* 9057 9058
+ 51 5334
+ 51 8792
* 9060 9061
= 9062 1
+ 1 8797
+ 51 9064
+ 9058 9065
+ 5 8799
+ 51 9067
+ 9061 9068
= 9069 1
+ 8788 9065
+ 51 9071
+ 8792 9068
+ 51 9073
= 9074 289
= 9073 1
+ 8584 9065
+ 1 9077
+ 397 9068
+ 5 9079
= 9080 8
= 9079 1
+ 8584 9064
+ 51 9083
+ 397 9067
+ 51 9085
= 9086 289
= 9085 1
spec 8821 8797 8822
subst 9088 8815 8597 8826 9089
refl 9084
law 9091
subst 9087 9083 8597 9090 9092
spec 8657 9064 8664
subst 9082 9084 8625 9093 9094
refl 9078
law 9096
subst 9081 9077 8625 9095 9097
spec 8828 9065 8829
subst 9076 9078 8626 9098 9099
subst 9076 8626 8599 8627 9100
refl 9072
law 9102
subst 9075 9071 8599 9101 9103
+ 9061 1
+ 51 8827
= 9105 9106
spec 7217 8788 7218
spec 9107 9065 9108
subst 9070 9072 8600 9104 9109
* 51 9058
* 289 9058
+ 9111 9112
* 51 9061
* 5334 9061
+ 9114 9115
= 9116 1
+ 9058 9112
+ 9061 9115
= 9119 9105
= 9115 1
+ 1 8593
+ 9058 9122
+ 5 8610
+ 9061 9124
= 9125 1
+ 8788 9122
+ 51 9127
+ 8792 9124
+ 51 9129
= 9130 289
= 9129 1
+ 8584 9122
+ 1 9133
+ 397 9124
+ 5 9135
= 9136 8
spec 8821 8593 8822
refl 9134
law 9139
subst 9137 9133 8797 9138 9140
spec 8828 9122 8829
subst 9132 9134 9064 9141 9142
refl 9128
law 9144
subst 9131 9127 9064 9143 9145
spec 9107 9122 9108
subst 9126 9128 9065 9146 9147
* 1 9058
+ 9111 9149
* 5 9061
+ 9114 9151
= 9152 1
+ 9058 9149
+ 9061 9151
= 9155 9105
= 9151 1
+ 52 8870
+ 5166 8872
= 9159 1
+ 1 8870
+ 5 8872
= 9162 8
refl 9161
law 9164
subst 9163 8870 8593 8879 9165
+ 1 8872
= 9159 9167
refl 9158
law 9169
subst 9168 52 1 5228 9170
subst 9160 9161 9122 9166 9171
spec 5235 8788 5236
subst 9157 9158 9122 9172 9173
refl 9154
law 9175
subst 9156 9149 9122 9174 9176
+ 1 9151
= 9152 9178
= 9114 1
+ 7342 8911
+ 7342 8913
= 9182 1
+ 51 8911
+ 51 8913
= 9185 289
refl 9184
law 9187
subst 9186 8911 8788 8940 9188
= 9182 8944
refl 9181
law 9191
subst 9190 7342 51 7357 9192
subst 9183 9184 9058 9189 9193
spec 7364 8788 7365
subst 9180 9181 9058 9194 9195
refl 9150
law 9197
subst 9179 9111 9058 9196 9198
subst 9153 9154 9123 9177 9199
spec 5337 9058 8967
subst 9121 9150 9123 9200 9201
subst 9121 9123 9065 9148 9202
refl 9118
law 9204
subst 9120 9112 9065 9203 9205
+ 1 9115
= 9116 9207
refl 9113
law 9209
subst 9208 9111 9058 9196 9210
subst 9117 9118 9066 9206 9211
* 9060 1
+ 55 5335
= 9213 9214
spec 5338 289 5339
spec 9215 9058 9216
subst 9063 9113 9066 9212 9217
subst 9063 9066 8600 9110 9218
* 193 1
s 9220
* 9057 9221
* 9060 8590
= 9223 9213
= 8590 1
+ 8788 51
+ 8792 51
= 9227 1
+ 51 8584
+ 1 9229
spec 6667 8584 6669
+ 8584 51
+ 1 9232
+ 397 51
+ 5 9234
= 9235 8
= 8655 8992
spec 15 8584 968
spec 9237 51 9238
refl 9233
law 9240
subst 9236 9232 9229 9239 9241
spec 8828 51 8829
subst 9228 9233 9230 9242 9243
subst 9228 9230 9058 9231 9244
s 8788
= 1 9227
+ 8788 0
s 9248
+ 8792 0
s 9250
= 9251 193
add0 8788
law 9253
refl 9249
law 9255
subst 9252 9248 8788 9254 9256
addS 8788 0
law 9258
subst 9228 9249 9246 9257 9259
refl 9226
law 9261
subst 9247 9226 9246 9260 9262
= 8590 193
= 8589 1
* 289 1
* 5334 5
= 9267 1
+ 55 8584
+ 218 397
= 9270 8992
refl 9269
law 9272
subst 9271 55 1 5737 9273
spec 5337 1 8967
subst 9268 9269 8788 9274 9275
= 8589 64
refl 9220
law 9278
subst 9277 193 289 7833 9279
subst 9265 9266 8788 9276 9280
refl 9221
law 9282
subst 9264 9220 8788 9281 9283
subst 9225 9246 9226 9263 9284
subst 9225 9226 9058 9245 9285
refl 9222
law 9287
subst 9224 9221 9058 9286 9288
* 1 8590
= 8591 9290
s 193
= 1873 1
+ 289 51
+ 5334 51
= 9295 1
+ 51 7814
+ 51 7782
= 9298 289
refl 9297
law 9300
subst 9299 7814 289 7816 9301
spec 7216 51 7810
subst 9296 9297 9057 9302 9303
s 289
= 1 9295
+ 289 0
s 9307
+ 5334 0
s 9309
= 9310 193
add0 289
law 9312
refl 9308
law 9314
subst 9311 9307 289 9313 9315
addS 289 0
law 9317
subst 9296 9308 9305 9316 9318
refl 9294
law 9320
subst 9306 9294 9305 9319 9321
= 1873 193
refl 9292
law 9324
subst 9323 193 289 7833 9325
subst 9293 9305 9294 9322 9326
subst 9293 9294 9057 9304 9327
* 9292 9221
refl 9329
law 9330
subst 9291 9292 9057 9328 9331
subst 8592 9222 9059 9289 9332
subst 8592 9059 8600 9219 9333
subst 8592 8600 8603 9056 9334
subst 8587 193 5 8588 9335
mp 8580 8581 9336
intro 9337
mp 8577 968 9338
intro 9339
gen 9340
mp 196 8570 9341
intro 9342
dne 9343
intro 9344
gen 9345
mp 405 8568 9346
intro 9347
spec 198 1 968
= 0 1
imp 9350 89
imp 302 9351
spec 189 0 968
spec 9352 1 9353
mp 302 9354 968
subst 3922 1 0 968 4045
mp 9350 9355 9356
intro 9357
mp 192 9349 9358
intro 9359
gen 9360
mp 396 9348 9361
intro 9362
imp 383 89
all 9364
= 3707 17
imp 9366 89
all 9367
imp 9368 89
imp 9369 89
imp 673 9370
imp 9371 89
imp 9372 89
all 9373
imp 9374 89
* 193 5
spec 373 9376 968
spec 9375 17 9377
imp 681 89
all 9379
imp 9380 89
spec 9379 1 968
imp 3714 681
* 438 1
+ 9384 5
= 9385 569
imp 9386 89
all 9387
imp 9388 89
imp 9389 89
imp 1241 9390
imp 9391 89
imp 9392 1250
all 9393
= 376 576
imp 9395 89
all 9396
imp 9397 89
imp 9398 89
imp 242 9399
imp 9400 89
= 576 244
imp 9402 89
all 9403
imp 9404 89
imp 9405 89
imp 242 9406
imp 9407 89
imp 9401 9408
all 9409
all 9410
spec 387 112 968
spec 9411 17 9412
spec 9394 5 9413
spec 9383 1 9414
mp 383 9415 968
mp 251 9382 9416
intro 9417
mp 9381 968 9418
intro 9419
gen 9420
mp 9365 9378 9421
intro 9422
dne 9423
gen 9424
gen 9425
gen 9426
mp 394 9363 9427
intro 9428
mp 382 968 3853
intro 9430
dne 9431
mp 242 968 9432
mp 380 968 968
intro 9434
intro 9435
mp 382 968 9436
intro 9437
dne 9438
spec 521 1 968
= 252 1
= 1 3866
subst 9442 376 127 968 3877
subst 9441 376 244 3878 9443
mp 245 9440 9444
intro 9445
mp 523 968 9446
intro 9447
gen 9448
mp 379 9439 9449
intro 9450
dne 9451
mp 248 9433 9452
intro 9453
intro 9454
gen 9455
gen 9456
gen 9457
gen 9458
mp 388 9429 9459
intro 9460
= 362 168
imp 9462 89
all 9463
imp 9464 89
imp 9465 89
imp 360 9466
imp 9467 89
imp 9468 89
all 9469
imp 9470 89
imp 372 9471
all 9472
= 7 168
imp 9474 89
all 9475
imp 9476 89
+ 8571 5
= 9478 0
imp 9479 89
all 9480
imp 9481 89
imp 9482 89
imp 9477 9483
imp 9484 89
imp 9485 89
all 9486
imp 9487 89
ind 372
+ 58 0
= 9490 0
imp 9491 89
all 9492
imp 9493 89
imp 9494 89
imp 293 9495
imp 9496 89
spec 9486 0 968
mp 293 968 7747
* 193 0
+ 9500 0
= 9501 0
spec 9492 0 968
* 6 0
+ 9504 0
= 9505 1
mul0 193
law 9507
add0 9500
law 9509
subst 9506 9500 0 9508 9510
mp 9502 9503 9511
intro 9512
mp 9494 9499 9513
intro 9514
mp 9497 9498 9515
intro 9516
mp 9488 9489 9517
+ 628 5
= 9519 356
imp 9520 89
all 9521
imp 9522 89
imp 9523 89
imp 6836 9524
imp 9525 89
imp 9526 89
all 9527
imp 9528 89
mp 366 968 968
intro 9530
intro 9531
mp 368 968 9532
intro 9533
dne 9534
+ 3918 5
= 9536 618
imp 9537 89
all 9538
imp 9539 89
imp 9540 89
imp 6927 9541
imp 9542 89
imp 9543 89
all 9544
imp 9545 89
= 6 356
imp 9547 89
= 1552 618
imp 9549 89
all 9550
imp 9551 89
+ 628 168
= 9553 356
imp 9554 89
all 9555
imp 9556 89
imp 9557 89
imp 9552 9558
imp 9559 89
spec 9544 6 968
imp 7781 89
= 1558 5
imp 9563 89
all 9564
imp 9565 89
imp 9562 9566
imp 1604 9567
spec 210 6 968
spec 9568 356 9569
mp 3015 9570 968
mp 9548 9571 968
mp 9552 968 9572
+ 361 6
= 9574 168
spec 9555 1 968
+ 625 168
= 9577 1
s 362
s 3900
= 9580 193
refl 9579
law 9582
subst 9581 362 17 968 9583
addS 361 5
law 9585
subst 9578 9579 168 9584 9586
mp 9575 9576 9587
intro 9588
mp 9557 9573 9589
intro 9590
mp 9560 9561 9591
intro 9592
mp 9546 968 9593
intro 9594
+ 628 0
= 9596 356
imp 9597 89
all 9598
imp 9599 89
imp 9600 89
imp 4682 9601
imp 9602 89
spec 9544 0 968
spec 293 112 968
mp 4682 968 9605
* 356 193
+ 9607 0
= 9608 168
spec 9598 193 968
+ 4350 0
= 9611 1
+ 361 356
= 4191 1
+ 64 1
+ 64 168
= 9615 9616
= 1 618
= 1 168
refl 6
law 9620
subst 9619 6 356 968 9621
refl 356
law 9623
subst 9618 356 6 9622 9624
+ 58 6
refl 9626
law 9627
subst 9617 6 356 9625 9628
subst 9614 9574 168 9587 9629
mulS 356 1
law 9631
add0 9607
law 9633
subst 9612 9607 9613 9632 9634
subst 9612 9613 168 9630 9635
mp 9609 9610 9636
intro 9637
mp 9600 9606 9638
intro 9639
mp 9603 9604 9640
intro 9641
mp 9546 968 9642
intro 9643
mp 9548 9595 9644
intro 9645
dne 9646
mp 9546 968 9647
intro 9648
gen 9649
mp 365 9535 9650
intro 9651
dne 9652
intro 9653
mp 368 968 4080
intro 9655
dne 9656
mp 360 9654 9657
mp 9529 968 9658
intro 9659
gen 9660
mp 371 968 9661
intro 9662
dne 9663
intro 9664
gen 9665
mp 9473 9518 9666
gen 9667
mp 374 9461 9668
intro 9669
= 8 356
imp 9671 89
all 9672
imp 9673 89
imp 9674 341
imp 302 9675
all 9676
imp 9677 345
imp 9678 89
imp 9679 89
imp 302 9680
imp 9681 89
imp 9682 89
all 9683
imp 9684 89
imp 353 9685
all 9686
= 8 0
imp 9688 89
all 9689
imp 9690 89
imp 9691 341
imp 302 9692
all 9693
imp 9694 200
imp 9695 89
imp 9696 89
imp 302 9697
imp 9698 89
imp 9699 89
all 9700
imp 9701 89
ind 353
= 59 168
imp 9704 89
all 9705
imp 9706 89
imp 9691 9707
imp 302 9708
all 9709
imp 102 89
imp 9710 9711
imp 9712 89
imp 9713 89
imp 293 9714
imp 9715 89
spec 9700 193 968
= 289 0
imp 9718 89
all 9719
imp 9720 89
spec 181 0 968
imp 108 302
imp 298 9723
all 9724
spec 125 51 968
spec 9725 1 9726
spec 9724 0 9727
mp 302 9728 968
mp 9691 9729 968
mp 9721 9722 9730
intro 9731
dne 9732
intro 9733
intro 9734
gen 9735
mp 9710 968 9736
mp 102 9737 3689
intro 9738
mp 9713 9499 9739
intro 9740
mp 9716 9717 9741
intro 9742
mp 9702 9703 9743
= 8 618
imp 9745 89
all 9746
imp 9747 89
imp 9748 341
imp 302 9749
all 9750
imp 692 89
imp 9751 9752
imp 9753 89
imp 9754 89
imp 302 9755
imp 9756 89
imp 9757 89
all 9758
imp 9759 89
* 5 168
= 289 9761
imp 9762 89
all 9763
imp 9764 89
* 17 356
= 59 9766
imp 9767 89
all 9768
imp 9769 89
imp 9674 9770
imp 302 9771
all 9772
= 113 9761
imp 9774 89
all 9775
imp 9776 89
imp 9777 89
imp 9773 9778
imp 9779 89
imp 9780 89
imp 9765 9781
imp 9782 89
spec 9758 9034 968
= 289 168
imp 9785 89
all 9786
imp 9787 89
spec 309 1 968
spec 308 6 9789
mp 302 9790 968
spec 293 5 968
mp 9788 9791 9792
mp 9765 968 9793
imp 9619 89
= 70 112
imp 9796 89
all 9797
imp 9798 89
= 70 148
imp 9800 89
all 9801
imp 9802 89
imp 9799 9803
spec 322 1 968
spec 321 5 9805
spec 9804 168 9806
imp 421 473
imp 302 9808
spec 9809 1 968
mp 302 9810 968
spec 324 17 7050
spec 209 168 4456
mp 9674 9813 968
mp 9795 9814 968
mp 360 9812 9815
mp 337 9811 9816
mp 341 9807 9817
mp 9770 968 9818
intro 9819
= 64 9761
spec 9768 5 968
= 1029 9766
subst 3922 1 168 968 4045
* 1 356
= 361 9825
spec 66 168 968
spec 9826 5 9827
subst 9823 168 1 9824 9828
mp 9821 9822 9829
intro 9830
mp 9770 968 9831
intro 9832
mp 9795 9820 9833
intro 9834
dne 9835
intro 9836
intro 9837
gen 9838
mp 9773 968 9839
= 8 9761
imp 9841 89
all 9842
imp 9843 89
spec 2789 1 2790
spec 4623 9034 9845
mp 121 9846 968
spec 332 1 968
spec 331 6 9848
mp 9788 9849 9792
mp 9844 9847 9850
mp 9777 9840 9851
intro 9852
mp 9780 9794 9853
intro 9854
mp 9783 9784 9855
intro 9856
intro 9857
mp 121 968 968
intro 9859
intro 9860
mp 346 968 9861
intro 9862
dne 9863
mp 121 9858 9864
intro 9865
mp 344 968 968
intro 9867
intro 9868
mp 346 968 9869
intro 9870
dne 9871
mp 344 9866 9872
intro 9873
mp 347 968 968
intro 9875
intro 9876
mp 349 968 9877
intro 9878
dne 9879
mp 347 9874 9880
intro 9881
mp 349 968 2972
intro 9883
dne 9884
mp 302 9882 9885
intro 9886
mp 350 9887 968
mp 9760 968 9888
intro 9889
gen 9890
mp 352 968 9891
intro 9892
dne 9893
intro 9894
gen 9895
mp 9687 9744 9896
gen 9897
mp 355 9670 9898
intro 9899
+ 5169 1
= 9901 69
imp 9902 89
all 9903
imp 9904 89
= 25 5169
imp 9906 89
all 9907
imp 9908 89
= 113 6019
imp 9910 89
all 9911
imp 9912 89
+ 6019 1
= 9914 5
imp 9915 89
all 9916
imp 9917 89
imp 9918 121
imp 9913 9919
spec 4624 5166 4625
spec 9920 59 9921
= 5 5166
spec 4463 5166 4464
= 1 5169
refl 5166
law 9926
subst 9925 5166 5 5192 9927
mp 9923 9924 9928
mp 9909 9922 9929
= 9914 148
imp 9931 89
all 9932
imp 9933 89
imp 302 9934
imp 6858 9935
= 147 6030
imp 9937 89
all 9938
imp 9939 89
imp 108 9940
imp 4674 9941
all 9942
= 2504 112
imp 9944 89
all 9945
imp 9946 89
* 252 17
+ 9948 1
= 9949 148
imp 9950 89
all 9951
imp 9952 89
imp 108 9953
imp 9947 9954
all 9955
all 9956
spec 157 5 968
spec 9957 5 9958
spec 9943 51 9959
spec 9936 1 9960
mp 3007 9961 3009
mp 302 9962 968
mp 9905 9930 9963
intro 9964
gen 9965
gen 9966
mp 333 9900 9967
intro 9968
+ 7784 1
= 9970 7782
imp 9971 89
all 9972
imp 9973 89
= 5898 18
imp 9975 89
all 9976
imp 9977 89
imp 9978 4621
all 9979
spec 166 5 968
spec 9980 1 9981
spec 164 51 9982
= 169 7782
imp 9984 89
all 9985
imp 9986 89
= 9970 168
imp 9988 89
all 9989
imp 9990 89
+ 6182 1
= 9992 356
imp 9993 89
all 9994
imp 9995 89
= 9992 5
imp 9997 89
all 9998
imp 9999 89
imp 1604 10000
imp 9996 10001
+ 5347 1
= 10003 17
imp 10004 89
all 10005
imp 10006 89
= 10003 5
imp 10008 89
all 10009
imp 10010 89
imp 108 10011
imp 10007 10012
all 10013
spec 125 7782 968
spec 10014 6 10015
spec 10002 7814 10016
= 7782 6
imp 7786 10000
spec 110 7782 968
spec 10019 6 10020
subst 9619 6 5334 7803 9621
subst 7786 5334 6 10022 7783
mp 10018 10021 10023
mp 9991 10017 10024
= 7 7782
imp 10026 89
all 10027
imp 10028 89
= 722 168
imp 10030 89
all 10031
imp 10032 89
imp 186 1604
imp 10033 10034
spec 3070 193 3071
spec 10035 7814 10036
mp 173 10037 968
= 193 7814
imp 7813 186
spec 110 193 968
spec 10040 7814 10041
subst 7817 7814 289 7816 7831
subst 7813 289 7814 10043 7833
mp 10039 10042 10044
mp 10029 10038 10045
mp 9987 10025 10046
mp 9974 9983 10047
intro 10048
gen 10049
gen 10050
mp 326 9969 10051
intro 10052
= 5678 406
imp 10054 89
all 10055
imp 10056 89
* 112 64
= 10058 69
spec 10055 64 968
* 127 5831
= 10061 1
* 311 5
* 6030 17
= 10064 1029
refl 10063
law 10066
subst 10065 311 17 968 10067
= 1 10064
spec 6539 1 6540
spec 6065 5 10070
subst 10069 10063 10058 10071 10067
subst 10062 10063 69 10068 10072
mp 10059 10060 10073
intro 10074
mp 10057 968 10075
intro 10076
gen 10077
mp 314 968 10078
intro 10079
dne 10080
intro 10081
gen 10082
gen 10083
gen 10084
mp 323 10053 10085
intro 10086
+ 7342 1
= 10088 69
imp 10089 89
all 10090
imp 10091 89
= 289 7342
imp 10093 89
all 10094
imp 10095 89
= 10088 5
imp 10097 89
all 10098
imp 10099 89
imp 10100 302
imp 10096 10101
spec 9725 7342 9726
spec 10102 59 10103
= 51 7342
= 51 1
imp 10106 302
spec 110 51 968
spec 10107 7342 10108
= 1 7342
refl 7342
law 10111
subst 10110 7342 51 7357 10112
mp 10105 10109 10113
mp 10096 10104 10114
= 10088 148
imp 10116 89
all 10117
imp 10118 89
imp 302 10119
imp 550 10120
= 4693 6030
imp 10122 89
all 10123
imp 10124 89
imp 108 10125
imp 417 10126
all 10127
spec 4708 5 4709
spec 10128 51 10129
spec 10121 1 10130
mp 298 10131 968
mp 302 10132 968
mp 10092 10115 10133
intro 10134
intro 10135
gen 10136
gen 10137
mp 310 10087 10138
intro 10139
imp 97 293
spec 175 0 968
spec 10141 1 10142
mp 97 10143 6818
gen 10144
mp 294 10140 10145
intro 10146
= 51 225
imp 10148 89
all 10149
imp 10150 89
imp 10151 89
imp 223 10152
imp 10153 89
= 51 244
imp 10155 89
all 10156
imp 10157 89
imp 10158 89
imp 242 10159
imp 10160 89
s 6327
+ 10162 1
= 10163 258
imp 10164 89
all 10165
imp 10166 89
+ 263 6327
= 51 10168
imp 10169 89
all 10170
imp 10171 89
imp 10172 89
imp 10167 10173
imp 10174 89
imp 10161 10175
imp 236 10176
all 10177
all 10178
imp 10154 89
imp 10179 10180
imp 10181 89
imp 10182 89
imp 10154 10183
imp 10184 89
imp 10185 89
all 10186
imp 10187 89
spec 285 51 968
s 7342
= 217 10190
imp 10191 89
all 10192
imp 10193 89
* 1 10190
+ 10195 51
= 51 10196
imp 10197 89
all 10198
imp 10199 89
imp 10200 89
imp 10194 10201
imp 10202 89
* 168 51
s 10204
= 7 10205
imp 10206 89
all 10207
imp 10208 89
* 1 10205
+ 10210 5
= 51 10211
imp 10212 89
all 10213
imp 10214 89
imp 10215 89
imp 10209 10216
imp 10217 89
s 5807
+ 10219 1
* 256 51
s 10221
= 10220 10222
imp 10223 89
all 10224
imp 10225 89
* 1 10222
+ 10227 5807
= 51 10228
imp 10229 89
all 10230
imp 10231 89
imp 10232 89
imp 10226 10233
imp 10234 89
imp 10218 10235
imp 236 10236
all 10237
all 10238
imp 10203 89
imp 10239 10240
imp 10241 89
imp 10242 89
imp 10203 10243
imp 10244 89
spec 10186 51 968
+ 216 0
= 10247 10190
spec 10192 0 968
= 10247 1
+ 51 51
= 1 10190
= 10190 1
= 1 10251
= 10251 1
+ 51 0
s 10256
= 10257 193
add0 51
law 10259
refl 10257
law 10261
subst 10258 10256 51 10260 10262
addS 51 0
law 10264
subst 10255 10257 216 10263 10265
refl 10251
law 10267
subst 10254 10251 216 10266 10268
= 10190 193
refl 10190
law 10271
subst 10270 7342 51 7357 10272
subst 10253 216 10251 10269 10273
subst 10252 10190 10251 10274 10272
+ 10251 0
add0 10251
law 10277
= 10247 7819
refl 10247
law 10280
subst 10279 216 10251 10269 10281
subst 10250 10276 10251 10278 10282
subst 10250 10251 10190 10275 10283
mp 10248 10249 10284
intro 10285
mp 10194 968 10286
* 0 10190
+ 10288 51
= 51 10289
spec 10198 0 968
= 1 10289
= 10289 1
+ 0 51
spec 3 51 968
= 10289 7814
= 10288 1
* 0 10251
spec 49 10251 968
= 10288 48
refl 10288
law 10301
subst 10300 10190 10251 10274 10302
subst 10297 10298 0 10299 10303
refl 10289
law 10305
subst 10296 10288 0 10304 10306
subst 10293 10294 51 10295 10307
subst 10292 10289 51 10308 10306
mp 10290 10291 10309
intro 10310
mp 10200 10287 10311
intro 10312
mp 10203 968 10313
mp 10239 968 3083
mp 10203 10315 10313
intro 10316
mp 10242 10314 10317
intro 10318
mp 10245 10246 10319
intro 10320
mp 10188 10189 10321
intro 10322
gen 10323
mp 288 10147 10324
intro 10325
spec 3070 1 3071
spec 6812 5 10327
spec 1854 1 1855
mp 108 10329 968
mp 187 10330 968
mp 186 10328 10331
mp 204 10332 968
mp 3052 3053 10333
intro 10334
dne 10335
intro 10336
intro 10337
gen 10338
gen 10339
mp 215 10326 10340
intro 10341
mp 192 9349 968
= 619 112
imp 10344 89
all 10345
imp 10346 89
spec 10345 1 968
+ 618 5
= 10349 1
= 1 133
refl 135
law 10352
subst 10351 135 17 968 10353
subst 4985 17 135 10354 4992
= 10349 128
+ 51 2796
+ 112 193
+ 127 6
= 1 10359
= 10359 1
+ 112 289
+ 127 5334
= 10363 1
+ 51 113
+ 51 2594
= 10366 289
spec 5571 1 5572
refl 10365
law 10369
subst 10367 113 2796 10368 10370
+ 127 289
+ 51 128
= 10372 10373
spec 5583 51 5584
spec 10374 1 10375
subst 10364 10365 10357 10371 10376
= 10359 128
refl 10358
law 10379
subst 10378 193 289 7833 10380
subst 10361 10362 10357 10377 10381
subst 10360 10358 10357 10382 10380
+ 5974 1
+ 5315 5
= 10385 1
+ 5315 1
= 10387 10373
spec 7217 112 7218
spec 10388 1 10389
subst 10386 10365 10357 10371 10390
= 10349 13
refl 722
law 10393
subst 10392 356 5974 6200 10394
subst 10350 10384 10357 10391 10395
subst 10350 10357 10358 10383 10396
subst 10356 193 5 8588 10397
subst 10350 135 17 10355 10398
mp 6807 10348 10399
intro 10400
mp 10347 968 10401
intro 10402
gen 10403
mp 196 10343 10404
intro 10405
dne 10406
mp 6810 968 10407
intro 10408
= 112 1
= 112 113
= 1 6186
refl 7789
law 10413
subst 10412 7789 17 8205 10414
subst 10411 0 1 9356 10415
subst 10410 25 5 968 10416
mp 37 968 10417
intro 10418
dne 10419
mp 6810 968 10420
intro 10421
mp 192 10409 10422
intro 10423
dne 10424
mp 6810 968 10425
intro 10426
gen 10427
mp 107 968 10428
intro 10429
dne 10430
intro 10431
intro 10432
gen 10433
gen 10434
mp 211 10342 10435
intro 10436
imp 186 89
= 8 168
imp 10439 89
all 10440
imp 10441 89
imp 10438 10442
all 10443
imp 206 10444
all 10445
imp 97 89
imp 10447 9691
all 10448
ind 206
mp 97 968 6818
intro 10451
dne 10452
intro 10453
gen 10454
mp 10449 10450 10455
= 25 356
imp 10457 89
all 10458
imp 10459 89
spec 175 1 968
spec 174 17 10461
imp 9752 421
spec 10463 1 968
= 619 6
imp 10465 89
all 10466
imp 10467 89
imp 692 10468
spec 175 17 968
spec 10469 1 10470
mp 121 10471 968
subst 3067 193 5 8588 10472
mp 6810 968 10473
intro 10474
mp 345 10464 10475
mp 337 10462 10476
subst 9748 193 5 8588 10477
mp 10460 968 10478
intro 10479
gen 10480
mp 196 10343 10481
intro 10482
dne 10483
mp 10442 968 10484
intro 10485
spec 97 6 968
subst 9674 0 1 9356 10487
mp 10442 968 10488
intro 10489
mp 192 10486 10490
intro 10491
dne 10492
intro 10493
gen 10494
intro 10495
gen 10496
mp 10446 10456 10497
mp 207 10437 10498
intro 10499
= 193 0
imp 10501 89
= 6 193
imp 10503 89
all 10504
imp 10505 89
imp 10502 10506
imp 198 10507
all 10508
= 0 0
imp 10510 89
= 0 193
imp 10512 89
all 10513
imp 10514 89
imp 10511 10515
ind 198
refl 0
law 10518
mp 10510 968 10519
intro 10520
dne 10521
intro 10522
mp 10516 10517 10523
= 193 193
spec 10504 1 968
refl 193
law 10527
mp 10525 10526 10528
intro 10529
intro 10530
intro 10531
gen 10532
mp 10509 10524 10533
mp 199 10500 10534
intro 10535
mp 186 10328 968
spec 110 1 968
spec 109 5 10538
subst 1889 5 1 968 1891
mp 3922 10539 10540
mp 204 10537 10541
mp 3052 3053 10542
intro 10543
intro 10544
gen 10545
gen 10546
mp 190 10536 10547
intro 10548
nz 1
law 10550
+ 5 193
= 10552 7787
+ 1 6
= 10554 7819
= 6 0
imp 10555 10556
+ 1 168
= 10558 13
= 168 5
imp 10559 10560
all 10561
spec 46 193 968
spec 10562 0 10563
spec 10557 5 10564
+ 17 6
= 10566 1
= 1 7789
refl 7787
law 10569
subst 10568 7787 5 7793 10570
subst 7765 5 7787 10571 968
+ 17 5334
= 10573 1
+ 17 289
= 10575 7775
spec 5425 51 5426
spec 10576 1 10577
subst 10574 6666 7762 7773 10578
= 10566 25
refl 10552
law 10581
subst 10580 193 289 7833 10582
subst 10567 6665 7762 10579 10583
subst 10567 7762 7 7808 10584
subst 10567 7 7787 10572 10585
mp 10553 10565 10586
mp 10501 10551 10587
mp 89 968 10588
intro 10589
gen 10590
mp 179 968 10591
intro 10592
dne 10593
intro 10594
gen 10595
mp 182 10549 10596
intro 10597
spec 10031 1 968
+ 356 5
= 10600 193
= 1 135
refl 25
law 10603
subst 10602 25 5 968 10604
subst 1889 5 25 10605 1891
= 10600 1
+ 51 42
s 25
s 135
= 1 10610
= 10610 1
+ 42 51
+ 5 112
+ 10614 51
= 10615 1
+ 1 7766
spec 6667 17 6669
+ 1 7784
+ 5 6182
= 10620 8
refl 10619
law 10622
subst 10621 7784 7766 8200 10623
+ 10614 1
= 10625 5423
spec 22 17 5115
spec 10626 51 10627
subst 10616 10619 10617 10624 10628
subst 10616 10617 10608 10618 10629
s 42
= 1 10615
+ 42 0
s 10633
+ 10614 0
s 10635
= 10636 193
add0 42
law 10638
refl 10634
law 10640
subst 10637 10633 42 10639 10641
addS 42 0
law 10643
subst 10616 10634 10631 10642 10644
refl 10613
law 10646
subst 10632 10613 10631 10645 10647
= 10610 193
spec 2797 1 2798
refl 10609
law 10651
subst 10649 25 42 10650 10652
subst 10612 10631 10613 10648 10653
subst 10612 10613 10608 10630 10654
subst 10611 10609 10608 10655 10652
+ 5974 5
= 10657 1
+ 51 135
= 10659 289
refl 7775
law 10661
subst 10660 25 42 10650 10662
= 10384 10365
spec 7217 17 7218
spec 10664 1 10665
subst 10658 7775 10608 10663 10666
= 10600 13
refl 169
law 10669
subst 10668 168 7766 8215 10670
subst 10607 7774 10608 10667 10671
subst 10607 10608 10609 10656 10672
subst 10601 25 5 10606 10673
mp 170 10599 10674
intro 10675
mp 10033 968 10676
intro 10677
gen 10678
mp 107 968 10679
intro 10680
dne 10681
intro 10682
gen 10683
gen 10684
mp 176 10598 10685
intro 10686
spec 130 1 968
+ 113 5
= 10689 18
= 5898 113
= 2594 112
imp 10691 10692
= 2443 8
= 2442 5
imp 10694 10695
all 10696
spec 40 113 968
spec 10697 17 10698
spec 10693 5 10699
+ 2594 17
= 10701 1
+ 1 10614
+ 133 5
= 1 10704
= 10704 1
+ 17 127
+ 10707 5
= 10708 1
+ 5 2796
spec 32 112 5441
+ 17 2594
= 10712 25
refl 5423
law 10714
subst 10713 113 2796 10368 10715
+ 10707 1
+ 17 128
= 10717 10718
spec 5072 112 5073
spec 10719 1 10720
subst 10709 5423 10710 10716 10721
subst 10709 10710 10703 10711 10722
= 10704 13
spec 5571 5 5572
refl 159
law 10726
subst 10724 135 10614 10725 10727
subst 10706 10625 10703 10723 10728
subst 10705 159 10703 10729 10727
+ 2796 5
+ 5 127
+ 10732 17
= 10733 1
+ 1 135
+ 5 133
= 10736 8
refl 10735
law 10738
subst 10737 135 10614 10725 10739
+ 10732 1
= 10741 5592
spec 22 112 5115
spec 10742 5 10743
subst 10734 10735 10703 10740 10744
= 10701 42
refl 10689
law 10747
subst 10746 113 2796 10368 10748
subst 10702 10731 10703 10745 10749
subst 10702 10703 159 10730 10750
subst 10702 159 18 968 10751
mp 10690 10700 10752
mp 114 10688 10753
intro 10754
mp 132 968 10755
intro 10756
gen 10757
mp 162 968 10758
intro 10759
dne 10760
intro 10761
gen 10762
gen 10763
gen 10764
mp 167 10687 10765
intro 10766
* 252 112
+ 10768 1
= 10769 146
imp 10770 89
all 10771
imp 10772 89
* 569 127
+ 10774 1
= 10775 10768
imp 10776 89
all 10777
imp 10778 89
+ 5807 5678
+ 10768 10780
= 10781 146
spec 10777 10780 968
+ 1297 64
+ 10774 10784
= 10785 6323
= 1 4954
refl 532
law 10788
subst 10787 532 127 968 10789
subst 3868 127 532 10790 3870
* 4954 5
+ 1297 10792
+ 10774 10793
* 4954 1
= 10794 10795
= 1 2594
refl 113
law 10798
subst 10797 113 17 968 10799
subst 4985 17 113 10800 4992
= 10794 1
+ 5807 854
+ 4998 10803
+ 64 10804
* 532 113
* 4954 2594
= 1 10807
= 10807 1
+ 5 252
* 10810 2796
+ 17 569
* 10812 10732
= 10813 1
+ 64 5807
+ 4998 854
+ 10815 10816
+ 5831 1297
+ 921 1172
+ 10818 10819
= 10820 1
+ 5807 10816
+ 64 10822
+ 1297 10819
+ 5831 10824
= 10825 5849
+ 1297 5042
+ 921 7202
= 10827 10828
spec 8259 4998 8260
spec 10829 854 10830
refl 10823
law 10832
subst 10826 10822 10804 10831 10833
+ 10818 1
+ 5831 7202
= 10835 10836
spec 5965 5807 5966
spec 10837 10816 10838
subst 10821 10823 10805 10834 10839
* 5 2796
* 252 2796
+ 10841 10842
* 17 10732
* 569 10732
+ 10844 10845
= 10846 1
+ 10815 10842
+ 10818 10845
= 10849 10835
= 10845 1
+ 5331 10768
+ 5651 10774
= 10853 1
+ 4998 10768
+ 921 10774
= 10856 5042
spec 5658 112 5659
refl 10855
law 10859
subst 10857 10768 854 10858 10860
+ 1 10774
= 10853 10862
refl 10852
law 10864
subst 10863 5331 4998 5660 10865
subst 10854 10855 10816 10861 10866
* 569 8
+ 5651 5657
= 10868 10869
* 576 8
* 576 5
+ 10872 8403
= 10871 10873
all 10874
spec 74 252 968
spec 10875 1 10876
spec 10870 112 10877
subst 10851 10852 10816 10867 10878
refl 10848
law 10880
subst 10850 10842 10816 10879 10881
+ 1 10845
= 10846 10883
= 10844 1
+ 59 5807
+ 69 1297
= 10887 8079
refl 10886
law 10889
subst 10888 59 64 7262 10890
spec 5183 1 5184
spec 72 112 10892
subst 10885 10886 10815 10891 10893
refl 10843
law 10895
subst 10884 10841 10815 10894 10896
subst 10847 10848 10817 10882 10897
* 10812 1
+ 70 5657
= 10899 10900
* 135 1
+ 311 59
= 10902 10903
all 10904
spec 80 5 968
spec 10905 252 10906
spec 10901 2796 10907
subst 10814 10843 10817 10898 10908
subst 10814 10817 10805 10840 10909
* 10810 113
* 10812 2594
= 10912 10899
refl 10911
law 10914
subst 10913 113 2796 10368 10915
* 1 2594
= 10807 10917
spec 5277 5 5278
refl 10806
law 10920
subst 10918 532 10810 10919 10921
subst 10809 10911 10811 10916 10922
subst 10809 10811 10805 10910 10923
subst 10808 10806 10805 10924 10921
+ 4998 5807
+ 64 10926
+ 854 10927
+ 921 1297
+ 5831 10929
+ 1172 10930
= 10931 1
+ 854 10926
+ 64 10933
+ 1172 10929
+ 5831 10935
= 10936 5849
= 10935 1
+ 854 5807
+ 4998 10939
+ 1172 1297
+ 921 10941
= 10942 5042
+ 1172 1
+ 1 1172
= 10944 10945
spec 15 854 968
spec 10946 5807 10947
refl 10940
law 10949
subst 10943 10939 10803 10948 10950
+ 1172 5042
+ 921 10944
= 10952 10953
+ 1207 8
+ 1207 1
+ 5 10956
= 10955 10957
all 10958
spec 34 854 968
spec 10959 4998 10960
spec 10954 5807 10961
subst 10938 10940 10804 10951 10962
refl 10934
law 10964
subst 10937 10933 10804 10963 10965
+ 1172 5849
+ 5831 10944
= 10967 10968
spec 10959 64 10960
spec 10969 10926 10970
subst 10932 10934 10805 10966 10971
* 532 1
+ 5807 10973
+ 854 10974
+ 1172 10793
= 10976 10944
= 10793 1
+ 64 4998
+ 5807 10979
+ 5831 921
+ 1297 10981
= 10982 1
+ 5807 4998
+ 64 10984
+ 1297 921
+ 5831 10986
= 10987 5849
spec 8080 4998 8081
refl 10985
law 10990
subst 10988 10984 10926 10989 10991
+ 1297 5849
= 10993 10836
spec 8259 64 8260
spec 10994 4998 10995
subst 10983 10985 10927 10992 10996
= 10793 7202
= 10792 1
* 10810 1
* 10812 5
= 11001 1
+ 59 5331
+ 69 5651
= 11004 1
+ 64 5331
+ 5831 5651
= 11007 5849
refl 11006
law 11009
subst 11008 5331 4998 5660 11010
= 11004 5664
refl 11003
law 11013
subst 11012 59 64 7262 11014
subst 11005 11006 10979 11011 11015
spec 10901 1 10907
subst 11002 11003 10979 11016 11017
= 10792 64
refl 10973
law 11020
subst 11019 532 10810 10919 11021
subst 10999 11000 10979 11018 11022
refl 10974
law 11024
subst 10998 10973 10979 11023 11025
subst 10978 10980 10927 10997 11026
refl 10975
law 11028
subst 10977 10974 10927 11027 11029
+ 1 10793
= 10794 11031
+ 10768 10974
refl 11033
law 11034
subst 11032 10768 854 10858 11035
subst 10802 10975 10928 11030 11036
subst 10802 10928 10805 10972 11037
subst 10802 10805 10806 10925 11038
subst 10796 113 17 10801 11039
subst 10786 532 127 10791 11040
mp 10782 10783 11041
intro 11042
mp 10779 968 11043
intro 11044
gen 11045
mp 116 968 11046
intro 11047
dne 11048
mp 10773 968 11049
intro 11050
gen 11051
mp 131 968 11052
intro 11053
dne 11054
intro 11055
intro 11056
gen 11057
gen 11058
gen 11059
gen 11060
mp 158 10767 11061
intro 11062
+ 252 112
+ 11064 1
= 11065 133
imp 11066 89
all 11067
imp 11068 89
+ 569 127
+ 11070 1
= 11071 11064
imp 11072 89
all 11073
imp 11074 89
+ 11064 8
= 11076 133
spec 11073 8 968
+ 11070 18
= 11079 2796
+ 4954 1
= 11079 11081
= 11079 1
+ 112 252
+ 5 11084
+ 1 11085
+ 532 113
+ 4954 2594
= 1 11088
= 11088 1
+ 10810 2796
+ 10812 10732
= 11092 1
+ 1 11084
+ 5 11094
spec 32 11084 5441
+ 252 2796
+ 5 11097
+ 569 10732
+ 17 11099
= 11100 25
= 11099 1
+ 1 11064
+ 5 11070
= 11104 8
spec 5277 112 5278
refl 11103
law 11107
subst 11105 11064 11084 11106 11108
+ 569 8
+ 5 2516
= 11110 11111
+ 576 8
+ 5 2531
= 11113 11114
all 11115
spec 34 252 968
spec 11116 1 11117
spec 11112 112 11118
subst 11102 11103 11094 11109 11119
refl 11098
law 11121
subst 11101 11097 11094 11120 11122
+ 10812 1
+ 17 2516
= 11124 11125
spec 5072 252 5073
spec 11126 2796 11127
subst 11093 11098 11095 11123 11128
subst 11093 11095 11086 11096 11129
+ 10810 113
+ 10812 2594
= 11132 11124
refl 11131
law 11134
subst 11133 113 2796 10368 11135
+ 1 2594
= 11088 11137
refl 11087
law 11139
subst 11138 532 10810 10919 11140
subst 11090 11131 11091 11136 11141
subst 11090 11091 11086 11130 11142
subst 11089 11087 11086 11143 11140
+ 11084 13
+ 127 569
+ 11146 5124
= 11147 1
+ 1 10810
+ 112 11149
+ 5 10812
+ 127 11151
= 11152 1
+ 112 10810
+ 1 11154
+ 127 10812
+ 5 11156
= 11157 8
+ 127 25
= 11159 10718
spec 5583 5 5584
spec 11160 252 11161
refl 11155
law 11163
subst 11158 11154 11085 11162 11164
spec 5593 10810 5594
subst 11153 11155 11086 11165 11166
+ 252 13
+ 112 11168
+ 569 5124
+ 127 11170
= 11171 128
= 11170 1
+ 1 532
+ 5 4954
= 11175 8
refl 11174
law 11177
subst 11176 532 10810 10919 11178
spec 11112 5 11118
subst 11173 11174 11149 11179 11180
refl 11169
law 11182
subst 11172 11168 11149 11181 11183
+ 11146 1
+ 127 2516
= 11185 11186
+ 532 1
= 11188 5580
all 11189
spec 23 112 968
spec 11190 252 11191
spec 11187 13 11192
subst 11148 11169 11150 11184 11193
subst 11148 11150 11086 11167 11194
+ 11084 8
+ 11146 18
= 11197 11185
refl 11196
law 11199
subst 11198 8 13 5383 11200
+ 1 18
= 11079 11202
refl 11076
law 11204
subst 11203 11064 11084 11106 11205
subst 11083 11196 11145 11201 11206
subst 11083 11145 11086 11195 11207
subst 11083 11086 11087 11144 11208
subst 11082 113 17 10801 11209
subst 11080 532 127 10791 11210
mp 11077 11078 11211
intro 11212
mp 11075 968 11213
intro 11214
gen 11215
mp 116 968 11216
intro 11217
dne 11218
mp 11069 968 11219
intro 11220
gen 11221
mp 131 968 11222
intro 11223
dne 11224
intro 11225
intro 11226
gen 11227
gen 11228
gen 11229
gen 11230
mp 145 11063 11231
intro 11232
= 5591 17
spec 9945 8 968
+ 252 18
= 11236 1
= 11236 13
= 1 2442
subst 11239 2594 112 968 2601
refl 112
law 11241
subst 7005 112 2594 11240 11242
+ 1 10732
+ 2442 5
= 1 11245
= 11245 1
+ 2793 5
= 11248 1
+ 5 3902
spec 32 127 5441
+ 17 532
= 11252 25
spec 5348 1 5349
refl 5592
law 11255
subst 11253 128 3902 11254 11256
+ 2793 1
+ 17 2504
= 11258 11259
spec 5072 127 5073
spec 11260 1 11261
subst 11249 5592 11250 11257 11262
subst 11249 11250 11244 11251 11263
= 11245 13
spec 5348 5 5349
refl 5898
law 11267
subst 11265 2594 10732 11266 11268
subst 11247 10741 11244 11264 11269
subst 11246 5898 11244 11270 11268
+ 127 13
+ 252 5124
= 11273 1
+ 5 2442
= 11275 8
refl 11137
law 11277
subst 11276 2594 10732 11266 11278
all 11112
spec 34 127 968
spec 11280 1 11281
spec 5582 5 11282
subst 11274 11137 11244 11279 11283
= 11236 2504
refl 5591
law 11286
subst 11285 8 13 5383 11287
subst 11237 11272 11244 11284 11288
subst 11237 11244 5898 11271 11289
subst 11238 2594 112 11243 11290
subst 11237 113 17 10801 11291
mp 11234 11235 11292
intro 11293
mp 9947 968 11294
intro 11295
gen 11296
mp 116 968 11297
intro 11298
dne 11299
mp 4621 968 11300
intro 11301
gen 11302
mp 116 968 11303
intro 11304
dne 11305
intro 11306
intro 11307
gen 11308
gen 11309
gen 11310
mp 126 11233 11311
intro 11312
= 7787 1
spec 106 0 968
= 7789 1
subst 11316 5 1 968 7793
mp 11314 11315 11317
intro 11318
intro 11319
gen 11320
gen 11321
mp 111 11313 11322
intro 11323
= 7814 193
spec 100 51 968
= 1 6
subst 11327 193 289 7833 10528
subst 7818 289 193 11328 7816
mp 11325 11326 11329
intro 11330
gen 11331
mp 103 11324 11332
intro 11333
spec 95 1 968
spec 3 1 968
mp 3 11335 11336
intro 11337
gen 11338
mp 98 11334 11339
intro 11340
= 7819 1
spec 90 0 968
mp 11342 11343 7823
intro 11344
gen 11345
mp 93 11341 11346
intro 11347
* 69 193
* 5 193
* 17 11350
= 11349 11351
imp 84 11352
all 11353
* 59 0
* 1 0
* 5 11356
= 11355 11357
ind 84
* 69 0
= 11360 1
* 5 0
* 17 0
= 11363 70
= 1 11362
mul0 1
law 11366
refl 11356
law 11368
subst 11365 11356 0 11367 11369
refl 11362
law 11371
subst 11364 0 11356 11370 11372
= 1 11363
mul0 5
law 11375
subst 11374 11362 0 11376 11372
subst 9350 11362 11357 11373 11377
mul0 59
law 11379
subst 11361 0 11357 11378 11380
mp 11358 11359 11381
* 406 6
= 11383 1
+ 82 69
* 406 5
+ 11386 406
= 11387 1
+ 83 69
+ 8510 406
= 11390 1
+ 59 5
* 17 11392
+ 69 17
* 112 11394
= 11395 311
* 17 6
= 1 11397
mulS 5 1
law 11399
refl 11350
law 11401
subst 11398 11350 11392 11400 11402
refl 11393
law 11404
subst 11396 11392 11350 11403 11405
= 1 11395
+ 69 1
* 112 11408
+ 8510 311
= 11409 11410
spec 6033 59 6034
spec 11411 5 11412
subst 11407 11393 11389 11413 11405
subst 11391 11393 11351 11406 11414
= 11387 7567
refl 11385
law 11417
subst 11416 82 83 968 11418
subst 11388 11389 11351 11415 11419
mulS 69 1
law 11421
subst 11384 11385 11351 11420 11422
intro 11423
gen 11424
mp 11354 11382 11425
gen 11426
gen 11427
mp 87 11348 11428
intro 11429
+ 112 17
* 11431 5
= 11432 1
* 1 18
* 5 11431
= 11435 1
+ 1029 64
+ 5807 5831
= 11438 1
+ 70 64
+ 148 5831
+ 148 1
= 11441 11442
spec 66 1 968
spec 65 5 11444
refl 11440
law 11446
subst 11443 64 59 11445 11447
+ 1 5831
= 11438 11449
spec 65 17 11444
refl 11437
law 11452
subst 11450 1029 70 11451 11453
subst 11439 11440 77 11448 11454
* 5 113
+ 5807 59
= 11456 11457
spec 73 17 5220
spec 11458 5 11459
subst 11436 11437 77 11455 11460
* 11431 1
* 1 11431
= 11462 11463
spec 66 18 968
spec 11464 1 11465
subst 11433 11434 77 11461 11466
gen 11467
gen 11468
gen 11469
mp 81 11430 11470
intro 11471
* 17 10552
* 17 193
+ 69 11474
= 11473 11475
imp 72 11476
all 11477
* 5 7819
+ 59 11362
= 11479 11480
ind 72
* 17 7787
= 11483 1
= 69 1
+ 59 0
+ 69 0
= 11487 11408
refl 11486
law 11489
subst 11488 0 11362 11377 11490
= 1 11487
add0 59
law 11493
subst 11492 11486 59 11494 11490
subst 11485 11486 11480 11491 11495
= 11483 70
refl 11479
law 11498
subst 11497 7819 1 7823 11499
subst 11484 59 11480 11496 11500
mp 11481 11482 11501
* 112 10566
= 11503 1
* 17 9
s 18
* 112 11506
= 11507 1
+ 68 17
* 112 18
+ 11510 112
= 11511 1
+ 71 17
+ 406 148
+ 11514 112
= 11515 1
+ 70 17
+ 69 11517
+ 148 112
+ 406 11519
+ 406 1
= 11520 11521
* 112 6
= 1 11523
mulS 17 1
law 11525
refl 11474
law 11527
subst 11524 11474 11517 11526 11528
refl 11518
law 11530
subst 11522 11517 11474 11529 11531
+ 11514 1
+ 406 11442
= 11533 11534
+ 5802 5
+ 11536 1
+ 5802 8
= 11537 11538
all 11539
spec 23 69 968
spec 11540 70 11541
spec 11535 17 11542
subst 11516 11518 11475 11532 11543
= 11511 2796
refl 11509
law 11546
subst 11545 68 71 968 11547
subst 11512 11513 11475 11544 11548
mulS 17 8
law 11550
subst 11508 11509 11475 11549 11551
= 11503 311
addS 5 1
law 11554
refl 11473
law 11556
subst 11553 10552 9 11555 11557
subst 11504 11505 11475 11552 11558
intro 11559
gen 11560
mp 11478 11502 11561
gen 11562
gen 11563
mp 75 11472 11564
intro 11565
= 11350 9376
imp 65 11567
all 11568
= 11356 48
ind 65
= 11362 1
* 0 5
= 1 11573
spec 49 1 968
refl 48
law 11576
subst 11574 48 0 11575 11577
subst 11572 0 48 11578 11367
mp 11570 11571 11579
= 11397 1
= 11394 1
+ 64 5
* 6 17
= 1 11584
spec 62 1 968
spec 61 5 11586
refl 9376
law 11588
subst 11585 9376 11583 11587 11589
= 11394 42
refl 11392
law 11592
subst 11591 59 64 968 11593
subst 11582 11583 9376 11590 11594
subst 11581 11392 9376 11595 11400
intro 11596
gen 11597
mp 11569 11580 11598
gen 11599
mp 67 11566 11600
intro 11601
* 6 193
+ 11350 193
= 11603 11604
imp 61 11605
all 11606
+ 11356 0
= 9500 11608
ind 61
= 9504 1
+ 11362 0
= 1 11612
add0 11356
law 11614
refl 11608
law 11616
subst 11613 11608 11356 11615 11617
subst 9350 11356 11608 11618 11370
subst 11611 0 11608 11619 9508
mp 11609 11610 11620
* 168 6
= 11622 1
+ 8044 168
= 11624 1
+ 60 6
+ 69 5
+ 11627 168
= 11628 1
+ 60 5
s 11630
+ 11627 17
s 11632
= 11633 1
+ 11392 1
s 11635
+ 11394 5
s 11637
= 11638 1
+ 11392 193
+ 11394 6
= 11641 10554
refl 11640
law 11643
subst 11642 11392 11350 11403 11644
= 1 11641
addS 11392 1
law 11647
subst 11646 11640 11636 11648 11644
subst 11639 11640 11604 11645 11649
= 11633 193
+ 11627 1
+ 11408 5
= 11652 11653
+ 502 1
+ 11521 5
= 11655 11656
all 11657
spec 29 59 968
spec 11658 1 11659
spec 11654 5 11660
refl 11631
law 11662
subst 11651 11630 11635 11661 11663
subst 11634 11636 11604 11650 11664
addS 60 5
law 11666
subst 11629 11631 11604 11665 11667
= 11624 10558
subst 11669 58 60 968 9628
subst 11625 11626 11604 11668 11670
mulS 6 1
law 11672
subst 11623 9626 11604 11671 11673
intro 11674
gen 11675
mp 11607 11621 11676
gen 11677
mp 63 11602 11678
intro 11679
* 51 193
= 11681 193
imp 56 11682
all 11683
* 51 0
= 11685 0
ind 56
mul0 51
law 11688
mp 11686 11687 11689
* 51 6
= 11691 1
+ 55 51
+ 218 51
= 11694 1
+ 55 0
s 11696
+ 218 0
s 11698
= 11699 1
s 55
= 219 193
refl 11701
law 11703
subst 11702 55 1 968 11704
= 11699 193
add0 55
law 11707
refl 11697
law 11709
subst 11706 11696 55 11708 11710
subst 11700 11701 193 11705 11711
addS 55 0
law 11713
subst 11695 11697 193 11712 11714
mulS 51 1
law 11716
subst 11692 11693 193 11715 11717
intro 11718
gen 11719
mp 11684 11690 11720
mp 57 11680 11721
intro 11722
= 5166 1
+ 11356 1
+ 11362 5
= 11726 1
= 11726 13
refl 11725
law 11729
subst 11728 11356 0 11367 11730
subst 11727 2 1 11336 11731
mulS 1 0
law 11733
subst 11724 11725 1 11732 11734
gen 11735
mp 54 11723 11736
intro 11737
* 0 193
= 11739 0
imp 49 11740
all 11741
* 0 0
= 11743 0
ind 49
mul0 0
law 11746
mp 11744 11745 11747
* 0 6
= 11749 1
+ 48 0
+ 11573 0
= 11752 1
add0 48
law 11754
subst 11753 48 0 968 11755
mulS 0 1
law 11757
subst 11750 11751 0 11756 11758
intro 11759
gen 11760
mp 11742 11748 11761
mp 50 11738 11762
intro 11763
= 113 25
imp 11765 3899
= 128 8
= 127 5
imp 11767 11768
all 11769
spec 40 17 968
spec 11770 5 11771
spec 11766 1 11772
= 135 1
= 10614 1
spec 14 5 7815
subst 11775 13 8 11776 968
subst 11774 42 8 11777 10650
mp 36 11773 11778
intro 11779
gen 11780
gen 11781
gen 11782
mp 47 11764 11783
intro 11784
+ 17 193
= 11786 10552
imp 11787 37
imp 38 11788
all 11789
= 7787 7819
imp 11791 104
ind 38
subst 11316 7819 1 7823 968
subst 1851 7787 1 11794 10571
intro 11795
mp 11792 11793 11796
= 10609 9
inj 25 8
law 11799
+ 112 6
= 11801 1
subst 11802 10552 9 11555 968
= 1 11801
addS 17 1
law 11805
refl 11786
law 11807
subst 11804 11786 10609 11806 11808
subst 10612 11786 9 11803 11809
mp 11798 11800 11810
mp 36 968 11811
intro 11812
intro 11813
gen 11814
mp 11790 11797 11815
gen 11816
gen 11817
mp 41 11785 11818
intro 11819
+ 112 18
= 11821 1
+ 11431 5
= 11823 1
+ 5124 1
+ 17 112
+ 11826 1
= 11827 5876
spec 5072 17 5073
spec 11828 1 11829
= 11823 13
spec 2797 5 2798
refl 19
law 11833
subst 11831 18 5124 11832 11834
subst 11824 11825 31 11830 11835
= 1 11823
+ 11431 1
= 11838 5875
spec 5900 5 5901
spec 11839 1 11840
subst 11837 19 20 11841 11834
subst 11822 19 31 11836 11842
gen 11843
gen 11844
gen 11845
mp 35 11820 11846
intro 11847
+ 17 13
+ 135 17
= 1 11850
spec 5900 1 5901
spec 5071 5 11852
refl 26
law 11854
subst 11851 26 11849 11853 11855
= 11821 113
refl 20
law 11858
subst 11857 8 13 5383 11859
subst 11822 11849 26 11856 11860
subst 11824 20 26 11861 11841
gen 11862
gen 11863
gen 11864
mp 30 11848 11865
intro 11866
+ 18 193
+ 17 10552
= 11868 11869
imp 21 11870
all 11871
+ 8 0
+ 5 7819
= 11873 11874
ind 21
+ 18 0
= 11877 1
= 18 25
= 1 7787
refl 7819
law 11881
subst 11880 7819 1 7823 11882
refl 8
law 11884
subst 11879 1 7819 11883 11885
add0 8
law 11887
subst 11878 8 11874 11886 11888
mp 11875 11876 11889
+ 11431 6
= 11891 1
s 19
s 11823
= 11894 1
s 20
s 11821
= 11897 1
+ 17 9
+ 112 11506
= 11900 113
= 1 10566
subst 11902 10552 9 11555 10582
refl 11899
law 11904
subst 11901 9 10552 11903 11905
= 1 11900
addS 17 8
law 11908
subst 11907 11899 11896 11909 11905
subst 11898 11899 11869 11906 11910
= 11894 193
refl 11893
law 11913
subst 11912 19 20 968 11914
subst 11895 11896 11869 11911 11915
addS 18 1
law 11917
subst 11892 11893 11869 11916 11918
intro 11919
gen 11920
mp 11872 11890 11921
gen 11922
gen 11923
mp 24 11867 11924
intro 11925
= 10552 7757
imp 14 11927
all 11928
= 7819 2
ind 14
+ 0 5
= 1 11932
refl 2
law 11934
subst 11933 2 1 11336 11935
subst 11314 1 2 11936 7823
mp 11930 11931 11937
= 11506 1
s 13
= 1 7760
spec 11 1 968
spec 10 5 11942
subst 11941 7757 11940 11943 7835
= 11506 193
refl 9
law 11946
subst 11945 8 13 968 11947
subst 11939 11940 7757 11944 11948
subst 10567 9 7757 11949 11555
intro 11950
gen 11951
mp 11929 11938 11952
gen 11953
mp 16 11926 11954
intro 11955
+ 6 193
s 10552
= 11957 11958
imp 10 11959
all 11960
+ 193 0
= 11962 7820
ind 10
+ 6 0
= 11965 1
subst 10503 1 7819 11883 10528
add0 193
law 11968
subst 11966 193 7820 11967 11969
mp 11963 11964 11970
+ 168 6
= 11972 1
s 7
s 7763
= 11975 1
s 9
s 11506
= 11978 193
refl 11977
law 11980
subst 11979 9 10552 11903 11981
= 11975 193
refl 11974
law 11984
subst 11983 7 9 968 11985
subst 11976 11977 11958 11982 11986
addS 6 1
law 11988
subst 11973 11974 11958 11987 11989
intro 11990
gen 11991
mp 11961 11971 11992
gen 11993
mp 12 11956 11994
intro 11995
+ 0 193
= 11997 193
imp 3 11998
all 11999
+ 0 0
= 12001 0
ind 3
add0 0
law 12004
mp 12002 12003 12005
+ 0 6
= 12007 1
s 2
s 11932
= 12010 193
refl 12009
law 12012
subst 12011 2 1 968 12013
addS 0 1
law 12015
subst 12008 12009 193 12014 12016
intro 12017
gen 12018
mp 12000 12006 12019
mp 4 11996 12020"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 1
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 1 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Peanlib.Checked.power_total

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace Peanlib.Checked.power_total
open Peanis

theorem paProof :
    target.scoped 0 0 ∧ target.firstOrder ∧ Derives .pa [] target :=
  (accept_iff (m := .pa) (p := target)).mp ⟨certificate, verified⟩

theorem paSound (ρ : Env) : Holds ρ target :=
  accept_sound verified ρ

theorem paConsistent : ¬ Derives .pa [] .bot :=
  consistent .pa

#print axioms verified
#print axioms paProof
#print axioms paSound
#print axioms paConsistent

open Lean in
run_cmd do
  for n in [``verified, ``paProof, ``paSound, ``paConsistent] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"

end Peanlib.Checked.power_total


namespace Peanlib.Checked.scope_minfac_search
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
s 0
s 1
v n0
* 2 3
v n1
= 4 5
bot
imp 6 7
all 8
imp 9 7
imp 10 7
+ 2 3
= 12 5
imp 13 7
all 14
imp 15 7
s 5
+ 17 3
s 2
= 18 19
imp 20 7
all 21
imp 22 7
* 5 3
v n2
= 24 25
imp 26 7
all 27
imp 28 7
imp 29 7
imp 23 30
imp 16 31
all 32
imp 11 33
all 34
= 12 2
imp 36 7
all 37
imp 38 7
= 18 2
imp 40 7
all 41
imp 42 7
imp 43 30
imp 16 44
all 45
imp 46 7
imp 10 47
imp 48 7
imp 49 7
imp 39 50
imp 51 7
imp 10 52
all 53
* 2 25
+ 55 1
= 18 56
imp 57 7
all 58
imp 59 7
v n3
= 24 61
imp 62 7
all 63
imp 64 7
imp 65 7
imp 60 66
imp 16 67
all 68
* 2 5
+ 70 1
* 71 3
= 72 25
imp 73 7
all 74
imp 75 7
imp 76 7
= 4 25
imp 78 7
all 79
imp 80 7
imp 81 7
s 56
s 83
= 18 84
imp 85 7
all 86
imp 87 7
imp 88 66
imp 16 89
all 90
imp 82 91
imp 77 92
imp 69 93
all 94
all 95
= 12 25
imp 97 7
all 98
imp 99 7
s 25
+ 101 3
* 5 5
= 102 103
imp 104 7
all 105
imp 106 7
= 18 25
imp 108 7
all 109
imp 110 7
imp 111 66
imp 16 112
all 113
* 25 3
= 115 25
imp 116 7
all 117
imp 118 7
= 18 61
imp 120 7
all 121
imp 122 7
imp 123 66
imp 16 124
all 125
imp 126 7
imp 119 127
imp 128 7
imp 129 7
imp 100 130
imp 131 7
imp 114 132
imp 107 133
imp 16 134
imp 100 135
all 136
all 137
imp 114 7
imp 29 139
imp 140 7
imp 141 7
imp 16 142
imp 143 7
= 3 1
imp 145 7
= 3 5
imp 146 147
imp 29 148
all 149
imp 150 7
imp 16 151
imp 152 7
imp 144 153
all 154
all 155
imp 156 7
imp 138 157
imp 158 7
imp 159 7
imp 96 160
imp 161 7
imp 162 7
imp 54 163
imp 164 7
imp 165 7
imp 35 166
imp 167 7"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "z
v n0
+ 0 1
= 2 1
all 3
v n1
s 5
+ 6 1
+ 5 1
s 8
= 7 9
all 10
all 11
+ 1 5
= 8 13
all 14
all 15
v n2
+ 17 5
+ 18 1
+ 17 8
= 19 20
all 21
all 22
all 23
+ 17 1
+ 25 5
= 19 26
all 27
all 28
all 29
+ 5 25
= 20 31
all 32
all 33
all 34
= 25 8
= 17 5
imp 36 37
all 38
all 39
all 40
+ 1 17
= 42 13
imp 43 37
all 44
all 45
all 46
* 0 1
= 48 0
all 49
s 0
* 1 51
= 52 1
all 53
* 51 1
= 55 1
all 56
* 6 1
* 5 1
+ 59 1
= 58 60
all 61
all 62
* 1 5
= 59 64
all 65
all 66
* 17 8
* 17 5
* 17 1
+ 69 70
= 68 71
all 72
all 73
all 74
* 18 1
+ 70 59
= 76 77
all 78
all 79
all 80
* 69 1
* 17 59
= 82 83
all 84
all 85
all 86
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
imp 178 113
all 221
all 222
s 51
* 224 1
= 225 5
imp 226 89
all 227
imp 228 89
imp 229 89
+ 224 1
= 231 5
imp 232 89
all 233
imp 234 89
s 224
= 7 236
imp 237 89
all 238
imp 239 89
= 59 17
imp 241 89
all 242
imp 243 89
imp 244 89
imp 240 245
imp 235 246
all 247
imp 230 248
all 249
= 231 224
imp 251 89
all 252
imp 253 89
= 7 224
imp 255 89
all 256
imp 257 89
imp 258 245
imp 235 259
all 260
imp 261 89
imp 229 262
imp 263 89
imp 264 89
imp 254 265
imp 266 89
imp 229 267
all 268
* 117 1
= 270 17
imp 271 89
all 272
imp 273 89
= 70 5
imp 275 89
all 276
imp 277 89
= 270 5
imp 279 89
all 280
imp 281 89
imp 278 282
imp 274 283
all 284
all 285
all 286
= 7 17
imp 288 89
all 289
imp 290 89
imp 205 291
all 292
all 293
imp 191 89
imp 295 209
all 296
all 297
* 224 17
+ 299 51
= 7 300
imp 301 89
all 302
imp 303 89
= 59 117
imp 305 89
all 306
imp 307 89
imp 308 89
imp 304 309
imp 235 310
all 311
* 224 5
+ 313 51
* 314 1
= 315 17
imp 316 89
all 317
imp 318 89
imp 319 89
= 225 17
imp 321 89
all 322
imp 323 89
imp 324 89
s 300
s 326
= 7 327
imp 328 89
all 329
imp 330 89
imp 331 309
imp 235 332
all 333
imp 325 334
imp 320 335
imp 312 336
all 337
all 338
= 5 51
imp 340 89
= 1 51
imp 342 89
= 1 5
imp 343 344
imp 244 345
all 346
imp 347 89
imp 235 348
imp 349 89
imp 350 89
imp 192 351
imp 341 352
imp 278 353
all 354
all 355
= 231 17
imp 357 89
all 358
imp 359 89
imp 191 351
imp 360 361
imp 278 362
all 363
all 364
+ 51 1
= 366 5
imp 367 89
all 368
imp 369 89
imp 370 202
all 371
* 0 0
+ 373 1
= 374 0
imp 375 89
all 376
imp 377 89
* 51 51
= 366 379
imp 380 89
all 381
imp 382 89
imp 383 89
imp 378 384
imp 385 89
* 5 5
s 387
+ 388 1
* 6 6
= 389 390
imp 391 89
all 392
imp 393 89
all 394
+ 387 1
= 396 387
imp 397 89
all 398
imp 399 89
imp 394 89
imp 400 401
imp 402 89
all 403
= 396 17
imp 405 89
all 406
imp 407 89
= 174 390
imp 409 89
all 410
imp 411 89
imp 412 89
imp 408 413
imp 414 89
s 117
= 396 416
imp 417 89
all 418
imp 419 89
s 416
+ 421 1
= 422 390
imp 423 89
all 424
imp 425 89
imp 426 89
imp 420 427
imp 428 89
imp 429 89
all 430
imp 431 89
imp 415 432
all 433
all 434
imp 415 89
all 436
imp 437 89
all 438
s 132
+ 440 1
= 441 117
imp 442 89
all 443
imp 444 89
= 366 17
imp 446 89
all 447
imp 448 89
s 151
+ 450 1
= 451 153
imp 452 89
all 453
imp 454 89
imp 113 455
imp 449 456
imp 445 457
all 458
all 459
all 460
all 461
= 7 387
imp 463 89
all 464
imp 465 89
imp 235 466
all 467
imp 415 291
imp 360 469
all 470
all 471
all 469
imp 235 473
all 474
imp 344 89
imp 476 89
imp 343 477
imp 478 89
imp 479 89
imp 244 480
imp 481 89
imp 482 89
all 483
imp 484 89
imp 351 485
imp 235 486
all 487
= 48 5
imp 489 89
all 490
imp 491 89
imp 492 196
all 493
= 5 0
imp 495 89
imp 197 496
imp 278 497
all 498
all 499
= 25 69
imp 501 89
all 502
imp 503 89
imp 370 504
all 505
all 506
imp 197 113
imp 278 508
all 509
all 510
imp 291 89
imp 235 512
imp 513 89
imp 514 89
imp 244 515
imp 516 89
imp 517 89
all 518
imp 519 89
imp 351 520
imp 235 521
all 522
* 17 17
+ 524 1
= 525 117
imp 526 89
all 527
imp 528 89
= 396 117
imp 530 89
all 531
imp 532 89
+ 416 1
= 534 390
imp 535 89
all 536
imp 537 89
imp 538 89
imp 533 539
imp 540 89
imp 541 113
imp 529 542
all 543
all 544
all 545
all 542
imp 547 245
imp 235 548
all 549
imp 550 89
imp 235 551
imp 552 89
imp 350 553
imp 553 350
imp 555 89
imp 554 556
imp 557 89
all 558
imp 209 309
imp 235 560
all 561
= 1 17
imp 343 563
imp 308 564
all 565
imp 566 89
imp 360 567
imp 568 89
imp 562 569
imp 412 570
imp 360 571
all 572
all 573
= 174 387
imp 575 89
all 576
imp 577 89
imp 291 309
imp 235 579
all 580
imp 581 569
imp 578 582
imp 235 583
imp 360 584
all 585
all 586
= 70 17
imp 588 89
all 589
imp 590 89
= 7 117
imp 592 89
all 593
imp 594 89
imp 595 309
imp 235 596
all 597
imp 598 89
imp 591 599
imp 600 89
imp 601 89
imp 360 602
imp 603 89
imp 581 604
imp 578 605
imp 235 606
imp 360 607
all 608
all 609
imp 291 245
imp 235 611
all 612
imp 613 89
imp 235 614
imp 615 89
imp 350 616
imp 616 350
imp 618 89
imp 617 619
imp 620 89
all 621
imp 581 89
imp 244 623
imp 624 89
imp 625 89
imp 235 626
imp 627 89
imp 628 350
all 629
all 630
imp 631 89
imp 610 632
imp 633 89
imp 634 89
imp 339 635
imp 636 89
imp 637 89
imp 269 638
imp 639 89
hyp
mp 250 641 641
mp 269 641 641
mp 339 641 641
mp 610 641 641
mp 631 645 641
intro 646
mp 634 644 647
intro 648
mp 637 643 649
intro 650
mp 640 642 651
intro 652
intro 653
spec 621 1 641
mp 618 641 641
intro 656
intro 657
mp 620 655 658
intro 659
dne 660
mp 235 641 641
= 59 132
imp 663 89
all 664
imp 665 89
imp 666 89
imp 595 667
imp 235 668
spec 669 1 641
mp 235 670 641
mp 291 671 641
= 70 117
imp 673 89
all 674
imp 675 89
imp 282 278
imp 676 677
spec 286 1 641
spec 285 5 679
spec 678 17 680
mp 244 681 641
mp 676 682 641
mp 308 672 683
intro 684
intro 685
intro 686
gen 687
mp 613 662 688
intro 689
mp 616 661 690
intro 691
mp 581 641 641
intro 693
intro 694
mp 624 641 695
intro 696
dne 697
mp 581 692 698
intro 699
mp 244 641 641
intro 701
intro 702
mp 624 641 703
intro 704
dne 705
mp 244 700 706
intro 707
mp 625 641 641
intro 709
intro 710
mp 627 641 711
intro 712
dne 713
mp 625 708 714
intro 715
intro 662
intro 717
mp 627 641 718
intro 719
dne 720
mp 235 716 721
intro 722
mp 628 723 641
intro 724
gen 725
gen 726
mp 631 654 727
intro 728
mp 349 641 718
intro 730
dne 731
mp 235 641 732
spec 364 1 641
spec 363 5 734
mp 244 735 641
mp 235 736 641
mp 291 737 641
mp 569 738 641
intro 739
intro 740
intro 741
gen 742
mp 613 733 743
intro 744
intro 745
mp 617 641 746
spec 522 1 641
mp 235 748 641
mp 351 749 641
spec 597 1 641
mp 235 751 641
mp 291 752 641
mp 244 753 641
intro 754
mp 291 641 641
intro 756
intro 757
mp 513 641 758
intro 759
dne 760
mp 291 755 761
intro 762
mp 513 641 718
intro 764
dne 765
mp 235 763 766
intro 767
mp 514 641 641
intro 769
intro 770
mp 516 641 771
intro 772
dne 773
mp 514 768 774
intro 775
mp 516 641 703
intro 777
dne 778
mp 244 776 779
intro 780
mp 517 781 641
mp 89 641 782
intro 783
gen 784
mp 519 750 785
intro 786
dne 787
intro 788
dne 789
intro 790
mp 613 641 641
intro 792
intro 793
mp 615 641 794
intro 795
dne 796
mp 613 791 797
intro 798
mp 615 641 718
intro 800
dne 801
mp 235 799 802
intro 803
mp 616 804 641
intro 805
mp 618 747 806
intro 807
gen 808
mp 622 729 809
intro 810
mp 360 641 641
spec 92 5 641
mp 591 641 813
= 231 117
imp 815 89
all 816
imp 817 89
= 1 117
imp 343 819
imp 666 820
all 821
imp 822 89
imp 818 823
imp 824 89
spec 363 17 734
mp 308 826 641
mp 235 827 641
mp 595 828 641
all 669
= 534 524
imp 831 89
all 832
imp 833 89
= 231 132
imp 835 89
all 836
imp 837 89
= 441 387
imp 839 89
all 840
imp 841 89
v n5
= 59 843
imp 844 89
all 845
imp 846 89
imp 847 89
imp 291 848
imp 235 849
all 850
= 1 132
imp 343 852
imp 847 853
all 854
imp 855 89
imp 838 856
imp 857 89
imp 851 858
imp 842 859
imp 235 860
imp 838 861
spec 586 17 641
spec 862 5 863
mp 818 864 641
mp 360 865 641
mp 834 866 641
mp 830 867 641
mp 825 829 868
intro 869
intro 870
intro 871
gen 872
mp 598 814 873
intro 874
mp 601 812 875
intro 876
intro 877
intro 878
intro 879
intro 880
gen 881
gen 882
mp 610 811 883
intro 884
spec 371 1 641
= 366 224
imp 887 89
all 888
imp 889 89
imp 235 370
imp 890 891
imp 113 370
imp 449 893
all 894
spec 130 51 641
spec 895 224 896
spec 892 1 897
spec 107 51 641
mp 890 898 899
mp 235 900 641
mp 370 886 901
imp 209 667
imp 235 903
all 904
= 441 390
imp 906 89
all 907
imp 908 89
imp 209 848
imp 235 910
all 911
imp 912 858
imp 909 913
imp 838 914
spec 573 17 641
spec 915 1 916
mp 818 917 641
subst 842 5 198 641 641
mp 538 918 919
= 7 132
imp 921 89
all 922
imp 923 89
imp 924 848
imp 235 925
spec 926 1 641
mp 235 927 641
refl 17
law 929
subst 819 17 6 641 930
spec 180 1 641
spec 179 5 932
mp 209 933 641
subst 191 6 17 931 934
mp 595 928 935
intro 936
intro 937
gen 938
mp 905 920 939
mp 825 641 940
intro 941
gen 942
mp 201 902 943
intro 944
dne 945
intro 946
intro 947
intro 948
intro 949
gen 950
gen 951
mp 587 885 952
intro 953
= 396 132
imp 955 89
all 956
imp 957 89
imp 909 89
imp 958 959
imp 960 89
imp 961 113
all 962
imp 963 309
imp 235 964
all 965
imp 966 89
imp 360 967
imp 968 89
imp 569 969
imp 969 569
imp 971 89
imp 970 972
spec 558 5 641
mp 971 641 641
intro 975
intro 976
mp 973 974 977
intro 978
dne 979
= 8 117
imp 981 89
all 982
imp 983 89
imp 984 667
imp 235 985
spec 986 1 641
mp 235 987 641
= 534 5
imp 989 89
all 990
imp 991 89
imp 992 89
imp 993 984
spec 297 5 641
spec 994 1 995
imp 961 89
all 997
spec 438 17 641
= 441 132
imp 1000 89
all 1001
imp 1002 89
spec 186 117 641
* 416 416
+ 1005 1
= 1006 132
imp 1007 89
all 1008
imp 1009 89
= 441 1005
imp 1011 89
all 1012
imp 1013 89
s 843
+ 1015 1
* 440 440
= 1016 1017
imp 1018 89
all 1019
imp 1020 89
+ 1017 1
= 1022 5
imp 1023 89
all 1024
imp 1025 89
= 1016 5
imp 1027 89
all 1028
imp 1029 89
imp 1026 1030
imp 1021 1031
v n6
s 1033
+ 1034 1
= 1035 17
imp 1036 89
all 1037
imp 1038 89
= 1035 5
imp 1040 89
all 1041
imp 1042 89
imp 113 1043
imp 1039 1044
all 1045
* 173 173
spec 130 416 641
spec 1046 1047 1048
spec 1032 117 1049
mp 1014 1050 641
= 1006 387
imp 1052 89
all 1053
imp 1054 89
= 1022 524
imp 1056 89
all 1057
imp 1058 89
= 525 5
imp 1060 89
all 1061
imp 1062 89
imp 1063 1026
imp 1059 1064
* 1015 1015
+ 1066 1
= 1067 17
imp 1068 89
all 1069
imp 1070 89
= 1067 5
imp 1072 89
all 1073
imp 1074 89
imp 113 1075
imp 1071 1076
all 1077
* 1 1
spec 130 1047 641
spec 1078 1079 1080
spec 1065 117 1081
= 441 17
imp 1083 89
all 1084
imp 1085 89
= 441 5
imp 1087 89
all 1088
imp 1089 89
= 1022 69
imp 1091 89
all 1092
imp 1093 89
imp 1090 1094
imp 1086 1095
= 1016 117
imp 1097 89
all 1098
imp 1099 89
* 1015 17
+ 1101 1
= 1102 153
imp 1103 89
all 1104
imp 1105 89
imp 113 1106
imp 1100 1107
all 1108
= 1035 117
imp 1110 89
all 1111
imp 1112 89
* 1034 17
+ 1114 1
= 1115 153
imp 1116 89
all 1117
imp 1118 89
imp 113 1119
imp 1113 1120
all 1121
all 1122
spec 162 173 641
spec 1123 1 1124
spec 1109 173 1125
spec 1096 1 1126
= 534 17
imp 1128 89
all 1129
imp 1130 89
imp 126 1090
imp 445 1132
= 1016 17
imp 1134 89
all 1135
imp 1136 89
imp 113 1030
imp 1137 1138
all 1139
spec 130 173 641
spec 1140 5 1141
spec 1133 1 1142
mp 1131 1143 641
= 396 843
imp 1145 89
all 1146
imp 1147 89
= 1016 390
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
imp 1148 1153
imp 1154 89
imp 1155 126
spec 1156 1 641
mp 961 1157 641
mp 113 1144 1158
mp 992 1127 1159
mp 992 1160 1159
mp 1055 1082 1161
mp 958 641 641
intro 1163
intro 1164
mp 960 641 1165
intro 1166
dne 1167
mp 958 1162 1168
mp 1010 1051 1169
mp 1003 1004 1170
mp 89 641 1171
intro 1172
gen 1173
mp 998 999 1174
intro 1175
dne 1176
intro 1177
mp 295 996 1178
mp 209 988 1179
mp 308 1180 641
intro 1181
intro 1182
intro 1183
gen 1184
mp 966 812 1185
intro 1186
mp 969 980 1187
intro 1188
intro 1189
intro 1190
gen 1191
gen 1192
mp 574 954 1193
intro 1194
imp 541 89
all 1196
spec 438 5 641
= 174 117
imp 1199 89
all 1200
imp 1201 89
imp 992 351
imp 818 1203
imp 282 1204
spec 364 5 641
spec 1205 17 1206
mp 676 1207 641
mp 360 1208 641
= 534 173
imp 1210 89
all 1211
imp 1212 89
imp 191 992
imp 1213 1214
imp 113 1090
imp 1086 1216
all 1217
spec 130 6 641
spec 1218 198 1219
spec 1215 17 1220
= 534 6
imp 1222 89
all 1223
imp 1224 89
imp 126 1225
spec 180 5 641
spec 1226 1 1227
imp 961 126
spec 1229 1 641
mp 541 1230 641
mp 113 1228 1231
mp 178 1221 1232
imp 961 924
spec 474 17 641
mp 818 641 641
intro 1236
intro 1237
mp 824 641 1238
intro 1239
dne 1240
mp 818 1235 1241
spec 1234 1 1242
mp 541 1243 641
mp 595 1233 1244
mp 1202 1209 1245
mp 825 1246 641
mp 89 641 1247
intro 1248
gen 1249
mp 1197 1198 1250
intro 1251
dne 1252
intro 1253
intro 1254
intro 1255
gen 1256
mp 550 733 1257
intro 1258
intro 1259
mp 554 641 1260
imp 1155 113
all 1262
imp 1263 667
imp 235 1264
spec 1265 1 641
= 51 1
imp 1267 89
imp 1268 235
imp 370 1269
spec 215 51 641
spec 1270 1 1271
= 0 1
imp 1273 89
imp 1274 370
imp 102 1275
spec 215 0 641
spec 1276 1 1277
spec 102 1 641
mp 102 1278 1279
= 17 0
imp 1281 89
spec 499 1 641
spec 498 17 1283
= 64 17
spec 306 5 641
* 5 17
= 1287 1
= 1 69
* 1 17
= 70 1290
spec 66 5 641
spec 1291 1 1292
refl 59
law 1294
subst 1289 59 64 1293 1295
subst 1288 59 17 641 1296
mp 1285 1286 1297
intro 1298
mp 308 1284 1299
= 0 17
= 366 117
imp 1302 89
all 1303
imp 1304 89
imp 370 1274
spec 194 0 641
spec 1306 17 1307
spec 892 17 897
mp 890 1309 899
mp 818 1310 641
mp 1305 1308 1311
subst 819 17 0 641 930
mp 1301 1312 1313
intro 1314
mp 1282 1300 1315
refl 0
law 1317
subst 196 0 1 641 1318
mp 196 1316 1319
intro 1320
mp 1274 1280 1321
mp 370 1272 1322
= 5 17
= 17 1
imp 1325 89
imp 992 1326
spec 194 5 641
spec 1327 17 1328
mp 1202 1329 641
refl 1
law 1331
subst 344 1 51 641 1332
spec 53 5 641
subst 588 51 1 1333 1334
subst 1289 59 5 1335 1295
subst 1325 59 17 641 1336
mp 1324 1330 1337
intro 1338
refl 51
law 1340
subst 342 51 1 641 1341
mp 342 1339 1342
intro 1343
mp 1268 1323 1344
mp 235 1266 1345
= 525 132
imp 1347 89
all 1348
imp 1349 89
* 117 117
+ 1351 1
= 1352 843
imp 1353 89
all 1354
imp 1355 89
imp 1356 1156
= 525 1033
imp 1358 89
all 1359
imp 1360 89
= 396 1033
imp 1362 89
all 1363
imp 1364 89
= 1035 390
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
imp 1365 1370
imp 1371 89
imp 1372 113
imp 1361 1373
all 1374
spec 545 117 641
spec 1375 5 1376
spec 1357 1 1377
* 117 17
+ 1379 1
= 1380 132
imp 1381 89
all 1382
imp 1383 89
= 525 1379
imp 1385 89
all 1386
imp 1387 89
* 132 117
= 1352 1389
imp 1390 89
all 1391
imp 1392 89
+ 1389 1
= 1394 5
imp 1395 89
all 1396
imp 1397 89
= 1352 5
imp 1399 89
all 1400
imp 1401 89
imp 1398 1402
imp 1393 1403
* 132 132
+ 1405 1
= 1406 17
imp 1407 89
all 1408
imp 1409 89
= 1406 5
imp 1411 89
all 1412
imp 1413 89
imp 113 1414
imp 1410 1415
all 1416
spec 130 387 641
spec 1417 69 1418
spec 1404 117 1419
= 25 17
imp 1421 89
all 1422
imp 1423 89
= 25 117
imp 1425 89
all 1426
imp 1427 89
= 118 132
imp 1429 89
all 1430
imp 1431 89
* 132 5
= 1352 1433
imp 1434 89
all 1435
imp 1436 89
imp 126 1437
imp 1432 1438
= 133 843
imp 1440 89
all 1441
imp 1442 89
* 843 5
= 152 1444
imp 1445 89
all 1446
imp 1447 89
imp 113 1448
imp 1443 1449
all 1450
+ 843 1
= 1452 117
imp 1453 89
all 1454
imp 1455 89
* 843 17
+ 1457 1
= 1458 153
imp 1459 89
all 1460
imp 1461 89
imp 113 1462
imp 1456 1463
all 1464
all 1465
spec 162 5 641
spec 1466 17 1467
spec 1451 5 1468
spec 1439 5 1469
imp 122 89
= 133 5
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
= 8 132
imp 1477 89
all 1478
imp 1479 89
imp 1476 1480
spec 211 17 641
spec 1481 5 1482
mp 1471 1483 641
mp 1428 1470 1484
spec 97 5 641
mp 1424 1485 1486
mp 1388 1420 1487
= 69 117
= 1379 1
imp 1490 1398
spec 115 69 641
spec 1491 117 1492
mp 1489 1493 641
mp 1384 1488 1494
mp 1350 1378 1495
mp 961 1496 641
intro 1497
gen 1498
mp 963 1346 1499
mp 308 1500 1299
mp 89 641 1501
intro 1502
all 1229
spec 1265 5 641
mp 360 1505 641
= 1352 132
imp 1507 89
all 1508
imp 1509 89
= 1406 843
imp 1511 89
all 1512
imp 1513 89
imp 1155 1475
imp 1514 1515
spec 1375 17 1376
spec 1516 1 1517
= 1352 1379
imp 1519 89
all 1520
imp 1521 89
= 1406 1389
imp 1523 89
all 1524
imp 1525 89
imp 1398 1414
imp 1526 1527
* 843 843
+ 1529 1
= 1530 17
imp 1531 89
all 1532
imp 1533 89
= 1530 5
imp 1535 89
all 1536
imp 1537 89
imp 113 1538
imp 1534 1539
all 1540
spec 130 524 641
spec 1541 69 1542
spec 1528 117 1543
= 118 117
imp 1545 89
all 1546
imp 1547 89
= 133 132
imp 1549 89
all 1550
imp 1551 89
= 1406 1433
imp 1553 89
all 1554
imp 1555 89
imp 1475 1556
imp 1552 1557
= 1452 843
imp 1559 89
all 1560
imp 1561 89
= 1458 1444
imp 1563 89
all 1564
imp 1565 89
imp 113 1566
imp 1562 1567
all 1568
+ 1033 1
= 1570 117
imp 1571 89
all 1572
imp 1573 89
* 1033 17
+ 1575 1
= 1576 153
imp 1577 89
all 1578
imp 1579 89
imp 113 1580
imp 1574 1581
all 1582
all 1583
spec 162 17 641
spec 1584 17 1585
spec 1569 17 1586
spec 1558 5 1587
spec 97 17 641
mp 1548 1588 1589
mp 122 1590 641
mp 1522 1544 1591
mp 1384 1592 1494
mp 1510 1518 1593
mp 961 1594 641
intro 1595
gen 1596
mp 1504 1506 1597
mp 676 1598 641
mp 89 641 1599
intro 1600
mp 205 1503 1601
intro 1602
dne 1603
mp 89 641 1604
intro 1605
gen 1606
mp 243 641 1607
intro 1608
dne 1609
intro 1610
mp 291 1611 761
intro 1612
mp 235 1613 766
intro 1614
mp 514 1615 774
intro 1616
mp 244 1617 779
intro 1618
mp 517 1619 641
mp 89 641 1620
intro 1621
gen 1622
mp 519 750 1623
intro 1624
dne 1625
intro 1626
dne 1627
intro 1628
mp 550 641 641
intro 1630
intro 1631
mp 552 641 1632
intro 1633
dne 1634
mp 550 1629 1635
intro 1636
mp 552 641 718
intro 1638
dne 1639
mp 235 1637 1640
intro 1641
mp 553 1642 641
intro 1643
mp 555 1261 1644
intro 1645
gen 1646
mp 559 1195 1647
intro 1648
spec 297 1 641
spec 296 5 1650
= 534 117
imp 1652 89
all 1653
imp 1654 89
spec 186 17 641
+ 390 1
= 1657 117
imp 1658 89
all 1659
imp 1660 89
= 441 1047
imp 1662 89
all 1663
imp 1664 89
+ 1047 1
= 1666 5
imp 1667 89
all 1668
imp 1669 89
imp 1670 1090
imp 1665 1671
* 198 198
spec 1140 1673 1141
spec 1672 17 1674
mp 538 641 641
intro 1676
intro 1677
mp 540 641 1678
intro 1679
dne 1680
mp 538 1675 1681
= 1657 524
imp 1683 89
all 1684
imp 1685 89
= 1666 1351
imp 1687 89
all 1688
imp 1689 89
imp 1402 1670
imp 1690 1691
= 1006 17
imp 1693 89
all 1694
imp 1695 89
= 1006 5
imp 1697 89
all 1698
imp 1699 89
imp 113 1700
imp 1696 1701
all 1702
spec 130 1673 641
spec 1703 387 1704
spec 1692 17 1705
= 1666 153
imp 1707 89
all 1708
imp 1709 89
imp 191 1710
imp 1202 1711
= 534 132
imp 1713 89
all 1714
imp 1715 89
* 416 17
+ 1717 1
= 1718 1433
imp 1719 89
all 1720
imp 1721 89
imp 113 1722
imp 1716 1723
all 1724
* 440 17
+ 1726 1
= 1727 153
imp 1728 89
all 1729
imp 1730 89
imp 113 1731
imp 445 1732
all 1733
all 1734
spec 162 198 641
spec 1735 5 1736
spec 1725 198 1737
spec 1712 5 1738
mp 291 1739 641
mp 291 1740 641
mp 1686 1706 1741
mp 529 1742 641
mp 1661 1682 1743
mp 1655 1656 1744
intro 1745
mp 512 1651 1746
intro 1747
intro 1748
gen 1749
gen 1750
gen 1751
mp 546 1649 1752
intro 1753
spec 487 1 641
mp 235 1755 641
mp 351 1756 641
imp 595 89
imp 235 1758
imp 1759 89
imp 1760 89
imp 308 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
spec 1764 1 641
spec 498 5 1283
mp 244 1768 641
= 0 5
spec 1306 5 1307
spec 892 5 897
mp 890 1772 899
mp 360 1773 641
mp 449 1771 1774
refl 5
law 1776
subst 563 5 0 641 1777
mp 1770 1775 1778
intro 1779
mp 496 1769 1780
mp 196 1781 1319
intro 1782
mp 1274 1280 1783
mp 370 1272 1784
mp 342 641 1342
intro 1786
mp 1268 1785 1787
mp 235 641 1788
spec 215 1 641
spec 214 5 1790
spec 510 1 641
spec 509 5 1792
mp 244 1793 641
mp 496 1794 1780
mp 209 1791 1795
mp 476 1796 641
mp 291 1789 1797
intro 1798
mp 514 701 1799
intro 1800
mp 517 1767 1801
intro 1802
intro 1803
mp 476 641 641
intro 1805
intro 1806
mp 478 641 1807
intro 1808
dne 1809
mp 476 1804 1810
intro 1811
mp 343 641 641
intro 1813
intro 1814
mp 478 641 1815
intro 1816
dne 1817
mp 343 1812 1818
intro 1819
mp 479 641 641
intro 1821
intro 1822
mp 481 641 1823
intro 1824
dne 1825
mp 479 1820 1826
intro 1827
mp 481 641 703
intro 1829
dne 1830
mp 244 1828 1831
intro 1832
mp 482 1833 641
mp 1766 641 1834
intro 1835
gen 1836
mp 484 1757 1837
intro 1838
dne 1839
intro 1840
intro 1841
gen 1842
mp 523 1754 1843
intro 1844
+ 153 1
= 1846 17
imp 1847 89
all 1848
imp 1849 89
= 118 153
imp 1851 89
all 1852
imp 1853 89
= 133 151
imp 1855 89
all 1856
imp 1857 89
= 152 5
imp 1859 89
all 1860
imp 1861 89
imp 1862 1475
imp 1858 1863
= 1452 17
imp 1865 89
all 1866
imp 1867 89
= 1452 5
imp 1869 89
all 1870
imp 1871 89
imp 113 1872
imp 1868 1873
all 1874
spec 130 17 641
spec 1875 70 1876
spec 1864 5 1877
= 133 1433
imp 1879 89
all 1880
imp 1881 89
imp 370 1882
spec 506 17 641
spec 1883 1 1884
mp 196 641 1319
intro 1886
mp 1274 1280 1887
mp 370 1885 1888
mp 1854 1878 1889
= 153 1
imp 1891 1862
spec 115 70 641
spec 1892 5 1893
mp 275 1894 641
mp 1850 1890 1895
intro 1896
* 17 0
mul0 17
law 1899
= 153 270
refl 70
law 1902
subst 1901 1 0 641 1903
subst 1891 1898 0 1900 1904
= 1 153
subst 1906 70 5 641 1903
subst 1325 70 0 1905 1907
mp 495 641 1908
intro 1909
mp 197 1897 1910
mp 122 641 1911
intro 1912
gen 1913
mp 277 641 1914
intro 1915
dne 1916
intro 1917
intro 1918
gen 1919
gen 1920
mp 511 1845 1921
intro 1922
* 17 51
+ 1924 1
= 1925 69
imp 1926 89
all 1927
imp 1928 89
= 25 1924
imp 1930 89
all 1931
imp 1932 89
* 117 51
= 118 1934
imp 1935 89
all 1936
imp 1937 89
+ 1934 1
= 1939 5
imp 1940 89
all 1941
imp 1942 89
imp 1943 126
imp 1938 1944
= 133 17
imp 1946 89
all 1947
imp 1948 89
imp 113 1475
imp 1949 1950
all 1951
* 5 51
spec 130 5 641
spec 1952 1953 1954
spec 1945 59 1955
= 5 1953
imp 1325 126
spec 115 5 641
spec 1958 1953 1959
= 1 1924
refl 1953
law 1962
subst 1961 1953 5 1334 1963
mp 1957 1960 1964
mp 1933 1956 1965
= 1939 153
imp 1967 89
all 1968
imp 1969 89
imp 370 1970
imp 1548 1971
= 152 1433
imp 1973 89
all 1974
imp 1975 89
imp 113 1976
imp 1552 1977
all 1978
spec 1466 5 1467
spec 1979 51 1980
spec 1972 1 1981
mp 1424 1982 1486
mp 370 1983 641
mp 1929 1966 1984
intro 1985
gen 1986
gen 1987
mp 507 1923 1988
intro 1989
spec 493 1 641
subst 244 5 0 641 641
mp 492 1991 1992
mp 196 641 1993
intro 1994
intro 1995
intro 1996
gen 1997
gen 1998
mp 500 1990 1999
intro 2000
spec 49 1 641
* 0 5
= 1 2003
refl 48
law 2005
subst 2004 48 5 641 2006
subst 1325 48 0 2002 2007
mp 495 641 2008
intro 2009
gen 2010
mp 491 641 2011
intro 2012
dne 2013
intro 2014
gen 2015
mp 494 2001 2016
intro 2017
imp 563 89
imp 2019 89
imp 343 2020
imp 2021 89
imp 2022 89
imp 308 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
spec 2026 1 641
mp 476 1813 641
intro 2030
mp 479 701 2031
intro 2032
mp 482 2029 2033
intro 2034
mp 2028 641 2035
intro 2036
dne 2037
intro 2038
intro 2039
gen 2040
mp 347 662 2041
intro 2042
mp 350 641 2043
intro 2044
dne 2045
intro 2046
intro 2047
gen 2048
mp 488 2018 2049
intro 2050
imp 541 595
imp 818 2052
spec 471 5 641
spec 2053 1 2054
mp 360 2055 641
mp 415 2056 641
intro 2057
gen 2058
intro 2059
gen 2060
mp 475 2051 2061
intro 2062
imp 126 89
imp 2064 595
spec 293 5 641
spec 2065 1 2066
= 174 17
imp 2068 89
all 2069
imp 2070 89
spec 186 5 641
= 525 17
imp 2073 89
all 2074
imp 2075 89
= 174 524
imp 2077 89
all 2078
imp 2079 89
= 534 1351
imp 2081 89
all 2082
imp 2083 89
imp 1402 992
imp 2084 2085
spec 1218 387 1219
spec 2086 5 2087
spec 467 5 641
mp 360 2089 641
mp 2080 2088 2090
= 525 387
imp 2092 89
all 2093
imp 2094 89
= 1352 524
imp 2096 89
all 2097
imp 2098 89
imp 1063 1402
imp 2099 2100
spec 1417 1079 1418
spec 2101 5 2102
= 1352 69
imp 2104 89
all 2105
imp 2106 89
imp 126 2107
imp 122 2108
spec 1466 1 1467
spec 160 5 2110
spec 2109 1 2111
mp 113 2112 641
mp 113 2113 641
mp 2095 2103 2114
mp 408 641 641
intro 2116
intro 2117
mp 414 641 2118
intro 2119
dne 2120
mp 408 2115 2121
mp 2076 2091 2122
mp 2071 2072 2123
intro 2124
mp 205 2067 2125
intro 2126
intro 2127
gen 2128
gen 2129
mp 472 2063 2130
intro 2131
* 51 5
s 2133
+ 2134 1
= 2135 387
imp 2136 89
all 2137
imp 2138 89
= 7 2134
imp 2140 89
all 2141
imp 2142 89
* 51 17
s 2144
= 174 2145
imp 2146 89
all 2147
imp 2148 89
+ 2145 1
= 2150 5
imp 2151 89
all 2152
imp 2153 89
imp 2154 191
imp 2149 2155
imp 113 992
imp 1131 2157
all 2158
s 55
spec 130 198 641
spec 2159 2160 2161
spec 2156 1079 2162
= 198 2160
= 6 1
imp 2165 191
spec 115 198 641
spec 2166 2160 2167
= 1 2134
= 2134 1
+ 1 51
spec 15 1 641
spec 14 51 2172
+ 5 51
= 1 2174
= 2174 1
+ 1 0
s 2177
+ 5 0
s 2179
= 2180 198
add0 1
law 2182
refl 2178
law 2184
subst 2181 2177 1 2183 2185
addS 1 0
law 2187
subst 2176 2178 198 2186 2188
refl 2171
law 2190
subst 2175 2171 198 2189 2191
= 2134 198
spec 56 1 641
refl 2160
law 2195
subst 2193 55 1 2194 2196
subst 2170 198 2171 2192 2197
subst 2170 2171 366 2173 2198
subst 2169 2160 366 2199 2196
subst 2165 2171 366 2173 2192
subst 2165 366 2160 2200 2201
mp 2164 2168 2202
mp 2143 2163 2203
= 2150 524
imp 2205 89
all 2206
imp 2207 89
imp 1063 2154
imp 2208 2209
* 51 117
s 2211
+ 2212 1
= 2213 17
imp 2214 89
all 2215
imp 2216 89
= 2213 5
imp 2218 89
all 2219
imp 2220 89
imp 113 2221
imp 2217 2222
all 2223
spec 130 2160 641
spec 2224 1079 2225
spec 2210 1079 2226
= 2150 69
imp 2228 89
all 2229
imp 2230 89
imp 113 2231
imp 449 2232
imp 360 2233
= 2150 153
imp 2235 89
all 2236
imp 2237 89
imp 113 2238
imp 449 2239
imp 818 2240
all 2241
all 2242
spec 461 51 641
spec 2243 1 2244
spec 2242 1 2245
spec 2234 1 2246
mp 235 2247 641
mp 370 2248 901
spec 97 1 641
mp 97 2249 2250
mp 2139 2227 2251
= 1079 1079
= 387 1
imp 2254 1063
spec 115 1079 641
spec 2255 1079 2256
refl 1079
law 2258
mp 2253 2257 2259
mp 400 2252 2260
mp 2139 2204 2261
intro 2262
gen 2263
mp 468 2132 2264
intro 2265
= 451 1726
imp 2267 89
all 2268
imp 2269 89
* 843 117
s 2271
+ 2272 1
* 1015 117
= 2273 2274
imp 2275 89
all 2276
imp 2277 89
+ 2274 1
= 2279 5
imp 2280 89
all 2281
imp 2282 89
= 2273 5
imp 2284 89
all 2285
imp 2286 89
imp 2283 2287
imp 2278 2288
* 1033 132
s 2290
+ 2291 1
= 2292 17
imp 2293 89
all 2294
imp 2295 89
= 2292 5
imp 2297 89
all 2298
imp 2299 89
imp 113 2300
imp 2296 2301
all 2302
* 416 5
s 153
spec 130 2305 641
spec 2303 2304 2306
spec 2289 70 2307
+ 151 51
+ 2309 1
= 2310 1726
imp 2311 89
all 2312
imp 2313 89
= 451 2309
imp 2315 89
all 2316
imp 2317 89
+ 2271 51
= 2273 2319
imp 2320 89
all 2321
imp 2322 89
+ 2319 1
= 2324 5
imp 2325 89
all 2326
imp 2327 89
imp 2328 2287
imp 2323 2329
+ 153 51
spec 2303 2331 2306
spec 2330 2304 2332
= 2305 2331
= 450 1
imp 2335 2287
spec 115 2305 641
spec 2336 2331 2337
* 5 117
+ 51 2339
= 1 2309
= 2309 1
+ 2339 51
* 17 132
+ 2344 1
+ 1 2344
= 2345 2346
spec 15 2339 641
spec 2347 51 2348
= 2309 2171
* 132 1
* 1 132
= 2351 2352
spec 66 117 641
spec 2353 5 2354
refl 2331
law 2356
subst 2350 153 2339 2355 2357
subst 2342 2343 2340 2349 2358
subst 2341 2331 2340 2359 2357
s 2339
+ 2344 51
= 1 2362
= 2362 1
+ 2339 0
s 2365
+ 2344 0
s 2367
= 2368 198
add0 2339
law 2370
refl 2366
law 2372
subst 2369 2365 2339 2371 2373
addS 2339 0
law 2375
subst 2364 2366 2361 2374 2376
refl 2343
law 2378
subst 2363 2343 2361 2377 2379
= 450 198
refl 2305
law 2382
subst 2381 153 2339 2355 2383
subst 2335 2361 2343 2380 2384
subst 2335 2343 2340 2349 2385
subst 2335 2340 2331 2360 2386
mp 2334 2338 2387
mp 2318 2333 2388
+ 151 17
+ 2390 1
= 2391 1726
imp 2392 89
all 2393
imp 2394 89
= 2310 2390
imp 2396 89
all 2397
imp 2398 89
+ 2271 117
= 2324 2400
imp 2401 89
all 2402
imp 2403 89
+ 2400 1
= 2405 5
imp 2406 89
all 2407
imp 2408 89
imp 2409 2328
imp 2404 2410
+ 2290 51
+ 2412 1
= 2413 17
imp 2414 89
all 2415
imp 2416 89
= 2413 5
imp 2418 89
all 2419
imp 2420 89
imp 113 2421
imp 2417 2422
all 2423
+ 153 5
spec 130 2331 641
spec 2424 2425 2426
spec 2411 2304 2427
= 152 151
imp 2429 89
all 2430
imp 2431 89
+ 2271 1
= 2433 2271
imp 2434 89
all 2435
imp 2436 89
+ 2271 5
= 2324 2438
imp 2439 89
all 2440
imp 2441 89
imp 370 2442
imp 2437 2443
+ 2290 1
= 2445 2290
imp 2446 89
all 2447
imp 2448 89
+ 2290 17
+ 2450 1
+ 2290 5
= 2451 2452
imp 2453 89
all 2454
imp 2455 89
imp 113 2456
imp 2449 2457
all 2458
v n7
* 2460 843
+ 2461 1
= 2462 117
imp 2463 89
all 2464
imp 2465 89
+ 2461 17
+ 2467 1
= 2468 140
imp 2469 89
all 2470
imp 2471 89
imp 113 2472
imp 2466 2473
all 2474
all 2475
spec 149 153 641
spec 2476 153 2477
spec 2459 51 2478
spec 2444 5 2479
spec 97 153 641
mp 2432 2480 2481
mp 449 2482 641
mp 2399 2428 2483
= 2425 2304
= 2390 1
imp 2486 2409
spec 115 2425 641
spec 2487 2304 2488
+ 5 2339
= 1 1726
= 1726 1
+ 51 117
* 2493 5
+ 51 132
* 2495 17
= 2496 1
+ 2133 153
+ 2144 151
= 2499 1
+ 5 153
+ 17 151
= 2502 25
refl 2501
law 2504
subst 2503 153 2339 2355 2505
+ 1 151
= 2499 2507
spec 56 5 641
refl 2498
law 2510
subst 2508 2133 5 2509 2511
subst 2500 2501 2490 2506 2512
* 2495 1
+ 55 2351
= 2514 2515
+ 51 5
* 2517 1
+ 55 59
= 2518 2519
all 2520
spec 80 51 641
spec 2521 117 2522
spec 2516 5 2523
subst 2497 2498 2490 2513 2524
= 1726 1290
= 440 1
+ 117 51
+ 1 132
= 133 2529
spec 15 117 641
spec 2530 51 2531
+ 132 51
= 1 2533
= 2533 1
+ 117 0
s 2536
+ 132 0
s 2538
= 2539 198
add0 117
law 2541
refl 2537
law 2543
subst 2540 2536 117 2542 2544
addS 117 0
law 2546
subst 2535 2537 416 2545 2547
refl 2528
law 2549
subst 2534 2528 416 2548 2550
subst 2527 2528 2493 2532 2551
refl 2304
law 2553
subst 2526 416 2493 2552 2554
subst 2492 2494 2490 2525 2555
subst 2491 2304 2490 2556 2554
+ 2339 5
spec 2347 5 2348
= 2390 42
refl 2425
law 2561
subst 2560 153 2339 2355 2562
subst 2486 2558 2490 2559 2563
subst 2486 2490 2304 2557 2564
mp 2485 2489 2565
mp 2395 2484 2566
mp 2314 2389 2567
mp 2270 2308 2568
= 1016 132
imp 2570 89
all 2571
imp 2572 89
= 2279 1433
imp 2574 89
all 2575
imp 2576 89
imp 126 2577
imp 2573 2578
= 1035 843
imp 2580 89
all 2581
imp 2582 89
= 1115 1444
imp 2584 89
all 2585
imp 2586 89
imp 113 2587
imp 2583 2588
all 2589
s 2460
+ 2591 1
= 2592 117
imp 2593 89
all 2594
imp 2595 89
* 2591 17
+ 2597 1
= 2598 153
imp 2599 89
all 2600
imp 2601 89
imp 113 2602
imp 2596 2603
all 2604
all 2605
spec 162 416 641
spec 2606 17 2607
spec 2590 5 2608
spec 2579 1 2609
mp 445 2610 641
mp 113 2611 641
mp 1731 2569 2612
intro 2613
intro 2614
intro 2615
gen 2616
gen 2617
gen 2618
gen 2619
mp 462 2266 2620
intro 2621
= 396 173
imp 2623 89
all 2624
imp 2625 89
s 173
+ 2627 1
= 2628 390
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
imp 2626 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 438 2638
all 2639
= 396 0
imp 2641 89
all 2642
imp 2643 89
= 366 390
imp 2645 89
all 2646
imp 2647 89
imp 2648 89
imp 2644 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
ind 438
spec 2652 0 641
mp 386 2656 641
intro 2657
mp 2654 2655 2658
= 396 440
imp 2660 89
all 2661
imp 2662 89
s 440
+ 2664 1
= 2665 390
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
imp 2663 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
imp 541 2675
spec 434 5 641
spec 2676 1 2677
mp 415 2678 641
mp 432 641 2679
intro 2680
gen 2681
mp 437 641 2682
intro 2683
dne 2684
intro 2685
gen 2686
mp 2640 2659 2687
mp 439 2622 2688
intro 2689
= 1657 173
imp 2691 89
all 2692
imp 2693 89
s 6
* 2695 2695
= 2628 2696
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
imp 2694 2701
imp 2702 89
spec 430 198 641
* 2627 2627
= 7 2705
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
imp 1670 2710
imp 2711 89
= 8 1047
imp 2713 89
all 2714
imp 2715 89
= 390 1
imp 2716 2717
imp 1670 2718
spec 219 1673 641
spec 2719 6 2720
= 422 5
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
= 8 416
imp 2727 89
all 2728
imp 2729 89
imp 2726 2730
spec 297 6 641
spec 2731 1673 2732
mp 2633 2733 641
mp 2694 2721 2734
mp 412 641 641
intro 2736
intro 2737
mp 414 641 2738
intro 2739
dne 2740
mp 412 2735 2741
spec 403 198 641
subst 2712 1673 6 2742 2743
mp 2703 2704 2744
intro 2745
mp 432 641 2746
intro 2747
spec 430 1 641
= 25 173
imp 2750 89
all 2751
imp 2752 89
imp 126 1063
imp 529 2754
= 1352 17
imp 2756 89
all 2757
imp 2758 89
imp 113 1402
imp 2759 2760
all 2761
spec 130 1079 641
spec 2762 5 2763
spec 2755 6 2764
mp 408 2765 2121
spec 107 5 641
mp 2753 2766 2767
mp 2626 641 2768
mp 2632 2769 641
intro 2770
mp 2635 2749 2771
intro 2772
mp 432 641 2773
intro 2774
mp 2633 2748 2775
intro 2776
dne 2777
intro 2778
gen 2779
gen 2780
mp 435 2690 2781
intro 2782
spec 97 1079 641
mp 400 641 2784
spec 394 1 641
mp 394 2785 2786
intro 2787
gen 2788
mp 404 2783 2789
intro 2790
s 1079
+ 1 1
+ 2792 2793
= 2794 1673
spec 392 2793 641
+ 5 5
+ 388 2797
= 2798 1
+ 1 1079
+ 1 2800
+ 51 2801
= 1 390
* 366 366
* 2517 2517
= 2805 1
+ 366 2800
+ 2517 1
+ 51 8
= 2808 2809
all 2810
spec 23 51 641
spec 2811 1 2812
spec 2810 2800 2813
* 51 366
* 1 366
+ 2815 2816
* 51 2517
* 5 2517
+ 2818 2819
= 2820 1
+ 366 2816
+ 2517 2819
= 2823 2808
= 2819 1
+ 52 1079
+ 1953 387
+ 1 387
= 2827 2828
spec 53 1 641
refl 2826
law 2831
subst 2829 52 1 2830 2832
* 5 366
+ 1953 59
= 2834 2835
spec 74 1 641
spec 73 51 2837
spec 2836 1 2838
subst 2825 2826 2800 2833 2839
refl 2822
law 2841
subst 2824 2816 2800 2840 2842
+ 1 2819
= 2820 2844
= 2818 1
+ 379 55
+ 379 2133
= 2848 1
+ 51 55
+ 51 2133
= 2851 366
refl 2850
law 2853
subst 2852 55 1 2194 2854
+ 1 2133
= 2848 2856
spec 56 51 641
refl 2847
law 2859
subst 2857 379 51 2858 2860
subst 2849 2850 366 2855 2861
= 2815 2847
* 51 8
+ 2133 55
= 2864 2865
all 2866
spec 74 51 641
spec 2867 51 2868
spec 2863 1 2869
subst 2846 2847 366 2862 2870
refl 2817
law 2872
subst 2845 2815 366 2871 2873
subst 2821 2822 2807 2843 2874
spec 2521 1 2522
spec 2520 366 2876
subst 2806 2817 2807 2875 2877
subst 2806 2807 2802 2814 2878
* 366 198
* 2517 6
= 2881 2518
refl 2880
law 2883
subst 2882 198 366 2201 2884
* 1 6
= 390 2886
refl 1673
law 2888
subst 2887 198 366 2201 2889
subst 2717 2880 2804 2885 2890
subst 2717 2804 2802 2879 2891
subst 2803 1673 2802 2892 2889
+ 51 1079
+ 2894 2793
+ 51 387
+ 2896 2797
= 2897 1
+ 1079 2793
+ 51 2899
+ 387 2797
+ 51 2901
= 2902 366
= 2901 1
+ 1079 1
+ 1 2905
+ 387 5
+ 5 2907
= 2908 8
= 396 2828
spec 15 1079 641
spec 2910 1 2911
refl 2906
law 2913
subst 2909 2905 2800 2912 2914
+ 387 8
+ 5 396
= 2916 2917
+ 524 8
+ 5 525
= 2919 2920
all 2921
spec 34 1079 641
spec 2922 1 2923
spec 2918 1 2924
subst 2904 2906 2801 2915 2925
refl 2900
law 2927
subst 2903 2899 2801 2926 2928
+ 2896 1
+ 51 396
= 2930 2931
spec 2811 1079 2812
spec 2932 2793 2933
subst 2898 2900 2802 2929 2934
+ 1 2797
= 2798 2936
= 388 1
+ 1079 51
spec 2910 51 2911
+ 387 51
= 1 2941
= 2941 1
+ 1079 0
s 2944
+ 387 0
s 2946
= 2947 198
add0 1079
law 2949
refl 2945
law 2951
subst 2948 2944 1079 2950 2952
addS 1079 0
law 2954
subst 2943 2945 2792 2953 2955
refl 2939
law 2957
subst 2942 2939 2792 2956 2958
subst 2938 2939 2894 2940 2959
refl 2794
law 2961
subst 2937 2792 2894 2960 2962
subst 2799 2895 2802 2935 2963
subst 2799 2802 1673 2893 2964
mp 2795 2796 2965
intro 2966
gen 2967
mp 395 2791 2968
intro 2969
+ 373 0
= 2971 0
spec 376 0 641
= 2971 1
+ 0 0
add0 0
law 2976
= 2971 2177
mul0 0
law 2979
refl 2971
law 2981
subst 2978 373 0 2980 2982
subst 2974 2975 0 2977 2983
mp 2972 2973 2984
intro 2985
mp 378 641 2986
+ 51 0
= 2988 379
spec 381 0 641
= 2988 1
= 1 379
refl 379
law 2993
subst 2992 379 51 2858 2994
add0 51
law 2996
subst 2991 51 379 2995 2997
mp 2989 2990 2998
intro 2999
mp 383 2987 3000
intro 3001
mp 386 2970 3002
intro 3003
spec 203 1 641
spec 1306 1 1307
mp 370 3006 641
subst 344 1 0 641 1332
mp 1273 3007 3008
intro 3009
mp 197 3005 3010
intro 3011
gen 3012
mp 372 3004 3013
intro 3014
= 17 51
imp 3016 89
imp 1326 351
imp 3017 3018
imp 282 3019
spec 355 5 641
spec 3020 1 3021
mp 278 3022 641
= 51 5
imp 235 1268
spec 194 51 641
spec 3025 5 3026
mp 360 3027 641
subst 563 5 51 641 1777
mp 3024 3028 3029
intro 3030
mp 341 3023 3031
spec 1327 1 1328
mp 191 3033 641
mp 192 3032 3034
intro 3035
intro 3036
intro 3037
gen 3038
gen 3039
mp 365 3015 3040
intro 3041
mp 347 641 641
intro 3043
intro 3044
mp 349 641 3045
intro 3046
dne 3047
spec 346 5 3048
mp 278 3049 641
mp 341 3050 641
mp 109 641 3051
intro 3052
intro 3053
intro 3054
intro 3055
gen 3056
gen 3057
mp 356 3042 3058
intro 3059
imp 304 89
= 1 314
imp 3062 89
= 225 117
imp 3064 89
all 3065
imp 3066 89
imp 278 229
imp 324 3068
all 3069
spec 286 224 641
spec 3070 1 3071
spec 3069 17 3072
* 224 6
= 3074 1
spec 227 6 641
* 224 173
= 3077 1
s 314
+ 326 1
= 3080 5
imp 3081 89
all 3082
imp 3083 89
= 8 326
imp 3085 89
all 3086
imp 3087 89
spec 219 1 641
spec 218 3079 3089
spec 222 1 641
spec 221 3079 3091
mp 331 3092 641
mp 3088 3090 3093
= 314 1
imp 3095 89
+ 300 1
= 3097 5
imp 3098 89
all 3099
imp 3100 89
* 224 117
+ 3102 51
+ 3103 1
= 3104 5
imp 3105 89
all 3106
imp 3107 89
= 300 1
imp 3109 89
s 3103
+ 3111 1
= 3112 5
imp 3113 89
all 3114
imp 3115 89
imp 3110 3116
imp 3108 3117
spec 215 314 641
spec 3118 1 3119
spec 296 314 1650
mp 3061 3121 641
mp 3101 3120 3122
= 1 300
refl 314
law 3125
subst 3124 314 1 641 3126
mp 3062 641 3127
intro 3128
mp 3096 3123 3129
mp 3084 3094 3130
subst 344 1 3079 3131 1332
+ 51 2797
+ 51 3133
= 1 326
= 326 1
+ 3133 51
+ 17 17
+ 51 3138
+ 3139 51
= 3140 1
+ 2797 51
+ 51 3142
+ 3138 51
+ 51 3144
= 3145 366
= 3144 1
+ 5 2517
+ 17 366
+ 51 25
= 3149 3150
+ 117 8
+ 5 118
= 3152 3153
all 3154
spec 34 5 641
spec 3155 51 3156
spec 3151 5 3157
+ 5 2174
+ 17 51
+ 17 3160
= 3161 25
= 25 42
spec 15 5 641
spec 3163 51 3164
refl 3159
law 3166
subst 3162 2174 2517 3165 3167
+ 3138 1
+ 17 25
= 3169 3170
= 164 3152
all 3172
spec 23 5 641
spec 3173 5 3174
spec 3171 51 3175
subst 3147 3159 3148 3168 3176
subst 3147 3148 3133 3158 3177
refl 3143
law 3179
subst 3146 3142 3133 3178 3180
+ 3139 1
+ 51 3169
= 3182 3183
spec 2811 2797 2812
spec 3184 51 3185
subst 3141 3143 3134 3181 3186
s 3133
= 1 3140
+ 3133 0
s 3190
+ 3139 0
s 3192
= 3193 198
add0 3133
law 3195
refl 3191
law 3197
subst 3194 3190 3133 3196 3198
addS 3133 0
law 3200
subst 3141 3191 3188 3199 3201
refl 3137
law 3203
subst 3189 3137 3188 3202 3204
= 326 198
= 300 2171
= 299 1
+ 51 51
* 3209 5
* 3209 17
= 3211 1
+ 2133 2133
+ 2144 2144
= 3214 1
+ 5 2133
+ 17 2144
= 3217 25
refl 3216
law 3219
subst 3218 2133 5 2509 3220
+ 1 2144
= 3214 3222
refl 3213
law 3224
subst 3223 2133 5 2509 3225
subst 3215 3216 2797 3221 3226
* 3209 1
+ 55 55
= 3228 3229
spec 2521 51 2522
spec 3230 5 3231
subst 3212 3213 2797 3227 3232
= 299 1290
= 1 3209
= 3209 1
s 2988
= 3237 198
refl 3237
law 3239
subst 3238 2988 51 2997 3240
addS 51 0
law 3242
subst 3236 3237 224 3241 3243
refl 3209
law 3245
subst 3235 3209 224 3244 3246
refl 313
law 3248
subst 3234 224 3209 3247 3249
subst 3208 3210 2797 3233 3250
subst 3207 313 2797 3251 3126
subst 3109 3142 3133 3178 3252
refl 3079
law 3254
subst 3206 314 3133 3253 3255
subst 3136 3188 3137 3205 3256
subst 3136 3137 3134 3187 3257
subst 3135 3079 3134 3258 3255
* 3209 2517
+ 51 17
* 3209 3261
= 3262 1
+ 2517 2517
+ 3261 3261
= 3265 1
+ 51 3148
+ 17 3261
+ 51 3268
= 3269 366
refl 3267
law 3271
subst 3270 3148 3133 3158 3272
+ 3261 1
= 3274 3150
spec 2811 5 2812
spec 3275 2517 3276
subst 3266 3267 3134 3273 3277
+ 2818 2818
* 51 3261
+ 3280 3280
= 3281 1
+ 2517 2818
+ 3261 3280
= 3284 3274
= 3280 1
+ 379 2144
= 3287 1
+ 51 2144
= 3289 366
refl 2851
law 3291
subst 3290 2133 5 2509 3292
= 3287 3222
refl 2848
law 3295
subst 3294 379 51 2858 3296
subst 3288 2851 2517 3293 3297
spec 2863 5 2869
subst 3286 2848 2517 3298 3299
refl 3283
law 3301
subst 3285 2818 2517 3300 3302
+ 1 3280
= 3281 3304
refl 3279
law 3306
subst 3305 2818 2517 3300 3307
subst 3282 3283 3264 3303 3308
spec 3230 2517 3231
subst 3263 3279 3264 3309 3310
subst 3263 3264 3134 3278 3311
* 3209 6
* 3209 173
= 3314 3228
= 173 1
= 1 3160
= 3160 1
+ 17 0
s 3319
= 3320 198
add0 5
law 3322
refl 2180
law 3324
subst 3321 2179 5 3323 3325
addS 5 0
law 3327
subst 3318 2180 6 3326 3328
refl 2174
law 3330
subst 3317 2174 6 3329 3331
subst 3316 2174 2517 3165 3332
refl 3313
law 3334
subst 3315 6 2517 3333 3335
* 1 173
= 3077 3337
refl 3074
law 3339
subst 3338 224 3209 3247 3340
subst 3078 3313 3260 3336 3341
subst 3078 3260 3134 3312 3342
subst 3078 3134 3079 3259 3343
subst 3078 3079 1 3132 3344
mp 3075 3076 3345
intro 3346
mp 229 3073 3347
mp 308 3348 641
mp 3067 641 3349
intro 3350
mp 309 641 3351
intro 3352
subst 344 1 314 641 1332
subst 667 314 1 3354 641
mp 309 641 3355
intro 3356
mp 3063 3353 3357
intro 3358
dne 3359
mp 309 641 3360
intro 3361
= 7 3103
imp 3363 89
all 3364
imp 3365 89
imp 3366 667
imp 235 3367
spec 3368 1 641
mp 235 3369 641
mp 304 3370 641
mp 309 641 3371
intro 3372
mp 3061 3362 3373
intro 3374
dne 3375
intro 3376
intro 3377
gen 3378
intro 3379
intro 3380
intro 3381
gen 3382
gen 3383
mp 339 3060 3384
intro 3385
imp 209 89
spec 293 1 641
spec 292 5 3388
mp 3387 3389 641
mp 191 641 3390
intro 3391
dne 3392
intro 3393
gen 3394
gen 3395
mp 298 3386 3396
intro 3397
imp 2064 984
spec 211 5 641
spec 3399 1 3400
mp 205 3401 641
mp 209 1791 3402
spec 1958 1 1959
subst 344 1 5 641 1332
mp 109 3404 3405
mp 113 641 3406
intro 3407
mp 476 3403 3408
intro 3409
gen 3410
gen 3411
mp 294 3398 3412
intro 3413
= 2351 17
imp 3415 89
all 3416
imp 3417 89
* 843 1
= 3419 117
imp 3420 89
all 3421
imp 3422 89
* 132 59
= 3424 17
spec 3421 59 641
* 843 69
= 3427 1
* 1433 1
* 1457 5
= 3430 1
= 3430 64
refl 3429
law 3433
subst 3432 1433 117 641 3434
subst 3431 270 17 641 3435
= 1 3430
* 1457 1
* 843 70
= 3438 3439
* 1033 5
* 3441 1
* 1033 59
= 3442 3443
all 3444
spec 86 132 641
spec 3445 5 3446
spec 3440 1 3447
subst 3437 3429 3424 3448 3434
subst 3428 3429 17 3436 3449
mp 3425 3426 3450
intro 3451
mp 3423 641 3452
intro 3453
gen 3454
mp 273 641 3455
intro 3456
dne 3457
mp 3418 641 3458
intro 3459
gen 3460
mp 273 641 3461
intro 3462
dne 3463
intro 3464
intro 3465
gen 3466
gen 3467
gen 3468
mp 287 3414 3469
intro 3470
spec 97 224 641
mp 254 641 3472
mp 229 641 641
spec 186 1 641
= 174 224
imp 3476 89
all 3477
imp 3478 89
imp 235 191
imp 3479 3480
spec 2159 224 2161
spec 3481 1 3482
mp 258 3483 641
mp 235 3484 641
mp 185 3475 3485
intro 3486
dne 3487
intro 3488
intro 3489
gen 3490
mp 261 3474 3491
intro 3492
mp 264 3473 3493
intro 3494
intro 3495
gen 3496
mp 269 3471 3497
intro 3498
= 8 224
imp 3500 89
all 3501
imp 3502 89
spec 218 224 3089
spec 221 224 3091
mp 240 3505 641
mp 3503 3504 3506
mp 235 3507 641
subst 344 1 224 3508 1332
subst 309 224 1 3509 641
intro 3510
intro 3511
gen 3512
intro 3513
gen 3514
mp 250 3499 3515
intro 3516
+ 3160 1
= 3518 2174
imp 3519 89
all 3520
imp 3521 89
+ 132 5
+ 3523 1
= 3524 18
imp 3525 89
all 3526
imp 3527 89
imp 3528 1949
all 3529
spec 171 5 641
spec 3530 1 3531
spec 169 51 3532
= 174 2174
imp 3534 89
all 3535
imp 3536 89
= 3518 173
imp 3538 89
all 3539
imp 3540 89
+ 2528 1
= 3542 416
imp 3543 89
all 3544
imp 3545 89
= 3542 5
imp 3547 89
all 3548
imp 3549 89
imp 992 3550
imp 3546 3551
+ 2533 1
= 3553 17
imp 3554 89
all 3555
imp 3556 89
= 3553 5
imp 3558 89
all 3559
imp 3560 89
imp 113 3561
imp 3557 3562
all 3563
spec 130 2174 641
spec 3564 6 3565
spec 3552 2171 3566
= 2174 6
imp 3318 3550
spec 115 2174 641
spec 3569 6 3570
= 1 173
refl 6
law 3573
subst 3572 6 2517 3333 3574
subst 3318 2517 6 3575 3165
mp 3568 3571 3576
mp 3541 3567 3577
= 7 2174
imp 3579 89
all 3580
imp 3581 89
spec 1215 2171 1220
mp 178 3583 641
= 198 2171
spec 2166 2171 2167
subst 2175 2171 366 2173 2191
subst 2165 366 2171 3587 2201
mp 3585 3586 3588
mp 3582 3584 3589
mp 3537 3578 3590
mp 3522 3533 3591
intro 3592
gen 3593
gen 3594
mp 223 3517 3595
intro 3596
spec 1218 1 1219
spec 2158 5 3598
imp 1326 992
imp 126 3600
spec 215 5 641
spec 3601 1 3602
mp 113 3603 641
mp 192 3604 641
mp 191 3599 3605
mp 209 3606 641
mp 2071 2072 3607
intro 3608
dne 3609
intro 3610
intro 3611
gen 3612
gen 3613
mp 220 3597 3614
intro 3615
mp 197 3005 641
spec 443 1 641
+ 440 5
= 3619 1
= 1 138
refl 140
law 3622
subst 3621 140 17 641 3623
subst 819 17 140 3624 930
= 3619 133
subst 563 5 198 641 1777
+ 1 117
+ 51 3628
+ 117 198
+ 132 6
= 1 3631
= 3631 1
+ 117 366
+ 132 2517
= 3635 1
+ 51 118
+ 51 3523
= 3638 366
spec 2530 1 2531
refl 3637
law 3641
subst 3639 118 3628 3640 3642
+ 132 366
+ 51 133
= 3644 3645
+ 843 8
+ 5 1452
= 3647 3648
all 3649
spec 34 117 641
spec 3650 51 3651
spec 3646 1 3652
subst 3636 3637 3629 3643 3653
= 3631 133
refl 3630
law 3656
subst 3655 198 366 2201 3657
subst 3633 3634 3629 3654 3658
subst 3632 3630 3629 3659 3657
+ 2493 1
+ 2495 5
= 3662 1
+ 2495 1
= 3664 3645
spec 2811 117 2812
spec 3665 1 3666
subst 3663 3637 3629 3643 3667
= 3619 13
refl 534
law 3670
subst 3669 416 2493 2552 3671
subst 3620 3661 3629 3668 3672
subst 3620 3629 3630 3660 3673
subst 3626 198 5 3627 3674
subst 3620 140 17 3625 3675
mp 1128 3618 3676
intro 3677
mp 445 641 3678
intro 3679
gen 3680
mp 201 3617 3681
intro 3682
dne 3683
mp 1131 641 3684
intro 3685
= 117 1
= 117 118
= 1 2536
add0 17
law 3690
refl 3319
law 3692
subst 3689 3319 17 3691 3693
subst 3688 0 1 3008 3694
subst 3687 25 5 641 3695
mp 37 641 3696
intro 3697
dne 3698
mp 1131 641 3699
intro 3700
mp 197 3686 3701
intro 3702
dne 3703
mp 1131 641 3704
intro 3705
gen 3706
mp 112 641 3707
intro 3708
dne 3709
intro 3710
intro 3711
gen 3712
gen 3713
mp 216 3616 3714
intro 3715
= 8 173
imp 3717 89
all 3718
imp 3719 89
imp 295 3720
all 3721
imp 211 3722
all 3723
imp 102 89
= 8 0
imp 3726 89
all 3727
imp 3728 89
imp 3725 3729
all 3730
ind 211
mp 102 641 1279
intro 3733
dne 3734
intro 3735
gen 3736
mp 3731 3732 3737
= 25 416
imp 3739 89
all 3740
imp 3741 89
= 8 440
imp 3743 89
all 3744
imp 3745 89
spec 179 17 932
spec 1481 1 641
= 441 6
imp 3749 89
all 3750
imp 3751 89
imp 1475 3752
spec 180 17 641
spec 3753 1 3754
mp 126 3755 641
subst 1090 198 5 3627 3756
mp 1131 641 3757
intro 3758
mp 2064 3748 3759
mp 984 3747 3760
subst 3746 198 5 3627 3761
mp 3742 641 3762
intro 3763
gen 3764
mp 201 3617 3765
intro 3766
dne 3767
mp 3720 641 3768
intro 3769
spec 102 6 641
subst 2730 0 1 3008 3771
mp 3720 641 3772
intro 3773
mp 197 3770 3774
intro 3775
dne 3776
intro 3777
gen 3778
intro 3779
gen 3780
mp 3724 3738 3781
mp 212 3716 3782
intro 3783
= 198 0
imp 3785 89
= 6 198
imp 3787 89
all 3788
imp 3789 89
imp 3786 3790
imp 203 3791
all 3792
= 0 0
imp 3794 89
= 0 198
imp 3796 89
all 3797
imp 3798 89
imp 3795 3799
ind 203
mp 3794 641 1318
intro 3802
dne 3803
intro 3804
mp 3800 3801 3805
= 198 198
spec 3788 1 641
refl 198
law 3809
mp 3807 3808 3810
intro 3811
intro 3812
intro 3813
gen 3814
mp 3793 3806 3815
mp 204 3784 3816
intro 3817
mp 191 3599 641
spec 115 1 641
spec 114 5 3820
subst 563 5 1 641 1777
mp 344 3821 3822
mp 209 3819 3823
mp 2071 2072 3824
intro 3825
intro 3826
gen 3827
gen 3828
mp 195 3818 3829
intro 3830
nz 1
law 3832
+ 5 198
= 3834 2179
+ 1 6
= 3836 2177
= 6 0
imp 3837 3838
+ 1 173
= 3840 13
= 173 5
imp 3841 3842
all 3843
spec 46 198 641
spec 3844 0 3845
spec 3839 5 3846
+ 17 6
= 3848 1
+ 173 5
= 3850 1
= 1 3319
refl 2179
law 3853
subst 3852 2179 5 3323 3854
subst 3851 5 2179 3855 641
+ 51 13
= 1 3850
+ 3261 5
= 3859 1
+ 51 18
= 3861 366
spec 3163 1 3164
refl 2809
law 3864
subst 3862 8 13 3863 3865
spec 3275 1 3276
subst 3860 2809 3857 3866 3867
= 3850 13
refl 7
law 3870
subst 3869 6 2517 3333 3871
subst 3851 2808 3857 3868 3872
subst 3858 7 3857 3873 3871
+ 5 366
+ 17 2517
= 3876 1
spec 3151 1 3157
subst 3877 2809 3857 3866 3878
= 3848 25
refl 3834
law 3881
subst 3880 198 366 2201 3882
subst 3849 3875 3857 3879 3883
subst 3849 3857 7 3874 3884
subst 3849 7 2179 3856 3885
mp 3835 3847 3886
mp 3785 3833 3887
mp 89 641 3888
intro 3889
gen 3890
mp 184 641 3891
intro 3892
dne 3893
intro 3894
gen 3895
mp 187 3831 3896
intro 3897
spec 1211 1 641
+ 416 5
= 3900 198
= 1 140
refl 25
law 3903
subst 3902 25 5 641 3904
subst 563 5 25 3905 1777
= 3900 1
+ 51 42
s 25
s 140
= 1 3910
= 3910 1
+ 42 51
+ 5 117
+ 3914 51
= 3915 1
+ 1 3261
= 3875 2809
spec 34 1 641
spec 33 51 3919
spec 3918 17 3920
+ 1 3160
+ 5 2528
= 3923 8
= 118 3628
spec 15 17 641
spec 3925 51 3926
refl 3922
law 3928
subst 3924 3160 3261 3927 3929
+ 3914 1
= 3931 3153
spec 23 1 641
spec 22 17 3933
spec 3932 51 3934
subst 3916 3922 3917 3930 3935
subst 3916 3917 3908 3921 3936
s 42
= 1 3915
+ 42 0
s 3940
+ 3914 0
s 3942
= 3943 198
add0 42
law 3945
refl 3941
law 3947
subst 3944 3940 42 3946 3948
addS 42 0
law 3950
subst 3916 3941 3938 3949 3951
refl 3913
law 3953
subst 3939 3913 3938 3952 3954
= 3910 198
spec 3925 1 3926
refl 3909
law 3958
subst 3956 25 42 3957 3959
subst 3912 3938 3913 3955 3960
subst 3912 3913 3908 3937 3961
subst 3911 3909 3908 3962 3959
+ 2493 5
= 3964 1
+ 51 140
= 3966 366
refl 3150
law 3968
subst 3967 25 42 3957 3969
= 3661 3637
spec 2811 17 2812
spec 3971 1 3972
subst 3965 3150 3908 3970 3973
= 3900 13
= 416 1
= 1 2528
= 2528 1
= 2537 198
refl 3320
law 3980
subst 3979 3319 17 3691 3981
addS 17 0
law 3983
subst 3978 3320 173 3982 3984
refl 3160
law 3986
subst 3977 3160 173 3985 3987
subst 3976 3160 3261 3927 3988
refl 174
law 3990
subst 3975 173 3261 3989 3991
subst 3907 3274 3908 3974 3992
subst 3907 3908 3909 3963 3993
subst 3901 25 5 3906 3994
mp 175 3899 3995
intro 3996
mp 1213 641 3997
intro 3998
gen 3999
mp 112 641 4000
intro 4001
dne 4002
intro 4003
gen 4004
gen 4005
mp 181 3898 4006
intro 4007
spec 135 1 641
+ 118 5
= 4010 18
= 3524 118
= 3523 117
imp 4012 4013
+ 843 17
+ 4015 1
= 4016 8
= 4015 5
imp 4017 4018
all 4019
spec 40 118 641
spec 4020 17 4021
spec 4014 5 4022
+ 3523 17
= 4024 1
+ 1 3914
+ 138 5
= 1 4027
= 4027 1
+ 17 132
+ 4030 5
= 4031 1
+ 5 3628
spec 3155 1 3156
spec 32 117 4034
+ 17 3523
= 4036 25
refl 3153
law 4038
subst 4037 118 3628 3640 4039
+ 4030 1
+ 17 133
= 4041 4042
spec 3173 117 3174
spec 4043 1 4044
subst 4032 3153 4033 4040 4045
subst 4032 4033 4026 4035 4046
= 4027 13
spec 2530 5 2531
refl 164
law 4050
subst 4048 140 3914 4049 4051
subst 4029 3931 4026 4047 4052
subst 4028 164 4026 4053 4051
+ 3628 5
+ 5 132
+ 4056 17
= 4057 1
+ 1 140
+ 5 138
= 4060 8
refl 4059
law 4062
subst 4061 140 3914 4049 4063
+ 4056 1
+ 5 133
= 4065 4066
spec 22 117 3933
spec 4067 5 4068
subst 4058 4059 4026 4064 4069
= 4024 42
refl 4010
law 4072
subst 4071 118 3628 3640 4073
subst 4025 4055 4026 4070 4074
subst 4025 4026 164 4054 4075
subst 4025 164 18 641 4076
mp 4011 4023 4077
mp 119 4009 4078
intro 4079
mp 137 641 4080
intro 4081
gen 4082
mp 167 641 4083
intro 4084
dne 4085
intro 4086
gen 4087
gen 4088
gen 4089
mp 172 4008 4090
intro 4091
= 2433 151
imp 4093 89
all 4094
imp 4095 89
= 2445 2271
imp 4097 89
all 4098
imp 4099 89
+ 2339 2351
+ 2271 4101
= 4102 151
spec 4098 4101 641
+ 2344 64
+ 2290 4105
* 1 117
= 4106 4107
+ 843 5
= 1 843
+ 1033 17
= 1 4111
refl 4109
law 4113
subst 4112 4109 132 641 4114
refl 132
law 4116
subst 4110 132 4109 4115 4117
* 4111 5
+ 2344 4119
+ 2290 4120
* 4111 1
= 4121 4122
= 1 3523
refl 118
law 4125
subst 4124 118 17 641 4126
subst 819 17 118 4127 930
= 4121 1
* 1 843
* 117 843
+ 2339 4131
+ 4130 4132
+ 64 4133
* 4109 118
* 4111 3523
= 1 4136
= 4136 1
+ 5 843
* 4139 3628
+ 17 1033
* 4141 4056
= 4142 1
+ 64 2339
+ 4130 4131
+ 4144 4145
+ 1287 2344
* 5 1033
* 132 1033
+ 4148 4149
+ 4147 4150
= 4151 1
+ 2339 4145
+ 64 4153
+ 2344 4150
+ 1287 4155
+ 1287 1
= 4156 4157
+ 4148 1
+ 2344 4159
+ 4148 2345
= 4160 4161
+ 4131 8
+ 4131 1
+ 5 4164
= 4163 4165
all 4166
spec 34 2339 641
spec 4167 4130 4168
spec 4162 4131 4169
refl 4154
law 4171
subst 4158 4153 4133 4170 4172
+ 4147 1
+ 1287 2345
= 4174 4175
* 17 117
+ 4177 5
+ 4178 1
+ 4177 8
= 4179 4180
all 4181
spec 23 64 641
spec 4182 2339 4183
spec 4176 4145 4184
subst 4152 4154 4134 4173 4185
* 5 3628
* 843 3628
+ 4187 4188
* 17 4056
* 1033 4056
+ 4190 4191
= 4192 1
+ 4144 4188
+ 4147 4191
= 4195 4174
= 4191 1
+ 3419 2271
+ 3441 2290
= 4199 1
+ 4130 2271
+ 4148 2290
= 4202 4159
* 1033 1
* 1 1033
= 4204 4205
spec 66 843 641
spec 4206 117 4207
refl 4201
law 4209
subst 4203 2271 4131 4208 4210
+ 1 2290
= 4199 4212
spec 4206 1 4207
refl 4198
law 4215
subst 4213 3419 4130 4214 4216
subst 4200 4201 4145 4211 4217
* 1033 8
+ 3441 4204
= 4219 4220
* 2460 8
* 2460 5
* 2460 1
+ 4223 4224
= 4222 4225
all 4226
spec 74 843 641
spec 4227 1 4228
spec 4221 117 4229
subst 4197 4198 4145 4218 4230
refl 4194
law 4232
subst 4196 4188 4145 4231 4233
+ 1 4191
= 4192 4235
= 4190 1
+ 59 2339
+ 69 2344
= 4239 2346
refl 4238
law 4241
subst 4240 59 64 1293 4242
* 117 8
+ 153 270
= 4244 4245
all 4246
spec 74 5 641
spec 4247 1 4248
spec 72 117 4249
subst 4237 4238 4144 4243 4250
refl 4189
law 4252
subst 4236 4187 4144 4251 4253
subst 4193 4194 4146 4234 4254
* 4141 1
+ 70 4204
= 4256 4257
* 140 1
+ 270 59
= 4259 4260
all 4261
spec 80 5 641
spec 4262 843 4263
spec 4258 3628 4264
subst 4143 4189 4146 4255 4265
subst 4143 4146 4134 4186 4266
* 4139 118
* 4141 3523
= 4269 4256
refl 4268
law 4271
subst 4270 118 3628 3640 4272
* 1 3523
= 4136 4274
+ 1 1033
= 1570 4276
spec 15 843 641
spec 4277 5 4278
refl 4135
law 4280
subst 4275 4109 4139 4279 4281
subst 4138 4268 4140 4273 4282
subst 4138 4140 4134 4267 4283
subst 4137 4135 4134 4284 4281
+ 4130 2339
+ 64 4286
+ 4131 4287
+ 4148 2344
+ 1287 4289
+ 4149 4290
= 4291 1
+ 4131 4286
+ 64 4293
+ 4149 4289
+ 1287 4295
= 4296 4157
= 4295 1
+ 4131 2339
+ 4130 4299
+ 4149 2344
+ 4148 4301
= 4302 4159
+ 4149 1
+ 1 4149
= 4304 4305
spec 15 4131 641
spec 4306 2339 4307
refl 4300
law 4309
subst 4303 4299 4132 4308 4310
+ 4149 4159
+ 4148 4304
= 4312 4313
* 843 2460
+ 4315 8
+ 4315 1
+ 5 4317
= 4316 4318
all 4319
spec 34 4131 641
spec 4320 4130 4321
spec 4314 2339 4322
subst 4298 4300 4133 4311 4323
refl 4294
law 4325
subst 4297 4293 4133 4324 4326
+ 4149 4157
+ 1287 4304
= 4328 4329
spec 4320 64 4321
spec 4330 4286 4331
subst 4292 4294 4134 4327 4332
* 4109 1
+ 2339 4334
+ 4131 4335
+ 4149 4120
= 4337 4304
= 4120 1
+ 64 4130
+ 2339 4340
+ 1287 4148
+ 2344 4342
= 4343 1
+ 2339 4130
+ 64 4345
+ 2344 4148
+ 1287 4347
= 4348 4157
spec 2347 4130 2348
refl 4346
law 4351
subst 4349 4345 4286 4350 4352
+ 2344 4157
= 4354 4175
spec 4167 64 4168
spec 4355 4130 4356
subst 4344 4346 4287 4353 4357
= 4120 2345
= 4119 1
* 4139 1
* 4141 5
= 4362 1
+ 59 3419
+ 69 3441
= 4365 1
+ 64 3419
+ 1287 3441
= 4368 4157
refl 4367
law 4370
subst 4369 3419 4130 4214 4371
+ 1 3441
= 4365 4373
refl 4364
law 4375
subst 4374 59 64 1293 4376
subst 4366 4367 4340 4372 4377
spec 4258 1 4264
subst 4363 4364 4340 4378 4379
= 4119 64
refl 4334
law 4382
subst 4381 4109 4139 4279 4383
subst 4360 4361 4340 4380 4384
refl 4335
law 4386
subst 4359 4334 4340 4385 4387
subst 4339 4341 4287 4358 4388
refl 4336
law 4390
subst 4338 4335 4287 4389 4391
+ 1 4120
= 4121 4393
+ 2271 4335
refl 4395
law 4396
subst 4394 2271 4131 4208 4397
subst 4129 4336 4288 4392 4398
subst 4129 4288 4134 4333 4399
subst 4129 4134 4135 4285 4400
subst 4123 118 17 4128 4401
subst 4108 4109 132 4118 4402
mp 4103 4104 4403
intro 4404
mp 4100 641 4405
intro 4406
gen 4407
mp 121 641 4408
intro 4409
dne 4410
mp 4096 641 4411
intro 4412
gen 4413
mp 136 641 4414
intro 4415
dne 4416
intro 4417
intro 4418
gen 4419
gen 4420
gen 4421
gen 4422
mp 163 4092 4423
intro 4424
+ 843 117
+ 4426 1
= 4427 138
imp 4428 89
all 4429
imp 4430 89
+ 1033 132
+ 4432 1
= 4433 4426
imp 4434 89
all 4435
imp 4436 89
+ 4426 8
= 4438 138
spec 4435 8 641
+ 4432 18
= 4441 3628
+ 4111 1
= 4441 4443
= 4441 1
+ 117 843
+ 5 4446
+ 1 4447
+ 4109 118
+ 4111 3523
= 1 4450
= 4450 1
+ 4139 3628
+ 4141 4056
= 4454 1
+ 1 4446
+ 5 4456
spec 32 4446 4034
+ 843 3628
+ 5 4459
+ 1033 4056
+ 17 4461
= 4462 25
= 4461 1
+ 1 4426
+ 5 4432
= 4466 8
spec 4277 117 4278
refl 4465
law 4469
subst 4467 4426 4446 4468 4470
+ 1033 8
+ 5 1570
= 4472 4473
+ 2460 8
+ 2460 1
+ 5 4476
= 4475 4477
all 4478
spec 34 843 641
spec 4479 1 4480
spec 4474 117 4481
subst 4464 4465 4456 4471 4482
refl 4460
law 4484
subst 4463 4459 4456 4483 4485
+ 4141 1
+ 17 1570
= 4487 4488
spec 3173 843 3174
spec 4489 3628 4490
subst 4455 4460 4457 4486 4491
subst 4455 4457 4448 4458 4492
+ 4139 118
+ 4141 3523
= 4495 4487
refl 4494
law 4497
subst 4496 118 3628 3640 4498
+ 1 3523
= 4450 4500
refl 4449
law 4502
subst 4501 4109 4139 4279 4503
subst 4452 4494 4453 4499 4504
subst 4452 4453 4448 4493 4505
subst 4451 4449 4448 4506 4503
+ 4446 13
+ 132 1033
+ 5 17
+ 4509 4510
= 4511 1
+ 1 4139
+ 117 4513
+ 5 4141
+ 132 4515
= 4516 1
+ 117 4139
+ 1 4518
+ 132 4141
+ 5 4520
= 4521 8
+ 132 25
= 4523 4042
spec 3650 5 3651
spec 4524 843 4525
refl 4519
law 4527
subst 4522 4518 4447 4526 4528
+ 132 8
= 4530 4066
spec 3650 1 3651
spec 4531 4139 4532
subst 4517 4519 4448 4529 4533
+ 843 13
+ 117 4535
+ 1033 4510
+ 132 4537
= 4538 133
= 4537 1
+ 1 4109
+ 5 4111
= 4542 8
refl 4541
law 4544
subst 4543 4109 4139 4279 4545
spec 4474 5 4481
subst 4540 4541 4513 4546 4547
refl 4536
law 4549
subst 4539 4535 4513 4548 4550
+ 4509 1
+ 132 1570
= 4552 4553
+ 4109 1
= 4555 3647
all 4556
spec 23 117 641
spec 4557 843 4558
spec 4554 13 4559
subst 4512 4536 4514 4551 4560
subst 4512 4514 4448 4534 4561
+ 4446 8
+ 4509 18
= 4564 4552
refl 4563
law 4566
subst 4565 8 13 3863 4567
+ 1 18
= 4441 4569
refl 4438
law 4571
subst 4570 4426 4446 4468 4572
subst 4445 4563 4508 4568 4573
subst 4445 4508 4448 4562 4574
subst 4445 4448 4449 4507 4575
subst 4444 118 17 4128 4576
subst 4442 4109 132 4118 4577
mp 4439 4440 4578
intro 4579
mp 4437 641 4580
intro 4581
gen 4582
mp 121 641 4583
intro 4584
dne 4585
mp 4431 641 4586
intro 4587
gen 4588
mp 136 641 4589
intro 4590
dne 4591
intro 4592
intro 4593
gen 4594
gen 4595
gen 4596
gen 4597
mp 150 4425 4598
intro 4599
= 4530 17
spec 1454 8 641
+ 843 18
= 4603 1
= 4603 13
= 1 4015
refl 3523
law 4607
subst 4606 3523 117 641 4608
refl 117
law 4610
subst 852 117 3523 4609 4611
+ 1 4056
+ 4015 5
= 1 4614
= 4614 1
+ 17 843
+ 4617 5
= 4618 1
+ 5 2529
spec 32 132 4034
+ 17 4109
= 4622 25
+ 1 843
= 1452 4624
spec 15 132 641
spec 4625 1 4626
refl 4066
law 4628
subst 4623 133 2529 4627 4629
+ 4617 1
+ 17 1452
= 4631 4632
spec 3173 132 3174
spec 4633 1 4634
subst 4619 4066 4620 4630 4635
subst 4619 4620 4613 4621 4636
= 4614 13
spec 4625 5 4626
refl 3524
law 4640
subst 4638 3523 4056 4639 4641
subst 4616 4065 4613 4637 4642
subst 4615 3524 4613 4643 4641
+ 132 13
+ 843 4510
= 4646 1
+ 5 4015
= 4648 8
refl 4500
law 4650
subst 4649 3523 4056 4639 4651
all 4474
spec 34 132 641
spec 4653 1 4654
spec 3649 5 4655
subst 4647 4500 4613 4652 4656
= 4603 1452
refl 4530
law 4659
subst 4658 8 13 3863 4660
subst 4604 4645 4613 4657 4661
subst 4604 4613 3524 4644 4662
subst 4605 3523 117 4612 4663
subst 4604 118 17 4128 4664
mp 4601 4602 4665
intro 4666
mp 1456 641 4667
intro 4668
gen 4669
mp 121 641 4670
intro 4671
dne 4672
mp 1949 641 4673
intro 4674
gen 4675
mp 121 641 4676
intro 4677
dne 4678
intro 4679
intro 4680
gen 4681
gen 4682
gen 4683
mp 131 4600 4684
intro 4685
= 2179 1
spec 111 0 641
= 3319 1
subst 4689 5 1 641 3323
mp 4687 4688 4690
intro 4691
intro 4692
gen 4693
gen 4694
mp 116 4686 4695
intro 4696
= 2171 198
spec 105 51 641
= 1 6
subst 4700 198 366 2201 3810
subst 2176 366 198 4701 2173
mp 4698 4699 4702
intro 4703
gen 4704
mp 108 4697 4705
intro 4706
spec 100 1 641
spec 3 1 641
mp 3 4708 4709
intro 4710
gen 4711
mp 103 4707 4712
intro 4713
= 2177 1
spec 95 0 641
mp 4715 4716 2183
intro 4717
gen 4718
mp 98 4714 4719
intro 4720
spec 90 51 641
mp 53 4722 2830
intro 4723
gen 4724
mp 93 4721 4725
intro 4726
* 69 198
* 5 198
* 17 4729
= 4728 4730
imp 84 4731
all 4732
* 59 0
* 1 0
* 5 4735
= 4734 4736
ind 84
* 69 0
= 4739 1
* 5 0
= 1898 70
= 1 4741
mul0 1
law 4744
refl 4735
law 4746
subst 4743 4735 0 4745 4747
refl 4741
law 4749
subst 4742 0 4735 4748 4750
= 1 1898
mul0 5
law 4753
subst 4752 4741 0 4754 4750
subst 1273 4741 4736 4751 4755
mul0 59
law 4757
subst 4740 0 4736 4756 4758
mp 4737 4738 4759
* 1379 6
= 4761 1
+ 82 69
* 1379 5
+ 4764 1379
= 4765 1
+ 83 69
* 117 69
+ 4768 1379
= 4769 1
+ 59 5
* 17 4771
+ 69 17
* 117 4773
= 4774 270
* 17 6
= 1 4776
mulS 5 1
law 4778
refl 4729
law 4780
subst 4777 4729 4771 4779 4781
refl 4772
law 4783
subst 4775 4771 4729 4782 4784
= 1 4774
+ 69 1
* 117 4787
+ 4768 270
= 4788 4789
* 132 8
+ 1433 2351
= 4791 4792
all 4793
spec 74 17 641
spec 4794 59 4795
spec 4790 5 4796
subst 4786 4772 4767 4797 4784
subst 4770 4772 4730 4785 4798
+ 1 1379
= 4765 4800
refl 4763
law 4802
subst 4801 82 83 641 4803
subst 4766 4767 4730 4799 4804
mulS 69 1
law 4806
subst 4762 4763 4730 4805 4807
intro 4808
gen 4809
mp 4733 4760 4810
gen 4811
gen 4812
mp 87 4727 4813
intro 4814
+ 117 17
* 4816 5
= 4817 1
* 1 18
* 5 4816
= 4820 1
+ 1290 64
+ 2339 1287
= 4823 1
+ 70 64
+ 153 1287
= 4826 1846
spec 66 1 641
spec 65 5 4828
refl 4825
law 4830
subst 4827 64 59 4829 4831
+ 1 1287
= 4823 4833
spec 65 17 4828
refl 4822
law 4836
subst 4834 1290 70 4835 4837
subst 4824 4825 77 4832 4838
* 5 118
+ 2339 59
= 4840 4841
spec 73 17 2837
spec 4842 5 4843
subst 4821 4822 77 4839 4844
* 4816 1
* 1 4816
= 4846 4847
spec 66 18 641
spec 4848 1 4849
subst 4818 4819 77 4845 4850
gen 4851
gen 4852
gen 4853
mp 81 4815 4854
intro 4855
* 17 3834
* 17 198
+ 69 4858
= 4857 4859
imp 72 4860
all 4861
* 5 2177
+ 59 4741
= 4863 4864
ind 72
* 17 2179
= 4867 1
= 69 1
+ 59 0
+ 69 0
= 4871 4787
refl 4870
law 4873
subst 4872 0 4741 4755 4874
= 1 4871
add0 59
law 4877
subst 4876 4870 59 4878 4874
subst 4869 4870 4864 4875 4879
= 4867 70
refl 4863
law 4882
subst 4881 2177 1 2183 4883
subst 4868 59 4864 4880 4884
mp 4865 4866 4885
* 117 3848
= 4887 1
* 17 9
s 18
* 117 4890
= 4891 1
+ 68 17
* 117 18
+ 4894 117
= 4895 1
+ 71 17
+ 1379 153
+ 4898 117
= 4899 1
+ 70 17
+ 69 4901
+ 153 117
+ 1379 4903
= 4904 1380
* 117 6
= 1 4906
mulS 17 1
law 4908
refl 4858
law 4910
subst 4907 4858 4901 4909 4911
refl 4902
law 4913
subst 4905 4901 4858 4912 4914
+ 4898 1
+ 1379 1846
= 4916 4917
+ 1389 5
+ 4919 1
+ 1389 8
= 4920 4921
all 4922
spec 23 69 641
spec 4923 70 4924
spec 4918 17 4925
subst 4900 4902 4859 4915 4926
= 4895 3628
refl 4893
law 4929
subst 4928 68 71 641 4930
subst 4896 4897 4859 4927 4931
mulS 17 8
law 4933
subst 4892 4893 4859 4932 4934
= 4887 270
addS 5 1
law 4937
refl 4857
law 4939
subst 4936 3834 9 4938 4940
subst 4888 4889 4859 4935 4941
intro 4942
gen 4943
mp 4862 4886 4944
gen 4945
gen 4946
mp 75 4856 4947
intro 4948
* 198 5
= 4729 4950
imp 65 4951
all 4952
= 4735 48
ind 65
= 4741 1
subst 2004 48 0 2002 2006
subst 4956 0 48 4957 4745
mp 4954 4955 4958
= 4776 1
= 4773 1
+ 64 5
* 6 17
= 1 4963
spec 62 1 641
spec 61 5 4965
refl 4950
law 4967
subst 4964 4950 4962 4966 4968
= 4773 42
refl 4771
law 4971
subst 4970 59 64 641 4972
subst 4961 4962 4950 4969 4973
subst 4960 4771 4950 4974 4779
intro 4975
gen 4976
mp 4953 4959 4977
gen 4978
mp 67 4949 4979
intro 4980
* 6 198
+ 4729 198
= 4982 4983
imp 61 4984
all 4985
* 198 0
+ 4735 0
= 4987 4988
ind 61
* 6 0
= 4991 1
+ 4741 0
= 1 4993
add0 4735
law 4995
refl 4988
law 4997
subst 4994 4988 4735 4996 4998
subst 1273 4735 4988 4999 4748
mul0 198
law 5001
subst 4992 0 4988 5000 5002
mp 4989 4990 5003
* 173 6
= 5005 1
+ 58 6
* 173 5
+ 5008 173
= 5009 1
+ 60 6
+ 69 5
+ 5012 173
= 5013 1
+ 60 5
s 5015
+ 5012 17
s 5017
= 5018 1
+ 4771 1
s 5020
+ 4773 5
s 5022
= 5023 1
+ 4771 198
+ 4773 6
= 5026 3836
refl 5025
law 5028
subst 5027 4771 4729 4782 5029
= 1 5026
addS 4771 1
law 5032
subst 5031 5025 5021 5033 5029
subst 5024 5025 4983 5030 5034
= 5018 198
+ 5012 1
+ 4787 5
= 5037 5038
+ 1379 5
+ 5040 1
+ 1380 5
= 5041 5042
all 5043
spec 29 59 641
spec 5044 1 5045
spec 5039 5 5046
refl 5016
law 5048
subst 5036 5015 5020 5047 5049
subst 5019 5021 4983 5035 5050
addS 60 5
law 5052
subst 5014 5016 4983 5051 5053
= 5009 3840
refl 5007
law 5056
subst 5055 58 60 641 5057
subst 5010 5011 4983 5054 5058
mulS 6 1
law 5060
subst 5006 5007 4983 5059 5061
intro 5062
gen 5063
mp 4986 5004 5064
gen 5065
mp 63 4981 5066
intro 5067
* 51 198
= 5069 198
imp 56 5070
all 5071
* 51 0
= 5073 0
ind 56
mul0 51
law 5076
mp 5074 5075 5077
* 51 6
= 5079 1
+ 55 51
+ 2133 51
= 5082 1
+ 55 0
s 5084
+ 2133 0
s 5086
= 5087 1
subst 2193 55 1 641 2196
= 5087 198
add0 55
law 5091
refl 5085
law 5093
subst 5090 5084 55 5092 5094
subst 5088 2160 198 5089 5095
addS 55 0
law 5097
subst 5083 5085 198 5096 5098
mulS 51 1
law 5100
subst 5080 5081 198 5099 5101
intro 5102
gen 5103
mp 5072 5078 5104
mp 57 5068 5105
intro 5106
= 1953 1
+ 4735 1
+ 4741 5
= 5110 1
= 5110 13
refl 5109
law 5113
subst 5112 4735 0 4745 5114
subst 5111 2 1 4709 5115
mulS 1 0
law 5117
subst 5108 5109 1 5116 5118
gen 5119
mp 54 5107 5120
intro 5121
* 0 198
= 5123 0
imp 49 5124
all 5125
= 373 0
ind 49
mp 5127 5128 2980
* 0 6
= 5130 1
+ 48 0
+ 2003 0
= 5133 1
add0 48
law 5135
subst 5134 48 0 641 5136
mulS 0 1
law 5138
subst 5131 5132 0 5137 5139
intro 5140
gen 5141
mp 5126 5129 5142
mp 50 5122 5143
intro 5144
= 118 25
= 117 17
imp 5146 5147
= 133 8
= 132 5
imp 5149 5150
all 5151
spec 40 17 641
spec 5152 5 5153
spec 5148 1 5154
= 140 1
= 3914 1
spec 14 5 2172
subst 5157 13 8 5158 641
subst 5156 42 8 5159 3957
mp 36 5155 5160
intro 5161
gen 5162
gen 5163
gen 5164
mp 47 5145 5165
intro 5166
+ 17 198
= 5168 3834
imp 5169 37
imp 38 5170
all 5171
= 2179 2177
imp 5173 109
ind 38
subst 4689 2177 1 2183 641
subst 1325 2179 1 5176 3855
intro 5177
mp 5174 5175 5178
= 3909 9
inj 25 8
law 5181
+ 117 6
= 5183 1
subst 5184 3834 9 4938 641
= 1 5183
addS 17 1
law 5187
refl 5168
law 5189
subst 5186 5168 3909 5188 5190
subst 3912 5168 9 5185 5191
mp 5180 5182 5192
mp 36 641 5193
intro 5194
intro 5195
gen 5196
mp 5172 5179 5197
gen 5198
gen 5199
mp 41 5167 5200
intro 5201
+ 117 18
= 5203 1
+ 4816 5
= 5205 1
+ 4510 1
+ 17 117
+ 5208 1
+ 17 118
= 5209 5210
spec 3173 17 3174
spec 5211 1 5212
= 5205 13
spec 3925 5 3926
refl 19
law 5216
subst 5214 18 4510 5215 5217
subst 5206 5207 31 5213 5218
= 1 5205
+ 4816 1
+ 117 25
= 5221 5222
= 3524 4530
all 5224
spec 23 17 641
spec 5225 5 5226
spec 5223 1 5227
subst 5220 19 20 5228 5217
subst 5204 19 31 5219 5229
gen 5230
gen 5231
gen 5232
mp 35 5202 5233
intro 5234
+ 17 13
+ 140 17
= 1 5237
spec 5225 1 5226
spec 3172 5 5239
refl 26
law 5241
subst 5238 26 5236 5240 5242
= 5203 118
refl 20
law 5245
subst 5244 8 13 3863 5246
subst 5204 5236 26 5243 5247
subst 5206 20 26 5248 5228
gen 5249
gen 5250
gen 5251
mp 30 5235 5252
intro 5253
+ 18 198
+ 17 3834
= 5255 5256
imp 21 5257
all 5258
+ 8 0
+ 5 2177
= 5260 5261
ind 21
+ 18 0
= 5264 1
= 18 25
= 1 2179
refl 2177
law 5268
subst 5267 2177 1 2183 5269
refl 8
law 5271
subst 5266 1 2177 5270 5272
add0 8
law 5274
subst 5265 8 5261 5273 5275
mp 5262 5263 5276
+ 4816 6
= 5278 1
s 19
s 5205
= 5281 1
s 20
s 5203
= 5284 1
+ 17 9
+ 117 4890
= 5287 118
= 1 3848
subst 5289 3834 9 4938 3882
refl 5286
law 5291
subst 5288 9 3834 5290 5292
= 1 5287
addS 17 8
law 5295
subst 5294 5286 5283 5296 5292
subst 5285 5286 5256 5293 5297
= 5281 198
refl 5280
law 5300
subst 5299 19 20 641 5301
subst 5282 5283 5256 5298 5302
addS 18 1
law 5304
subst 5279 5280 5256 5303 5305
intro 5306
gen 5307
mp 5259 5277 5308
gen 5309
gen 5310
mp 24 5254 5311
intro 5312
+ 198 5
= 3834 5314
imp 14 5315
all 5316
= 2177 2
ind 14
+ 0 5
= 1 5320
refl 2
law 5322
subst 5321 2 1 4709 5323
subst 4687 1 2 5324 2183
mp 5318 5319 5325
= 4890 1
s 13
+ 6 17
= 1 5329
spec 11 1 641
spec 10 5 5331
refl 5314
law 5333
subst 5330 5314 5328 5332 5334
= 4890 198
refl 9
law 5337
subst 5336 8 13 641 5338
subst 5327 5328 5314 5335 5339
subst 3849 9 5314 5340 4938
intro 5341
gen 5342
mp 5317 5326 5343
gen 5344
mp 16 5313 5345
intro 5346
+ 6 198
s 3834
= 5348 5349
imp 10 5350
all 5351
+ 198 0
= 5353 2178
ind 10
+ 6 0
= 5356 1
subst 3787 1 2177 5270 3810
add0 198
law 5359
subst 5357 198 2178 5358 5360
mp 5354 5355 5361
+ 173 6
= 5363 1
s 7
s 3850
= 5366 1
s 9
s 4890
= 5369 198
refl 5368
law 5371
subst 5370 9 3834 5290 5372
= 5366 198
refl 5365
law 5375
subst 5374 7 9 641 5376
subst 5367 5368 5349 5373 5377
addS 6 1
law 5379
subst 5364 5365 5349 5378 5380
intro 5381
gen 5382
mp 5352 5362 5383
gen 5384
mp 12 5347 5385
intro 5386
+ 0 198
= 5388 198
imp 3 5389
all 5390
= 2975 0
ind 3
mp 5392 5393 2977
+ 0 6
= 5395 1
s 2
s 5320
= 5398 198
refl 5397
law 5400
subst 5399 2 1 641 5401
addS 0 1
law 5403
subst 5396 5397 198 5402 5404
intro 5405
gen 5406
mp 5391 5394 5407
mp 4 5387 5408"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 4
theorem result4 : part4.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part4.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 4 result4 bodyOk)))))
theorem exportedNegative :
    (((∀ n0 : Nat, ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((((∀ n2 : Nat, (((n0 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → False) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → (((∃ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0)) → False) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) * n2) = n0)) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (n1 * n1))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ ((∃ n2 : Nat, ((n0 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))))))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Peanlib.Checked.scope_minfac_search

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace Peanlib.Checked.scope_minfac_search
open Peanis

theorem paProof :
    target.scoped 0 0 ∧ target.firstOrder ∧ Derives .pa [] target :=
  (accept_iff (m := .pa) (p := target)).mp ⟨certificate, verified⟩

theorem paSound (ρ : Env) : Holds ρ target :=
  accept_sound verified ρ

theorem paConsistent : ¬ Derives .pa [] .bot :=
  consistent .pa

#print axioms verified
#print axioms paProof
#print axioms paSound
#print axioms paConsistent

open Lean in
run_cmd do
  for n in [``verified, ``paProof, ``paSound, ``paConsistent] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"

end Peanlib.Checked.scope_minfac_search


namespace Peanlib.Checked.scope_minfac_total
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n1
z
s 1
= 0 2
v n0
= 4 2
imp 3 5
bot
imp 3 7
s 2
+ 9 4
= 10 0
imp 11 7
all 12
imp 13 7
* 0 4
v n2
= 15 16
imp 17 7
all 18
imp 19 7
s 0
+ 21 4
= 22 16
imp 23 7
all 24
imp 25 7
v n3
= 15 27
imp 28 7
all 29
imp 30 7
imp 31 7
imp 26 32
imp 14 33
all 34
imp 35 7
imp 20 36
imp 37 7
imp 38 7
imp 14 39
imp 40 7
imp 8 41
imp 42 7
imp 6 43
imp 44 7
imp 45 7
all 46
imp 47 7
all 48"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "z
v n0
+ 0 1
= 2 1
all 3
v n1
s 5
+ 6 1
+ 5 1
s 8
= 7 9
all 10
all 11
+ 1 5
= 8 13
all 14
all 15
v n2
+ 17 5
+ 18 1
+ 17 8
= 19 20
all 21
all 22
all 23
+ 17 1
+ 5 25
= 20 26
all 27
all 28
all 29
= 25 8
= 17 5
imp 31 32
all 33
all 34
all 35
+ 1 17
= 37 13
imp 38 32
all 39
all 40
all 41
s 0
* 1 43
= 44 1
all 45
* 5 1
= 47 5
bot
imp 48 49
all 50
imp 51 49
all 52
= 8 5
imp 54 49
all 55
imp 56 49
all 57
= 2 5
imp 59 49
all 60
imp 61 49
all 62
= 5 1
= 25 5
imp 65 49
all 66
imp 67 49
imp 64 68
all 69
all 70
v n3
+ 72 1
= 73 17
imp 74 49
all 75
imp 76 49
= 73 5
imp 78 49
all 79
imp 80 49
imp 68 81
imp 77 82
all 83
all 84
all 85
+ 72 5
+ 87 1
= 88 18
imp 89 49
all 90
imp 91 49
imp 92 77
all 93
all 94
all 95
s 17
+ 97 1
= 98 6
imp 99 49
all 100
imp 101 49
imp 68 102
all 103
all 104
= 7 5
imp 106 49
all 107
imp 108 49
imp 109 49
all 110
= 1 0
imp 112 49
s 1
= 5 114
imp 115 49
all 116
imp 117 49
imp 113 118
all 119
imp 68 49
= 8 17
imp 122 49
all 123
imp 124 49
imp 121 125
all 126
all 127
imp 64 49
= 98 5
imp 130 49
all 131
imp 132 49
imp 129 133
imp 68 134
all 135
all 136
imp 125 64
imp 68 138
all 139
all 140
imp 102 68
all 142
all 143
= 7 17
imp 145 49
all 146
imp 147 49
imp 121 148
all 149
all 150
imp 133 49
imp 152 125
all 153
all 154
s 43
+ 156 1
= 157 5
imp 158 49
all 159
imp 160 49
= 47 17
imp 162 49
all 163
imp 164 49
= 47 72
imp 166 49
all 167
imp 168 49
imp 169 49
imp 148 170
imp 161 171
all 172
imp 173 49
imp 165 174
imp 175 49
imp 176 49
imp 161 177
imp 178 49
imp 179 49
all 180
imp 181 49
imp 182 49
all 173
imp 183 184
all 185
v n4
= 47 187
imp 188 49
all 189
imp 190 49
imp 191 49
imp 148 192
imp 161 193
all 194
imp 195 49
imp 169 196
imp 197 49
imp 198 49
imp 161 199
imp 200 49
imp 201 49
all 202
imp 203 49
imp 165 204
imp 161 205
all 206
all 207
= 1 43
imp 209 49
= 5 43
imp 211 209
imp 211 49
imp 213 179
imp 214 49
imp 212 215
imp 216 49
imp 217 49
all 218
imp 219 49
hyp
spec 207 1 221
spec 206 1 222
= 43 1
imp 224 49
+ 43 1
= 226 5
imp 227 49
all 228
imp 229 49
imp 225 161
imp 230 231
spec 136 43 221
spec 232 1 233
= 0 1
imp 235 49
imp 236 230
imp 62 237
spec 136 0 221
spec 238 1 239
spec 62 1 221
mp 62 240 241
refl 0
law 243
subst 112 0 1 221 244
mp 112 221 245
intro 246
mp 236 242 247
mp 230 234 248
refl 43
law 250
subst 209 43 1 221 251
mp 209 221 252
intro 253
mp 225 249 254
mp 161 223 255
spec 52 1 221
mp 52 256 257
= 17 43
imp 259 209
imp 259 49
imp 261 201
imp 262 49
imp 260 263
imp 264 49
imp 265 49
all 266
imp 267 49
spec 266 1 221
mp 211 221 221
intro 270
dne 271
intro 272
mp 212 221 273
intro 221
mp 214 274 275
intro 276
mp 217 269 277
intro 278
mp 268 221 279
intro 280
gen 281
mp 181 258 282
intro 283
dne 284
mp 220 221 285
intro 286
* 156 1
= 288 5
imp 289 49
all 290
imp 291 49
= 157 156
imp 293 49
all 294
imp 295 49
spec 206 156 222
spec 57 156 221
mp 296 297 298
= 1 5
refl 1
law 301
subst 300 1 0 221 302
* 156 0
= 304 0
= 288 0
imp 306 49
spec 307 0 221
= 304 1
+ 43 43
* 310 0
mul0 310
law 312
* 1 0
= 304 314
= 1 310
= 310 1
+ 43 0
s 318
= 319 114
add0 43
law 321
refl 319
law 323
subst 320 318 43 322 324
addS 43 0
law 326
subst 317 319 156 325 327
refl 310
law 329
subst 316 310 156 328 330
refl 304
law 332
subst 315 156 310 331 333
subst 309 311 0 313 334
mp 305 308 335
intro 336
subst 292 0 1 303 337
mp 292 299 338
mp 181 339 282
intro 340
dne 341
mp 220 221 342
intro 343
mp 113 287 344
intro 345
dne 346
mp 220 221 347
intro 348
= 43 43
imp 209 350
= 157 43
imp 352 49
all 353
imp 354 49
* 43 1
= 356 5
imp 357 49
all 358
imp 359 49
= 7 43
imp 361 49
all 362
imp 363 49
imp 165 49
imp 364 365
imp 161 366
all 367
imp 368 49
imp 360 369
imp 370 49
imp 371 49
imp 355 372
imp 373 49
imp 210 374
imp 375 49
imp 351 376
imp 377 49
spec 218 43 221
intro 251
mp 351 221 380
mp 209 221 221
intro 382
dne 383
intro 384
mp 375 381 385
intro 386
mp 378 379 387
intro 388
mp 220 221 389
intro 390
mp 210 349 391
intro 392
dne 393
gen 394
intro 395
= 7 6
imp 397 49
all 398
imp 399 49
= 7 97
imp 401 49
all 402
imp 403 49
imp 404 170
imp 161 405
imp 204 49
spec 185 5 221
mp 407 408 221
spec 195 114 409
spec 406 1 410
mp 161 411 221
spec 57 114 221
mp 400 412 413
mp 165 414 221
intro 415
dne 416
intro 417
intro 418
gen 419
gen 420
mp 208 396 421
intro 422
all 406
imp 173 424
all 425
= 7 0
imp 427 49
all 428
imp 429 49
imp 430 365
imp 161 431
all 432
ind 173
spec 110 1 221
= 98 0
imp 436 49
all 437
imp 438 49
imp 62 133
imp 439 440
s 72
+ 442 1
= 443 17
imp 444 49
all 445
imp 446 49
= 443 5
imp 448 49
all 449
imp 450 49
imp 68 451
imp 447 452
all 453
spec 85 114 221
spec 454 0 455
spec 441 1 456
mp 430 457 221
mp 62 458 241
mp 109 435 459
intro 460
intro 461
intro 462
gen 463
mp 433 434 464
imp 148 49
v n5
= 47 467
imp 468 49
all 469
imp 470 49
imp 471 49
imp 148 472
imp 161 473
all 474
imp 475 49
imp 191 476
imp 477 49
imp 478 49
imp 161 479
imp 480 49
imp 481 49
all 482
imp 483 49
= 157 17
imp 485 49
all 486
imp 487 49
* 17 1
= 489 72
imp 490 49
all 491
imp 492 49
= 7 72
imp 494 49
all 495
imp 496 49
imp 497 192
imp 161 498
all 499
imp 500 49
imp 493 501
imp 502 49
imp 503 49
imp 488 504
imp 505 49
spec 482 5 221
spec 140 1 221
spec 139 5 508
spec 143 1 221
spec 142 5 510
mp 404 511 221
mp 125 509 512
spec 154 1 221
spec 153 5 514
mp 466 515 221
mp 68 513 516
subst 161 1 5 517 221
mp 488 221 518
subst 191 1 5 517 221
mp 493 221 520
mp 500 521 221
intro 522
mp 503 519 523
intro 524
mp 506 507 525
intro 526
mp 484 221 527
mp 49 221 528
intro 529
spec 499 1 221
mp 161 531 221
mp 148 532 221
mp 169 533 221
mp 49 221 534
intro 535
mp 466 530 536
intro 537
dne 538
intro 539
intro 540
intro 541
gen 542
intro 543
gen 544
mp 426 465 545
intro 546
gen 547
mp 186 423 548
intro 549
imp 125 49
spec 150 1 221
spec 149 5 552
mp 551 553 221
mp 133 221 554
intro 555
dne 556
intro 557
gen 558
gen 559
mp 155 550 560
intro 561
imp 300 49
spec 136 1 221
spec 135 5 564
imp 81 49
= 8 72
imp 567 49
all 568
imp 569 49
imp 566 570
spec 127 5 221
spec 571 1 572
mp 121 573 221
mp 125 565 574
= 17 1
imp 576 81
spec 70 5 221
spec 577 1 578
subst 300 1 5 221 302
mp 64 579 580
mp 68 221 581
intro 582
mp 563 575 583
intro 584
gen 585
gen 586
mp 151 562 587
intro 588
+ 17 43
+ 590 1
+ 5 43
= 591 592
imp 593 49
all 594
imp 595 49
+ 187 5
+ 597 1
= 598 18
imp 599 49
all 600
imp 601 49
+ 187 1
= 603 17
imp 604 49
all 605
imp 606 49
imp 602 607
all 608
spec 95 5 221
spec 609 1 610
spec 93 43 611
= 98 592
imp 613 49
all 614
imp 615 49
= 591 97
imp 617 49
all 618
imp 619 49
+ 72 43
+ 621 1
= 622 442
imp 623 49
all 624
imp 625 49
= 622 5
imp 627 49
all 628
imp 629 49
imp 451 630
imp 626 631
+ 1 43
+ 187 43
+ 634 1
= 635 17
imp 636 49
all 637
imp 638 49
= 635 5
imp 640 49
all 641
imp 642 49
imp 68 643
imp 639 644
all 645
spec 85 592 221
spec 646 6 647
spec 632 633 648
= 592 6
= 590 1
imp 651 630
spec 70 592 221
spec 652 6 653
+ 43 5
= 1 97
= 97 1
= 25 37
spec 15 5 221
spec 658 43 659
= 1 590
+ 5 0
s 662
+ 17 0
s 664
= 665 114
add0 5
law 667
refl 663
law 669
subst 666 662 5 668 670
addS 5 0
law 672
subst 651 663 6 671 673
refl 592
law 675
subst 661 592 6 674 676
subst 657 592 655 660 677
refl 6
law 679
subst 656 6 655 678 680
subst 651 655 6 681 660
mp 650 654 682
mp 620 649 683
= 7 592
imp 685 49
all 686
imp 687 49
= 443 97
imp 689 49
all 690
imp 691 49
imp 133 451
imp 692 693
s 187
+ 695 1
= 696 17
imp 697 49
all 698
imp 699 49
= 696 5
imp 701 49
all 702
imp 703 49
imp 68 704
imp 700 705
all 706
spec 85 6 221
spec 707 114 708
spec 694 633 709
mp 102 710 221
= 114 633
= 6 1
imp 713 133
spec 70 114 221
spec 714 633 715
= 1 592
spec 15 1 221
spec 14 43 718
refl 633
law 720
subst 717 633 226 719 721
= 592 1
+ 1 0
s 724
= 663 114
add0 1
law 727
refl 725
law 729
subst 726 724 1 728 730
addS 1 0
law 732
subst 723 725 114 731 733
subst 717 633 114 734 721
subst 713 633 226 719 735
subst 713 226 633 722 736
mp 712 716 737
mp 688 711 738
mp 616 684 739
mp 596 612 740
intro 741
gen 742
gen 743
mp 144 589 744
intro 745
= 98 17
imp 747 49
all 748
imp 749 49
spec 110 5 221
spec 707 1 708
spec 453 5 752
imp 576 49
imp 754 451
imp 81 755
spec 136 5 221
spec 756 1 757
mp 68 758 221
mp 129 759 221
mp 133 753 760
mp 125 761 221
mp 750 751 762
intro 763
dne 764
intro 765
intro 766
gen 767
gen 768
mp 141 746 769
intro 770
spec 119 1 221
mp 113 772 221
= 696 72
imp 774 49
all 775
imp 776 49
spec 775 1 221
+ 695 5
= 779 1
= 1 72
+ 187 17
= 1 782
refl 87
law 784
subst 783 87 17 221 785
refl 17
law 787
subst 781 17 87 786 788
= 779 603
= 1 17
refl 5
law 792
subst 791 5 114 221 793
+ 1 72
+ 43 795
+ 72 114
+ 187 6
= 1 798
= 798 1
+ 72 226
+ 187 655
= 802 1
+ 43 73
+ 43 597
= 805 226
+ 1 187
= 603 807
spec 15 72 221
spec 808 1 809
refl 804
law 811
subst 806 73 795 810 812
+ 187 226
+ 43 603
= 814 815
+ 467 8
+ 467 1
+ 5 818
= 817 819
all 820
spec 29 72 221
spec 821 43 822
spec 816 1 823
subst 803 804 796 813 824
= 798 603
refl 797
law 827
subst 826 114 226 736 828
subst 800 801 796 825 829
subst 799 797 796 830 828
+ 43 72
+ 832 1
+ 43 187
+ 834 5
= 835 1
+ 834 1
= 837 815
+ 655 1
+ 43 8
= 839 840
all 841
spec 23 43 221
spec 842 72 843
spec 838 1 844
subst 836 804 796 813 845
= 779 13
= 695 1
spec 808 43 809
= 1 634
= 634 1
+ 72 0
s 852
+ 187 0
s 854
= 855 114
add0 72
law 857
refl 853
law 859
subst 856 852 72 858 860
addS 72 0
law 862
subst 851 853 442 861 863
refl 621
law 865
subst 850 621 442 864 866
subst 848 621 832 849 867
refl 443
law 869
subst 847 442 832 868 870
subst 780 833 796 846 871
subst 780 796 797 831 872
subst 790 114 5 794 873
subst 780 87 17 789 874
mp 444 778 875
intro 876
mp 777 221 877
intro 878
gen 879
mp 117 773 880
intro 881
dne 882
mp 447 221 883
intro 884
= 72 1
= 72 73
= 1 852
add0 17
law 889
refl 664
law 891
subst 888 664 17 890 892
subst 887 0 1 303 893
subst 886 25 5 221 894
mp 32 221 895
intro 896
dne 897
mp 447 221 898
intro 899
mp 113 885 900
intro 901
dne 902
mp 447 221 903
intro 904
gen 905
mp 67 221 906
intro 907
dne 908
intro 909
intro 910
gen 911
gen 912
mp 137 771 913
intro 914
= 8 97
imp 916 49
all 917
imp 918 49
imp 152 919
all 920
imp 127 921
all 922
imp 62 49
= 8 0
imp 925 49
all 926
imp 927 49
imp 924 928
all 929
ind 127
mp 62 221 241
intro 932
dne 933
intro 934
gen 935
mp 930 931 936
= 25 442
imp 938 49
all 939
imp 940 49
= 8 695
imp 942 49
all 943
imp 944 49
spec 104 1 221
spec 103 17 946
= 603 5
imp 948 49
all 949
imp 950 49
imp 951 49
= 8 187
imp 953 49
all 954
imp 955 49
imp 952 956
spec 957 1 221
= 696 6
imp 959 49
all 960
imp 961 49
imp 951 962
spec 104 17 221
spec 963 1 964
mp 81 965 221
subst 704 114 5 794 966
mp 447 221 967
intro 968
mp 566 958 969
mp 570 947 970
subst 945 114 5 794 971
mp 941 221 972
intro 973
gen 974
mp 117 773 975
intro 976
dne 977
mp 919 221 978
intro 979
= 8 442
imp 981 49
all 982
imp 983 49
spec 62 6 221
subst 984 0 1 303 985
mp 919 221 986
intro 987
mp 113 980 988
intro 989
dne 990
intro 991
gen 992
intro 993
gen 994
mp 923 937 995
mp 128 915 996
intro 997
= 114 0
imp 999 49
= 6 114
imp 1001 49
all 1002
imp 1003 49
imp 1000 1004
imp 119 1005
all 1006
= 0 0
imp 1008 49
= 0 114
imp 1010 49
all 1011
imp 1012 49
imp 1009 1013
ind 119
mp 1008 221 244
intro 1016
dne 1017
intro 1018
mp 1014 1015 1019
= 114 114
spec 1002 1 221
refl 114
law 1023
mp 1021 1022 1024
intro 1025
intro 1026
intro 1027
gen 1028
mp 1007 1020 1029
mp 120 998 1030
intro 1031
nz 1
law 1033
+ 5 114
= 1035 662
+ 1 6
= 1037 724
= 6 0
imp 1038 1039
+ 1 97
= 1041 13
= 97 5
imp 1042 1043
all 1044
spec 41 114 221
spec 1045 0 1046
spec 1040 5 1047
+ 17 6
= 1049 1
+ 97 5
= 1051 1
= 1 664
refl 662
law 1054
subst 1053 662 5 668 1055
subst 1052 5 662 1056 221
+ 43 13
= 1 1051
+ 43 17
+ 1060 5
= 1061 1
+ 43 18
= 1063 226
spec 658 1 659
refl 840
law 1066
subst 1064 8 13 1065 1067
+ 1060 1
+ 43 25
= 1069 1070
spec 842 5 843
spec 1071 1 1072
subst 1062 840 1058 1068 1073
= 1051 13
refl 7
law 1076
subst 1075 6 655 678 1077
subst 1052 839 1058 1074 1078
subst 1059 7 1058 1079 1077
+ 5 226
+ 17 655
= 1082 1
+ 17 226
= 1084 1070
+ 72 8
+ 5 73
= 1086 1087
all 1088
spec 29 5 221
spec 1089 43 1090
spec 1085 1 1091
subst 1083 840 1058 1068 1092
= 1049 25
refl 1035
law 1095
subst 1094 114 226 736 1096
subst 1050 1081 1058 1093 1097
subst 1050 1058 7 1080 1098
subst 1050 7 662 1057 1099
mp 1036 1048 1100
mp 999 1034 1101
mp 49 221 1102
intro 1103
gen 1104
mp 108 221 1105
intro 1106
dne 1107
intro 1108
gen 1109
mp 111 1032 1110
intro 1111
spec 690 1 221
+ 442 5
= 1114 114
= 1 87
refl 25
law 1117
subst 1116 25 5 221 1118
subst 791 5 25 1119 793
= 1114 1
+ 43 37
s 25
s 87
= 1 1124
= 1124 1
+ 37 43
+ 5 72
+ 1128 43
= 1129 1
+ 1 1060
= 1081 840
spec 29 1 221
spec 28 43 1133
spec 1132 17 1134
+ 1 590
+ 5 621
= 1137 8
= 73 795
spec 15 17 221
spec 1139 43 1140
refl 1136
law 1142
subst 1138 590 1060 1141 1143
+ 1128 1
= 1145 1087
spec 23 1 221
spec 22 17 1147
spec 1146 43 1148
subst 1130 1136 1131 1144 1149
subst 1130 1131 1122 1135 1150
s 37
= 1 1129
+ 37 0
s 1154
+ 1128 0
s 1156
= 1157 114
add0 37
law 1159
refl 1155
law 1161
subst 1158 1154 37 1160 1162
addS 37 0
law 1164
subst 1130 1155 1152 1163 1165
refl 1127
law 1167
subst 1153 1127 1152 1166 1168
= 1124 114
spec 1139 1 1140
refl 1123
law 1172
subst 1170 25 37 1171 1173
subst 1126 1152 1127 1169 1174
subst 1126 1127 1122 1151 1175
subst 1125 1123 1122 1176 1173
+ 832 5
= 1178 1
+ 43 87
= 1180 226
refl 1070
law 1182
subst 1181 25 37 1171 1183
= 833 804
spec 842 17 843
spec 1185 1 1186
subst 1179 1070 1122 1184 1187
= 1114 13
= 442 1
= 1 621
= 621 1
= 853 114
refl 665
law 1194
subst 1193 664 17 890 1195
addS 17 0
law 1197
subst 1192 665 97 1196 1198
refl 590
law 1200
subst 1191 590 97 1199 1201
subst 1190 590 1060 1141 1202
refl 98
law 1204
subst 1189 97 1060 1203 1205
subst 1121 1069 1122 1188 1206
subst 1121 1122 1123 1177 1207
subst 1115 25 5 1120 1208
mp 99 1113 1209
intro 1210
mp 692 221 1211
intro 1212
gen 1213
mp 67 221 1214
intro 1215
dne 1216
intro 1217
gen 1218
gen 1219
mp 105 1112 1220
intro 1221
= 603 72
imp 1223 49
all 1224
imp 1225 49
spec 1224 1 221
+ 73 5
= 1228 18
= 598 73
= 597 72
imp 1230 1231
+ 467 17
+ 1233 1
= 1234 8
= 1233 5
imp 1235 1236
all 1237
spec 35 73 221
spec 1238 17 1239
spec 1232 5 1240
+ 597 17
= 1242 1
+ 1 1128
+ 782 5
= 1 1245
= 1245 1
+ 17 187
+ 1248 5
= 1249 1
+ 5 795
spec 1089 1 1090
spec 27 72 1252
+ 17 597
= 1254 25
refl 1087
law 1256
subst 1255 73 795 810 1257
+ 1248 1
+ 17 603
= 1259 1260
= 88 1086
all 1262
spec 23 5 221
spec 1263 72 1264
spec 1261 1 1265
subst 1250 1087 1251 1258 1266
subst 1250 1251 1244 1253 1267
= 1245 13
spec 808 5 809
refl 88
law 1271
subst 1269 87 1128 1270 1272
subst 1247 1145 1244 1268 1273
subst 1246 88 1244 1274 1272
+ 795 5
+ 5 187
+ 1277 17
= 1278 1
+ 1 87
+ 5 782
= 1281 8
refl 1280
law 1283
subst 1282 87 1128 1270 1284
+ 1277 1
+ 5 603
= 1286 1287
spec 22 72 1147
spec 1288 5 1289
subst 1279 1280 1244 1285 1290
= 1242 37
refl 1228
law 1293
subst 1292 73 795 810 1294
subst 1243 1276 1244 1291 1295
subst 1243 1244 88 1275 1296
subst 1243 88 18 221 1297
mp 1229 1241 1298
mp 74 1227 1299
intro 1300
mp 1226 221 1301
intro 1302
gen 1303
mp 91 221 1304
intro 1305
dne 1306
intro 1307
gen 1308
gen 1309
gen 1310
mp 96 1222 1311
intro 1312
= 818 72
imp 1314 49
all 1315
imp 1316 49
+ 187 8
= 1318 17
spec 1315 8 221
+ 467 18
= 1321 1
= 1 597
refl 73
law 1324
subst 1323 73 17 221 1325
subst 781 17 73 1326 788
= 1321 13
= 1 187
= 1 1233
refl 597
law 1331
subst 1330 597 72 221 1332
refl 72
law 1334
subst 1329 72 597 1333 1335
+ 1 1277
+ 1233 5
= 1 1338
= 1338 1
+ 17 467
+ 1341 5
= 1342 1
+ 5 807
spec 27 187 1252
+ 467 5
+ 17 1346
= 1347 25
+ 1 467
= 818 1349
spec 15 187 221
spec 1350 1 1351
refl 1287
law 1353
subst 1348 603 807 1352 1354
+ 1341 1
+ 17 818
= 1356 1357
spec 1263 187 1264
spec 1358 1 1359
subst 1343 1287 1344 1355 1360
subst 1343 1344 1337 1345 1361
= 1338 13
spec 1350 5 1351
refl 598
law 1365
subst 1363 597 1277 1364 1366
subst 1340 1286 1337 1362 1367
subst 1339 598 1337 1368 1366
+ 187 13
+ 5 17
+ 467 1371
= 1372 1
+ 1 597
+ 5 1233
= 1375 8
refl 1374
law 1377
subst 1376 597 1277 1364 1378
v n6
+ 1380 8
+ 1380 1
+ 5 1382
= 1381 1383
all 1384
spec 29 187 221
spec 1385 1 1386
spec 820 5 1387
subst 1373 1374 1337 1379 1388
= 1321 818
refl 1318
law 1391
subst 1390 8 13 1065 1392
subst 1322 1370 1337 1389 1393
subst 1322 1337 598 1369 1394
subst 1328 597 72 1336 1395
subst 1322 73 17 1327 1396
mp 1319 1320 1397
intro 1398
mp 1317 221 1399
intro 1400
gen 1401
mp 76 221 1402
intro 1403
dne 1404
mp 607 221 1405
intro 1406
gen 1407
mp 76 221 1408
intro 1409
dne 1410
intro 1411
intro 1412
gen 1413
gen 1414
gen 1415
mp 86 1313 1416
intro 1417
= 662 1
spec 66 0 221
= 664 1
subst 1421 5 1 221 668
mp 1419 1420 1422
intro 1423
intro 1424
gen 1425
gen 1426
mp 71 1418 1427
intro 1428
spec 60 1 221
spec 3 1 221
mp 3 1430 1431
intro 1432
gen 1433
mp 63 1429 1434
intro 1435
= 724 1
spec 55 0 221
mp 1437 1438 728
intro 1439
gen 1440
mp 58 1436 1441
intro 1442
spec 50 43 221
spec 45 1 221
mp 45 1444 1445
intro 1446
gen 1447
mp 53 1443 1448
intro 1449
* 5 43
= 1451 1
+ 314 1
* 5 0
+ 1454 5
= 1455 1
= 1455 13
mul0 1
law 1458
refl 1453
law 1460
subst 1457 314 0 1459 1461
subst 1456 2 1 1431 1462
mulS 1 0
law 1464
subst 1452 1453 1 1463 1465
gen 1466
mp 46 1450 1467
intro 1468
= 73 25
= 72 17
imp 1470 1471
= 603 8
= 187 5
imp 1473 1474
all 1475
spec 35 17 221
spec 1476 5 1477
spec 1472 1 1478
= 87 1
= 1128 1
spec 14 5 718
subst 1481 13 8 1482 221
subst 1480 37 8 1483 1171
mp 31 1479 1484
intro 1485
gen 1486
gen 1487
gen 1488
mp 42 1469 1489
intro 1490
+ 17 114
= 1492 1035
imp 1493 32
imp 33 1494
all 1495
= 662 724
imp 1497 64
ind 33
subst 1421 724 1 728 221
subst 576 662 1 1500 1056
intro 1501
mp 1498 1499 1502
= 1123 9
inj 25 8
law 1505
+ 72 6
= 1507 1
addS 5 1
law 1509
subst 1508 1035 9 1510 221
= 1 1507
addS 17 1
law 1513
refl 1492
law 1515
subst 1512 1492 1123 1514 1516
subst 1126 1492 9 1511 1517
mp 1504 1506 1518
mp 31 221 1519
intro 1520
intro 1521
gen 1522
mp 1496 1503 1523
gen 1524
gen 1525
mp 36 1491 1526
intro 1527
+ 72 18
= 1529 1
+ 72 17
+ 1531 5
= 1532 1
+ 1371 1
+ 17 72
+ 1535 1
+ 17 73
= 1536 1537
spec 1263 17 1264
spec 1538 1 1539
= 1532 13
spec 1139 5 1140
refl 19
law 1543
subst 1541 18 1371 1542 1544
subst 1533 1534 26 1540 1545
= 1 1532
+ 1531 1
+ 72 25
= 1548 1549
= 598 1318
all 1551
spec 23 17 221
spec 1552 5 1553
spec 1550 1 1554
subst 1547 19 20 1555 1544
subst 1530 19 26 1546 1556
gen 1557
gen 1558
gen 1559
mp 30 1528 1560
intro 1561
+ 18 114
+ 17 1035
= 1563 1564
imp 21 1565
all 1566
+ 8 0
+ 5 724
= 1568 1569
ind 21
+ 18 0
= 1572 1
= 18 25
= 1 662
refl 724
law 1576
subst 1575 724 1 728 1577
refl 8
law 1579
subst 1574 1 724 1578 1580
add0 8
law 1582
subst 1573 8 1569 1581 1583
mp 1570 1571 1584
+ 1531 6
= 1586 1
s 19
s 1532
= 1589 1
s 20
s 1529
= 1592 1
+ 17 9
s 18
+ 72 1595
= 1596 73
= 1 1049
subst 1598 1035 9 1510 1096
refl 1594
law 1600
subst 1597 9 1035 1599 1601
= 1 1596
addS 17 8
law 1604
subst 1603 1594 1591 1605 1601
subst 1593 1594 1564 1602 1606
= 1589 114
refl 1588
law 1609
subst 1608 19 20 221 1610
subst 1590 1591 1564 1607 1611
addS 18 1
law 1613
subst 1587 1588 1564 1612 1614
intro 1615
gen 1616
mp 1567 1585 1617
gen 1618
gen 1619
mp 24 1562 1620
intro 1621
+ 114 5
= 1035 1623
imp 14 1624
all 1625
= 724 2
ind 14
+ 0 5
= 1 1629
refl 2
law 1631
subst 1630 2 1 1431 1632
subst 1419 1 2 1633 728
mp 1627 1628 1634
= 1595 1
s 13
+ 6 17
= 1 1638
spec 11 1 221
spec 10 5 1640
refl 1623
law 1642
subst 1639 1623 1637 1641 1643
= 1595 114
refl 9
law 1646
subst 1645 8 13 221 1647
subst 1636 1637 1623 1644 1648
subst 1050 9 1623 1649 1510
intro 1650
gen 1651
mp 1626 1635 1652
gen 1653
mp 16 1622 1654
intro 1655
+ 6 114
s 1035
= 1657 1658
imp 10 1659
all 1660
+ 114 0
= 1662 725
ind 10
+ 6 0
= 1665 1
subst 1001 1 724 1578 1024
add0 114
law 1668
subst 1666 114 725 1667 1669
mp 1663 1664 1670
+ 97 6
= 1672 1
s 7
s 1051
= 1675 1
s 9
s 1595
= 1678 114
refl 1677
law 1680
subst 1679 9 1035 1599 1681
= 1675 114
refl 1674
law 1684
subst 1683 7 9 221 1685
subst 1676 1677 1658 1682 1686
addS 6 1
law 1688
subst 1673 1674 1658 1687 1689
intro 1690
gen 1691
mp 1661 1671 1692
gen 1693
mp 12 1656 1694
intro 1695
+ 0 114
= 1697 114
imp 3 1698
all 1699
+ 0 0
= 1701 0
ind 3
add0 0
law 1704
mp 1702 1703 1705
+ 0 6
= 1707 1
s 2
s 1629
= 1710 114
refl 1709
law 1712
subst 1711 2 1 221 1713
addS 0 1
law 1715
subst 1708 1709 114 1714 1716
intro 1717
gen 1718
mp 1700 1706 1719
mp 4 1696 1720"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 2
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 2 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, ((∀ n1 : Nat, (((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∃ n1 : Nat, (((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Peanlib.Checked.scope_minfac_total

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace Peanlib.Checked.scope_minfac_total
open Peanis

theorem paProof :
    target.scoped 0 0 ∧ target.firstOrder ∧ Derives .pa [] target :=
  (accept_iff (m := .pa) (p := target)).mp ⟨certificate, verified⟩

theorem paSound (ρ : Env) : Holds ρ target :=
  accept_sound verified ρ

theorem paConsistent : ¬ Derives .pa [] .bot :=
  consistent .pa

#print axioms verified
#print axioms paProof
#print axioms paSound
#print axioms paConsistent

open Lean in
run_cmd do
  for n in [``verified, ``paProof, ``paSound, ``paConsistent] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"

end Peanlib.Checked.scope_minfac_total


namespace Peanlib.Checked.scope_minfac_unique
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n2
z
s 1
= 0 2
v n1
= 4 2
imp 3 5
bot
imp 3 7
s 2
v n0
+ 9 10
= 11 0
imp 12 7
all 13
imp 14 7
* 0 10
v n3
= 16 17
imp 18 7
all 19
imp 20 7
= 11 4
imp 22 7
all 23
imp 24 7
s 4
+ 26 10
= 27 17
imp 28 7
all 29
imp 30 7
* 4 10
v n4
= 32 33
imp 34 7
all 35
imp 36 7
imp 37 7
imp 31 38
imp 25 39
all 40
imp 41 7
imp 21 42
imp 43 7
imp 44 7
imp 15 45
imp 46 7
imp 8 47
imp 48 7
imp 6 49
imp 50 7
= 10 2
imp 3 52
= 32 17
imp 54 7
all 55
imp 56 7
= 27 0
imp 58 7
all 59
imp 60 7
imp 61 38
imp 25 62
all 63
imp 64 7
imp 57 65
imp 66 7
imp 67 7
imp 25 68
imp 69 7
imp 8 70
imp 71 7
imp 53 72
imp 73 7
= 4 10
imp 74 75
imp 51 76
all 77
all 78
all 79"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "z
v n0
+ 0 1
= 2 1
all 3
v n1
s 5
+ 6 1
+ 5 1
s 8
= 7 9
all 10
all 11
+ 1 5
= 8 13
all 14
all 15
v n2
+ 17 5
+ 18 1
+ 17 8
= 19 20
all 21
all 22
all 23
+ 17 1
+ 25 5
= 19 26
all 27
all 28
all 29
+ 5 25
= 20 31
all 32
all 33
all 34
= 25 8
= 17 5
imp 36 37
all 38
all 39
all 40
+ 1 17
= 42 13
imp 43 37
all 44
all 45
all 46
* 0 1
= 48 0
all 49
s 0
* 1 51
= 52 1
all 53
* 51 1
= 55 1
all 56
* 6 1
* 5 1
+ 59 1
= 58 60
all 61
all 62
* 1 5
= 59 64
all 65
all 66
* 17 8
* 17 5
* 17 1
+ 69 70
= 68 71
all 72
all 73
all 74
* 18 1
+ 70 59
= 76 77
all 78
all 79
all 80
* 69 1
* 17 59
= 82 83
all 84
all 85
all 86
= 2 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 5 1
= 25 5
imp 95 89
all 96
imp 97 89
imp 94 98
all 99
all 100
v n3
+ 102 1
= 103 17
imp 104 89
all 105
imp 106 89
= 103 5
imp 108 89
all 109
imp 110 89
imp 98 111
imp 107 112
all 113
all 114
all 115
s 17
+ 117 1
= 118 6
imp 119 89
all 120
imp 121 89
imp 98 122
all 123
all 124
= 7 5
imp 126 89
all 127
imp 128 89
imp 129 89
all 130
= 1 0
imp 132 89
s 1
= 5 134
imp 135 89
all 136
imp 137 89
imp 133 138
all 139
imp 98 89
= 8 17
imp 142 89
all 143
imp 144 89
imp 141 145
all 146
all 147
imp 94 89
= 118 5
imp 150 89
all 151
imp 152 89
imp 149 153
imp 98 154
all 155
all 156
imp 145 94
imp 98 158
all 159
all 160
= 7 17
imp 162 89
all 163
imp 164 89
imp 141 165
all 166
all 167
imp 153 89
imp 169 145
all 170
all 171
s 51
+ 173 1
= 174 17
imp 175 89
all 176
imp 177 89
= 70 102
imp 179 89
all 180
imp 181 89
= 174 5
imp 183 89
all 184
imp 185 89
= 7 102
imp 187 89
all 188
imp 189 89
v n4
= 59 191
imp 192 89
all 193
imp 194 89
imp 195 89
imp 190 196
imp 186 197
all 198
imp 199 89
imp 182 200
imp 201 89
imp 202 89
imp 178 203
imp 204 89
= 59 102
imp 206 89
all 207
imp 208 89
imp 165 196
imp 186 210
all 211
imp 212 89
imp 209 213
imp 214 89
imp 215 89
imp 186 216
imp 217 89
imp 218 94
imp 205 219
all 220
all 221
all 222
= 17 51
imp 224 89
hyp
= 174 102
imp 227 89
all 228
imp 229 89
* 102 1
= 231 191
imp 232 89
all 233
imp 234 89
= 7 191
imp 236 89
all 237
imp 238 89
v n5
= 59 240
imp 241 89
all 242
imp 243 89
imp 244 89
imp 239 245
imp 186 246
all 247
imp 248 89
imp 235 249
imp 250 89
imp 251 89
imp 230 252
imp 253 89
imp 165 245
imp 186 255
all 256
imp 257 89
imp 195 258
imp 259 89
imp 260 89
imp 186 261
imp 262 89
= 17 1
imp 263 264
imp 254 265
= 70 240
imp 267 89
all 268
imp 269 89
v n6
= 59 271
imp 272 89
all 273
imp 274 89
imp 275 89
imp 190 276
imp 186 277
all 278
imp 279 89
imp 270 280
imp 281 89
imp 282 89
imp 178 283
imp 284 89
imp 165 276
imp 186 286
all 287
imp 288 89
imp 244 289
imp 290 89
imp 291 89
imp 186 292
imp 293 89
imp 294 94
imp 285 295
all 296
spec 222 17 226
spec 297 5 298
spec 266 1 299
= 5 51
imp 224 301
imp 225 205
imp 303 89
imp 302 304
mp 303 226 226
intro 306
intro 307
mp 305 226 308
intro 309
dne 310
mp 225 311 226
mp 205 300 312
= 1 51
imp 224 314
imp 225 218
imp 316 89
imp 315 317
mp 316 226 226
intro 319
intro 320
mp 318 226 321
intro 322
dne 323
mp 225 324 226
mp 218 313 325
mp 94 226 326
intro 327
= 1 5
mp 315 226 226
intro 330
intro 331
mp 318 226 332
intro 333
dne 334
mp 224 335 226
refl 1
law 337
subst 329 1 51 336 338
mp 302 226 226
intro 340
intro 341
mp 305 226 342
intro 343
dne 344
mp 224 345 226
subst 264 51 1 339 346
mp 94 226 347
intro 348
mp 225 328 349
intro 350
dne 351
intro 352
intro 353
gen 354
gen 355
gen 356
intro 357
imp 165 89
= 8 102
imp 360 89
all 361
imp 362 89
imp 363 264
imp 111 364
spec 160 5 226
spec 365 1 366
spec 171 1 226
spec 170 5 368
mp 359 369 226
mp 98 367 370
s 102
+ 372 1
= 373 5
imp 374 89
all 375
imp 376 89
imp 377 89
imp 378 363
spec 171 5 226
spec 379 1 380
mp 169 381 226
mp 145 371 382
mp 94 226 383
intro 384
mp 202 226 226
intro 386
intro 387
mp 204 226 388
intro 389
dne 390
mp 199 226 226
intro 392
intro 393
mp 201 391 394
intro 395
dne 396
spec 198 1 397
mp 186 226 226
intro 399
intro 400
mp 217 226 401
intro 402
dne 403
mp 186 398 404
mp 165 405 226
mp 215 226 226
intro 407
intro 408
mp 217 226 409
intro 410
dne 411
mp 209 226 226
intro 413
intro 414
mp 214 412 415
intro 416
dne 417
mp 209 406 418
intro 419
dne 420
mp 94 226 421
intro 422
mp 359 385 423
intro 424
dne 425
mp 94 226 426
intro 427
mp 212 226 226
intro 429
intro 430
mp 214 412 431
intro 432
dne 433
spec 211 5 434
mp 178 226 226
intro 436
intro 437
mp 204 226 438
intro 439
dne 440
mp 178 435 441
mp 153 442 226
mp 182 226 226
intro 444
intro 445
mp 201 391 446
intro 447
dne 448
mp 182 443 449
intro 450
dne 451
mp 94 226 452
intro 453
mp 169 428 454
intro 455
dne 456
intro 457
intro 458
gen 459
gen 460
gen 461
mp 223 358 462
intro 463
imp 145 89
spec 167 1 226
spec 166 5 466
mp 465 467 226
mp 153 226 468
intro 469
dne 470
intro 471
gen 472
gen 473
mp 172 464 474
intro 475
imp 329 89
spec 156 1 226
spec 155 5 478
imp 111 89
imp 480 363
spec 147 5 226
spec 481 1 482
mp 141 483 226
mp 145 479 484
imp 264 111
spec 100 5 226
spec 486 1 487
subst 329 1 5 226 338
mp 94 488 489
mp 98 226 490
intro 491
mp 477 485 492
intro 493
gen 494
gen 495
mp 168 476 496
intro 497
= 118 17
imp 499 89
all 500
imp 501 89
spec 130 5 226
= 373 17
imp 504 89
all 505
imp 506 89
imp 98 377
imp 507 508
s 191
+ 510 1
= 511 17
imp 512 89
all 513
imp 514 89
= 511 5
imp 516 89
all 517
imp 518 89
imp 98 519
imp 515 520
all 521
spec 115 6 226
spec 522 1 523
spec 509 5 524
imp 264 89
imp 526 377
imp 111 527
spec 156 5 226
spec 528 1 529
mp 98 530 226
mp 149 531 226
mp 153 525 532
mp 145 533 226
mp 502 503 534
intro 535
dne 536
intro 537
intro 538
gen 539
gen 540
mp 161 498 541
intro 542
spec 139 1 226
mp 133 544 226
= 511 102
imp 546 89
all 547
imp 548 89
spec 547 1 226
+ 510 5
= 551 1
+ 102 5
= 1 102
+ 191 17
= 1 555
refl 553
law 557
subst 556 553 17 226 558
refl 17
law 560
subst 554 17 553 559 561
+ 191 1
= 551 563
= 1 17
refl 5
law 566
subst 565 5 134 226 567
+ 1 102
+ 51 569
+ 102 134
+ 191 6
= 1 572
= 572 1
+ 51 1
+ 102 575
+ 51 5
+ 191 577
= 578 1
+ 51 103
+ 191 5
+ 51 581
= 582 575
+ 1 191
= 563 584
spec 15 102 226
spec 585 1 586
refl 580
law 588
subst 583 103 569 587 589
+ 191 575
+ 51 563
= 591 592
+ 240 8
+ 240 1
+ 5 595
= 594 596
all 597
spec 34 102 226
spec 598 51 599
spec 593 1 600
subst 579 580 570 590 601
= 572 563
= 6 1
+ 1 51
spec 15 1 226
spec 14 51 606
+ 5 51
= 1 608
= 608 1
+ 1 0
s 611
+ 5 0
s 613
= 614 134
add0 1
law 616
refl 612
law 618
subst 615 611 1 617 619
addS 1 0
law 621
subst 610 612 134 620 622
refl 605
law 624
subst 609 605 134 623 625
subst 604 605 575 607 626
refl 571
law 628
subst 603 134 575 627 629
subst 574 576 570 602 630
subst 573 571 570 631 629
+ 51 102
+ 633 1
+ 51 191
+ 635 5
= 636 1
+ 635 1
= 638 592
+ 577 1
+ 51 8
= 640 641
all 642
spec 23 51 226
spec 643 102 644
spec 639 1 645
subst 637 580 570 590 646
= 551 13
= 510 1
+ 102 51
spec 585 51 586
+ 191 51
= 1 652
= 652 1
+ 102 0
s 655
+ 191 0
s 657
= 658 134
add0 102
law 660
refl 656
law 662
subst 659 655 102 661 663
addS 102 0
law 665
subst 654 656 372 664 666
refl 650
law 668
subst 653 650 372 667 669
subst 649 650 633 651 670
refl 373
law 672
subst 648 372 633 671 673
subst 552 634 570 647 674
subst 552 570 571 632 675
subst 564 134 5 568 676
subst 552 553 17 562 677
mp 504 550 678
intro 679
mp 549 226 680
intro 681
gen 682
mp 137 545 683
intro 684
dne 685
mp 507 226 686
intro 687
= 102 1
= 102 103
subst 329 1 0 226 338
= 1 655
+ 17 0
add0 17
law 694
refl 693
law 696
subst 692 693 17 695 697
subst 690 0 1 691 698
subst 689 25 5 226 699
mp 37 226 700
intro 701
dne 702
mp 507 226 703
intro 704
mp 133 688 705
intro 706
dne 707
mp 507 226 708
intro 709
gen 710
mp 97 226 711
intro 712
dne 713
intro 714
intro 715
gen 716
gen 717
mp 157 543 718
intro 719
= 8 117
imp 721 89
all 722
imp 723 89
imp 169 724
all 725
imp 147 726
all 727
imp 92 89
= 8 0
imp 730 89
all 731
imp 732 89
imp 729 733
all 734
ind 147
spec 92 1 226
mp 92 226 737
intro 738
dne 739
intro 740
gen 741
mp 735 736 742
= 25 372
imp 744 89
all 745
imp 746 89
= 8 510
imp 748 89
all 749
imp 750 89
spec 124 1 226
spec 123 17 752
= 563 5
imp 754 89
all 755
imp 756 89
imp 757 89
= 8 191
imp 759 89
all 760
imp 761 89
imp 758 762
spec 763 1 226
= 511 6
imp 765 89
all 766
imp 767 89
imp 757 768
spec 124 17 226
spec 769 1 770
mp 111 771 226
subst 519 134 5 568 772
mp 507 226 773
intro 774
mp 480 764 775
mp 363 753 776
subst 751 134 5 568 777
mp 747 226 778
intro 779
gen 780
mp 137 545 781
intro 782
dne 783
mp 724 226 784
intro 785
= 8 372
imp 787 89
all 788
imp 789 89
spec 92 6 226
subst 790 0 1 691 791
mp 724 226 792
intro 793
mp 133 786 794
intro 795
dne 796
intro 797
gen 798
intro 799
gen 800
mp 728 743 801
mp 148 720 802
intro 803
= 134 0
imp 805 89
= 6 134
imp 807 89
all 808
imp 809 89
imp 806 810
imp 139 811
all 812
= 0 0
imp 814 89
= 0 134
imp 816 89
all 817
imp 818 89
imp 815 819
ind 139
refl 0
law 822
mp 814 226 823
intro 824
dne 825
intro 826
mp 820 821 827
= 134 134
spec 808 1 226
refl 134
law 831
mp 829 830 832
intro 833
intro 834
intro 835
gen 836
mp 813 828 837
mp 140 804 838
intro 839
nz 1
law 841
+ 5 134
= 843 613
+ 1 6
= 845 611
= 6 0
imp 846 847
+ 1 117
= 849 13
= 117 5
imp 850 851
all 852
spec 46 134 226
spec 853 0 854
spec 848 5 855
+ 17 6
= 857 1
+ 117 5
= 859 1
= 1 693
add0 5
law 862
refl 613
law 864
subst 861 613 5 863 865
subst 860 5 613 866 226
+ 51 13
= 1 859
+ 51 17
+ 870 5
= 871 1
+ 51 18
= 873 575
= 25 42
spec 15 5 226
spec 875 1 876
refl 641
law 878
subst 874 8 13 877 879
+ 870 1
+ 51 25
= 881 882
spec 643 5 644
spec 883 1 884
subst 872 641 868 880 885
= 859 13
= 117 1
spec 875 51 876
+ 17 51
= 1 890
= 890 1
s 693
= 893 134
refl 614
law 895
subst 894 613 5 863 896
addS 5 0
law 898
subst 892 614 6 897 899
refl 608
law 901
subst 891 608 6 900 902
subst 888 608 577 889 903
refl 7
law 905
subst 887 6 577 904 906
subst 860 640 868 886 907
subst 869 7 868 908 906
+ 5 575
+ 17 577
= 911 1
+ 17 575
= 913 882
+ 102 8
+ 5 103
= 915 916
all 917
spec 34 5 226
spec 918 51 919
spec 914 1 920
subst 912 641 868 880 921
= 857 25
refl 843
law 924
subst 923 134 575 627 925
subst 858 910 868 922 926
subst 858 868 7 909 927
subst 858 7 613 867 928
mp 844 856 929
mp 805 842 930
mp 89 226 931
intro 932
gen 933
mp 128 226 934
intro 935
dne 936
intro 937
gen 938
mp 131 840 939
intro 940
= 373 117
imp 942 89
all 943
imp 944 89
spec 943 1 226
+ 372 5
= 947 134
= 1 553
refl 25
law 950
subst 949 25 5 226 951
subst 565 5 25 952 567
= 947 1
+ 51 42
s 25
s 553
= 1 957
= 957 1
+ 42 51
+ 5 102
+ 961 51
= 962 1
+ 1 870
= 910 641
spec 34 1 226
spec 33 51 966
spec 965 17 967
+ 1 890
+ 5 650
= 970 8
= 103 569
spec 15 17 226
spec 972 51 973
refl 969
law 975
subst 971 890 870 974 976
+ 961 1
= 978 916
spec 23 1 226
spec 22 17 980
spec 979 51 981
subst 963 969 964 977 982
subst 963 964 955 968 983
s 42
= 1 962
+ 42 0
s 987
+ 961 0
s 989
= 990 134
add0 42
law 992
refl 988
law 994
subst 991 987 42 993 995
addS 42 0
law 997
subst 963 988 985 996 998
refl 960
law 1000
subst 986 960 985 999 1001
= 957 134
spec 972 1 973
refl 956
law 1005
subst 1003 25 42 1004 1006
subst 959 985 960 1002 1007
subst 959 960 955 984 1008
subst 958 956 955 1009 1006
+ 633 5
= 1011 1
+ 51 553
= 1013 575
refl 882
law 1015
subst 1014 25 42 1004 1016
= 634 580
spec 643 17 644
spec 1018 1 1019
subst 1012 882 955 1017 1020
= 947 13
= 372 1
= 1 650
= 650 1
= 656 134
refl 893
law 1027
subst 1026 693 17 695 1028
addS 17 0
law 1030
subst 1025 893 117 1029 1031
refl 890
law 1033
subst 1024 890 117 1032 1034
subst 1023 890 870 974 1035
refl 118
law 1037
subst 1022 117 870 1036 1038
subst 954 881 955 1021 1039
subst 954 955 956 1010 1040
subst 948 25 5 953 1041
mp 119 946 1042
intro 1043
mp 945 226 1044
intro 1045
gen 1046
mp 97 226 1047
intro 1048
dne 1049
intro 1050
gen 1051
gen 1052
mp 125 941 1053
intro 1054
= 563 17
imp 1056 89
all 1057
imp 1058 89
= 595 102
imp 1060 89
all 1061
imp 1062 89
+ 191 8
= 1064 17
spec 1061 8 226
+ 240 18
= 1067 1
= 1 581
refl 103
law 1070
subst 1069 103 17 226 1071
subst 554 17 103 1072 561
= 1067 13
= 1 191
+ 240 17
= 1 1076
refl 581
law 1078
subst 1077 581 102 226 1079
refl 102
law 1081
subst 1075 102 581 1080 1082
+ 5 191
+ 1 1084
+ 581 1
+ 1076 5
= 1 1087
= 1087 1
+ 1084 1
+ 17 240
+ 1091 5
= 1092 1
+ 5 584
spec 918 1 919
spec 32 191 1095
+ 5 563
+ 240 5
+ 17 1098
= 1099 25
+ 1 240
= 595 1101
spec 15 191 226
spec 1102 1 1103
refl 1097
law 1105
subst 1100 563 584 1104 1106
+ 1091 1
+ 17 595
= 1108 1109
+ 553 1
= 1111 915
all 1112
spec 23 5 226
spec 1113 191 1114
spec 1110 1 1115
subst 1093 1097 1094 1107 1116
subst 1093 1094 1085 1096 1117
= 1087 13
spec 1102 5 1103
refl 1086
law 1121
subst 1119 581 1084 1120 1122
subst 1089 1090 1085 1118 1123
subst 1088 1086 1085 1124 1122
+ 191 13
+ 5 17
+ 240 1127
= 1128 1
+ 1 581
+ 5 1076
= 1131 8
refl 1130
law 1133
subst 1132 581 1084 1120 1134
+ 271 8
+ 271 1
+ 5 1137
= 1136 1138
all 1139
spec 34 191 226
spec 1140 1 1141
spec 597 5 1142
subst 1129 1130 1085 1135 1143
= 1067 595
refl 1064
law 1146
subst 1145 8 13 877 1147
subst 1068 1126 1085 1144 1148
subst 1068 1085 1086 1125 1149
subst 1074 581 102 1083 1150
subst 1068 103 17 1073 1151
mp 1065 1066 1152
intro 1153
mp 1063 226 1154
intro 1155
gen 1156
mp 106 226 1157
intro 1158
dne 1159
mp 1059 226 1160
intro 1161
gen 1162
mp 106 226 1163
intro 1164
dne 1165
intro 1166
intro 1167
gen 1168
gen 1169
gen 1170
mp 116 1055 1171
intro 1172
= 613 1
spec 96 0 226
= 693 1
subst 1176 5 1 226 863
mp 1174 1175 1177
intro 1178
intro 1179
gen 1180
gen 1181
mp 101 1173 1182
intro 1183
spec 90 1 226
spec 3 1 226
mp 3 1185 1186
intro 1187
gen 1188
mp 93 1184 1189
intro 1190
* 69 134
* 5 134
* 17 1193
= 1192 1194
imp 84 1195
all 1196
* 59 0
* 1 0
* 5 1199
= 1198 1200
ind 84
* 69 0
= 1203 1
= 0 1
* 5 0
* 17 0
= 1207 70
= 1 1206
mul0 1
law 1210
refl 1199
law 1212
subst 1209 1199 0 1211 1213
refl 1206
law 1215
subst 1208 0 1199 1214 1216
= 1 1207
mul0 5
law 1219
subst 1218 1206 0 1220 1216
subst 1205 1206 1200 1217 1221
mul0 59
law 1223
subst 1204 0 1200 1222 1224
mp 1201 1202 1225
* 102 17
* 1227 6
= 1228 1
+ 82 69
* 1227 5
+ 1231 1227
= 1232 1
+ 83 69
* 102 69
+ 1235 1227
= 1236 1
+ 59 5
* 17 1238
+ 69 17
* 102 1240
= 1241 231
* 17 6
= 1 1243
mulS 5 1
law 1245
refl 1193
law 1247
subst 1244 1193 1238 1246 1248
refl 1239
law 1250
subst 1242 1238 1193 1249 1251
= 1 1241
+ 69 1
* 102 1254
+ 1235 231
= 1255 1256
* 191 8
* 191 5
* 191 1
+ 1259 1260
= 1258 1261
all 1262
spec 74 17 226
spec 1263 59 1264
spec 1257 5 1265
subst 1253 1239 1234 1266 1251
subst 1237 1239 1194 1252 1267
+ 1 1227
= 1232 1269
refl 1230
law 1271
subst 1270 82 83 226 1272
subst 1233 1234 1194 1268 1273
mulS 69 1
law 1275
subst 1229 1230 1194 1274 1276
intro 1277
gen 1278
mp 1197 1226 1279
gen 1280
gen 1281
mp 87 1191 1282
intro 1283
+ 102 17
* 1285 5
= 1286 1
* 1 18
* 5 1285
= 1289 1
* 1 17
+ 1291 64
* 5 102
* 5 17
+ 1293 1294
= 1295 1
+ 70 64
* 102 5
+ 1298 1294
+ 1298 1
= 1299 1300
spec 66 1 226
spec 65 5 1302
refl 1297
law 1304
subst 1301 64 59 1303 1305
+ 1 1294
= 1295 1307
spec 65 17 1302
refl 1292
law 1310
subst 1308 1291 70 1309 1311
subst 1296 1297 77 1306 1312
* 5 103
+ 1293 59
= 1314 1315
spec 74 1 226
spec 73 17 1317
spec 1316 5 1318
subst 1290 1292 77 1313 1319
* 1285 1
* 1 1285
= 1321 1322
spec 66 18 226
spec 1323 1 1324
subst 1287 1288 77 1320 1325
gen 1326
gen 1327
gen 1328
mp 81 1284 1329
intro 1330
* 17 843
* 17 134
+ 69 1333
= 1332 1334
imp 72 1335
all 1336
* 5 611
+ 59 1206
= 1338 1339
ind 72
* 17 613
= 1342 1
= 69 1
+ 59 0
+ 69 0
= 1346 1254
refl 1345
law 1348
subst 1347 0 1206 1221 1349
= 1 1346
add0 59
law 1352
subst 1351 1345 59 1353 1349
subst 1344 1345 1339 1350 1354
= 1342 70
refl 1338
law 1357
subst 1356 611 1 617 1358
subst 1343 59 1339 1355 1359
mp 1340 1341 1360
* 102 857
= 1362 1
* 17 9
s 18
* 102 1365
= 1366 1
+ 68 17
* 102 18
+ 1369 102
= 1370 1
+ 71 17
+ 1227 1298
+ 1373 102
= 1374 1
+ 70 17
+ 69 1376
+ 1298 102
+ 1227 1378
+ 1227 1
= 1379 1380
* 102 6
= 1 1382
mulS 17 1
law 1384
refl 1333
law 1386
subst 1383 1333 1376 1385 1387
refl 1377
law 1389
subst 1381 1376 1333 1388 1390
+ 1373 1
+ 1227 1300
= 1392 1393
* 191 102
+ 1395 5
+ 1396 1
+ 1395 8
= 1397 1398
all 1399
spec 23 69 226
spec 1400 70 1401
spec 1394 17 1402
subst 1375 1377 1334 1391 1403
= 1370 569
refl 1368
law 1406
subst 1405 68 71 226 1407
subst 1371 1372 1334 1404 1408
mulS 17 8
law 1410
subst 1367 1368 1334 1409 1411
= 1362 231
addS 5 1
law 1414
refl 1332
law 1416
subst 1413 843 9 1415 1417
subst 1363 1364 1334 1412 1418
intro 1419
gen 1420
mp 1337 1361 1421
gen 1422
gen 1423
mp 75 1331 1424
intro 1425
* 134 5
= 1193 1427
imp 65 1428
all 1429
= 1199 48
ind 65
= 1206 1
* 0 5
= 1 1434
spec 49 1 226
refl 48
law 1437
subst 1435 48 0 1436 1438
subst 1433 0 48 1439 1211
mp 1431 1432 1440
= 1243 1
= 1240 1
+ 64 5
* 6 17
= 1 1445
spec 62 1 226
spec 61 5 1447
refl 1427
law 1449
subst 1446 1427 1444 1448 1450
= 1240 42
refl 1238
law 1453
subst 1452 59 64 226 1454
subst 1443 1444 1427 1451 1455
subst 1442 1238 1427 1456 1246
intro 1457
gen 1458
mp 1430 1441 1459
gen 1460
mp 67 1426 1461
intro 1462
* 6 134
+ 1193 134
= 1464 1465
imp 61 1466
all 1467
* 134 0
+ 1199 0
= 1469 1470
ind 61
* 6 0
= 1473 1
+ 1206 0
= 1 1475
add0 1199
law 1477
refl 1470
law 1479
subst 1476 1470 1199 1478 1480
subst 1205 1199 1470 1481 1214
mul0 134
law 1483
subst 1474 0 1470 1482 1484
mp 1471 1472 1485
* 117 6
= 1487 1
+ 58 6
* 117 5
+ 1490 117
= 1491 1
+ 60 6
+ 69 5
+ 1494 117
= 1495 1
+ 60 5
s 1497
+ 1494 17
s 1499
= 1500 1
+ 1238 1
s 1502
+ 1240 5
s 1504
= 1505 1
+ 1238 134
+ 1240 6
= 1508 845
refl 1507
law 1510
subst 1509 1238 1193 1249 1511
= 1 1508
addS 1238 1
law 1514
subst 1513 1507 1503 1515 1511
subst 1506 1507 1465 1512 1516
= 1500 134
+ 1494 1
+ 1254 5
= 1519 1520
+ 1227 5
+ 1522 1
+ 1380 5
= 1523 1524
all 1525
spec 29 59 226
spec 1526 1 1527
spec 1521 5 1528
refl 1498
law 1530
subst 1518 1497 1502 1529 1531
subst 1501 1503 1465 1517 1532
addS 60 5
law 1534
subst 1496 1498 1465 1533 1535
= 1491 849
refl 1489
law 1538
subst 1537 58 60 226 1539
subst 1492 1493 1465 1536 1540
mulS 6 1
law 1542
subst 1488 1489 1465 1541 1543
intro 1544
gen 1545
mp 1468 1486 1546
gen 1547
mp 63 1463 1548
intro 1549
* 51 134
= 1551 134
imp 56 1552
all 1553
* 51 0
= 1555 0
ind 56
mul0 51
law 1558
mp 1556 1557 1559
* 51 6
= 1561 1
+ 55 51
* 51 5
+ 1564 51
= 1565 1
+ 55 0
s 1567
+ 1564 0
s 1569
= 1570 1
s 55
s 1564
= 1573 134
refl 1572
law 1575
subst 1574 55 1 226 1576
= 1570 134
add0 55
law 1579
refl 1568
law 1581
subst 1578 1567 55 1580 1582
subst 1571 1572 134 1577 1583
addS 55 0
law 1585
subst 1566 1568 134 1584 1586
mulS 51 1
law 1588
subst 1562 1563 134 1587 1589
intro 1590
gen 1591
mp 1554 1560 1592
mp 57 1550 1593
intro 1594
* 5 51
= 1596 1
+ 1199 1
+ 1206 5
= 1599 1
= 1599 13
refl 1598
law 1602
subst 1601 1199 0 1211 1603
subst 1600 2 1 1186 1604
mulS 1 0
law 1606
subst 1597 1598 1 1605 1607
gen 1608
mp 54 1595 1609
intro 1610
* 0 134
= 1612 0
imp 49 1613
all 1614
* 0 0
= 1616 0
ind 49
mul0 0
law 1619
mp 1617 1618 1620
* 0 6
= 1622 1
+ 48 0
+ 1434 0
= 1625 1
add0 48
law 1627
subst 1626 48 0 226 1628
mulS 0 1
law 1630
subst 1623 1624 0 1629 1631
intro 1632
gen 1633
mp 1615 1621 1634
mp 50 1611 1635
intro 1636
= 103 25
= 102 17
imp 1638 1639
= 563 8
= 191 5
imp 1641 1642
all 1643
spec 40 17 226
spec 1644 5 1645
spec 1640 1 1646
= 553 1
= 961 1
spec 14 5 606
subst 1649 13 8 1650 226
subst 1648 42 8 1651 1004
mp 36 1647 1652
intro 1653
gen 1654
gen 1655
gen 1656
mp 47 1637 1657
intro 1658
+ 17 134
= 1660 843
imp 1661 37
imp 38 1662
all 1663
= 613 611
imp 1665 94
ind 38
subst 1176 611 1 617 226
subst 264 613 1 1668 866
intro 1669
mp 1666 1667 1670
= 956 9
inj 25 8
law 1673
+ 102 6
= 1675 1
subst 1676 843 9 1415 226
= 1 1675
addS 17 1
law 1679
refl 1660
law 1681
subst 1678 1660 956 1680 1682
subst 959 1660 9 1677 1683
mp 1672 1674 1684
mp 36 226 1685
intro 1686
intro 1687
gen 1688
mp 1664 1671 1689
gen 1690
gen 1691
mp 41 1659 1692
intro 1693
+ 102 18
= 1695 1
+ 1285 5
= 1697 1
+ 1127 1
+ 17 102
+ 1700 1
+ 17 103
= 1701 1702
spec 1113 17 1114
spec 1703 1 1704
= 1697 13
spec 972 5 973
refl 19
law 1708
subst 1706 18 1127 1707 1709
subst 1698 1699 31 1705 1710
= 1 1697
+ 1285 1
+ 102 25
= 1713 1714
= 1086 1064
all 1716
spec 23 17 226
spec 1717 5 1718
spec 1715 1 1719
subst 1712 19 20 1720 1709
subst 1696 19 31 1711 1721
gen 1722
gen 1723
gen 1724
mp 35 1694 1725
intro 1726
+ 17 13
+ 553 17
= 1 1729
spec 1717 1 1718
spec 1112 5 1731
refl 26
law 1733
subst 1730 26 1728 1732 1734
= 1695 103
refl 20
law 1737
subst 1736 8 13 877 1738
subst 1696 1728 26 1735 1739
subst 1698 20 26 1740 1720
gen 1741
gen 1742
gen 1743
mp 30 1727 1744
intro 1745
+ 18 134
+ 17 843
= 1747 1748
imp 21 1749
all 1750
+ 8 0
+ 5 611
= 1752 1753
ind 21
+ 18 0
= 1756 1
= 18 25
= 1 613
refl 611
law 1760
subst 1759 611 1 617 1761
refl 8
law 1763
subst 1758 1 611 1762 1764
add0 8
law 1766
subst 1757 8 1753 1765 1767
mp 1754 1755 1768
+ 1285 6
= 1770 1
s 19
s 1697
= 1773 1
s 20
s 1695
= 1776 1
+ 17 9
+ 102 1365
= 1779 103
= 1 857
subst 1781 843 9 1415 925
refl 1778
law 1783
subst 1780 9 843 1782 1784
= 1 1779
addS 17 8
law 1787
subst 1786 1778 1775 1788 1784
subst 1777 1778 1748 1785 1789
= 1773 134
refl 1772
law 1792
subst 1791 19 20 226 1793
subst 1774 1775 1748 1790 1794
addS 18 1
law 1796
subst 1771 1772 1748 1795 1797
intro 1798
gen 1799
mp 1751 1769 1800
gen 1801
gen 1802
mp 24 1746 1803
intro 1804
+ 134 5
= 843 1806
imp 14 1807
all 1808
= 611 2
ind 14
+ 0 5
= 1 1812
refl 2
law 1814
subst 1813 2 1 1186 1815
subst 1174 1 2 1816 617
mp 1810 1811 1817
= 1365 1
s 13
+ 6 17
= 1 1821
spec 11 1 226
spec 10 5 1823
refl 1806
law 1825
subst 1822 1806 1820 1824 1826
= 1365 134
refl 9
law 1829
subst 1828 8 13 226 1830
subst 1819 1820 1806 1827 1831
subst 858 9 1806 1832 1415
intro 1833
gen 1834
mp 1809 1818 1835
gen 1836
mp 16 1805 1837
intro 1838
+ 6 134
s 843
= 1840 1841
imp 10 1842
all 1843
+ 134 0
= 1845 612
ind 10
+ 6 0
= 1848 1
subst 807 1 611 1762 832
add0 134
law 1851
subst 1849 134 612 1850 1852
mp 1846 1847 1853
+ 117 6
= 1855 1
s 7
s 859
= 1858 1
s 9
s 1365
= 1861 134
refl 1860
law 1863
subst 1862 9 843 1782 1864
= 1858 134
refl 1857
law 1867
subst 1866 7 9 226 1868
subst 1859 1860 1841 1865 1869
addS 6 1
law 1871
subst 1856 1857 1841 1870 1872
intro 1873
gen 1874
mp 1844 1854 1875
gen 1876
mp 12 1839 1877
intro 1878
+ 0 134
= 1880 134
imp 3 1881
all 1882
+ 0 0
= 1884 0
ind 3
add0 0
law 1887
mp 1885 1886 1888
+ 0 6
= 1890 1
s 2
s 1812
= 1893 134
refl 1892
law 1895
subst 1894 2 1 226 1896
addS 0 1
law 1898
subst 1891 1892 134 1897 1899
intro 1900
gen 1901
mp 1883 1889 1902
mp 4 1879 1903"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 5
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 5 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → (((((∀ n3 : Nat, (((n1 * n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → (n1 = n2)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ ((∃ n3 : Nat, ((n1 * n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n0)) → False)))))))) → ((((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ ((∃ n3 : Nat, ((n2 * n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) → ((∃ n4 : Nat, ((n3 * n4) = n0)) → False)))))))) → (n1 = n2)))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Peanlib.Checked.scope_minfac_unique

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace Peanlib.Checked.scope_minfac_unique
open Peanis

theorem paProof :
    target.scoped 0 0 ∧ target.firstOrder ∧ Derives .pa [] target :=
  (accept_iff (m := .pa) (p := target)).mp ⟨certificate, verified⟩

theorem paSound (ρ : Env) : Holds ρ target :=
  accept_sound verified ρ

theorem paConsistent : ¬ Derives .pa [] .bot :=
  consistent .pa

#print axioms verified
#print axioms paProof
#print axioms paSound
#print axioms paConsistent

open Lean in
run_cmd do
  for n in [``verified, ``paProof, ``paSound, ``paConsistent] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"

end Peanlib.Checked.scope_minfac_unique

namespace Peanlib.Structural
open Peanlib.Compare
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
theorem equivalent : (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (∀ n2 : Nat, (((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → (((((∀ n3 : Nat, (((n1 * n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → ((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n3) = n0) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n4 : Nat, (((n1 * n4) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → False) → (n2 = 0)) → False)) → False) → (n2 = 0))))) → False))) ↔ (∀ a0 : Nat, ((1 < a0) → (((Peanlib.ValuationView.scalarFactor a0 (Peanlib.ScopeListSum.cleanMinFac a0)) = 0) → False))) :=
  (forall_congr' (fun a0 : Nat => (imp_congr (nltIff 1 a0) (imp_congr (by
    constructor
    · intro source
      exact Iff.rfl.mp (source (Peanlib.ScopeListSum.cleanMinFac a0) (Peanlib.ValuationView.scalarFactor a0 (Peanlib.ScopeListSum.cleanMinFac a0)) ((Peanlib.ScopeListSum.nMinFacIff Peanlib.Checked.scope_minfac_search.exportedNegative Peanlib.Checked.scope_minfac_unique.exportedNegative a0 (Peanlib.ScopeListSum.cleanMinFac a0)).mpr rfl) ((Peanlib.ValuationView.nScalarFactorIff Peanlib.Checked.power_total.exportedNegative a0 (Peanlib.ScopeListSum.cleanMinFac a0) (Peanlib.ValuationView.scalarFactor a0 (Peanlib.ScopeListSum.cleanMinFac a0))).mpr rfl))
    · intro source g0 g1 hg0 hg1
      have eg0 := (Peanlib.ScopeListSum.nMinFacIff Peanlib.Checked.scope_minfac_search.exportedNegative Peanlib.Checked.scope_minfac_unique.exportedNegative a0 g0).mp hg0
      have eg1 := (Peanlib.ValuationView.nScalarFactorIff Peanlib.Checked.power_total.exportedNegative a0 g0 g1).mp hg1
      subst g0
      subst g1
      exact Iff.rfl.mpr source) Iff.rfl))))
theorem original : (∀ a0 : Nat, ((1 < a0) → (((Peanlib.ValuationView.scalarFactor a0 (Peanlib.ScopeListSum.cleanMinFac a0)) = 0) → False))) := equivalent.mp Replay.exportedNegative
end Peanlib.Structural
#print axioms Peanlib.Structural.equivalent
#print axioms Peanlib.Structural.original
