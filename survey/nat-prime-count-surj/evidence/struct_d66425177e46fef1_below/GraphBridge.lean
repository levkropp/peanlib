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


namespace Peanlib.Compare
open Peanlib.ValuationView

def primeTest (n : Nat) : Bool := @decide (primeNat n) (primeDecision n)
def countBelow (n : Nat) : Nat := (List.range n).countP primeTest
def countLE (n : Nat) : Nat := countBelow n.succ

theorem countPGoAdd (p : Nat → Bool) (l : List Nat) (acc : Nat) :
    List.countP.go p l acc = List.countP.go p l 0 + acc := by
  induction l generalizing acc with
  | nil => exact (Nat.zero_add acc).symm
  | cons h t ih =>
    change (bif p h then List.countP.go p t (acc+1) else List.countP.go p t acc) =
      (bif p h then List.countP.go p t (0+1) else List.countP.go p t 0)+acc
    cases hp : p h with
    | false => exact ih acc
    | true =>
      change List.countP.go p t (acc+1)=List.countP.go p t 1+acc
      rw [ih (acc+1),ih 1]
      exact (congrArg (fun d => List.countP.go p t 0 + d) (Nat.add_comm acc 1)).trans (Nat.add_assoc _ _ _).symm

theorem countPCons (p : Nat → Bool) (a : Nat) (l : List Nat) :
    List.countP p (a::l) = List.countP p l + if p a then 1 else 0 := by
  change (bif p a then List.countP.go p l (0+1) else List.countP.go p l 0) = List.countP.go p l 0 + if p a then 1 else 0
  cases hp : p a with
  | false => rfl
  | true => exact countPGoAdd p l 1

theorem countPFilter (p : Nat → Bool) (l : List Nat) : List.countP p l = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [countPCons,ih,filteredHead]
      cases hp : p a with
      | false => rfl
      | true => rfl

theorem countBelowTally (n : Nat) : countBelow n = tally primeTest n :=
  (countPFilter primeTest _).trans (tallyLength primeTest n [])

theorem primeTestTrue (n : Nat) (h : primeNat n) : primeTest n=true :=
  @decide_eq_true (primeNat n) (primeDecision n) h

theorem primeTestFalse (n : Nat) (h : ¬primeNat n) : ¬primeTest n=true :=
  fun e => h (@of_decide_eq_true (primeNat n) (primeDecision n) e)

abbrev nPrimeCount (k z : Nat) :=
  nEx fun a => nEx fun b => nPair (nCell a b 0 0)
    (nPair (∀ i x, nle i.succ k → nCell a b i x →
      nPair (nPrime i → nCell a b i.succ x.succ)
        ((nPrime i → False) → nCell a b i.succ x))
      (nCell a b k z))
abbrev PrimeCountTotal := ∀ n, nEx (nPrimeCount n)

theorem readPrimeCount {k z : Nat} (trace : nPrimeCount k z) : z = tally primeTest k := by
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
  have atIndex (i : Nat) (hi : i ≤ k) : nCell a b i (tally primeTest i) := by
    induction i with
    | zero => exact first
    | succ i ih =>
      have step := advance i _ ((nltIff i k).mpr hi) (ih (Nat.le_of_lt hi))
      rw [tally]
      intro reject
      apply step
      intro yes no
      let : Decidable (primeNat i) := primeDecision i
      by_cases h : primeNat i
      · rw [if_pos (primeTestTrue i h)] at reject
        exact yes ((nPrimeIff _).mpr h) reject
      · rw [if_neg (primeTestFalse i h)] at reject
        exact no (fun c => h ((nPrimeIff _).mp c)) reject
  exact bad (singleCell last (atIndex k (Nat.le_refl k)))

theorem nPrimeBelowIff (total : PrimeCountTotal) (n z : Nat) :
    nPrimeCount n z ↔ z=countBelow n :=
  ⟨fun h => (readPrimeCount h).trans (countBelowTally n).symm, fun e no => total n fun x h =>
    have eq : x=z := (readPrimeCount h).trans ((countBelowTally n).symm.trans e.symm)
    (eq ▸ h : nPrimeCount n z) no⟩

theorem nPrimeLEIff (total : PrimeCountTotal) (n z : Nat) :
    nPrimeCount n.succ z ↔ z=countLE n := nPrimeBelowIff total n.succ z

end Peanlib.Compare


namespace Peanlib.Checked.factorial_total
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
* 23 5
s 49
+ 50 3
s 23
* 52 32
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 39 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 48 67
imp 29 68
all 69
all 70
s 32
+ 72 3
s 39
* 74 5
s 75
= 73 76
imp 77 9
all 78
imp 79 9
* 3 76
+ 81 32
= 13 82
imp 83 9
all 84
imp 85 9
imp 86 9
imp 80 87
imp 88 9
imp 89 9
imp 71 90
imp 91 9
imp 92 9
imp 22 93
imp 94 9
imp 95 9
all 96
imp 97 9
imp 98 9
all 99
imp 100 9
imp 101 9
all 102
imp 103 9
all 104"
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
* 168 5
s 252
+ 253 1
s 168
* 255 112
s 256
= 254 257
imp 258 89
all 259
imp 260 89
* 1 257
+ 262 252
= 127 263
imp 264 89
all 265
imp 266 89
imp 267 89
imp 261 268
imp 269 89
imp 251 270
imp 236 271
all 272
all 273
imp 232 89
imp 274 275
imp 276 89
imp 277 89
imp 232 278
imp 279 89
imp 280 89
all 281
imp 282 89
imp 283 89
all 284
imp 285 89
+ 51 1
= 287 6
imp 288 89
all 289
imp 290 89
all 291
= 287 17
imp 293 89
all 294
imp 295 89
= 287 5
imp 297 89
all 298
imp 299 89
= 287 69
imp 301 89
all 302
imp 303 89
imp 300 304
imp 296 305
all 306
all 307
* 112 1
= 309 17
imp 310 89
all 311
imp 312 89
= 309 69
imp 314 89
all 315
imp 316 89
imp 313 317
all 318
all 319
all 320
imp 173 108
all 322
all 323
= 25 69
imp 325 89
all 326
imp 327 89
imp 300 328
all 329
all 330
= 8 112
imp 332 89
all 333
imp 334 89
= 59 17
imp 336 89
all 337
imp 338 89
imp 335 339
imp 300 340
all 341
imp 121 89
imp 342 343
imp 344 89
imp 345 89
imp 300 346
imp 347 89
imp 348 89
all 349
imp 350 89
all 351
all 352
s 112
= 7 354
imp 355 89
all 356
imp 357 89
* 354 1
+ 359 5
= 360 17
imp 361 89
all 362
imp 363 89
imp 364 89
imp 358 365
imp 366 89
imp 367 89
all 368
imp 369 89
all 370
all 371
* 238 1
+ 373 5
= 374 127
imp 375 89
all 376
imp 377 89
imp 378 89
imp 242 379
imp 380 89
imp 381 251
all 382
all 383
all 384
all 385
imp 251 89
all 387
imp 388 89
all 389
all 390
all 391
imp 300 197
all 393
* 5 5
* 5 395
s 396
= 58 397
imp 398 89
all 399
imp 400 89
imp 300 401
all 402
* 112 17
* 404 59
* 148 70
= 405 406
all 407
all 408
all 409
all 410
= 287 127
imp 412 89
all 413
imp 414 89
= 8 127
imp 416 89
all 417
imp 418 89
v n5
= 59 420
imp 421 89
all 422
imp 423 89
imp 419 424
imp 300 425
all 426
= 25 112
imp 428 89
all 429
imp 430 89
= 7 17
imp 432 89
all 433
imp 434 89
* 168 420
s 436
* 437 5
* 354 420
s 439
* 440 1
s 441
= 438 442
imp 443 89
all 444
imp 445 89
imp 446 89
all 447
imp 448 89
imp 435 449
imp 431 450
imp 427 451
imp 415 452
all 453
all 454
all 455
all 456
s 70
* 5 458
+ 459 1
* 17 460
s 461
s 69
* 463 458
= 462 464
all 465
all 466
all 467
= 59 112
imp 469 89
all 470
imp 471 89
imp 204 472
imp 300 473
all 474
= 7 112
imp 476 89
all 477
imp 478 89
* 6 127
s 480
* 481 1
* 354 127
s 483
* 484 17
s 485
= 482 486
imp 487 89
all 488
imp 489 89
imp 479 490
all 491
imp 492 89
all 493
imp 494 89
imp 475 495
imp 296 496
all 497
all 498
s 359
+ 404 5
* 500 501
+ 17 502
* 1 501
+ 504 17
* 505 354
+ 506 5
= 503 507
all 508
all 509
all 510
all 511
= 169 484
imp 513 89
all 514
imp 515 89
* 1 484
+ 517 17
= 420 518
imp 519 89
all 520
imp 521 89
imp 522 89
imp 516 523
imp 524 89
* 484 1
= 526 5
imp 527 89
all 528
imp 529 89
+ 420 5
= 531 518
imp 532 89
all 533
imp 534 89
imp 535 89
imp 516 536
imp 537 89
imp 530 538
imp 525 539
all 540
all 541
all 542
all 543
all 544
= 287 112
imp 546 89
all 547
imp 548 89
= 59 127
imp 550 89
all 551
imp 552 89
imp 335 553
imp 300 554
all 555
= 5 518
imp 557 89
all 558
imp 559 89
imp 560 89
imp 516 561
imp 562 89
= 169 420
imp 564 89
all 565
imp 566 89
v n6
* 168 568
s 569
= 7 570
imp 571 89
all 572
imp 573 89
v n7
* 1 570
+ 576 5
= 575 577
imp 578 89
all 579
imp 580 89
imp 581 89
imp 574 582
imp 583 89
= 112 577
imp 585 89
all 586
imp 587 89
imp 588 89
imp 574 589
imp 590 89
imp 584 591
imp 567 592
all 593
all 594
imp 595 89
imp 563 596
imp 597 89
imp 598 89
all 599
imp 600 89
imp 335 601
imp 556 602
imp 549 603
all 604
all 605
all 606
all 607
imp 251 419
all 609
all 610
all 611
all 612
imp 200 435
all 614
all 615
s 127
+ 617 1
s 420
= 618 619
imp 620 89
all 621
imp 622 89
* 617 5
+ 624 112
= 625 420
* 617 1
+ 627 17
= 628 420
imp 629 204
imp 626 630
imp 623 631
all 632
all 633
all 634
all 635
all 636
all 637
= 169 354
imp 639 89
all 640
imp 641 89
+ 359 17
= 643 127
imp 644 89
all 645
imp 646 89
imp 647 89
imp 642 648
imp 649 89
= 360 127
imp 651 89
all 652
imp 653 89
imp 654 89
imp 358 655
imp 656 89
imp 657 104
imp 650 658
all 659
all 660
all 661
all 662
imp 251 381
all 664
all 665
all 666
all 667
= 7 484
imp 669 89
all 670
imp 671 89
+ 517 5
= 420 673
imp 674 89
all 675
imp 676 89
imp 677 89
imp 672 678
imp 679 89
imp 680 104
imp 525 681
all 682
all 683
all 684
all 685
all 686
= 128 5
imp 688 89
all 689
imp 690 89
* 168 127
s 692
= 7 693
imp 694 89
all 695
imp 696 89
* 1 693
+ 698 5
= 112 699
imp 700 89
all 701
imp 702 89
imp 703 89
imp 697 704
imp 705 89
imp 584 706
imp 567 707
all 708
all 709
imp 710 89
all 711
imp 712 89
imp 691 713
imp 342 714
imp 300 715
all 716
all 717
all 718
all 719
+ 354 1
s 624
= 721 722
imp 723 89
all 724
imp 725 89
* 1 722
+ 727 112
= 17 728
imp 729 89
all 730
imp 731 89
imp 732 89
imp 726 733
imp 734 89
= 169 568
imp 736 89
all 737
imp 738 89
* 168 575
s 740
= 7 741
imp 742 89
all 743
imp 744 89
v n8
* 1 741
+ 747 5
= 746 748
imp 749 89
all 750
imp 751 89
imp 752 89
imp 745 753
imp 754 89
imp 755 251
imp 739 756
all 757
all 758
imp 759 89
imp 735 760
imp 761 89
imp 762 89
all 763
imp 764 89
imp 765 89
all 766
imp 767 89
all 768
all 769
all 770
all 771
* 168 746
s 773
= 7 774
imp 775 89
all 776
imp 777 89
v n9
* 1 774
+ 780 5
= 779 781
imp 782 89
all 783
imp 784 89
imp 785 89
imp 778 786
imp 787 89
imp 788 584
imp 567 789
all 790
all 791
= 169 112
imp 793 89
all 794
imp 795 89
= 420 699
imp 797 89
all 798
imp 799 89
imp 800 89
imp 697 801
imp 802 89
imp 803 584
imp 796 804
imp 792 805
all 806
all 807
all 808
all 809
all 810
all 811
all 812
imp 739 271
all 814
all 815
imp 735 89
imp 816 817
imp 818 89
imp 819 89
imp 232 820
imp 821 89
imp 822 89
all 823
imp 824 89
imp 825 89
all 826
imp 827 89
s 568
= 169 829
imp 830 89
all 831
imp 832 89
imp 833 271
all 834
all 835
* 617 112
s 837
+ 838 1
s 617
* 840 5
s 841
= 839 842
imp 843 89
all 844
imp 845 89
* 1 842
+ 847 837
= 17 848
imp 849 89
all 850
imp 851 89
imp 852 89
imp 846 853
imp 854 89
imp 855 89
imp 836 856
imp 857 89
imp 858 89
imp 232 859
imp 860 89
imp 861 89
all 862
imp 863 89
imp 864 89
all 865
imp 866 89
imp 828 867
all 868
all 869
imp 828 89
all 871
imp 872 89
= 721 842
imp 874 89
all 875
imp 876 89
+ 847 112
= 17 878
imp 879 89
all 880
imp 881 89
imp 882 89
imp 877 883
imp 884 89
imp 885 89
imp 836 886
imp 887 89
imp 888 89
imp 232 889
imp 890 89
imp 891 89
all 892
imp 893 89
imp 894 89
all 895
imp 896 89
imp 897 89
all 898
imp 899 89
imp 873 900
all 901
= 721 219
imp 903 89
all 904
imp 905 89
+ 224 112
= 17 907
imp 908 89
all 909
imp 910 89
imp 911 89
imp 906 912
imp 913 89
imp 914 89
imp 274 915
imp 916 89
imp 917 89
imp 232 918
imp 919 89
imp 920 89
all 921
imp 922 89
imp 923 89
all 924
imp 925 89
imp 926 89
all 927
imp 928 89
ind 873
hyp
spec 927 51 931
mp 286 932 931
intro 933
mp 929 930 934
s 575
= 169 936
imp 937 89
all 938
imp 939 89
imp 940 271
all 941
all 942
s 619
* 944 5
s 945
= 721 946
imp 947 89
all 948
imp 949 89
* 1 946
+ 951 112
= 17 952
imp 953 89
all 954
imp 955 89
imp 956 89
imp 950 957
imp 958 89
imp 959 89
imp 943 960
imp 961 89
imp 962 89
imp 232 963
imp 964 89
imp 965 89
all 966
imp 967 89
imp 968 89
all 969
imp 970 89
imp 971 89
all 972
imp 973 89
spec 972 58 931
= 169 575
imp 976 89
all 977
imp 978 89
imp 979 271
all 980
all 981
* 619 5
s 983
= 721 984
imp 985 89
all 986
imp 987 89
* 1 984
+ 989 112
= 17 990
imp 991 89
all 992
imp 993 89
imp 994 89
imp 988 995
imp 996 89
imp 997 89
imp 982 998
imp 999 89
imp 1000 89
imp 232 1001
imp 1002 89
imp 1003 89
all 1004
imp 1005 89
imp 1006 89
all 1007
imp 1008 89
* 619 112
s 1010
+ 1011 1
= 1012 946
imp 1013 89
all 1014
imp 1015 89
+ 951 1010
= 17 1017
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
imp 1016 1022
imp 1023 89
imp 1024 89
imp 943 1025
imp 1026 89
imp 1027 89
imp 232 1028
imp 1029 89
imp 1030 89
all 1031
imp 1032 89
imp 1033 89
all 1034
imp 1035 89
imp 1009 1036
spec 869 5 931
spec 1037 1 1038
mp 828 1039 931
mp 867 975 1040
intro 1041
mp 974 931 1042
intro 1043
gen 1044
mp 872 931 1045
intro 1046
dne 1047
intro 1048
gen 1049
mp 902 935 1050
intro 1051
* 619 127
s 1053
+ 1054 1
= 1055 946
imp 1056 89
all 1057
imp 1058 89
+ 951 1053
= 17 1060
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
imp 1059 1065
imp 1066 89
imp 1067 89
imp 943 1068
imp 1069 89
imp 1070 89
imp 232 1071
imp 1072 89
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
all 1077
imp 1078 89
s 746
= 169 1080
imp 1081 89
all 1082
imp 1083 89
imp 1084 271
all 1085
all 1086
* 829 420
s 1088
+ 1089 1
s 829
* 1091 5
s 1092
= 1090 1093
imp 1094 89
all 1095
imp 1096 89
* 1 1093
+ 1098 1088
= 17 1099
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
imp 1097 1104
imp 1105 89
imp 1106 89
imp 1087 1107
imp 1108 89
imp 1109 89
imp 232 1110
imp 1111 89
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
all 1116
imp 1117 89
= 7 437
imp 1119 89
all 1120
imp 1121 89
* 1 437
+ 1123 5
= 568 1124
imp 1125 89
all 1126
imp 1127 89
imp 1128 89
imp 1122 1129
imp 1130 89
imp 1131 251
imp 1084 1132
all 1133
all 1134
imp 1135 89
imp 1106 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
all 1142
s 936
* 1144 5
s 1145
= 721 1146
imp 1147 89
all 1148
imp 1149 89
* 1 1146
+ 1151 112
= 17 1152
imp 1153 89
all 1154
imp 1155 89
imp 1156 89
imp 1150 1157
imp 1158 89
s 779
= 169 1160
imp 1161 89
all 1162
imp 1163 89
imp 584 251
imp 1164 1165
all 1166
all 1167
imp 1168 89
imp 1159 1169
imp 1170 89
imp 1171 89
all 1172
imp 1173 89
imp 1174 89
all 1175
imp 1176 89
* 354 17
= 779 748
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 745 1183
imp 1184 89
imp 1185 251
imp 739 1186
all 1187
all 1188
imp 1189 89
imp 735 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
all 1196
imp 1197 89
all 1198
all 1199
spec 771 5 931
spec 1200 1 1201
spec 769 354 1202
spec 1177 1178 1203
imp 1164 271
all 1205
all 1206
* 936 568
s 1208
+ 1209 1
= 1210 1146
imp 1211 89
all 1212
imp 1213 89
+ 1151 1208
= 17 1215
imp 1216 89
all 1217
imp 1218 89
imp 1219 89
imp 1214 1220
imp 1221 89
imp 1222 89
imp 1207 1223
imp 1224 89
imp 1225 89
imp 232 1226
imp 1227 89
imp 1228 89
all 1229
imp 1230 89
imp 1231 89
all 1232
imp 1233 89
v n10
s 1235
= 169 1236
imp 1237 89
all 1238
imp 1239 89
imp 1240 271
all 1241
all 1242
* 1080 575
s 1244
+ 1245 1
s 1080
* 1247 5
s 1248
= 1246 1249
imp 1250 89
all 1251
imp 1252 89
* 1 1249
+ 1254 1244
= 17 1255
imp 1256 89
all 1257
imp 1258 89
imp 1259 89
imp 1253 1260
imp 1261 89
imp 1262 89
imp 1243 1263
imp 1264 89
imp 1265 89
imp 232 1266
imp 1267 89
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
all 1272
imp 1273 89
= 112 225
imp 1275 89
all 1276
imp 1277 89
imp 1278 89
imp 223 1279
imp 1280 89
= 420 244
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
imp 242 1286
imp 1287 89
= 420 263
imp 1289 89
all 1290
imp 1291 89
imp 1292 89
imp 261 1293
imp 1294 89
imp 1288 1295
imp 1164 1296
all 1297
all 1298
= 112 1215
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
imp 1214 1304
imp 1305 89
imp 1306 89
imp 1299 1307
imp 1308 89
imp 1309 89
imp 1281 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
spec 1272 5 931
spec 1313 1 931
* 51 112
s 1318
= 217 1319
imp 1320 89
all 1321
imp 1322 89
* 1 1319
+ 1324 51
= 127 1325
imp 1326 89
all 1327
imp 1328 89
imp 1329 89
imp 1323 1330
imp 1331 89
= 287 829
imp 1333 89
all 1334
imp 1335 89
= 287 936
imp 1337 89
all 1338
imp 1339 89
* 51 127
s 1341
= 7 1342
imp 1343 89
all 1344
imp 1345 89
* 1 1342
+ 1347 5
= 420 1348
imp 1349 89
all 1350
imp 1351 89
imp 1352 89
imp 1346 1353
imp 1354 89
* 51 17
s 1356
= 7 1357
imp 1358 89
all 1359
imp 1360 89
* 1 1357
+ 1362 5
= 112 1363
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
imp 1361 1368
imp 1369 89
imp 1355 1370
imp 1340 1371
spec 1134 0 931
spec 1372 51 1373
spec 291 420 931
mp 1336 1374 1375
mp 1332 1376 931
mp 232 931 1377
= 5 575
imp 1379 89
= 169 746
imp 1381 89
all 1382
imp 1383 89
* 255 420
s 1385
= 254 1386
imp 1387 89
all 1388
imp 1389 89
* 1 1386
+ 1391 252
= 568 1392
imp 1393 89
all 1394
imp 1395 89
imp 1396 89
imp 1390 1397
imp 1398 89
+ 255 1
= 1400 1080
imp 1401 89
all 1402
imp 1403 89
s 354
+ 1405 1
= 1406 1160
imp 1407 89
all 1408
imp 1409 89
* 1405 568
s 1411
= 7 1412
imp 1413 89
all 1414
imp 1415 89
* 1 1412
+ 1417 5
= 575 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1416 1423
imp 1424 89
* 1405 127
s 1426
= 7 1427
imp 1428 89
all 1429
imp 1430 89
* 1 1427
+ 1432 5
= 420 1433
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
imp 1431 1438
imp 1439 89
imp 1425 1440
imp 1410 1441
imp 755 1131
imp 1240 1443
all 1444
spec 1445 6 931
spec 1442 58 1446
= 721 5
imp 1448 89
all 1449
imp 1450 89
= 1406 6
imp 1452 89
all 1453
imp 1454 89
imp 1451 1455
spec 175 6 931
spec 1456 575 1457
mp 1384 1458 931
mp 1404 1447 1459
= 721 779
imp 1461 89
all 1462
imp 1463 89
* 354 568
s 1465
= 7 1466
imp 1467 89
all 1468
imp 1469 89
* 1 1466
+ 1471 5
= 575 1472
imp 1473 89
all 1474
imp 1475 89
imp 1476 89
imp 1470 1477
imp 1478 89
* 354 5
s 1480
+ 1481 1
= 1482 1412
imp 1483 89
all 1484
imp 1485 89
+ 1417 1480
= 575 1487
imp 1488 89
all 1489
imp 1490 89
imp 1491 89
imp 1486 1492
imp 1493 89
imp 1479 1494
imp 1464 1495
= 169 1235
imp 1497 89
all 1498
imp 1499 89
* 255 575
s 1501
= 254 1502
imp 1503 89
all 1504
imp 1505 89
* 1 1502
+ 1507 252
= 746 1508
imp 1509 89
all 1510
imp 1511 89
imp 1512 89
imp 1506 1513
imp 1514 89
imp 755 1515
imp 1500 1516
all 1517
spec 1518 5 931
spec 1496 1 1519
mp 1384 1520 931
all 1445
v n11
s 1523
= 169 1524
imp 1525 89
all 1526
imp 1527 89
imp 1528 789
all 1529
all 1530
= 721 1160
imp 1532 89
all 1533
imp 1534 89
imp 680 1479
imp 1535 1536
imp 1531 1537
v n12
s 1539
= 169 1540
imp 1541 89
all 1542
imp 1543 89
* 168 779
s 1545
= 7 1546
imp 1547 89
all 1548
imp 1549 89
* 1 1546
+ 1551 5
= 1235 1552
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
imp 1550 1557
imp 1558 89
imp 1559 755
imp 1544 1560
all 1561
all 1562
imp 1131 755
imp 1240 1564
imp 1563 1565
all 1566
* 168 1235
s 1568
= 7 1569
imp 1570 89
all 1571
imp 1572 89
* 1 1569
+ 1574 5
= 1523 1575
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
imp 1573 1580
imp 1581 89
imp 1582 788
imp 567 1583
all 1584
all 1585
imp 584 788
imp 796 1587
imp 1586 1588
all 1589
all 1590
* 168 1523
s 1592
= 7 1593
imp 1594 89
all 1595
imp 1596 89
* 1 1593
+ 1598 5
= 1539 1599
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
imp 1597 1604
imp 1605 89
= 1235 577
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
imp 574 1611
imp 1612 89
imp 1606 1613
imp 567 1614
all 1615
all 1616
= 746 699
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
imp 697 1622
imp 1623 89
imp 1624 1559
imp 796 1625
imp 1617 1626
all 1627
all 1628
all 1629
* 168 1539
s 1631
= 7 1632
imp 1633 89
all 1634
imp 1635 89
v n13
* 1 1632
+ 1638 5
= 1637 1639
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
imp 1636 1644
imp 1645 89
imp 1646 584
imp 567 1647
all 1648
all 1649
imp 803 1582
imp 796 1651
imp 1650 1652
all 1653
all 1654
all 1655
all 1656
v n14
= 1658 781
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
imp 778 1663
imp 1664 89
imp 1665 584
imp 567 1666
all 1667
all 1668
= 1539 577
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
imp 574 1674
imp 1675 89
imp 803 1676
imp 796 1677
imp 1669 1678
all 1679
all 1680
all 1681
all 1682
all 1683
spec 812 420 931
spec 1684 127 1685
spec 1657 112 1686
spec 1630 17 1687
spec 1591 936 1688
spec 1567 5 1689
spec 1538 1 1690
mp 1522 1691 931
mp 1084 1692 931
mp 251 1693 931
mp 1131 1521 1694
mp 1399 1460 1695
intro 1696
= 25 746
imp 1698 89
all 1699
imp 1700 89
= 17 1
imp 1702 89
imp 1703 1451
imp 121 1704
spec 210 5 931
spec 1705 575 1706
= 721 6
imp 1708 89
all 1709
imp 1710 89
imp 1711 121
spec 323 5 931
spec 1712 575 1713
mp 1084 1714 931
mp 1701 1707 1715
mp 1380 1716 931
mp 1384 1697 1717
mp 270 931 1718
intro 1719
* 6 17
s 1721
+ 1722 1
s 6
* 1724 127
s 1725
= 1723 1726
imp 1727 89
all 1728
imp 1729 89
* 1 1726
+ 1731 1721
= 420 1732
imp 1733 89
all 1734
imp 1735 89
imp 1736 89
imp 1730 1737
imp 1738 89
= 1 17
refl 5
law 1741
subst 1740 5 575 931 1742
* 1160 5
s 1744
+ 1745 1
s 1160
* 1747 127
s 1748
= 1746 1749
imp 1750 89
all 1751
imp 1752 89
* 1 1749
+ 1754 1744
= 420 1755
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
imp 1753 1760
imp 1761 89
* 1080 112
s 1763
= 7 1764
imp 1765 89
all 1766
imp 1767 89
* 1 1764
+ 1769 5
= 127 1770
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
imp 1768 1775
imp 1776 89
+ 936 1
= 1778 1764
imp 1779 89
all 1780
imp 1781 89
+ 1769 575
= 127 1783
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
imp 1782 1788
imp 1789 89
+ 1080 1
* 1160 127
s 1792
= 1791 1793
imp 1794 89
all 1795
imp 1796 89
* 1 1793
+ 1798 746
= 420 1799
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
imp 1797 1804
imp 1805 89
= 7 1793
imp 1807 89
all 1808
imp 1809 89
+ 1798 5
= 420 1811
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
imp 1810 1816
imp 1817 89
= 575 1
imp 1818 1819
imp 1806 1820
* 1236 420
s 1822
= 169 1823
imp 1824 89
all 1825
imp 1826 89
* 1 1823
+ 1828 17
= 568 1829
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
imp 1827 1834
imp 1835 89
= 7 1823
imp 1837 89
all 1838
imp 1839 89
+ 1828 5
= 568 1841
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
imp 1840 1846
imp 1847 89
imp 1848 104
imp 1836 1849
all 1850
= 169 1466
imp 1852 89
all 1853
imp 1854 89
+ 1471 17
= 575 1856
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
imp 1855 1861
imp 1862 89
imp 1479 104
imp 1863 1864
all 1865
all 1866
= 746 518
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
imp 516 1872
imp 1873 89
= 746 673
imp 1875 89
all 1876
imp 1877 89
imp 1878 89
imp 672 1879
imp 1880 89
imp 1881 104
imp 1874 1882
all 1883
all 1884
all 1885
spec 686 112 931
spec 1886 17 1887
spec 1867 575 1888
spec 1851 568 1889
spec 1821 1 1890
* 1080 420
s 1892
= 1778 1893
imp 1894 89
all 1895
imp 1896 89
* 1 1893
+ 1898 575
= 568 1899
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
imp 1897 1904
imp 1905 89
= 1791 1080
imp 1907 89
all 1908
imp 1909 89
+ 1160 1
= 1911 1160
imp 1912 89
all 1913
imp 1914 89
* 1160 568
s 1916
= 7 1917
imp 1918 89
all 1919
imp 1920 89
* 1 1917
+ 1922 5
= 575 1923
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
imp 1921 1928
imp 1929 89
imp 1930 1818
imp 1915 1931
spec 1445 575 931
spec 1932 568 1933
spec 92 936 931
mp 1910 1934 1935
mp 1906 1936 931
mp 1790 1891 1937
= 169 481
imp 1939 89
all 1940
imp 1941 89
* 1 481
+ 1943 17
= 420 1944
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
imp 1942 1949
imp 1950 89
subst 1951 5 575 931 931
mp 1777 1938 1952
subst 1762 568 1 1953 931
subst 1739 575 5 1743 1954
mp 270 931 1955
intro 1956
mp 1380 1720 1957
intro 1958
dne 1959
intro 1960
intro 1961
gen 1962
gen 1963
mp 1087 931 1964
mp 1106 1965 931
intro 1966
mp 1109 1378 1967
intro 1968
mp 1112 1317 1969
intro 1970
mp 1315 1316 1971
intro 1972
intro 1973
mp 1135 931 931
intro 1975
intro 1976
mp 1137 931 1977
intro 1978
dne 1979
mp 1135 1974 1980
intro 1981
mp 1106 931 931
intro 1983
intro 1984
mp 1137 931 1985
intro 1986
dne 1987
mp 1106 1982 1988
intro 1989
mp 1138 1990 931
mp 1274 931 1991
intro 1992
gen 1993
mp 1140 931 1994
intro 1995
dne 1996
mp 1234 931 1997
intro 1998
gen 1999
mp 1143 1204 2000
intro 2001
dne 2002
intro 2003
mp 735 931 931
intro 2005
intro 2006
mp 818 931 2007
intro 2008
dne 2009
mp 735 2004 2010
intro 2011
mp 816 931 931
intro 2013
intro 2014
mp 818 931 2015
intro 2016
dne 2017
mp 816 2012 2018
intro 2019
mp 819 931 931
intro 2021
intro 2022
mp 821 931 2023
intro 2024
dne 2025
mp 819 2020 2026
intro 2027
mp 232 931 931
intro 2029
intro 2030
mp 821 931 2031
intro 2032
dne 2033
mp 232 2028 2034
intro 2035
mp 822 2036 931
mp 1118 931 2037
intro 2038
gen 2039
mp 824 931 2040
intro 2041
dne 2042
mp 1079 931 2043
intro 2044
gen 2045
mp 827 931 2046
intro 2047
dne 2048
intro 2049
gen 2050
gen 2051
mp 870 1052 2052
intro 2053
* 354 575
s 2055
= 7 2056
imp 2057 89
all 2058
imp 2059 89
* 1 2056
+ 2061 5
= 746 2062
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
imp 2060 2067
imp 2068 89
imp 2069 89
all 2070
imp 788 89
all 2072
imp 2073 89
= 1235 244
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
imp 242 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
all 2084
spec 391 568 931
spec 2085 420 2086
spec 2074 5 2087
= 169 2056
imp 2089 89
all 2090
imp 2091 89
+ 2061 17
= 746 2093
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
imp 2092 2098
imp 2099 89
* 617 746
s 2101
= 7 2102
imp 2103 89
all 2104
imp 2105 89
* 1 2102
+ 2107 5
= 779 2108
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
imp 2106 2113
imp 2114 89
= 169 440
imp 2116 89
all 2117
imp 2118 89
* 1 440
+ 2120 17
= 568 2121
imp 2122 89
all 2123
imp 2124 89
imp 2125 89
imp 2119 2126
imp 2127 89
= 7 440
imp 2129 89
all 2130
imp 2131 89
+ 2120 5
= 568 2133
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
imp 2132 2138
imp 2139 89
* 617 568
s 2141
= 169 2142
imp 2143 89
all 2144
imp 2145 89
* 1 2142
+ 2147 17
= 575 2148
imp 2149 89
all 2150
imp 2151 89
imp 2152 89
imp 2146 2153
imp 2154 89
= 7 2142
imp 2156 89
all 2157
imp 2158 89
+ 2147 5
= 575 2160
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
imp 2159 2165
imp 2166 89
imp 2167 104
imp 2155 2168
* 619 575
s 2170
= 169 2171
imp 2172 89
all 2173
imp 2174 89
* 1 2171
+ 2176 17
= 746 2177
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
imp 2175 2182
imp 2183 89
= 7 2171
imp 2185 89
all 2186
imp 2187 89
+ 2176 5
= 746 2189
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
imp 2188 2194
imp 2195 89
imp 2196 104
imp 2184 2197
all 2198
* 354 746
s 2200
= 169 2201
imp 2202 89
all 2203
imp 2204 89
* 1 2201
+ 2206 17
= 779 2207
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
imp 2205 2212
imp 2213 89
= 7 2201
imp 2215 89
all 2216
imp 2217 89
+ 2206 5
= 779 2219
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
imp 2218 2224
imp 2225 89
imp 2226 104
imp 2214 2227
all 2228
all 2229
= 1235 518
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
imp 516 2235
imp 2236 89
= 1235 673
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
imp 672 2242
imp 2243 89
imp 2244 104
imp 2237 2245
all 2246
all 2247
all 2248
spec 686 420 931
spec 2249 127 2250
spec 2230 17 2251
spec 2199 1 2252
spec 2169 5 2253
= 721 127
imp 2255 89
all 2256
imp 2257 89
= 618 420
imp 2259 89
all 2260
imp 2261 89
imp 2115 2167
imp 2262 2263
imp 739 1560
all 2265
spec 2266 17 931
spec 2264 1 2267
mp 2258 2268 931
mp 2069 2269 931
mp 2140 2254 2270
mp 2128 2271 931
subst 2115 1 5 2272 931
mp 2100 931 2273
intro 2274
gen 2275
mp 2071 2088 2276
intro 2277
dne 2278
intro 2279
intro 2280
intro 2281
gen 2282
gen 2283
gen 2284
gen 2285
gen 2286
gen 2287
gen 2288
mp 813 2054 2289
intro 2290
imp 419 339
imp 300 2292
all 2293
+ 420 17
+ 2295 1
= 2296 5
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
imp 2294 2301
imp 2302 89
imp 2303 89
imp 300 2304
imp 2305 89
imp 2306 89
all 2307
+ 568 112
+ 2309 1
= 2310 5
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
imp 342 2315
imp 2316 89
imp 2317 89
imp 300 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
spec 352 113 931
spec 2323 5 2324
= 618 984
imp 2326 89
all 2327
imp 2328 89
+ 989 127
= 17 2330
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
imp 2329 2335
imp 2336 89
imp 788 251
imp 979 2338
all 2339
all 2340
imp 2341 89
imp 2337 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
imp 755 706
imp 739 2351
all 2352
all 2353
imp 2354 89
all 2355
+ 420 1
= 2357 5
imp 2358 89
all 2359
imp 2360 89
= 8 420
imp 2362 89
all 2363
imp 2364 89
imp 2365 339
imp 300 2366
all 2367
+ 568 1
= 2369 5
imp 2370 89
all 2371
imp 2372 89
imp 788 706
imp 979 2374
all 2375
all 2376
imp 2377 89
all 2378
imp 2379 89
imp 2373 2380
imp 2368 2381
imp 300 2382
+ 575 1
= 2384 5
imp 2385 89
all 2386
imp 2387 89
imp 1559 706
imp 567 2389
all 2390
all 2391
imp 2392 89
all 2393
imp 2394 89
imp 2388 2395
imp 342 2396
imp 300 2397
all 2398
+ 746 1
= 2400 5
imp 2401 89
all 2402
imp 2403 89
= 1523 577
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
imp 574 2409
imp 2410 89
imp 2411 706
imp 567 2412
all 2413
all 2414
imp 2415 89
all 2416
imp 2417 89
imp 2404 2418
imp 342 2419
imp 300 2420
all 2421
all 2422
spec 719 127 931
spec 2423 112 2424
spec 2399 17 2425
spec 2383 1 2426
mp 300 2427 931
mp 2294 2428 931
= 2357 2295
imp 2430 89
all 2431
imp 2432 89
= 2369 2309
imp 2434 89
all 2435
imp 2436 89
imp 2314 2373
imp 2437 2438
= 2384 17
imp 2440 89
all 2441
imp 2442 89
imp 108 2388
imp 2443 2444
all 2445
+ 127 5
spec 125 127 931
spec 2446 2447 2448
spec 2439 1 2449
= 2447 2447
spec 2431 5 931
refl 2447
law 2453
mp 2451 2452 2454
intro 2455
mp 2433 2450 2456
mp 2300 2457 931
mp 2361 2429 2458
+ 619 1
* 829 5
s 2461
= 2460 2462
imp 2463 89
all 2464
imp 2465 89
* 1 2462
+ 2467 420
= 17 2468
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
imp 2466 2473
imp 2474 89
imp 1559 251
imp 1384 2476
all 2477
all 2478
imp 2479 89
imp 2475 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
= 618 1011
imp 2489 89
all 2490
imp 2491 89
* 1 1011
+ 2493 127
= 5 2494
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
imp 2492 2499
imp 2500 89
= 127 1124
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
imp 1122 2506
imp 2507 89
= 112 1124
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
imp 1122 2513
imp 2514 89
imp 2508 2515
imp 979 2516
all 2517
all 2518
imp 2519 89
imp 2501 2520
imp 2521 89
imp 2522 89
all 2523
imp 2365 472
imp 300 2525
all 2526
= 8 568
imp 2528 89
all 2529
imp 2530 89
imp 2531 553
imp 300 2532
all 2533
* 829 127
s 2535
= 169 2536
imp 2537 89
all 2538
imp 2539 89
* 1 2536
+ 2541 17
= 5 2542
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
imp 2540 2547
imp 2548 89
= 420 577
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
imp 574 2554
imp 2555 89
imp 2556 591
imp 1384 2557
all 2558
all 2559
imp 2560 89
imp 2549 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
imp 335 2566
imp 2534 2567
imp 549 2568
imp 335 424
imp 300 2570
all 2571
= 5 2121
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
imp 2119 2577
imp 2578 89
= 568 748
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
imp 745 2584
imp 2585 89
= 112 748
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
imp 745 2591
imp 2592 89
imp 2586 2593
imp 567 2594
all 2595
all 2596
imp 2597 89
imp 2579 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
imp 419 2603
imp 2572 2604
imp 415 2605
all 2606
spec 607 1 931
spec 606 5 2608
spec 2607 112 2609
spec 2569 17 2610
mp 296 2611 931
mp 2527 2612 931
= 2310 17
imp 2614 89
all 2615
imp 2616 89
= 113 2309
imp 2618 89
all 2619
imp 2620 89
+ 575 127
= 128 2622
imp 2623 89
all 2624
imp 2625 89
+ 2622 1
= 2627 5
imp 2628 89
all 2629
imp 2630 89
imp 2631 691
imp 2626 2632
= 2357 17
imp 2634 89
all 2635
imp 2636 89
imp 108 2361
imp 2637 2638
all 2639
spec 125 17 931
spec 2640 2295 2641
spec 2633 5 2642
+ 17 420
= 2644 2295
spec 2619 420 931
+ 1 112
= 113 2647
spec 15 17 931
spec 2648 420 2649
mp 2645 2646 2650
intro 2651
mp 2621 2643 2652
mp 2617 2653 931
mp 117 2613 2654
+ 829 1
* 936 5
s 2657
= 2656 2658
imp 2659 89
all 2660
imp 2661 89
* 1 2658
+ 2663 568
= 17 2664
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
imp 2662 2669
imp 2670 89
= 169 779
imp 2672 89
all 2673
imp 2674 89
imp 1582 251
imp 2675 2676
all 2677
all 2678
imp 2679 89
imp 2671 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
spec 2686 1 931
imp 788 2515
imp 979 2690
all 2691
all 2692
imp 2693 89
imp 2501 2694
imp 2695 89
spec 2483 17 931
mp 2501 931 931
= 721 746
imp 2699 89
all 2700
imp 2701 89
= 420 1472
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
imp 1470 2707
imp 2708 89
= 127 1472
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
imp 1470 2714
imp 2715 89
imp 2709 2716
imp 2702 2717
= 420 748
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
imp 745 2723
imp 2724 89
imp 2586 2725
imp 2675 2726
all 2727
spec 2728 5 931
spec 2718 1 2729
mp 979 2730 931
* 354 779
s 2732
= 7 2733
imp 2734 89
all 2735
imp 2736 89
* 1 2733
+ 2738 5
= 1235 2739
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
imp 2737 2744
imp 2745 89
imp 2746 2709
imp 2702 2747
imp 1582 2586
imp 2675 2749
all 2750
spec 2751 5 931
spec 2748 1 2752
mp 979 2753 931
mp 788 2754 931
mp 2508 2731 2755
intro 2756
intro 2757
gen 2758
gen 2759
mp 2693 2698 2760
intro 2761
mp 2696 2697 2762
intro 2763
mp 2485 2689 2764
intro 2765
intro 2766
mp 2519 931 931
intro 2768
intro 2769
mp 2521 931 2770
intro 2771
dne 2772
mp 2519 2767 2773
intro 2774
intro 2698
intro 2776
mp 2521 931 2777
intro 2778
dne 2779
mp 2501 2775 2780
intro 2781
mp 2522 2782 931
mp 2688 931 2783
intro 2784
gen 2785
mp 2524 2655 2786
intro 2787
dne 2788
mp 2488 931 2789
intro 2790
gen 2791
mp 2356 2459 2792
intro 2793
dne 2794
intro 2795
mp 2300 931 931
intro 2797
intro 2798
mp 2302 931 2799
intro 2800
dne 2801
mp 2300 2796 2802
intro 2803
mp 2294 931 931
intro 2805
intro 2806
mp 2302 931 2807
intro 2808
dne 2809
mp 2294 2804 2810
intro 2811
mp 2303 931 931
intro 2813
intro 2814
mp 2305 931 2815
intro 2816
dne 2817
mp 2303 2812 2818
intro 2819
mp 300 931 931
intro 2821
intro 2822
mp 2305 931 2823
intro 2824
dne 2825
mp 300 2820 2826
intro 2827
mp 2306 2828 931
mp 2350 931 2829
intro 2830
gen 2831
mp 2308 2325 2832
intro 2833
dne 2834
gen 2835
gen 2836
gen 2837
gen 2838
mp 772 2291 2839
intro 2840
= 169 127
imp 2842 89
all 2843
imp 2844 89
imp 755 2515
imp 2845 2846
all 2847
all 2848
imp 2849 89
all 2850
imp 2851 89
imp 335 2852
all 2853
= 25 17
imp 2855 89
all 2856
imp 2857 89
spec 2853 5 931
spec 92 5 931
mp 2858 2859 2860
intro 2861
= 169 617
imp 2863 89
all 2864
imp 2865 89
imp 2866 2846
all 2867
all 2868
imp 2869 89
all 2870
imp 2871 89
imp 479 2872
imp 2853 2873
all 2874
= 2 17
imp 2876 89
all 2877
imp 2878 89
imp 236 707
all 2880
all 2881
imp 2882 89
all 2883
imp 2884 89
imp 2879 2885
ind 2853
= 0 244
imp 2888 89
all 2889
imp 2890 89
imp 2891 89
imp 242 2892
imp 2893 89
imp 1131 2894
imp 236 2895
all 2896
all 2897
spec 2883 0 931
= 169 17
imp 2900 89
all 2901
imp 2902 89
spec 181 5 931
= 721 0
imp 2905 89
all 2906
imp 2907 89
imp 97 1451
imp 2908 2909
= 618 17
imp 2911 89
all 2912
imp 2913 89
= 618 5
imp 2915 89
all 2916
imp 2917 89
imp 108 2918
imp 2914 2919
all 2920
spec 125 6 931
spec 2921 0 2922
spec 2910 5 2923
mp 236 2924 931
spec 97 5 931
mp 2879 2925 2926
mp 2903 2904 2927
intro 2928
dne 2929
intro 2930
intro 2931
gen 2932
gen 2933
mp 2898 2899 2934
intro 2935
intro 2936
mp 2886 2887 2937
mp 335 931 931
= 169 619
imp 2940 89
all 2941
imp 2942 89
imp 788 591
imp 2943 2944
all 2945
all 2946
imp 2947 89
all 2948
imp 2949 89
imp 1479 89
all 2951
imp 755 89
all 2953
imp 2954 89
= 779 244
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
imp 242 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
all 2965
spec 391 420 931
spec 2966 127 2967
spec 2955 5 2968
imp 1559 2593
imp 833 2970
all 2971
all 2972
imp 2973 89
all 2974
imp 2975 89
* 617 420
s 2977
= 169 2978
imp 2979 89
all 2980
imp 2981 89
* 1 2978
+ 2983 17
= 5 2984
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
imp 2982 2989
imp 2990 89
imp 2725 2593
imp 739 2992
all 2993
all 2994
imp 2995 89
imp 2991 2996
imp 2997 89
imp 2998 89
all 2999
= 287 420
imp 3001 89
all 3002
imp 3003 89
= 59 568
imp 3005 89
all 3006
imp 3007 89
imp 2365 3008
imp 300 3009
all 3010
* 619 568
s 3012
= 169 3013
imp 3014 89
all 3015
imp 3016 89
* 1 3013
+ 3018 17
= 5 3019
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
imp 3017 3024
imp 3025 89
= 568 781
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
imp 778 3031
imp 3032 89
= 112 781
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
imp 778 3038
imp 3039 89
imp 3033 3040
imp 979 3041
all 3042
all 3043
imp 3044 89
imp 3026 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 2365 3050
imp 3011 3051
imp 3004 3052
= 287 568
imp 3054 89
all 3055
imp 3056 89
= 59 575
imp 3058 89
all 3059
imp 3060 89
imp 335 3061
imp 300 3062
all 3063
= 5 2093
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
imp 2092 3069
imp 3070 89
= 575 1552
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
imp 1550 3076
imp 3077 89
= 112 1552
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
imp 1550 3083
imp 3084 89
imp 3078 3085
imp 567 3086
all 3087
all 3088
imp 3089 89
imp 3071 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
imp 2531 3095
imp 3064 3096
imp 3057 3097
all 3098
= 746 577
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
imp 574 3104
imp 3105 89
imp 3106 591
imp 567 3107
all 3108
all 3109
imp 3110 89
imp 563 3111
imp 3112 89
imp 3113 89
all 3114
imp 3115 89
imp 335 3116
imp 556 3117
imp 549 3118
all 3119
all 3120
spec 607 5 931
spec 3121 112 3122
spec 3099 17 3123
spec 3053 1 3124
mp 415 3125 931
= 8 575
imp 3127 89
all 3128
imp 3129 89
imp 3130 3008
imp 300 3131
spec 3132 1 931
mp 300 3133 931
= 128 568
imp 3135 89
all 3136
imp 3137 89
= 25 420
imp 3139 89
all 3140
imp 3141 89
imp 2361 108
imp 3142 3143
spec 125 1 931
spec 124 112 3145
spec 3144 420 3146
mp 419 3147 931
mp 3138 3148 931
mp 2531 3134 3149
intro 3150
intro 3151
gen 3152
mp 427 3126 3153
= 2384 127
imp 3155 89
all 3156
imp 3157 89
imp 2404 108
imp 1701 3159
spec 124 568 3145
spec 3160 112 3161
* 617 575
s 3163
= 7 3164
imp 3165 89
all 3166
imp 3167 89
* 1 3164
+ 3169 5
= 746 3170
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
imp 3168 3175
imp 3176 89
= 8 746
imp 3178 89
all 3179
imp 3180 89
imp 3177 3181
= 8 779
imp 3183 89
all 3184
imp 3185 89
imp 788 3186
all 3187
= 8 1235
imp 3189 89
all 3190
imp 3191 89
imp 2081 3192
all 3193
all 3194
spec 612 568 931
spec 3195 420 3196
spec 3188 17 3197
spec 3182 1 3198
mp 1479 3199 931
mp 3130 3162 3200
mp 3158 3201 931
mp 419 3154 3202
imp 1582 3040
imp 940 3204
all 3205
all 3206
imp 3207 89
all 3208
imp 3209 89
spec 3208 1 931
= 5 420
imp 3212 89
= 721 575
imp 3214 89
all 3215
imp 3216 89
= 568 2219
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
imp 2218 3222
imp 3223 89
= 127 2219
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
imp 2218 3229
imp 3230 89
imp 3224 3231
imp 3217 3232
= 420 1552
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
imp 1550 3238
imp 3239 89
imp 3078 3240
imp 1384 3241
all 3242
spec 3243 5 931
spec 3233 1 3244
mp 739 3245 931
* 354 1235
s 3247
= 7 3248
imp 3249 89
all 3250
imp 3251 89
* 1 3248
+ 3253 5
= 1523 3254
imp 3255 89
all 3256
imp 3257 89
imp 3258 89
imp 3252 3259
imp 3260 89
imp 3261 3224
imp 3217 3262
imp 1606 3078
imp 1384 3264
all 3265
spec 3266 5 931
spec 3263 1 3267
mp 739 3268 931
mp 1559 3269 931
mp 2725 3246 3270
intro 3271
= 25 568
imp 3273 89
all 3274
imp 3275 89
spec 1705 420 1706
spec 1712 420 1713
mp 833 3278 931
mp 3276 3277 3279
mp 3213 3280 931
mp 739 3272 3281
mp 2593 931 3282
intro 3283
* 6 746
s 3285
= 169 3286
imp 3287 89
all 3288
imp 3289 89
* 1 3286
+ 3291 17
= 127 3292
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
imp 3290 3297
imp 3298 89
subst 1740 5 420 931 1742
* 829 779
s 3301
= 7 3302
imp 3303 89
all 3304
imp 3305 89
* 1 3302
+ 3307 5
= 1235 3308
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
imp 3306 3313
imp 3314 89
* 936 746
s 3316
= 7 3317
imp 3318 89
all 3319
imp 3320 89
* 1 3317
+ 3322 5
= 127 3323
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
imp 3321 3328
imp 3329 89
= 618 3302
imp 3331 89
all 3332
imp 3333 89
+ 3307 127
= 1235 3335
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
imp 3334 3340
imp 3341 89
* 936 1235
s 3343
= 2460 3344
imp 3345 89
all 3346
imp 3347 89
* 1 3344
+ 3349 420
= 1523 3350
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
imp 3348 3355
imp 3356 89
= 7 3344
imp 3358 89
all 3359
imp 3360 89
+ 3349 5
= 1523 3362
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
imp 3361 3367
imp 3368 89
= 127 1
imp 3369 3370
imp 3357 3371
* 1080 1523
s 3373
= 169 3374
imp 3375 89
all 3376
imp 3377 89
* 1 3374
+ 3379 17
= 1539 3380
imp 3381 89
all 3382
imp 3383 89
imp 3384 89
imp 3378 3385
imp 3386 89
= 7 3374
imp 3388 89
all 3389
imp 3390 89
+ 3379 5
= 1539 3392
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
imp 3391 3397
imp 3398 89
imp 3399 104
imp 3387 3400
all 3401
* 354 1539
s 3403
= 169 3404
imp 3405 89
all 3406
imp 3407 89
* 1 3404
+ 3409 17
= 1637 3410
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
imp 3408 3415
imp 3416 89
= 7 3404
imp 3418 89
all 3419
imp 3420 89
+ 3409 5
= 1637 3422
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
imp 3421 3427
imp 3428 89
imp 3429 104
imp 3417 3430
all 3431
all 3432
= 1658 518
imp 3434 89
all 3435
imp 3436 89
imp 3437 89
imp 516 3438
imp 3439 89
= 1658 673
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
imp 672 3445
imp 3446 89
imp 3447 104
imp 3440 3448
all 3449
all 3450
all 3451
spec 686 779 931
spec 3452 746 3453
spec 3433 420 3454
spec 3402 112 3455
spec 3372 1 3456
mp 3342 3457 931
mp 3315 3458 931
subst 3330 112 1 3459 931
intro 3460
* 6 1235
s 3462
= 169 3463
imp 3464 89
all 3465
imp 3466 89
* 1 3463
+ 3468 17
= 1523 3469
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
imp 3467 3474
imp 3475 89
= 1 568
refl 420
law 3478
subst 3477 420 5 3300 3479
subst 3476 5 420 3480 931
mp 3315 3461 3481
subst 3299 420 5 3300 3482
mp 2593 931 3483
intro 3484
mp 3213 3284 3485
intro 3486
dne 3487
intro 3488
intro 3489
gen 3490
gen 3491
mp 2973 3211 3492
intro 3493
intro 3494
mp 2995 931 931
intro 3496
intro 3497
mp 2997 931 3498
intro 3499
dne 3500
mp 2995 3495 3501
intro 3502
mp 2991 931 931
intro 3504
intro 3505
mp 2997 931 3506
intro 3507
dne 3508
mp 2991 3503 3509
intro 3510
mp 2998 3511 931
mp 3210 931 3512
intro 3513
gen 3514
mp 3000 3203 3515
intro 3516
dne 3517
mp 2976 931 3518
intro 3519
gen 3520
mp 2952 2969 3521
intro 3522
dne 3523
mp 2950 931 3524
intro 3525
gen 3526
mp 2851 2939 3527
intro 3528
dne 3529
intro 3530
= 25 168
imp 3532 89
all 3533
imp 3534 89
imp 186 108
imp 3535 3536
spec 124 193 3145
spec 3537 17 3538
spec 102 1 931
mp 102 3539 3540
mp 479 3541 931
mp 335 3531 3542
intro 3543
intro 3544
gen 3545
mp 2875 2938 3546
mp 2854 2862 3547
intro 3548
intro 3549
intro 3550
gen 3551
gen 3552
gen 3553
gen 3554
mp 720 2841 3555
intro 3556
+ 526 5
= 3558 420
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
imp 672 3563
imp 3564 89
+ 526 17
= 3566 420
imp 3567 89
all 3568
imp 3569 89
imp 3570 89
imp 516 3571
imp 3572 89
= 721 2978
imp 3574 89
all 3575
imp 3576 89
* 2978 1
+ 3578 112
= 3579 568
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
imp 3577 3584
imp 3585 89
= 7 2978
imp 3587 89
all 3588
imp 3589 89
+ 3578 5
= 3591 568
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
imp 3590 3596
imp 3597 89
imp 3598 1702
imp 3586 3599
* 3013 1
+ 3601 17
= 3602 575
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
imp 3017 3607
imp 3608 89
= 7 3013
imp 3610 89
all 3611
imp 3612 89
+ 3601 5
= 3614 575
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
imp 3613 3619
imp 3620 89
imp 3621 104
imp 3609 3622
all 3623
= 643 746
imp 3625 89
all 3626
imp 3627 89
imp 3628 89
imp 642 3629
imp 3630 89
= 360 746
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
imp 358 3636
imp 3637 89
imp 3638 104
imp 3631 3639
all 3640
all 3641
spec 662 127 931
spec 3642 237 3643
spec 3624 5 3644
spec 3600 1 3645
+ 2983 5
= 568 3647
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
imp 3590 3652
imp 3653 89
imp 3654 3598
* 570 1
+ 3656 5
= 3657 575
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
imp 574 3662
imp 3663 89
imp 584 3664
all 3665
= 746 244
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
imp 242 3671
imp 3672 89
= 374 746
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
imp 242 3678
imp 3679 89
imp 3673 3680
all 3681
all 3682
spec 667 127 931
spec 3683 112 3684
spec 3666 17 3685
spec 3655 5 3686
mp 525 3687 931
mp 3573 3646 3688
spec 3655 1 3686
mp 680 3690 931
mp 3565 3689 3691
intro 3692
intro 3693
gen 3694
gen 3695
gen 3696
gen 3697
gen 3698
mp 687 3557 3699
intro 3700
mp 242 931 931
intro 3702
intro 3703
mp 250 931 3704
intro 3705
dne 3706
mp 242 931 3707
mp 248 931 931
intro 3709
intro 3710
mp 250 931 3711
intro 3712
dne 3713
spec 3568 1 931
* 484 5
+ 3716 17
= 3717 1
= 1 420
refl 127
law 3720
subst 3719 127 244 931 3721
= 3717 42
= 526 517
spec 66 238 931
spec 3724 1 3725
refl 374
law 3727
subst 3723 373 243 3726 3728
subst 3718 244 127 3722 3729
mp 375 3715 3730
intro 3731
mp 3570 931 3732
intro 3733
gen 3734
mp 247 3714 3735
intro 3736
dne 3737
mp 378 3708 3738
intro 3739
intro 3740
gen 3741
gen 3742
gen 3743
gen 3744
mp 668 3701 3745
intro 3746
imp 629 89
all 3748
= 112 17
+ 624 17
= 625 3751
+ 1 127
= 3753 2647
= 127 112
imp 3754 3755
+ 1 420
= 3757 13
= 420 5
imp 3758 3759
all 3760
spec 46 112 931
spec 3761 17 3762
spec 3756 624 3763
* 619 17
+ 3765 127
= 3766 1
= 568 1
* 619 1
+ 3769 112
+ 3765 112
= 3770 3771
= 1 5
imp 335 1702
imp 121 3774
spec 214 5 931
spec 3775 1 3776
= 721 619
imp 3778 89
all 3779
imp 3780 89
= 618 829
imp 3782 89
all 3783
imp 3784 89
+ 983 112
= 3786 568
+ 3769 127
= 3788 568
imp 3789 204
imp 3787 3790
imp 3785 3791
= 2460 936
imp 3793 89
all 3794
imp 3795 89
+ 2461 127
= 3797 575
* 829 1
+ 3799 420
= 3800 575
imp 3801 204
imp 3798 3802
imp 3796 3803
all 3804
= 2656 1080
imp 3806 89
all 3807
imp 3808 89
+ 2657 420
= 3810 746
* 936 1
+ 3812 17
= 3813 746
imp 3814 204
imp 3811 3815
imp 3809 3816
all 3817
all 3818
= 618 1160
imp 3820 89
all 3821
imp 3822 89
* 1080 5
+ 3824 112
= 3825 779
* 1080 1
+ 3827 17
= 3828 779
imp 3829 204
imp 3826 3830
imp 3823 3831
all 3832
all 3833
all 3834
= 625 1235
= 628 1235
imp 3837 204
imp 3836 3838
imp 623 3839
all 3840
all 3841
all 3842
all 3843
spec 637 420 931
spec 3844 127 3845
spec 3835 17 3846
spec 3819 112 3847
spec 3805 1 3848
spec 3792 5 3849
mp 3781 3850 931
mp 629 3851 931
mp 626 3852 931
mp 108 3777 3853
= 2460 829
imp 3855 89
all 3856
imp 3857 89
= 3766 568
= 3770 568
imp 3860 335
imp 3859 3861
imp 3858 3862
= 2656 936
imp 3864 89
all 3865
imp 3866 89
+ 2461 420
= 3868 575
+ 3799 127
= 3870 575
imp 3871 204
imp 3869 3872
imp 3867 3873
all 3874
= 1778 1080
imp 3876 89
all 3877
imp 3878 89
+ 2657 568
= 3880 746
imp 3881 3815
imp 3879 3882
all 3883
all 3884
spec 3835 112 3846
spec 3885 17 3886
spec 3875 5 3887
spec 3863 1 3888
mp 623 3889 931
mp 626 3890 931
mp 629 3891 931
mp 204 3854 3892
subst 1740 5 1 3893 1742
refl 1
law 3895
subst 3773 1 5 3894 3896
refl 3751
law 3898
subst 3772 5 1 3897 3899
= 1 3786
refl 628
law 3902
subst 3901 628 420 931 3903
subst 3768 628 3751 3900 3904
subst 3767 420 3751 3905 931
mp 3752 3764 3906
mp 3750 931 3907
intro 3908
gen 3909
mp 3749 931 3910
intro 3911
dne 3912
mp 37 931 3913
intro 3914
gen 3915
mp 646 931 3916
intro 3917
dne 3918
intro 3919
mp 654 931 931
intro 3921
intro 3922
mp 656 931 3923
intro 3924
dne 3925
mp 654 3920 3926
intro 3927
mp 358 931 931
intro 3929
intro 3930
mp 656 931 3931
intro 3932
dne 3933
mp 358 3928 3934
intro 3935
mp 657 3936 931
intro 3937
mp 647 931 931
intro 3939
intro 3940
mp 649 931 3941
intro 3942
dne 3943
mp 647 3938 3944
intro 3945
mp 642 931 931
intro 3947
intro 3948
mp 649 931 3949
intro 3950
dne 3951
mp 642 3946 3952
intro 3953
mp 650 3954 931
intro 3955
intro 3956
gen 3957
gen 3958
gen 3959
gen 3960
mp 663 3747 3961
intro 3962
s 3766
+ 3964 1
= 3965 3766
imp 3966 89
all 3967
imp 3968 89
spec 181 625 931
+ 3786 1
= 3971 3766
imp 3972 89
all 3973
imp 3974 89
= 3965 3786
imp 3976 89
all 3977
imp 3978 89
* 829 112
+ 3980 420
s 3981
+ 3982 1
* 829 17
+ 3984 127
= 3983 3985
imp 3986 89
all 3987
imp 3988 89
+ 3985 1
= 3990 5
imp 3991 89
all 3992
imp 3993 89
= 3983 5
imp 3995 89
all 3996
imp 3997 89
imp 3994 3998
imp 3989 3999
* 936 127
+ 4001 568
s 4002
+ 4003 1
= 4004 17
imp 4005 89
all 4006
imp 4007 89
= 4004 5
imp 4009 89
all 4010
imp 4011 89
imp 108 4012
imp 4008 4013
all 4014
s 625
spec 125 4016 931
spec 4015 628 4017
spec 4000 625 4018
+ 3765 619
+ 4020 1
= 4021 3786
imp 4022 89
all 4023
imp 4024 89
= 3965 4020
imp 4026 89
all 4027
imp 4028 89
+ 3980 829
= 3983 4030
imp 4031 89
all 4032
imp 4033 89
+ 4030 1
= 4035 5
imp 4036 89
all 4037
imp 4038 89
imp 4039 3998
imp 4034 4040
+ 624 617
spec 4015 4042 4017
spec 4041 628 4043
+ 3765 617
+ 4045 1
= 4046 4020
imp 4047 89
all 4048
imp 4049 89
= 3965 4045
imp 4051 89
all 4052
imp 4053 89
+ 3980 619
= 3983 4055
imp 4056 89
all 4057
imp 4058 89
+ 4055 1
= 4060 5
imp 4061 89
all 4062
imp 4063 89
imp 4064 3998
imp 4059 4065
+ 624 354
spec 4015 4067 4017
spec 4066 4042 4068
= 4016 4067
= 3964 1
imp 4071 3998
spec 110 4016 931
spec 4072 4067 4073
= 1 4045
addS 624 112
law 4076
refl 4067
law 4078
subst 4075 4067 4016 4077 4079
mp 4070 4074 4080
mp 4054 4069 4081
+ 3765 1
= 4083 3765
imp 4084 89
all 4085
imp 4086 89
+ 3980 1
= 4088 3980
imp 4089 89
all 4090
imp 4091 89
= 2460 5
imp 4093 89
all 4094
imp 4095 89
+ 3980 5
= 4060 4097
imp 4098 89
all 4099
imp 4100 89
imp 4096 4101
imp 4092 4102
+ 4001 1
= 4104 4001
imp 4105 89
all 4106
imp 4107 89
+ 4001 17
+ 4109 1
+ 4001 5
= 4110 4111
imp 4112 89
all 4113
imp 4114 89
imp 108 4115
imp 4108 4116
all 4117
+ 1892 1
= 4119 112
imp 4120 89
all 4121
imp 4122 89
+ 1892 17
+ 4124 1
= 4125 135
imp 4126 89
all 4127
imp 4128 89
imp 108 4129
imp 4123 4130
all 4131
all 4132
spec 144 624 931
spec 4133 624 4134
spec 4118 354 4135
spec 4103 617 4136
spec 92 624 931
mp 4087 4137 4138
mp 623 4139 931
mp 4050 4082 4140
mp 4029 4044 4141
+ 983 1
= 4143 3786
imp 4144 89
all 4145
imp 4146 89
= 4021 983
imp 4148 89
all 4149
imp 4150 89
= 4035 3984
imp 4152 89
all 4153
imp 4154 89
+ 3984 1
= 4156 5
imp 4157 89
all 4158
imp 4159 89
imp 4160 4039
imp 4155 4161
+ 4001 936
+ 4163 1
= 4164 17
imp 4165 89
all 4166
imp 4167 89
= 4164 5
imp 4169 89
all 4170
imp 4171 89
imp 108 4172
imp 4168 4173
all 4174
spec 125 4042 931
spec 4175 627 4176
spec 4162 628 4177
* 619 168
+ 4179 1
= 4180 983
imp 4181 89
all 4182
imp 4183 89
= 4021 4179
imp 4185 89
all 4186
imp 4187 89
* 829 354
= 4035 4189
imp 4190 89
all 4191
imp 4192 89
+ 4189 1
= 4194 5
imp 4195 89
all 4196
imp 4197 89
imp 4198 4039
imp 4193 4199
* 617 6
spec 4175 4201 4176
spec 4200 627 4202
= 4042 4201
= 4020 1
imp 4205 4039
spec 110 4042 931
spec 4206 4201 4207
= 1 4179
mulS 617 5
law 4210
refl 4201
law 4212
subst 4209 4201 4042 4211 4213
mp 4204 4208 4214
mp 4188 4203 4215
= 2460 619
imp 4217 89
all 4218
imp 4219 89
= 2656 829
imp 4221 89
all 4222
imp 4223 89
= 4194 2461
imp 4225 89
all 4226
imp 4227 89
imp 1451 4228
imp 4224 4229
= 1778 936
imp 4231 89
all 4232
imp 4233 89
* 936 17
+ 4235 1
= 4236 2657
imp 4237 89
all 4238
imp 4239 89
imp 108 4240
imp 4234 4241
all 4242
= 1791 112
imp 4244 89
all 4245
imp 4246 89
* 1080 17
+ 4248 1
= 4249 148
imp 4250 89
all 4251
imp 4252 89
imp 108 4253
imp 4247 4254
all 4255
all 4256
spec 157 617 931
spec 4257 617 4258
spec 4243 6 4259
spec 4230 1 4260
spec 92 617 931
mp 4220 4261 4262
mp 186 4263 931
mp 4184 4216 4264
mp 4151 4178 4265
= 628 628
spec 4145 17 931
mp 4267 4268 3903
intro 4269
mp 4147 4266 4270
mp 4025 4142 4271
mp 3979 4019 4272
= 628 625
= 3786 1
imp 4275 3994
spec 110 628 931
spec 4276 625 4277
= 1 3766
refl 625
law 4280
subst 4279 625 420 931 4281
subst 4275 420 625 4282 931
mp 4274 4278 4283
mp 3975 4273 4284
mp 3969 3970 4285
intro 4286
imp 204 89
spec 615 1 931
spec 614 5 4289
mp 4288 4290 931
mp 186 4287 4291
intro 4292
dne 4293
intro 4294
intro 4295
intro 4296
gen 4297
gen 4298
gen 4299
gen 4300
gen 4301
gen 4302
mp 638 3963 4303
intro 4304
imp 3773 89
spec 210 1 931
spec 209 5 4307
imp 343 335
spec 206 5 931
spec 4309 1 4310
mp 200 4311 931
mp 204 4308 4312
imp 1702 121
spec 110 5 931
spec 4314 1 4315
subst 3773 1 5 931 3896
mp 104 4316 4317
mp 108 931 4318
intro 4319
mp 4306 4313 4320
intro 4321
gen 4322
gen 4323
mp 616 4305 4324
intro 4325
+ 5 243
= 4327 127
spec 3140 243 931
* 5 484
+ 17 4330
= 4331 1
= 25 42
spec 15 5 931
spec 4333 243 4334
subst 4332 244 127 3722 4335
mp 4328 4329 4336
intro 4337
mp 3142 931 4338
intro 4339
gen 4340
mp 247 3714 4341
intro 4342
dne 4343
intro 4344
gen 4345
gen 4346
gen 4347
gen 4348
mp 613 4326 4349
intro 4350
= 7 127
imp 4352 89
all 4353
imp 4354 89
* 6 420
s 4356
* 4357 1
* 2978 17
s 4359
= 4358 4360
imp 4361 89
all 4362
imp 4363 89
imp 4355 4364
all 4365
imp 4366 89
all 4367
imp 204 424
imp 300 4369
all 4370
* 6 568
s 4372
* 4373 1
* 1466 17
s 4375
= 4374 4376
imp 4377 89
all 4378
imp 4379 89
imp 479 4380
all 4381
imp 4382 89
all 4383
imp 4384 89
imp 4371 4385
imp 415 4386
spec 498 17 931
spec 4387 5 4388
mp 549 4389 931
mp 556 4390 931
+ 2983 112
= 5 4392
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
imp 3577 4397
imp 4398 89
imp 755 2593
imp 739 4400
all 4401
all 4402
imp 4403 89
imp 4399 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
s 3716
* 483 420
+ 4411 17
* 4410 4412
+ 420 4413
= 4414 518
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
imp 516 4419
imp 4420 89
* 3013 112
s 4422
* 3012 575
+ 4424 127
* 4423 4425
+ 575 4426
= 4427 577
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
imp 574 4432
imp 4433 89
imp 584 4434
imp 567 4435
all 4436
all 4437
imp 4438 89
imp 4421 4439
imp 4440 89
s 373
* 237 127
+ 4443 5
* 4442 4444
+ 127 4445
spec 4407 4446 931
= 25 483
imp 4448 89
all 4449
imp 4450 89
imp 121 1711
spec 175 5 931
spec 4452 237 4453
= 128 483
imp 4455 89
all 4456
imp 4457 89
= 25 127
imp 4459 89
all 4460
imp 4461 89
= 113 420
imp 4463 89
all 4464
imp 4465 89
imp 2361 121
imp 4466 4467
= 128 17
imp 4469 89
all 4470
imp 4471 89
imp 108 691
imp 4472 4473
all 4474
spec 125 5 931
spec 4475 112 4476
spec 4468 237 4477
mp 4462 4478 931
+ 1341 1
= 4480 483
imp 4481 89
all 4482
imp 4483 89
= 128 1341
imp 4485 89
all 4486
imp 4487 89
* 51 420
= 2357 4489
imp 4490 89
all 4491
imp 4492 89
+ 4489 1
= 4494 5
imp 4495 89
all 4496
imp 4497 89
imp 4498 2361
imp 4493 4499
= 2369 17
imp 4501 89
all 4502
imp 4503 89
imp 108 2373
imp 4504 4505
all 4506
spec 125 112 931
spec 4507 1318 4508
spec 4500 237 4509
= 112 1318
imp 3370 2361
spec 110 112 931
spec 4512 1318 4513
= 1 1341
spec 56 112 931
refl 1318
law 4517
subst 4515 1318 112 4516 4518
mp 4511 4514 4519
mp 4488 4510 4520
= 128 127
imp 4522 89
all 4523
imp 4524 89
= 287 354
imp 4526 89
all 4527
imp 4528 89
= 287 617
imp 4530 89
all 4531
imp 4532 89
= 4494 624
imp 4534 89
all 4535
imp 4536 89
imp 2361 4537
imp 4533 4538
= 287 619
imp 4540 89
all 4541
imp 4542 89
+ 1356 1
= 4544 983
imp 4545 89
all 4546
imp 4547 89
imp 108 4548
imp 4543 4549
all 4550
= 4544 148
imp 4552 89
all 4553
imp 4554 89
imp 108 4555
imp 549 4556
all 4557
all 4558
spec 157 51 931
spec 4559 168 4560
spec 4551 112 4561
spec 4539 112 4562
spec 291 17 931
mp 4529 4563 4564
spec 92 112 931
mp 4525 4565 4566
mp 4484 4521 4567
mp 4458 4479 4568
mp 4451 4454 4569
mp 516 931 4570
* 1 4444
+ 4572 127
* 4573 238
+ 4574 5
= 4446 4575
spec 4416 4573 931
s 526
* 4578 4412
+ 420 4579
* 1 4412
+ 4581 420
* 4582 484
+ 4583 17
= 4580 4584
s 3578
* 2977 568
+ 4587 5
* 4586 4588
+ 568 4589
* 1 4588
+ 4591 568
* 4592 2978
+ 4593 5
= 4590 4594
all 4595
s 3601
* 3012 17
+ 4598 5
* 4597 4599
+ 17 4600
* 1 4599
+ 4602 17
* 4603 3013
+ 4604 5
= 4601 4605
all 4606
all 4607
spec 511 237 931
spec 4608 127 4609
spec 4596 5 4610
spec 4585 1 4611
mp 4576 4577 4612
intro 4613
mp 4418 4571 4614
intro 4615
mp 4421 931 4616
= 3656 4426
imp 4618 89
all 4619
imp 4620 89
* 2056 1
= 4622 5
imp 4623 89
all 4624
imp 4625 89
+ 746 5
= 4627 2093
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
imp 2092 4632
imp 4633 89
imp 4626 4634
imp 2100 4635
+ 4587 112
* 4360 4637
= 169 2102
imp 4639 89
all 4640
imp 4641 89
+ 2107 17
= 779 4643
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
imp 4642 4648
imp 4649 89
* 2102 1
= 4651 5
imp 4652 89
all 4653
imp 4654 89
+ 779 5
= 4656 4643
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
imp 4642 4661
imp 4662 89
imp 4655 4663
imp 4650 4664
all 4665
= 169 2733
imp 4667 89
all 4668
imp 4669 89
+ 2738 17
= 1235 4671
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
imp 4670 4676
imp 4677 89
* 2733 1
= 4679 5
imp 4680 89
all 4681
imp 4682 89
+ 1235 5
= 4684 4671
imp 4685 89
all 4686
imp 4687 89
imp 4688 89
imp 4670 4689
imp 4690 89
imp 4683 4691
imp 4678 4692
all 4693
all 4694
= 1523 518
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
imp 516 4700
imp 4701 89
+ 1523 5
= 4703 518
imp 4704 89
all 4705
imp 4706 89
imp 4707 89
imp 516 4708
imp 4709 89
imp 530 4710
imp 4702 4711
all 4712
all 4713
all 4714
spec 544 568 931
spec 4715 420 4716
spec 4695 5 4717
spec 4666 1 4718
spec 4636 4638 4719
mp 584 4720 931
= 3656 4423
imp 4722 89
all 4723
imp 4724 89
* 829 575
s 4726
* 4727 127
s 4728
= 4622 4729
imp 4730 89
all 4731
imp 4732 89
* 4729 5
= 4622 4734
imp 4735 89
all 4736
imp 4737 89
imp 4733 4738
= 4651 17
imp 4740 89
all 4741
imp 4742 89
= 4651 69
imp 4744 89
all 4745
imp 4746 89
imp 4743 4747
all 4748
spec 320 4357 931
spec 4749 4360 4750
spec 4739 4637 4751
= 7 568
imp 4753 89
all 4754
imp 4755 89
* 6 575
s 4757
* 4758 1
= 4759 4729
imp 4760 89
all 4761
imp 4762 89
imp 4756 4763
spec 4764 5 931
mp 567 4765 931
mp 4725 4752 4766
mp 4621 4721 4767
intro 4768
intro 4769
gen 4770
gen 4771
mp 4438 4617 4772
intro 4773
mp 4441 4447 4774
intro 4775
mp 4409 931 4776
intro 4777
gen 4778
mp 4368 4391 4779
intro 4780
dne 4781
intro 4782
intro 4783
intro 4784
gen 4785
gen 4786
gen 4787
gen 4788
mp 608 4351 4789
intro 4790
mp 516 931 931
intro 4792
intro 4793
mp 524 931 4794
intro 4795
dne 4796
mp 516 931 4797
mp 522 931 931
intro 4799
intro 4800
mp 524 931 4801
intro 4802
dne 4803
+ 568 17
= 4805 4392
imp 4806 89
all 4807
imp 4808 89
= 3578 17
imp 4810 89
all 4811
+ 575 112
+ 3018 127
= 4813 4814
imp 4815 89
all 4816
imp 4817 89
* 8 2978
+ 4819 112
= 4805 4820
spec 4816 8 931
* 18 3013
+ 4823 127
= 2647 4824
* 5 2978
+ 4826 112
= 1 575
refl 568
law 4829
subst 4828 568 4827 931 4830
* 17 3013
+ 4832 127
+ 4833 1
= 4834 4824
= 1 112
* 3013 5
= 1 4837
refl 3578
law 4839
subst 4838 3578 17 931 4840
refl 17
law 4842
subst 4836 17 3578 4841 4843
+ 4833 4837
= 4845 1
* 127 420
* 1 4847
* 1 420
* 5 4847
* 5 420
+ 4851 112
+ 4850 4852
+ 5 4853
+ 4849 4854
+ 4848 4855
+ 1 4856
= 1 4824
= 4824 1
+ 4850 4851
+ 5 4860
+ 4849 4861
+ 4848 4862
+ 1 4863
+ 4864 112
* 420 568
* 5 4866
* 5 568
* 17 4866
* 17 568
+ 4869 4870
+ 17 4871
+ 4868 4872
+ 4867 4873
+ 5 4874
+ 4875 127
= 4876 1
+ 4863 112
+ 1 4878
+ 4874 127
+ 5 4880
= 4881 8
= 4880 1
+ 4862 112
+ 4848 4884
+ 4873 127
+ 4867 4886
+ 4867 1
= 4887 4888
= 4886 1
+ 4861 112
+ 4849 4891
+ 4872 127
+ 4868 4893
+ 4868 1
= 4894 4895
= 4893 1
+ 4860 112
+ 5 4898
+ 4871 127
+ 17 4900
= 4901 25
+ 4871 1
+ 4870 1
+ 4869 4904
= 4903 4905
* 568 575
* 112 4907
+ 4908 5
+ 4909 1
+ 4908 8
= 4910 4911
all 4912
spec 23 4850 931
spec 4913 4851 4914
spec 4906 112 4915
refl 4899
law 4917
subst 4902 4898 4853 4916 4918
+ 4872 1
+ 17 4903
= 4920 4921
+ 112 8
= 159 4923
all 4924
spec 23 5 931
spec 4925 4860 4926
spec 4922 112 4927
subst 4897 4899 4854 4919 4928
refl 4892
law 4930
subst 4896 4891 4854 4929 4931
+ 4873 1
+ 4868 4920
= 4933 4934
* 17 575
+ 4936 5
+ 4937 1
+ 4936 8
= 4938 4939
all 4940
spec 23 4849 931
spec 4941 4861 4942
spec 4935 112 4943
subst 4890 4892 4855 4932 4944
refl 4885
law 4946
subst 4889 4884 4855 4945 4947
+ 4874 1
+ 4867 4933
= 4949 4950
* 17 4907
+ 4952 5
+ 4953 1
+ 4952 8
= 4954 4955
all 4956
spec 23 4848 931
spec 4957 4862 4958
spec 4951 112 4959
subst 4883 4885 4856 4948 4960
refl 4879
law 4962
subst 4882 4878 4856 4961 4963
+ 4875 1
+ 5 4949
= 4965 4966
spec 23 1 931
spec 22 4863 4968
spec 4967 112 4969
subst 4877 4879 4857 4964 4970
= 4824 3753
= 4823 1
+ 4847 420
+ 51 4974
* 13 4975
+ 5 17
+ 4866 568
+ 51 4978
* 4977 4979
= 4980 1
+ 4848 4849
+ 1 4982
+ 4983 4861
+ 4867 4868
+ 5 4985
+ 4986 4872
= 4987 1
+ 4982 4861
+ 1 4989
+ 4985 4872
+ 5 4991
= 4992 8
+ 4985 1
+ 4867 4895
= 4994 4995
spec 4957 4849 4958
spec 4996 4861 4997
refl 4990
law 4999
subst 4993 4989 4863 4998 5000
+ 4986 1
+ 5 4994
= 5002 5003
spec 22 4982 4968
spec 5004 4861 5005
subst 4988 4990 4864 5001 5006
* 1 4975
* 5 4975
+ 5008 5009
* 5 4979
* 17 4979
+ 5011 5012
= 5013 1
+ 4983 5009
+ 4986 5012
= 5016 5002
= 5012 1
* 5 51
* 5 4974
+ 5019 5020
* 17 51
* 17 4978
+ 5022 5023
= 5024 1
+ 5 5020
+ 17 5023
= 5027 25
+ 4866 1
* 17 5029
+ 4869 70
= 5030 5031
* 112 8
+ 148 309
= 5033 5034
all 5035
spec 74 5 931
spec 5036 4847 5037
spec 5032 420 5038
refl 5026
law 5040
subst 5028 5020 4860 5039 5041
+ 1 5023
= 5024 5043
spec 53 5 931
refl 5021
law 5046
subst 5044 5019 5 5045 5047
subst 5025 5026 4861 5042 5048
* 17 287
+ 5022 70
= 5050 5051
spec 5036 51 5037
spec 5052 4974 5053
subst 5018 5021 4861 5049 5054
refl 5015
law 5056
subst 5017 5009 4861 5055 5057
+ 1 5012
= 5013 5059
= 5011 1
* 1 4974
+ 52 5062
* 5 4978
+ 5019 5064
= 5065 1
+ 1 5062
+ 5 5064
= 5068 8
* 5 5029
+ 4867 59
= 5070 5071
spec 74 1 931
spec 73 4847 5073
spec 5072 420 5074
refl 5067
law 5076
subst 5069 5062 4982 5075 5077
+ 1 5064
= 5065 5079
spec 53 1 931
refl 5063
law 5082
subst 5080 52 1 5081 5083
subst 5066 5067 4983 5078 5084
* 5 287
+ 5019 59
= 5086 5087
spec 73 51 5073
spec 5088 4974 5089
subst 5061 5063 4983 5085 5090
refl 5010
law 5092
subst 5060 5008 4983 5091 5093
subst 5014 5015 4984 5058 5094
* 4977 1
+ 59 70
= 5096 5097
spec 80 1 931
spec 79 5 5099
spec 5098 4975 5100
subst 4981 5010 4984 5095 5101
subst 4981 4984 4864 5007 5102
* 13 2978
* 4977 3013
= 5105 5096
= 3013 1
+ 4974 51
+ 4978 51
= 5109 1
+ 51 420
+ 4847 5111
+ 4866 287
+ 51 5029
= 5113 5114
+ 4907 8
+ 4907 1
+ 5 5117
= 5116 5118
all 5119
spec 34 4847 931
spec 5120 51 5121
spec 5115 420 5122
+ 420 51
+ 4847 5124
+ 568 51
+ 4866 5126
= 5127 5029
+ 1 568
= 2369 5129
spec 15 420 931
spec 5130 51 5131
refl 5125
law 5133
subst 5128 5124 5111 5132 5134
+ 4978 1
+ 4866 2369
= 5136 5137
+ 4907 5
+ 5139 1
= 5140 5116
all 5141
spec 23 4847 931
spec 5142 420 5143
spec 5138 51 5144
subst 5110 5125 5112 5135 5145
subst 5110 5112 4975 5123 5146
s 4974
= 1 5109
+ 4974 0
s 5150
+ 4978 0
s 5152
= 5153 193
add0 4974
law 5155
refl 5151
law 5157
subst 5154 5150 4974 5156 5158
addS 4974 0
law 5160
subst 5110 5151 5148 5159 5161
refl 5108
law 5163
subst 5149 5108 5148 5162 5164
= 3013 193
= 3012 1
+ 51 127
* 5168 420
* 5111 568
= 5170 1
+ 420 4847
spec 5130 4847 5131
+ 4489 4847
* 51 568
+ 5175 4866
+ 1 4866
= 5176 5177
spec 56 420 931
refl 5174
law 5180
subst 5178 4489 420 5179 5181
* 5111 1
* 420 1
+ 55 5184
= 5183 5185
+ 51 5
* 5187 1
+ 55 59
= 5188 5189
all 5190
spec 80 51 931
spec 5191 127 5192
spec 5186 420 5193
subst 5171 5174 5172 5182 5194
subst 5171 5172 4974 5173 5195
* 1 568
= 3012 5197
= 619 1
+ 127 51
= 2357 3757
spec 15 127 931
spec 5201 51 5202
= 1 5124
= 5124 1
+ 127 0
s 5206
+ 420 0
s 5208
= 5209 193
add0 127
law 5211
refl 5207
law 5213
subst 5210 5206 127 5212 5214
addS 127 0
law 5216
subst 5205 5207 617 5215 5217
refl 5200
law 5219
subst 5204 5200 617 5218 5220
subst 5199 5200 5168 5203 5221
refl 2977
law 5223
subst 5198 617 5168 5222 5224
subst 5167 5169 4974 5196 5225
refl 2978
law 5227
subst 5166 2977 4974 5226 5228
subst 5107 5148 5108 5165 5229
subst 5107 5108 4975 5147 5230
refl 5104
law 5232
subst 5106 2978 4975 5231 5233
= 4823 3018
spec 4333 1 4334
refl 4819
law 5237
subst 5235 8 13 5236 5238
subst 4973 5104 4976 5234 5239
subst 4973 4976 4864 5103 5240
refl 4820
law 5242
subst 4972 4819 4864 5241 5243
subst 4859 4865 4857 4971 5244
subst 4858 4820 4857 5245 5243
+ 4854 4983
+ 4870 127
+ 4869 5248
+ 17 5249
+ 5250 4986
= 5251 1
+ 4849 4853
+ 4848 5253
+ 1 5254
+ 5 5255
+ 4868 5249
+ 4867 5257
+ 5 5258
+ 17 5259
= 5260 1
+ 5 5254
+ 1 5262
+ 17 5258
+ 5 5264
= 5265 8
= 5264 1
+ 5 5253
+ 4848 5268
+ 17 5257
+ 4867 5270
= 5271 4888
+ 17 4895
+ 4868 25
= 5273 5274
+ 5 113
= 4923 5276
all 5277
spec 34 5 931
spec 5278 4849 5279
spec 5275 4853 5280
refl 5269
law 5282
subst 5272 5268 4855 5281 5283
+ 17 4888
+ 4867 25
= 5285 5286
spec 5278 4848 5279
spec 5287 5253 5288
subst 5267 5269 4856 5284 5289
refl 5263
law 5291
subst 5266 5262 4856 5290 5292
spec 5278 1 5279
spec 32 5254 5294
subst 5261 5263 4857 5293 5295
+ 4853 4983
+ 5 5297
+ 5249 4986
+ 17 5299
= 5300 25
= 5299 1
+ 4849 4852
+ 4848 5303
+ 1 5304
+ 4850 5305
+ 4868 5248
+ 4867 5307
+ 5 5308
+ 4869 5309
= 5310 1
+ 4850 5304
+ 1 5312
+ 4869 5308
+ 5 5314
= 5315 8
= 5314 1
+ 4850 5303
+ 4848 5318
+ 4869 5307
+ 4867 5320
= 5321 4888
+ 4869 4895
+ 4869 1
+ 4868 5324
= 5323 5325
+ 4908 1
+ 5 5327
= 4911 5328
all 5329
spec 34 4850 931
spec 5330 4849 5331
spec 5326 4852 5332
refl 5319
law 5334
subst 5322 5318 5253 5333 5335
+ 4869 4888
+ 4867 5324
= 5337 5338
spec 5330 4848 5331
spec 5339 5303 5340
subst 5317 5319 5254 5336 5341
refl 5313
law 5343
subst 5316 5312 5254 5342 5344
+ 4869 8
+ 5 5324
= 5346 5347
spec 5330 1 5331
spec 5348 5304 5349
subst 5311 5313 5255 5345 5350
+ 4852 4983
+ 4850 5352
+ 5248 4986
+ 4869 5354
= 5355 5324
= 5354 1
+ 4849 112
+ 4848 5358
+ 1 5359
+ 4851 5360
+ 4868 127
+ 4867 5362
+ 5 5363
+ 4870 5364
= 5365 1
+ 4851 5359
+ 1 5367
+ 4870 5363
+ 5 5369
= 5370 8
= 5369 1
+ 4851 5358
+ 4848 5373
+ 4870 5362
+ 4867 5375
= 5376 4888
+ 4870 4895
+ 4868 4904
= 5378 5379
* 112 575
+ 5381 8
+ 5381 1
+ 5 5383
= 5382 5384
all 5385
spec 34 4851 931
spec 5386 4849 5387
spec 5380 112 5388
refl 5374
law 5390
subst 5377 5373 5303 5389 5391
+ 4870 4888
+ 4867 4904
= 5393 5394
spec 5386 4848 5387
spec 5395 5358 5396
subst 5372 5374 5304 5392 5397
refl 5368
law 5399
subst 5371 5367 5304 5398 5400
+ 4870 8
+ 5 4904
= 5402 5403
spec 5386 1 5387
spec 5404 5359 5405
subst 5366 5368 5305 5401 5406
+ 112 4983
+ 4851 5408
+ 127 4986
+ 4870 5410
= 5411 4904
= 5410 1
+ 112 4982
+ 1 5414
+ 127 4985
+ 5 5416
= 5417 8
= 5416 1
+ 112 4849
+ 4848 5420
+ 127 4868
+ 4867 5422
= 5423 4888
= 128 3753
spec 15 112 931
spec 5425 4849 5426
refl 5421
law 5428
subst 5424 5420 5358 5427 5429
+ 127 4888
+ 4867 128
= 5431 5432
+ 420 8
+ 5 2357
= 5434 5435
all 5436
spec 34 112 931
spec 5437 4848 5438
spec 5433 4849 5439
subst 5419 5421 5359 5430 5440
refl 5415
law 5442
subst 5418 5414 5359 5441 5443
+ 127 8
+ 5 128
= 5445 5446
spec 5437 1 5438
spec 5447 4982 5448
subst 5413 5415 5360 5444 5449
refl 5409
law 5451
subst 5412 5408 5360 5450 5452
+ 5248 1
+ 4870 128
= 5454 5455
+ 5381 5
+ 5457 1
= 5458 5382
all 5459
spec 23 4851 931
spec 5460 112 5461
spec 5456 4983 5462
subst 5357 5409 5361 5453 5463
subst 5357 5361 5305 5407 5464
refl 5353
law 5466
subst 5356 5352 5305 5465 5467
+ 5249 1
+ 4869 5454
= 5469 5470
spec 4913 4852 4914
spec 5471 4983 5472
subst 5302 5353 5306 5468 5473
subst 5302 5306 5255 5351 5474
refl 5298
law 5476
subst 5301 5297 5255 5475 5477
+ 5250 1
+ 17 5469
= 5479 5480
spec 4925 4853 4926
spec 5481 4983 5482
subst 5252 5298 5256 5478 5483
subst 5252 5256 4857 5296 5484
+ 4854 3578
+ 5250 4837
= 5487 5479
= 4837 1
* 4975 1
* 4979 5
= 5491 1
* 4974 1
+ 55 5493
* 4978 5
+ 218 5495
= 5496 1
+ 1 5493
+ 5 5495
= 5499 8
= 5495 1
* 4847 1
+ 5502 5184
* 4866 5
* 568 5
+ 5504 5505
= 5506 1
+ 4848 5184
+ 4867 5505
= 5509 4888
* 568 1
= 5511 5197
spec 66 420 931
spec 5512 1 5513
refl 5508
law 5515
subst 5510 5184 4849 5514 5516
+ 1 5505
= 5506 5518
= 5504 1
* 127 4849
* 420 4868
= 5522 1
* 1 127
* 5524 420
* 4851 1
* 5 5184
= 5526 5527
spec 86 1 931
spec 85 127 5529
spec 5528 420 5530
* 127 1
* 5532 420
* 420 5
* 5534 568
= 5535 5197
= 5184 4849
spec 66 127 931
spec 5537 1 5538
refl 5533
law 5540
subst 5536 5532 5524 5539 5541
= 1 5535
* 5534 1
* 420 59
= 5544 5545
* 5505 1
* 568 59
= 5547 5548
all 5549
spec 86 127 931
spec 5550 1 5551
spec 5546 420 5552
subst 5543 5533 5521 5553 5541
subst 5523 5533 5525 5542 5554
subst 5523 5525 4848 5531 5555
* 127 5184
* 420 5505
= 5558 5184
refl 5557
law 5560
subst 5559 5184 4849 5514 5561
* 4866 1
* 420 5511
= 5563 5564
spec 5550 420 5551
spec 5565 1 5566
subst 5520 5557 5521 5562 5567
subst 5520 5521 4848 5556 5568
refl 5503
law 5570
subst 5519 5502 4848 5569 5571
subst 5507 5508 4982 5517 5572
* 4978 1
+ 5563 5511
= 5574 5575
* 5139 1
* 4907 1
+ 5578 59
= 5577 5579
all 5580
spec 80 4847 931
spec 5581 420 5582
spec 5576 1 5583
subst 5501 5503 4982 5573 5584
refl 5498
law 5586
subst 5500 5493 4982 5585 5587
+ 1 5495
= 5496 5589
spec 56 1 931
refl 5494
law 5592
subst 5590 55 1 5591 5593
subst 5497 5498 4983 5588 5594
* 4979 1
+ 55 5574
= 5596 5597
spec 5191 4974 5192
spec 5598 1 5599
subst 5492 5494 4983 5595 5600
= 4837 64
subst 5602 2978 4975 5231 4840
subst 5489 5490 4983 5601 5603
refl 5486
law 5605
subst 5488 3578 4983 5604 5606
+ 1 4837
= 4845 5608
= 4833 1
= 4833 3753
= 4832 1
= 4832 70
refl 4826
law 5614
subst 5613 2978 4975 5231 5615
subst 5612 5009 4861 5055 5616
refl 4827
law 5618
subst 5611 4826 4861 5617 5619
subst 5610 4891 4854 4929 5620
+ 4827 3578
refl 5622
law 5623
subst 5609 4827 4854 5621 5624
subst 4846 5486 5247 5607 5625
subst 4846 5247 4857 5485 5626
subst 4846 4857 4820 5246 5627
subst 4835 3578 17 4844 5628
subst 4825 4827 568 4831 5629
mp 4821 4822 5630
intro 5631
mp 4818 931 5632
intro 5633
gen 5634
mp 4812 931 5635
intro 5636
dne 5637
mp 4809 931 5638
intro 5639
gen 5640
mp 521 4804 5641
intro 5642
dne 5643
mp 535 4798 5644
intro 5645
intro 5646
intro 5647
gen 5648
gen 5649
gen 5650
gen 5651
gen 5652
mp 545 4791 5653
intro 5654
* 127 112
+ 5656 17
* 722 5657
+ 112 5658
= 5659 1
* 5 112
* 1 5661
* 17 112
* 1 5663
* 112 112
* 17 5665
* 1 5666
+ 17 5663
+ 5 5668
+ 5667 5669
+ 5664 5670
+ 5662 5671
+ 64 5672
* 5 5657
+ 5674 112
* 5675 617
+ 5676 17
= 1 5677
= 5677 1
+ 5667 5668
+ 5664 5680
+ 5662 5681
+ 64 5682
+ 5683 5
* 5 17
* 17 127
* 5 5686
* 112 127
* 5 5688
* 127 127
* 112 5690
* 5 5691
+ 112 5688
+ 5692 5693
+ 5689 5694
+ 5687 5695
+ 5685 5696
+ 5697 17
= 5698 1
+ 5682 5
+ 64 5700
+ 5696 17
+ 5685 5702
+ 5685 1
= 5703 5704
= 5702 1
+ 5681 5
+ 5662 5707
+ 5695 17
+ 5687 5709
+ 5687 1
= 5710 5711
= 5709 1
+ 5680 5
+ 5664 5714
+ 5694 17
+ 5689 5716
+ 5689 1
= 5717 5718
= 5716 1
+ 5668 5
+ 5667 5721
+ 5693 17
+ 5692 5723
+ 5692 1
= 5724 5725
= 5723 1
+ 5 5663
+ 17 5728
+ 112 25
+ 17 113
= 5730 5731
all 5447
spec 34 17 931
spec 5733 5 5734
spec 5732 5663 5735
+ 5663 5
+ 17 5737
+ 5688 17
+ 112 5739
= 5740 113
+ 5688 1
+ 1 5688
= 5742 5743
spec 15 5663 931
spec 5744 5 5745
refl 5738
law 5747
subst 5741 5737 5728 5746 5748
+ 5693 1
+ 112 5742
= 5750 5751
+ 2447 1
= 5753 5445
all 5754
spec 23 17 931
spec 5755 5663 5756
spec 5752 5 5757
subst 5727 5738 5729 5749 5758
subst 5727 5729 5669 5736 5759
refl 5722
law 5761
subst 5726 5721 5669 5760 5762
+ 5694 1
+ 5692 5750
= 5764 5765
* 420 420
* 127 5767
* 17 5768
+ 5769 5
+ 5770 1
+ 5769 8
= 5771 5772
all 5773
spec 23 5667 931
spec 5774 5668 5775
spec 5766 5 5776
subst 5720 5722 5670 5763 5777
refl 5715
law 5779
subst 5719 5714 5670 5778 5780
+ 5695 1
+ 5689 5764
= 5782 5783
* 17 4847
+ 5785 5
+ 5786 1
+ 5785 8
= 5787 5788
all 5789
spec 23 5664 931
spec 5790 5680 5791
spec 5784 5 5792
subst 5713 5715 5671 5781 5793
refl 5708
law 5795
subst 5712 5707 5671 5794 5796
+ 5696 1
+ 5687 5782
= 5798 5799
* 112 420
* 17 5801
+ 5802 5
+ 5803 1
+ 5802 8
= 5804 5805
all 5806
spec 23 5662 931
spec 5807 5681 5808
spec 5800 5 5809
subst 5706 5708 5672 5797 5810
refl 5701
law 5812
subst 5705 5700 5672 5811 5813
+ 5697 1
+ 5685 5798
= 5815 5816
+ 5737 1
+ 5663 8
= 5818 5819
all 5820
spec 23 64 931
spec 5821 5682 5822
spec 5817 5 5823
subst 5699 5701 5673 5814 5824
= 5677 42
= 5676 1
+ 5664 17
+ 64 5828
+ 51 112
* 5829 5830
+ 5689 112
+ 5685 5832
* 5833 5168
= 5834 1
+ 64 5662
+ 5836 5681
+ 5685 5687
+ 5838 1
+ 5685 5711
= 5839 5840
spec 5821 5662 5822
spec 5841 5681 5842
* 64 5830
* 5828 5830
+ 5844 5845
* 5685 5168
* 5832 5168
+ 5847 5848
= 5849 1
+ 5836 5845
+ 5838 5848
= 5852 5839
= 5848 1
+ 5664 5667
+ 5855 5668
+ 5689 5692
+ 5857 1
+ 5689 5725
= 5858 5859
spec 5790 5667 5791
spec 5860 5668 5861
* 5664 5830
* 17 5830
+ 5863 5864
* 5689 5168
* 112 5168
+ 5866 5867
= 5868 1
+ 5855 5864
+ 5857 5867
= 5871 5858
= 5867 1
+ 5022 5663
* 112 51
+ 5875 5688
= 5876 5743
spec 53 17 931
refl 5874
law 5879
subst 5877 5022 17 5878 5880
* 112 287
+ 5875 309
= 5882 5883
* 127 8
* 127 5
+ 5886 5532
= 5885 5887
all 5888
spec 74 17 931
spec 5889 51 5890
spec 5884 112 5891
subst 5873 5874 5668 5881 5892
refl 5870
law 5894
subst 5872 5864 5668 5893 5895
+ 1 5867
= 5868 5897
= 5866 1
* 5664 51
* 5664 112
+ 5900 5901
* 5689 51
* 5689 127
+ 5903 5904
= 5905 1
+ 5664 5901
+ 5689 5904
= 5908 5718
= 5904 1
* 5663 112
* 1 5911
* 5688 127
* 5 5913
= 5914 59
* 5688 1
* 112 5532
= 5916 5917
* 5886 1
* 127 59
= 5919 5920
all 5921
spec 86 17 931
spec 5922 112 5923
spec 5918 112 5924
refl 5912
law 5926
subst 5915 5911 5666 5925 5927
* 5689 1
* 5 5916
= 5929 5930
spec 85 5663 5529
spec 5931 112 5932
subst 5910 5912 5667 5928 5933
refl 5907
law 5935
subst 5909 5901 5667 5934 5936
+ 1 5904
= 5905 5938
spec 53 5664 931
refl 5902
law 5941
subst 5939 5900 5664 5940 5942
subst 5906 5907 5855 5937 5943
* 5689 287
+ 5903 5929
= 5945 5946
* 5785 8
* 5785 5
* 5785 1
+ 5949 5950
= 5948 5951
all 5952
spec 74 5664 931
spec 5953 51 5954
spec 5947 112 5955
subst 5899 5902 5855 5944 5956
refl 5865
law 5958
subst 5898 5863 5855 5957 5959
subst 5869 5870 5856 5896 5960
* 5832 1
+ 5929 309
= 5962 5963
* 5786 1
+ 5950 59
= 5965 5966
all 5967
spec 80 5664 931
spec 5968 17 5969
spec 5964 5830 5970
subst 5854 5865 5856 5961 5971
subst 5854 5856 5681 5862 5972
refl 5851
law 5974
subst 5853 5845 5681 5973 5975
+ 1 5848
= 5849 5977
= 5847 1
* 64 51
* 64 112
+ 5980 5981
* 5685 51
* 5685 127
+ 5983 5984
= 5985 1
+ 64 5981
+ 5685 5984
= 5988 5704
* 5685 1
* 5 70
= 5990 5991
spec 85 5 5529
spec 5992 112 5993
refl 5987
law 5995
subst 5989 5981 5662 5994 5996
+ 1 5984
= 5985 5998
spec 53 64 931
refl 5982
law 6001
subst 5999 5980 64 6000 6002
subst 5986 5987 5836 5997 6003
* 5685 287
+ 5983 5990
= 6005 6006
* 5663 8
* 5663 5
* 5663 1
+ 6009 6010
= 6008 6011
all 6012
spec 74 64 931
spec 6013 51 6014
spec 6007 112 6015
subst 5979 5982 5836 6004 6016
refl 5846
law 6018
subst 5978 5844 5836 6017 6019
subst 5850 5851 5837 5976 6020
* 5833 1
+ 5990 5962
= 6022 6023
* 5737 1
+ 6010 59
= 6025 6026
all 6027
spec 80 64 931
spec 6028 5828 6029
spec 6024 5830 6030
subst 5835 5846 5837 6021 6031
subst 5835 5837 5683 5843 6032
* 5829 354
* 5833 617
= 6035 6022
= 617 1
+ 112 51
spec 5425 51 5426
= 1 5200
= 5200 1
+ 112 0
s 6042
= 5207 193
add0 112
law 6045
refl 6043
law 6047
subst 6044 6042 112 6046 6048
addS 112 0
law 6050
subst 6041 6043 354 6049 6051
refl 6038
law 6053
subst 6040 6038 354 6052 6054
subst 6037 6038 5830 6039 6055
refl 6034
law 6057
subst 6036 354 5830 6056 6058
* 1 617
= 5676 6060
= 5675 1
+ 64 5664
+ 6063 17
+ 5685 5689
+ 6065 1
+ 5685 5718
= 6066 6067
spec 5821 5664 5822
spec 6068 17 6069
= 5675 2647
= 5674 1
* 1 5728
* 5 25
+ 5685 59
= 6074 6075
spec 73 5 5073
spec 6076 5663 6077
= 5674 59
= 5657 1
= 5657 42
= 5532 5524
spec 66 112 931
spec 6082 17 6083
refl 501
law 6085
subst 6081 404 5663 6084 6086
subst 6080 5737 5728 5746 6087
refl 504
law 6089
subst 6079 501 5728 6088 6090
subst 6072 6073 6063 6078 6091
refl 505
law 6093
subst 6071 504 6063 6092 6094
subst 6062 6064 5829 6070 6095
refl 506
law 6097
subst 6061 505 5829 6096 6098
subst 5827 6034 5831 6059 6099
subst 5827 5831 5683 6033 6100
refl 507
law 6102
subst 5826 506 5683 6101 6103
subst 5679 5684 5673 5825 6104
subst 5678 507 5673 6105 6103
+ 5667 5728
+ 5664 6107
+ 5662 6108
+ 64 6109
+ 17 6110
+ 17 5688
+ 5692 6112
+ 5689 6113
+ 5687 6114
+ 5685 6115
+ 112 6116
= 6117 1
+ 17 6109
+ 64 6119
+ 112 6115
+ 5685 6121
= 6122 5704
= 6121 1
+ 17 6108
+ 5662 6125
+ 112 6114
+ 5687 6127
= 6128 5711
= 6127 1
+ 17 6107
+ 5664 6131
+ 112 6113
+ 5689 6133
= 6134 5718
= 6133 1
+ 5667 5729
+ 112 6112
+ 5692 6138
= 6139 5725
refl 6137
law 6141
subst 6140 5729 5669 5736 6142
+ 112 5725
+ 5692 113
= 6144 6145
spec 5733 5667 5734
spec 6146 5728 6147
subst 6136 6137 5670 6143 6148
refl 6132
law 6150
subst 6135 6131 5670 6149 6151
+ 112 5718
+ 5689 113
= 6153 6154
spec 5733 5664 5734
spec 6155 6107 6156
subst 6130 6132 5671 6152 6157
refl 6126
law 6159
subst 6129 6125 5671 6158 6160
+ 112 5711
+ 5687 113
= 6162 6163
spec 5733 5662 5734
spec 6164 6108 6165
subst 6124 6126 5672 6161 6166
refl 6120
law 6168
subst 6123 6119 5672 6167 6169
+ 112 5704
+ 5685 113
= 6171 6172
spec 5733 64 5734
spec 6173 6109 6174
subst 6118 6120 5673 6170 6175
= 5659 113
= 5658 1
* 1 112
+ 1 6179
+ 51 6180
* 6181 5728
* 5 127
+ 5 6183
+ 51 6184
* 6185 6112
= 6186 1
+ 5662 5855
+ 64 6188
+ 5728 6189
+ 5687 5857
+ 5685 6191
+ 6112 6192
= 6193 1
+ 5667 5663
+ 5664 6195
+ 5662 6196
+ 64 6197
+ 5 6198
+ 5692 5688
+ 5689 6200
+ 5687 6201
+ 5685 6202
+ 17 6203
= 6204 1
+ 5 6197
+ 64 6206
+ 17 6202
+ 5685 6208
= 6209 5704
= 6208 1
+ 5 6196
+ 5662 6212
+ 17 6201
+ 5687 6214
= 6215 5711
= 6214 1
+ 5 6195
+ 5664 6218
+ 17 6200
+ 5689 6220
= 6221 5718
+ 17 5725
+ 5692 25
= 6223 6224
spec 5278 5667 5279
spec 6225 5663 6226
refl 6219
law 6228
subst 6222 6218 6107 6227 6229
+ 17 5718
+ 5689 25
= 6231 6232
spec 5278 5664 5279
spec 6233 6195 6234
subst 6217 6219 6108 6230 6235
refl 6213
law 6237
subst 6216 6212 6108 6236 6238
+ 17 5711
+ 5687 25
= 6240 6241
spec 5278 5662 5279
spec 6242 6196 6243
subst 6211 6213 6109 6239 6244
refl 6207
law 6246
subst 6210 6206 6109 6245 6247
+ 17 5704
+ 5685 25
= 6249 6250
spec 5278 64 5279
spec 6251 6197 6252
subst 6205 6207 6110 6248 6253
+ 5663 6189
+ 5 6255
+ 5688 6192
+ 17 6257
= 6258 25
= 6257 1
+ 5663 6188
+ 64 6261
+ 5688 6191
+ 5685 6263
= 6264 5704
= 6263 1
+ 5663 5855
+ 5662 6267
+ 5688 5857
+ 5687 6269
= 6270 5711
= 6269 1
+ 5663 5667
+ 5664 6273
+ 5688 5692
+ 5689 6275
= 6276 5718
spec 5744 5667 5745
refl 6274
law 6279
subst 6277 6273 6195 6278 6280
+ 5688 5718
+ 5689 5742
= 6282 6283
+ 4847 8
+ 4847 1
+ 5 6286
= 6285 6287
all 6288
spec 34 5663 931
spec 6289 5664 6290
spec 6284 5667 6291
subst 6272 6274 6196 6281 6292
refl 6268
law 6294
subst 6271 6267 6196 6293 6295
+ 5688 5711
+ 5687 5742
= 6297 6298
spec 6289 5662 6290
spec 6299 5855 6300
subst 6266 6268 6197 6296 6301
refl 6262
law 6303
subst 6265 6261 6197 6302 6304
+ 5688 5704
+ 5685 5742
= 6306 6307
spec 6289 64 6290
spec 6308 6188 6309
subst 6260 6262 6198 6305 6310
refl 6256
law 6312
subst 6259 6255 6198 6311 6313
+ 6112 1
+ 17 5742
= 6315 6316
spec 4925 5663 4926
spec 6317 6189 6318
subst 6194 6256 6199 6314 6319
subst 6194 6199 6110 6254 6320
* 51 5728
* 6180 5728
+ 6322 6323
* 51 6112
* 6184 6112
+ 6325 6326
= 6327 1
+ 5728 6323
+ 6112 6326
= 6330 6315
= 6326 1
+ 5662 5667
+ 6063 6333
+ 5687 5692
+ 6065 6335
= 6336 1
+ 5664 6333
+ 64 6338
+ 5689 6335
+ 5685 6340
= 6341 5704
+ 5689 5711
+ 5687 5718
= 6343 6344
+ 5785 1
+ 5 6346
= 5788 6347
all 6348
spec 34 5664 931
spec 6349 5662 6350
spec 6345 5667 6351
refl 6339
law 6353
subst 6342 6338 6188 6352 6354
spec 6068 6333 6069
subst 6337 6339 6189 6355 6356
* 6179 5728
+ 6073 6358
* 5 6112
* 6183 6112
+ 6360 6361
= 6362 1
+ 6063 6358
+ 6065 6361
= 6365 6066
= 6361 1
* 6179 5
* 6179 5663
+ 6368 6369
* 6183 17
* 6183 5688
+ 6371 6372
= 6373 1
+ 5662 6369
+ 5687 6372
= 6376 5711
= 6372 1
* 112 5663
* 1 6379
* 127 5688
* 5 6381
= 6382 59
= 6381 1
* 404 112
* 5656 127
= 6386 5524
refl 6385
law 6388
subst 6387 404 5663 6084 6389
= 1 6386
* 5656 1
* 127 309
= 6392 6393
all 5546
spec 86 112 931
spec 6395 17 6396
spec 6394 112 6397
subst 6391 6385 6379 6398 6389
subst 6384 6385 5911 6390 6399
subst 6384 5911 5666 5925 6400
refl 6380
law 6402
subst 6383 6379 5666 6401 6403
* 6183 1
* 5 5532
= 6405 6406
spec 85 112 5529
spec 6407 5663 6408
subst 6378 6380 5667 6404 6409
refl 6375
law 6411
subst 6377 6369 5667 6410 6412
+ 1 6372
= 6373 6414
= 6371 1
* 1 148
* 5 146
= 6418 59
spec 6082 5 6083
refl 6417
law 6421
subst 6419 148 5661 6420 6422
spec 6407 5 6408
subst 6416 6417 5662 6423 6424
refl 6370
law 6426
subst 6415 6368 5662 6425 6427
subst 6374 6375 6333 6413 6428
* 6183 25
+ 6371 6405
= 6430 6431
* 17 420
* 6433 8
* 6433 5
* 6433 1
+ 6435 6436
= 6434 6437
all 6438
spec 74 6179 931
spec 6439 5 6440
spec 6432 5663 6441
subst 6367 6370 6333 6429 6442
refl 6364
law 6444
subst 6366 6358 6333 6443 6445
+ 1 6361
= 6362 6447
refl 6359
law 6449
subst 6448 6073 6063 6078 6450
subst 6363 6364 6334 6446 6451
* 6184 1
+ 59 6405
= 6453 6454
spec 79 6179 5099
spec 6455 5728 6456
subst 6332 6359 6334 6452 6457
subst 6332 6334 6189 6357 6458
refl 6329
law 6460
subst 6331 6323 6189 6459 6461
+ 1 6326
= 6327 6463
= 6325 1
* 51 5663
+ 218 6466
* 51 5688
+ 1356 6468
= 6469 1
+ 5 6466
+ 17 6468
= 6472 25
spec 56 5663 931
refl 6471
law 6475
subst 6473 6466 5663 6474 6476
+ 1 6468
= 6469 6478
spec 56 5 931
refl 6467
law 6481
subst 6479 218 5 6480 6482
subst 6470 6471 5728 6477 6483
* 51 25
+ 1356 55
= 6485 6486
* 51 8
+ 218 55
= 6488 6489
all 6490
spec 74 51 931
spec 6491 5 6492
spec 6487 5663 6493
subst 6465 6467 5728 6484 6494
refl 6324
law 6496
subst 6464 6322 5728 6495 6497
subst 6328 6329 6190 6462 6498
* 6185 1
+ 55 6453
= 6500 6501
spec 5191 6180 5192
spec 6502 5728 6503
subst 6187 6324 6190 6499 6504
subst 6187 6190 6110 6321 6505
* 6181 501
* 6185 5657
= 6508 6500
refl 6507
law 6510
subst 6509 501 5728 6088 6511
* 1 5657
= 5658 6513
= 722 1
+ 6180 51
+ 6184 51
= 6517 1
+ 51 6179
+ 1 6519
+ 5 287
+ 51 8
= 6521 6522
spec 34 1 931
spec 33 51 6524
spec 6523 6179 6525
+ 6179 51
+ 1 6527
+ 6183 51
+ 5 6529
= 6530 8
+ 6183 1
+ 1 6183
= 6532 6533
spec 15 6179 931
spec 6534 51 6535
refl 6528
law 6537
subst 6531 6527 6519 6536 6538
+ 6184 1
+ 5 6532
= 6540 6541
spec 22 6179 4968
spec 6542 51 6543
subst 6518 6528 6520 6539 6544
subst 6518 6520 6181 6526 6545
s 6180
= 1 6517
+ 6180 0
s 6549
+ 6184 0
s 6551
= 6552 193
add0 6180
law 6554
refl 6550
law 6556
subst 6553 6549 6180 6555 6557
addS 6180 0
law 6559
subst 6518 6550 6547 6558 6560
refl 6516
law 6562
subst 6548 6516 6547 6561 6563
= 722 193
= 624 1
* 5830 1
* 5168 5
= 6568 1
+ 55 309
+ 218 5886
= 6571 1
+ 1 309
+ 5 5886
= 6574 8
spec 6082 1 6083
refl 6573
law 6577
subst 6575 309 6179 6576 6578
+ 1 5886
= 6571 6580
refl 6570
law 6582
subst 6581 55 1 5591 6583
subst 6572 6573 6180 6579 6584
* 5168 1
+ 55 5532
= 6586 6587
spec 5191 112 5192
spec 6588 1 6589
subst 6569 6570 6180 6585 6590
= 624 64
refl 359
law 6593
subst 6592 354 5830 6056 6594
subst 6566 6567 6180 6591 6595
refl 500
law 6597
subst 6565 359 6180 6596 6598
subst 6515 6547 6516 6564 6599
subst 6515 6516 6181 6546 6600
refl 502
law 6602
subst 6514 500 6181 6601 6603
subst 6178 6507 6182 6512 6604
subst 6178 6182 6110 6506 6605
refl 503
law 6607
subst 6177 502 6110 6606 6608
subst 5660 6111 5673 6176 6609
subst 5660 5673 507 6106 6610
gen 6611
gen 6612
gen 6613
gen 6614
mp 512 5655 6615
intro 6616
imp 479 4364
all 6618
imp 6619 89
all 6620
imp 6621 89
imp 204 6622
all 6623
spec 6623 1 931
spec 92 1 931
mp 92 6625 6626
intro 6627
imp 358 4364
all 6629
imp 6630 89
all 6631
imp 6632 89
imp 435 6633
imp 6623 6634
all 6635
= 7 0
imp 6637 89
all 6638
imp 6639 89
imp 6640 490
all 6641
imp 6642 89
all 6643
imp 6644 89
imp 97 6645
ind 6623
* 6 112
s 6648
* 6649 1
* 238 0
s 6651
= 6650 6652
imp 6653 89
all 6654
imp 6655 89
imp 6640 6656
all 6657
spec 6643 0 931
spec 181 1 931
imp 97 186
imp 236 6661
= 721 17
imp 6663 89
all 6664
imp 6665 89
imp 108 1451
imp 6666 6667
all 6668
spec 125 193 931
spec 6669 0 6670
spec 6662 1 6671
mp 6640 6672 931
spec 97 1 931
mp 97 6673 6674
mp 180 6660 6675
intro 6676
dne 6677
intro 6678
gen 6679
mp 6658 6659 6680
intro 6681
intro 6682
mp 6646 6647 6683
spec 3537 5 3538
mp 102 6685 3540
mp 435 6686 931
mp 204 931 6687
= 7 617
imp 6689 89
all 6690
imp 6691 89
* 3013 17
s 6693
= 4374 6694
imp 6695 89
all 6696
imp 6697 89
imp 6692 6698
all 6699
imp 6700 89
all 6701
imp 6702 89
* 440 5
= 6704 4586
imp 6705 89
all 6706
imp 6707 89
imp 6708 89
all 6709
= 113 112
imp 6711 89
all 6712
imp 6713 89
* 570 5
= 6715 4597
imp 6716 89
all 6717
imp 6718 89
imp 6719 89
all 6720
imp 6721 89
imp 4355 6722
imp 4525 6723
imp 3011 6724
imp 3004 6725
imp 2531 3061
imp 300 6727
all 6728
* 741 5
s 4622
= 6730 6731
imp 6732 89
all 6733
imp 6734 89
imp 6735 89
all 6736
imp 6737 89
imp 435 6738
imp 3142 6739
imp 6729 6740
imp 3057 6741
all 6742
= 287 575
imp 6744 89
all 6745
imp 6746 89
= 59 746
imp 6748 89
all 6749
imp 6750 89
imp 419 6751
imp 300 6752
all 6753
* 774 5
* 2201 1
s 6756
= 6755 6757
imp 6758 89
all 6759
imp 6760 89
imp 6761 89
all 6762
imp 6763 89
imp 435 6764
imp 431 6765
imp 6754 6766
imp 6747 6767
all 6768
all 6769
spec 456 112 931
spec 6770 17 6771
spec 6743 17 6772
spec 6726 5 6773
mp 415 6774 931
mp 427 6775 931
spec 92 17 931
mp 6714 6776 6777
mp 796 6778 931
= 7 619
imp 6780 89
all 6781
imp 6782 89
* 4727 17
s 6784
= 4759 6785
imp 6786 89
all 6787
imp 6788 89
imp 6783 6789
all 6790
imp 6791 89
all 6792
imp 6793 89
= 7 829
imp 6795 89
all 6796
imp 6797 89
* 3286 1
* 3317 17
s 6800
= 6799 6801
imp 6802 89
all 6803
imp 6804 89
imp 6798 6805
all 6806
imp 6807 89
all 6808
imp 6809 89
* 127 6785
+ 6811 17
* 4727 6812
s 6813
= 4759 6814
imp 6815 89
all 6816
imp 6817 89
imp 6783 6818
all 6819
* 17 4586
+ 6821 1
spec 6808 6822 931
* 774 1
= 6824 5
imp 6825 89
all 6826
imp 6827 89
s 4837
* 4423 6829
* 112 6829
+ 6831 5
* 3013 6832
s 6833
= 1 6814
* 4727 1
s 6836
* 127 6837
+ 6838 1
* 4727 6839
s 6840
* 4729 6837
= 6841 6842
* 3317 1
s 6844
* 5 6845
+ 6846 1
* 3317 6847
s 6848
* 3317 5
s 6850
* 6851 6845
= 6849 6852
all 6853
spec 467 3013 931
spec 6854 112 6855
spec 6843 5 6856
refl 6834
law 6858
subst 6835 6834 6830 6857 6859
= 1 127
imp 6861 89
* 4729 6785
= 4759 6863
imp 6864 89
all 6865
imp 6866 89
* 3317 420
s 6868
= 6824 6869
imp 6870 89
all 6871
imp 6872 89
* 6869 5
= 6824 6874
imp 6875 89
all 6876
imp 6877 89
imp 6873 6878
= 4679 17
imp 6880 89
all 6881
imp 6882 89
= 4679 69
imp 6884 89
all 6885
imp 6886 89
imp 6883 6887
all 6888
* 193 568
s 6890
spec 320 6891 931
spec 6889 4423 6892
spec 6879 6829 6893
= 7 420
imp 6895 89
all 6896
imp 6897 89
= 6799 6869
imp 6899 89
all 6900
imp 6901 89
imp 4756 6902
spec 6903 1 931
spec 209 127 4307
spec 323 1 931
spec 322 127 6906
mp 6783 6907 931
mp 2365 6905 6908
mp 6862 6909 931
mp 6898 6904 6910
mp 4763 6894 6911
mp 6867 931 6912
intro 6913
* 3317 112
s 6915
* 6869 6916
= 6799 6917
imp 6918 89
all 6919
imp 6920 89
subst 3773 1 127 931 3896
* 829 746
s 6923
* 6924 1
= 6925 5
imp 6926 89
all 6927
imp 6928 89
* 6829 4423
= 1 6863
* 4729 1
* 1 4729
= 6932 6933
spec 66 4423 931
spec 6934 6829 6935
refl 6830
law 6937
subst 6931 6830 6930 6936 6938
* 2171 1
= 6940 6785
imp 6941 89
all 6942
imp 6943 89
= 6925 6916
imp 6945 89
all 6946
imp 6947 89
* 6916 5
= 6925 6949
imp 6950 89
all 6951
imp 6952 89
imp 6948 6953
* 936 779
s 6955
* 6956 1
= 6957 17
imp 6958 89
all 6959
imp 6960 89
= 6957 69
imp 6962 89
all 6963
imp 6964 89
imp 6961 6965
all 6966
spec 320 2142 931
spec 6967 6829 6968
spec 6954 4423 6969
* 2142 17
= 6971 6829
spec 6942 17 931
mp 6972 6973 931
intro 6974
mp 6944 6970 6975
subst 6929 6930 6830 6939 6976
subst 6921 127 1 6922 6977
mp 6867 931 6978
intro 6979
mp 6862 6914 6980
intro 6981
dne 6982
subst 6828 6830 6834 6860 6983
intro 6984
gen 6985
mp 6820 6823 6986
intro 6987
mp 6810 931 6988
intro 6989
gen 6990
mp 6707 931 6991
intro 6992
dne 6993
mp 6794 931 6994
intro 6995
gen 6996
mp 6710 6779 6997
intro 6998
dne 6999
mp 6703 931 7000
intro 7001
gen 7002
mp 6621 6688 7003
intro 7004
dne 7005
intro 7006
intro 7007
gen 7008
mp 6636 6684 7009
mp 6624 6628 7010
intro 7011
intro 7012
gen 7013
gen 7014
mp 499 6617 7015
intro 7016
s 148
* 17 7018
+ 7019 5
* 112 7020
s 7021
= 7022 1
* 17 17
* 5 7024
* 1 7025
* 1 17
+ 7027 5685
+ 7026 7028
+ 51 7029
s 404
* 7031 7018
= 1 7032
= 7032 1
+ 51 5685
+ 51 7027
* 7035 7036
+ 51 5663
+ 51 5661
* 7038 7039
= 7040 1
+ 7026 5685
+ 7036 7042
* 5 5666
+ 7044 5663
+ 7039 7045
= 7046 1
+ 7027 7042
+ 51 7048
+ 5661 7045
+ 51 7050
= 7051 287
+ 7044 1
+ 5661 7053
+ 5661 1
+ 7044 7055
= 7054 7056
+ 5686 8
+ 5686 1
+ 5 7059
= 7058 7060
all 7061
spec 34 7027 931
spec 7062 7026 7063
spec 7057 5685 7064
refl 7049
law 7066
subst 7052 7048 7029 7065 7067
+ 7039 1
+ 51 7055
= 7069 7070
+ 5187 1
= 7072 6522
all 7073
spec 23 51 931
spec 7074 7027 7075
spec 7071 7042 7076
subst 7047 7049 7030 7068 7077
* 51 7036
* 5685 7036
+ 7079 7080
* 51 7039
* 5663 7039
+ 7082 7083
= 7084 1
+ 7036 7080
+ 7039 7083
= 7087 7069
= 7083 1
+ 5685 7026
+ 5663 1
+ 1 5663
= 7091 7092
spec 15 5685 931
spec 7093 7026 7094
* 5685 7027
+ 5983 7096
* 5663 51
* 5663 5661
+ 7098 7099
= 7100 1
+ 5685 7096
+ 5663 7099
= 7103 7091
= 7099 1
* 1 7024
* 5 7106
* 5 5665
* 17 7108
= 7109 1
* 64 7024
spec 5992 7024 5993
* 59 7024
* 69 5665
* 1 5665
= 7114 7115
= 70 7027
spec 66 5 931
spec 7117 1 7118
refl 7113
law 7120
subst 7116 59 64 7119 7121
= 1 7114
* 148 1
* 112 59
= 7124 7125
all 7126
spec 86 5 931
spec 7127 1 7128
spec 84 7024 7129
subst 7123 7113 7107 7130 7121
subst 7110 7113 7111 7122 7131
subst 7110 7111 7026 7112 7132
* 17 7027
* 5 7134
* 112 5661
* 17 7136
= 7137 70
= 7136 1
* 7027 17
* 5661 1
* 5 309
= 7141 7142
spec 85 17 5529
spec 7143 17 7144
* 70 17
* 148 112
= 7147 6179
= 309 6179
spec 66 17 931
spec 7149 1 7150
refl 7146
law 7152
subst 7148 70 7027 7151 7153
= 1 7147
spec 5922 1 5923
spec 7126 17 7156
subst 7155 7146 7134 7157 7153
subst 7139 7146 7140 7154 7158
subst 7139 7140 7106 7145 7159
refl 7135
law 7161
subst 7138 7134 7106 7160 7162
* 17 309
= 6010 7164
spec 7127 17 7128
spec 7165 7027 7166
subst 7105 7135 7107 7163 7167
subst 7105 7107 7026 7133 7168
refl 7102
law 7170
subst 7104 7096 7026 7169 7171
+ 1 7099
= 7100 7173
spec 53 5685 931
refl 7097
law 7176
subst 7174 5983 5685 7175 7177
subst 7101 7102 7090 7172 7178
* 5663 287
+ 7098 6010
= 7180 7181
* 5688 8
* 5688 5
+ 7184 5916
= 7183 7185
all 7186
spec 74 5685 931
spec 7187 51 7188
spec 7182 7027 7189
subst 7089 7097 7090 7179 7190
subst 7089 7090 7042 7095 7191
refl 7086
law 7193
subst 7088 7080 7042 7192 7194
+ 1 7083
= 7084 7196
= 7082 1
* 51 51
* 51 7027
+ 7199 7200
* 51 5661
+ 7199 7202
= 7203 1
+ 51 7200
+ 51 7202
= 7206 287
spec 56 7027 931
refl 7205
law 7209
subst 7207 7200 7027 7208 7210
+ 1 7202
= 7203 7212
spec 56 51 931
refl 7201
law 7215
subst 7213 7199 51 7214 7216
subst 7204 7205 7036 7211 7217
* 51 287
+ 7199 55
= 7219 7220
spec 6491 51 6492
spec 7221 7027 7222
subst 7198 7201 7036 7218 7223
refl 7081
law 7225
subst 7197 7079 7036 7224 7226
subst 7085 7086 7043 7195 7227
* 7038 1
+ 55 6010
= 7229 7230
spec 5191 5685 5192
spec 7231 7036 7232
subst 7041 7081 7043 7228 7233
subst 7041 7043 7030 7078 7234
* 7035 458
* 7038 7018
= 7237 7229
= 7018 1
+ 7027 51
+ 1 5661
= 7055 7241
spec 15 7027 931
spec 7242 51 7243
s 7027
+ 5661 51
= 1 7246
= 7246 1
+ 7027 0
s 7249
+ 5661 0
s 7251
= 7252 193
add0 7027
law 7254
refl 7250
law 7256
subst 7253 7249 7027 7255 7257
addS 7027 0
law 7259
subst 7248 7250 7245 7258 7260
refl 7240
law 7262
subst 7247 7240 7245 7261 7263
= 7018 193
refl 458
law 7266
subst 7265 70 7027 7151 7267
subst 7239 7245 7240 7264 7268
subst 7239 7240 7036 7244 7269
refl 7236
law 7271
subst 7238 458 7036 7270 7272
* 1 7018
= 7032 7274
= 7031 1
+ 5685 51
spec 7093 51 7094
s 5685
+ 5663 51
= 1 7280
= 7280 1
+ 5685 0
s 7283
+ 5663 0
s 7285
= 7286 193
add0 5685
law 7288
refl 7284
law 7290
subst 7287 7283 5685 7289 7291
addS 5685 0
law 7293
subst 7282 7284 7279 7292 7294
refl 7277
law 7296
subst 7281 7277 7279 7295 7297
= 7031 193
spec 7149 5 7150
refl 463
law 7301
subst 7299 69 5685 7300 7302
subst 7276 7279 7277 7298 7303
subst 7276 7277 7035 7278 7304
refl 464
law 7306
subst 7275 463 7035 7305 7307
subst 7034 7236 7037 7273 7308
subst 7034 7037 7030 7235 7309
subst 7033 464 7030 7310 7307
+ 7029 51
+ 5661 5663
+ 7044 7313
+ 7314 51
= 7315 1
+ 51 7028
+ 7026 7317
+ 7044 287
+ 51 7053
= 7319 7320
* 17 5691
+ 7322 8
+ 7322 1
+ 5 7324
= 7323 7325
all 7326
spec 34 7026 931
spec 7327 51 7328
spec 7321 7028 7329
+ 7028 51
+ 7026 7331
+ 7313 51
+ 7044 7333
= 7334 7053
= 7333 1
+ 7027 7035
+ 5661 287
= 7338 7070
spec 7062 51 7063
spec 7339 5685 7340
+ 7027 7277
+ 5661 7280
= 7343 7055
refl 7342
law 7345
subst 7344 7277 7035 7278 7346
+ 7313 1
+ 5661 7091
= 7348 7349
+ 5686 5
+ 7351 1
= 7352 7058
all 7353
spec 23 7027 931
spec 7354 5685 7355
spec 7350 51 7356
subst 7336 7342 7337 7347 7357
subst 7336 7337 7317 7341 7358
refl 7332
law 7360
subst 7335 7331 7317 7359 7361
+ 7314 1
+ 7044 7348
= 7363 7364
+ 7322 5
+ 7366 1
= 7367 7323
all 7368
spec 23 7026 931
spec 7369 7028 7370
spec 7365 51 7371
subst 7316 7332 7318 7362 7372
subst 7316 7318 7030 7330 7373
s 7029
= 1 7315
+ 7029 0
s 7377
+ 7314 0
s 7379
= 7380 193
add0 7029
law 7382
refl 7378
law 7384
subst 7381 7377 7029 7383 7385
addS 7029 0
law 7387
subst 7316 7378 7375 7386 7388
refl 7312
law 7390
subst 7376 7312 7375 7389 7391
= 7022 193
= 7021 1
* 1 5685
+ 7395 5
+ 1 7396
* 17 7397
* 5 5663
+ 7399 17
+ 5 7400
* 112 7401
= 7402 1
* 17 7396
+ 70 7404
* 112 7400
+ 148 7406
= 7407 1
+ 7027 7404
+ 5661 7406
= 7410 7055
= 7406 1
* 17 7395
+ 7413 69
* 112 7399
+ 7415 404
= 7416 1
+ 7026 69
+ 7044 404
= 7419 7053
refl 7418
law 7421
subst 7420 69 5685 7300 7422
+ 1 404
= 7416 7424
= 7415 1
* 17 5685
* 1 7427
* 5 6379
= 7429 59
= 6379 1
* 5685 17
spec 7165 17 7166
* 69 17
= 6385 6179
refl 7434
law 7436
subst 7435 69 5685 7300 7437
= 1 6385
* 404 1
* 112 70
= 7440 7441
spec 5922 5 5923
spec 7442 17 7443
subst 7439 7434 7427 7444 7437
subst 7431 7434 7432 7438 7445
subst 7431 7432 7025 7433 7446
refl 7428
law 7448
subst 7430 7427 7025 7447 7449
* 7027 5685
spec 7143 5685 7144
* 70 5685
* 148 5663
= 7454 5664
refl 7453
law 7456
subst 7455 70 7027 7151 7457
= 1 7454
spec 7126 5685 7156
subst 7459 7453 7413 7460 7457
subst 7426 7453 7451 7458 7461
subst 7426 7451 7428 7452 7462
subst 7426 7428 7026 7450 7463
refl 7414
law 7465
subst 7425 7413 7026 7464 7466
subst 7417 7418 7042 7423 7467
+ 7399 1
* 112 7469
+ 7415 309
= 7470 7471
spec 5889 7395 5890
spec 7472 5 7473
subst 7412 7414 7042 7468 7474
refl 7409
law 7476
subst 7411 7404 7042 7475 7477
+ 1 7406
= 7407 7479
refl 7405
law 7481
subst 7480 70 7027 7151 7482
subst 7408 7409 7048 7478 7483
spec 5889 1 5890
spec 5035 7396 7485
subst 7403 7405 7048 7484 7486
subst 7403 7048 7029 7065 7487
= 7021 309
= 7020 1
+ 7396 1
+ 7400 5
= 7492 1
+ 7395 13
+ 7399 8
+ 5 7469
= 7495 7496
* 17 5688
+ 7498 8
+ 7498 1
+ 5 7500
= 7499 7501
all 7502
spec 34 7395 931
spec 7503 1 7504
spec 7497 5 7505
+ 7395 8
+ 7399 18
= 7508 7469
refl 7507
law 7510
subst 7509 8 13 5236 7511
+ 7400 1
+ 7399 25
= 7513 7514
+ 7498 5
+ 7516 1
= 7517 7499
all 7518
spec 23 7395 931
spec 7519 5 7520
spec 7515 1 7521
subst 7493 7507 7494 7512 7522
subst 7493 7494 7397 7506 7523
= 7020 13
= 7019 1
* 5 7036
* 17 7039
= 7528 1
+ 5 7395
spec 4333 7395 4334
* 5 7027
+ 5019 7532
* 17 5661
+ 5022 7534
= 7535 1
+ 5 7532
+ 17 7534
= 7538 25
= 7534 1
* 64 17
spec 5992 17 5993
* 59 17
* 69 112
= 7544 6179
refl 7543
law 7546
subst 7545 59 64 7119 7547
= 1 7544
spec 84 17 7129
subst 7549 7543 7532 7550 7547
subst 7540 7543 7541 7548 7551
subst 7540 7541 7395 7542 7552
refl 7537
law 7554
subst 7539 7532 7395 7553 7555
+ 1 7534
= 7535 7557
refl 7533
law 7559
subst 7558 5019 5 5045 7560
subst 7536 7537 7530 7556 7561
spec 5052 7027 5053
subst 7529 7533 7530 7562 7563
subst 7529 7530 7396 7531 7564
= 7019 70
refl 459
law 7567
subst 7566 458 7036 7270 7568
subst 7526 7527 7396 7565 7569
refl 460
law 7571
subst 7525 459 7396 7570 7572
subst 7490 7491 7397 7524 7573
refl 461
law 7575
subst 7489 460 7397 7574 7576
subst 7394 7398 7029 7488 7577
refl 462
law 7579
subst 7393 461 7029 7578 7580
subst 7023 7375 7312 7392 7581
subst 7023 7312 7030 7374 7582
subst 7023 7030 464 7311 7583
gen 7584
gen 7585
gen 7586
mp 468 7017 7587
intro 7588
* 1466 5
* 2142 1
s 7591
= 7590 7592
imp 7593 89
all 7594
imp 7595 89
imp 7596 89
all 7597
imp 7598 89
= 58 420
imp 7600 89
all 7601
spec 3010 193 931
spec 291 1 931
mp 291 7603 7604
= 113 127
imp 7606 89
all 7607
imp 7608 89
imp 691 186
imp 2845 7610
spec 6669 17 6670
spec 7611 112 7612
+ 193 5
= 7614 17
spec 477 5 931
+ 6 17
= 7617 1
+ 51 13
+ 168 5
= 1 7620
= 7620 1
+ 51 17
+ 7623 5
= 7624 1
+ 51 18
= 7626 287
refl 6522
law 7628
subst 7627 8 13 5236 7629
+ 7623 1
+ 51 25
= 7631 7632
spec 7074 5 7075
spec 7633 1 7634
subst 7625 6522 7619 7630 7635
= 7620 13
= 168 1
+ 5 51
spec 4333 51 4334
+ 17 51
= 1 7641
= 7641 1
+ 5 0
s 7644
+ 17 0
s 7646
= 7647 193
add0 5
law 7649
refl 7645
law 7651
subst 7648 7644 5 7650 7652
addS 5 0
law 7654
subst 7643 7645 6 7653 7655
refl 7639
law 7657
subst 7642 7639 6 7656 7658
subst 7638 7639 5187 7640 7659
refl 7
law 7661
subst 7637 6 5187 7660 7662
subst 7622 7072 7619 7636 7663
subst 7621 7 7619 7664 7662
+ 287 5
spec 7074 1 7075
spec 7073 5 7667
= 7617 42
= 6 1
+ 1 51
spec 15 1 931
spec 14 51 7672
= 1 7639
= 7639 1
+ 1 0
s 7676
= 7645 193
add0 1
law 7679
refl 7677
law 7681
subst 7678 7676 1 7680 7682
addS 1 0
law 7684
subst 7675 7677 193 7683 7685
refl 7671
law 7687
subst 7674 7671 193 7686 7688
subst 7670 7671 287 7673 7689
refl 7614
law 7691
subst 7669 193 287 7690 7692
subst 7618 7666 7619 7668 7693
subst 7618 7619 7 7665 7694
subst 7618 7 17 931 7695
mp 7615 7616 7696
intro 7697
mp 479 7613 7698
mp 7609 7699 931
mp 4355 7605 7700
* 3164 5
s 6940
= 7702 7703
imp 7704 89
all 7705
imp 7706 89
imp 7707 89
all 7708
imp 7709 89
* 1466 1
* 1465 1465
* 1465 7712
s 7713
= 7711 7714
imp 7715 89
all 7716
= 287 1465
imp 7718 89
all 7719
imp 7720 89
spec 402 436 931
= 287 624
imp 7723 89
all 7724
imp 7725 89
imp 300 7726
imp 4533 7727
spec 307 168 931
spec 7728 420 7729
mp 4529 7730 4564
mp 3057 7731 931
mp 7721 7722 7732
* 619 746
s 7734
* 7735 5
s 6925
= 7736 7737
imp 7738 89
all 7739
imp 7740 89
imp 7741 89
all 7742
imp 7743 89
* 617 17
* 617 3163
* 7745 7746
+ 7747 5
* 3164 7748
= 7749 7703
imp 7750 89
all 7751
imp 7752 89
* 354 1465
* 1480 7754
+ 7755 1
spec 7742 7756 931
* 1466 7756
* 2142 7755
s 7759
= 7758 7760
spec 7751 7755 931
= 7749 1
* 1466 7755
+ 7764 7711
* 3164 7747
+ 7766 7702
= 7767 1
+ 7764 7714
* 3163 3163
* 3163 7770
s 7771
+ 7766 7772
= 7773 1
* 569 7755
s 7775
+ 7764 7776
* 2055 7747
s 7778
+ 7766 7779
= 7780 1
+ 1466 569
* 7782 7755
s 7783
+ 3164 2055
* 7785 7747
s 7786
* 1 7747
s 7788
= 7787 7789
= 1 2171
= 2171 1
+ 354 168
* 7793 568
s 7794
+ 617 354
* 7796 575
s 7797
= 7798 1
+ 1465 569
s 7800
= 1 7785
+ 3164 1
+ 3163 1
s 7804
= 7803 7805
spec 11 1465 931
spec 7806 569 7807
refl 7782
law 7809
subst 7802 7782 7801 7808 7810
= 7798 193
* 7796 1
+ 627 359
= 7813 7814
+ 619 5
* 7816 1
+ 3769 59
= 7817 7818
all 7819
spec 80 354 931
spec 7820 168 7821
spec 7815 568 7822
refl 7795
law 7824
subst 7812 7794 7800 7823 7825
subst 7799 7801 7782 7811 7826
* 1 575
s 7828
= 2171 7829
+ 354 17
s 7831
= 1 7796
addS 354 17
law 7834
refl 7793
law 7836
subst 7833 7793 7832 7835 7837
= 619 193
+ 617 112
= 1 7840
refl 7831
law 7842
subst 7841 7831 127 931 7843
refl 617
law 7845
subst 7839 127 7831 7844 7846
subst 5199 7832 7793 7838 7847
refl 2142
law 7849
subst 7830 617 7793 7848 7850
subst 7792 7795 7782 7827 7851
subst 7791 2142 7782 7852 7850
refl 7784
law 7854
subst 7790 7782 2142 7853 7855
+ 7764 7775
s 7857
+ 7766 7778
s 7859
= 7860 193
= 1 7786
* 7785 1
* 3164 1
* 2055 1
+ 7864 7865
= 7863 7866
+ 7735 5
* 7868 1
* 7735 1
+ 7870 59
= 7869 7871
all 7872
spec 80 1466 931
spec 7873 569 7874
spec 7867 7755 7875
refl 7783
law 7877
subst 7862 7783 7857 7876 7878
refl 7858
law 7880
subst 7861 7857 7783 7879 7881
addS 7764 7775
law 7883
subst 7781 7858 7784 7882 7884
subst 7781 7784 7760 7856 7885
+ 7766 193
= 7773 7887
= 1 7778
= 7778 1
* 168 1480
* 568 7754
* 7891 7892
* 575 7746
* 1 7894
= 7895 7771
* 354 7745
= 1 7897
= 7897 1
* 354 252
* 617 1178
= 7901 627
refl 7900
law 7903
subst 7902 252 568 931 7904
+ 7399 5661
+ 5685 7906
+ 5 7907
= 1 7901
= 7901 1
+ 5 5685
* 5830 7911
* 5168 5668
= 7913 1
+ 7911 7906
+ 5668 1
+ 17 7091
= 7916 7917
spec 4925 5685 4926
spec 7918 7906 7919
* 51 7911
* 112 7911
+ 7921 7922
* 51 5668
* 127 5668
+ 7924 7925
= 7926 1
+ 7911 7922
+ 5668 7925
= 7929 7916
= 7925 1
+ 5661 7399
+ 1 5686
= 7059 7933
spec 15 5661 931
spec 7934 7399 7935
* 112 5685
+ 148 7937
* 127 5663
+ 146 7939
= 7940 1
+ 5661 7937
+ 5686 7939
= 7943 7059
= 7939 1
* 5 404
* 17 5656
= 7947 70
refl 7946
law 7949
subst 7948 404 5663 6084 7950
* 5661 17
* 5686 1
* 17 5532
= 7953 7954
spec 7127 112 7128
spec 7955 17 7956
* 148 17
* 146 112
= 7959 6179
refl 7958
law 7961
subst 7960 148 5661 6420 7962
= 1 7959
* 146 1
* 127 70
= 7965 7966
spec 6395 5 6396
spec 7967 17 7968
subst 7964 7958 7937 7969 7962
subst 7945 7958 7952 7963 7970
subst 7945 7952 7946 7957 7971
subst 7945 7946 7399 7951 7972
refl 7942
law 7974
subst 7944 7937 7399 7973 7975
+ 1 7939
= 7940 7977
refl 7938
law 7979
subst 7978 148 5661 6420 7980
subst 7941 7942 7932 7976 7981
* 127 25
+ 146 5532
= 7983 7984
* 420 8
+ 5534 5184
= 7986 7987
all 7988
spec 74 112 931
spec 7989 5 7990
spec 7985 5685 7991
subst 7931 7938 7932 7982 7992
subst 7931 7932 7906 7936 7993
refl 7928
law 7995
subst 7930 7922 7906 7994 7996
+ 1 7925
= 7926 7998
= 7924 1
* 51 5685
+ 218 8001
+ 1356 6466
= 8003 1
+ 5 8001
+ 17 6466
= 8006 25
spec 56 5685 931
refl 8005
law 8009
subst 8007 8001 5685 8008 8010
+ 1 6466
= 8003 8012
refl 8002
law 8014
subst 8013 218 5 6480 8015
subst 8004 8005 7911 8011 8016
spec 6487 5685 6493
subst 8000 8002 7911 8017 8018
refl 7923
law 8020
subst 7999 7921 7911 8019 8021
subst 7927 7928 7915 7997 8022
spec 6588 7911 6589
subst 7914 7923 7915 8023 8024
subst 7914 7915 7908 7920 8025
* 5830 252
* 5168 1178
= 8028 6586
= 1178 1
* 7623 5
* 5830 17
= 8032 1
+ 218 69
+ 1356 404
= 8035 1
+ 5 69
+ 17 404
= 8038 25
refl 8037
law 8040
subst 8039 69 5685 7300 8041
= 8035 7424
refl 8034
law 8044
subst 8043 218 5 6480 8045
subst 8036 8037 7911 8042 8046
= 6567 6570
spec 5191 17 5192
spec 8048 5 8049
subst 8033 8034 7911 8047 8050
= 1178 7027
= 354 1
spec 2648 51 2649
= 1 6038
= 6038 1
= 6043 193
add0 17
law 8058
refl 7647
law 8060
subst 8057 7646 17 8059 8061
addS 17 0
law 8063
subst 8056 7647 168 8062 8064
refl 7641
law 8066
subst 8055 7641 168 8065 8067
subst 8053 7641 7623 8054 8068
refl 252
law 8070
subst 8052 168 7623 8069 8071
subst 8030 8031 7911 8051 8072
refl 8027
law 8074
subst 8029 252 7911 8073 8075
* 1 1178
= 7901 8077
subst 8078 354 5830 6056 7904
subst 7910 8027 7912 8076 8079
subst 7910 7912 7908 8026 8080
subst 7909 7900 7908 8081 7904
+ 5 5661
* 7623 8083
+ 17 5686
* 5830 8085
= 8086 1
+ 5685 7399
+ 8083 8088
+ 5663 7498
+ 8085 8090
= 8091 1
+ 5661 8088
+ 5 8093
+ 5686 8090
+ 17 8095
= 8096 25
= 8095 1
+ 5685 7932
+ 5686 7498
+ 5663 8100
= 8101 7091
refl 8099
law 8103
subst 8102 7932 7906 7936 8104
+ 5686 7091
+ 5663 7059
= 8106 8107
+ 5801 8
+ 5801 1
+ 5 8110
= 8109 8111
all 8112
spec 34 5661 931
spec 8113 5685 8114
spec 8108 7399 8115
subst 8098 8099 7907 8105 8116
refl 8094
law 8118
subst 8097 8093 7907 8117 8119
+ 8085 1
+ 17 7059
= 8121 8122
spec 4925 5661 4926
spec 8123 8088 8124
subst 8092 8094 7908 8120 8125
* 51 8083
* 17 8083
+ 8127 8128
* 51 8085
* 112 8085
+ 8130 8131
= 8132 1
+ 8083 8128
+ 8085 8131
= 8135 8121
= 8131 1
+ 69 7534
* 112 5686
+ 404 8139
= 8140 1
+ 5685 7534
+ 5663 8139
= 8143 7091
= 8139 1
* 5685 112
spec 7165 112 7166
* 404 127
= 8148 5524
refl 7544
law 8150
subst 8149 69 5685 7300 8151
= 1 8148
spec 7442 112 7443
subst 8153 7544 7534 8154 8151
subst 8145 7544 8146 8152 8155
subst 8145 8146 7399 8147 8156
refl 8142
law 8158
subst 8144 7534 7399 8157 8159
+ 1 8139
= 8140 8161
refl 8138
law 8163
subst 8162 69 5685 7300 8164
subst 8141 8142 8088 8160 8165
* 112 25
+ 404 309
= 8167 8168
spec 5889 5 5890
spec 8169 5661 8170
subst 8137 8138 8088 8166 8171
refl 8134
law 8173
subst 8136 8128 8088 8172 8174
+ 1 8131
= 8132 8176
= 8130 1
+ 218 7202
* 51 5686
+ 1356 8180
= 8181 1
+ 5 7202
+ 17 8180
= 8184 25
spec 56 5661 931
refl 8183
law 8187
subst 8185 7202 5661 8186 8188
+ 1 8180
= 8181 8190
refl 8179
law 8192
subst 8191 218 5 6480 8193
subst 8182 8183 8083 8189 8194
spec 6487 5661 6493
subst 8178 8179 8083 8195 8196
refl 8129
law 8198
subst 8177 8127 8083 8197 8199
subst 8133 8134 8089 8175 8200
spec 8048 8083 8049
subst 8087 8129 8089 8201 8202
subst 8087 8089 7908 8126 8203
* 7623 1480
* 5830 7745
= 8206 6567
= 7745 1
* 5830 5
* 5168 17
= 8210 1
+ 218 148
+ 1356 146
= 8213 1
+ 5 148
+ 17 146
= 8216 25
refl 8215
law 8218
subst 8217 148 5661 6420 8219
+ 1 146
= 8213 8221
refl 8212
law 8223
subst 8222 218 5 6480 8224
subst 8214 8215 8083 8220 8225
spec 6588 5 6589
subst 8211 8212 8083 8226 8227
= 7745 7027
refl 1480
law 8230
subst 8229 354 5830 6056 8231
subst 8208 8209 8083 8228 8232
refl 8205
law 8234
subst 8207 1480 8083 8233 8235
* 1 7745
= 7897 8237
refl 7891
law 8239
subst 8238 168 7623 8069 8240
subst 7899 8205 8084 8236 8241
subst 7899 8084 7908 8204 8242
subst 7899 7908 7900 8082 8243
subst 7899 7900 1465 7905 8244
subst 7898 7891 1465 8245 8240
* 3163 1
= 8247 7771
= 1 7894
= 7894 1
* 568 354
* 8251 1465
* 575 617
* 8253 3163
* 1 3163
= 8254 8255
* 575 1
= 8257 7828
spec 66 568 931
spec 8258 354 8259
refl 8252
law 8261
subst 8256 8251 1465 8260 8262
= 1 8254
* 8253 1
* 575 627
= 8265 8266
* 746 5
* 8268 1
* 746 59
= 8269 8270
all 8271
spec 86 568 931
spec 8272 354 8273
spec 8267 1465 8274
subst 8264 8252 7892 8275 8262
subst 8250 8252 7712 8263 8276
refl 7892
law 8278
subst 8249 7892 7712 8277 8279
refl 7713
law 8281
subst 8248 7712 7892 8280 8282
subst 7896 1465 7891 8246 8283
* 7745 1
* 2055 8285
* 7897 8257
= 8286 8287
* 2101 59
* 746 1
* 624 8290
= 8289 8291
all 8292
* 3765 59
* 983 70
= 8294 8295
all 8296
all 8297
spec 410 168 931
spec 8298 568 8299
spec 8293 1480 8300
spec 8288 7754 8301
subst 7890 7893 7713 8284 8302
refl 7775
law 8304
subst 7889 7775 7713 8303 8305
refl 7769
law 8307
subst 7888 7713 7775 8306 8308
subst 7774 7777 7760 7886 8309
+ 7766 1
= 7767 8311
refl 7765
law 8313
subst 8312 7711 7714 931 8314
subst 7768 7769 7760 8310 8315
+ 7747 1
* 3164 8317
+ 7766 7864
= 8318 8319
* 7735 8
+ 7736 7870
= 8321 8322
all 8323
spec 74 1466 931
spec 8324 7755 8325
spec 8320 1 8326
subst 7763 7765 7760 8316 8327
mp 7761 7762 8328
intro 8329
mp 7753 7757 8330
intro 8331
mp 7744 931 8332
intro 8333
gen 8334
mp 7717 7733 8335
intro 8336
dne 8337
mp 7710 931 8338
intro 8339
gen 8340
mp 7602 7701 8341
intro 8342
dne 8343
mp 7599 931 8344
intro 8345
gen 8346
mp 434 931 8347
intro 8348
dne 8349
intro 8350
intro 8351
intro 8352
intro 8353
gen 8354
gen 8355
gen 8356
gen 8357
mp 457 7589 8358
intro 8359
* 5656 69
= 8361 1
* 112 83
* 112 69
* 127 8364
= 8365 1
* 112 5991
* 146 148
= 1 8368
spec 7967 70 7968
refl 406
law 8371
subst 8369 406 8367 8370 8372
= 8365 5532
= 8364 1
* 17 148
= 1 8376
= 8376 1
= 8376 70
refl 5991
law 8380
subst 8379 70 7027 7151 8381
subst 8378 7532 7395 7553 8382
subst 8377 5991 7395 8383 8381
* 17 64
= 7937 1
* 1 69
= 7946 59
refl 8387
law 8389
subst 8388 69 5685 7300 8390
* 7027 5
spec 7143 5 7144
* 70 5
= 7958 7027
refl 8394
law 8396
subst 8395 70 7027 7151 8397
= 1 7958
spec 7126 5 7156
subst 8399 8394 8385 8400 8397
subst 8386 8394 8392 8398 8401
subst 8386 8392 8387 8393 8402
subst 8386 8387 7395 8391 8403
= 8364 309
refl 83
law 8406
subst 8405 59 64 7119 8407
subst 8375 8385 7395 8404 8408
subst 8375 7395 5991 8384 8409
refl 8363
law 8411
subst 8374 83 5991 8410 8412
subst 8366 8367 406 8373 8413
spec 6394 59 6397
subst 8362 8363 406 8414 8415
gen 8416
gen 8417
gen 8418
gen 8419
mp 411 8360 8420
intro 8421
spec 393 1 931
mp 300 8423 931
* 168 1
* 17 7024
s 8426
= 8425 8427
imp 8428 89
all 8429
imp 8430 89
s 59
* 6 8432
= 8433 397
spec 8429 8432 931
s 64
* 193 8436
* 1 1
* 1 8438
s 8439
= 8437 8440
subst 1740 5 193 931 1742
* 6 5
s 8443
* 1724 8444
= 8445 1
+ 8438 8439
+ 8438 8447
+ 8438 8448
+ 1 8449
+ 1 8450
+ 1 8451
+ 51 8452
+ 51 8453
* 193 193
* 193 8455
s 8456
* 6 6
* 6 8458
s 8459
= 1 8460
= 8460 1
+ 8453 51
+ 395 396
+ 395 8464
+ 395 8465
+ 5 8466
+ 5 8467
+ 5 8468
+ 51 8469
+ 8470 51
= 8471 1
+ 8452 51
+ 51 8473
+ 8469 51
+ 51 8475
= 8476 287
= 8475 1
+ 51 8451
+ 1 8479
spec 6523 8451 6525
+ 8451 51
+ 1 8482
+ 8468 51
+ 5 8484
= 8485 8
= 8484 1
+ 51 8450
+ 1 8488
spec 6523 8450 6525
+ 8450 51
+ 1 8491
+ 8467 51
+ 5 8493
= 8494 8
= 8493 1
+ 51 8449
+ 1 8497
spec 6523 8449 6525
+ 8449 51
+ 1 8500
+ 8466 51
+ 5 8502
= 8503 8
= 8502 1
+ 51 8448
+ 8438 8506
+ 395 287
+ 395 1
+ 51 8509
= 8508 8510
+ 7024 8
+ 7024 1
+ 5 8513
= 8512 8514
all 8515
spec 34 8438 931
spec 8516 51 8517
spec 8511 8448 8518
+ 8448 51
+ 8438 8520
+ 8465 51
+ 395 8522
= 8523 8509
= 8522 1
+ 51 8447
+ 8438 8526
spec 8511 8447 8518
+ 8447 51
+ 8438 8529
+ 8464 51
+ 395 8531
= 8532 8509
= 8531 1
+ 51 8439
+ 8438 8535
spec 8511 8439 8518
+ 8439 51
+ 8438 8538
+ 396 51
+ 395 8540
= 8541 8509
+ 396 1
+ 1 396
= 8543 8544
spec 15 8439 931
spec 8545 51 8546
refl 8539
law 8548
subst 8542 8538 8535 8547 8549
+ 8464 1
+ 395 8543
= 8551 8552
+ 7024 5
+ 8554 1
= 8555 8512
all 8556
spec 23 8438 931
spec 8557 8439 8558
spec 8553 51 8559
subst 8534 8539 8536 8550 8560
subst 8534 8536 8526 8537 8561
refl 8530
law 8563
subst 8533 8529 8526 8562 8564
+ 8465 1
+ 395 8551
= 8566 8567
spec 8557 8447 8558
spec 8568 51 8569
subst 8525 8530 8527 8565 8570
subst 8525 8527 8506 8528 8571
refl 8521
law 8573
subst 8524 8520 8506 8572 8574
+ 8466 1
+ 395 8566
= 8576 8577
spec 8557 8448 8558
spec 8578 51 8579
subst 8505 8521 8507 8575 8580
subst 8505 8507 8497 8519 8581
refl 8501
law 8583
subst 8504 8500 8497 8582 8584
+ 8467 1
+ 5 8576
= 8586 8587
spec 22 8449 4968
spec 8588 51 8589
subst 8496 8501 8498 8585 8590
subst 8496 8498 8488 8499 8591
refl 8492
law 8593
subst 8495 8491 8488 8592 8594
+ 8468 1
+ 5 8586
= 8596 8597
spec 22 8450 4968
spec 8598 51 8599
subst 8487 8492 8489 8595 8600
subst 8487 8489 8479 8490 8601
refl 8483
law 8603
subst 8486 8482 8479 8602 8604
+ 8469 1
+ 5 8596
= 8606 8607
spec 22 8451 4968
spec 8608 51 8609
subst 8478 8483 8480 8605 8610
subst 8478 8480 8453 8481 8611
refl 8474
law 8613
subst 8477 8473 8453 8612 8614
+ 8470 1
+ 51 8606
= 8616 8617
spec 7074 8452 7075
spec 8618 51 8619
subst 8472 8474 8454 8615 8620
s 8453
= 1 8471
+ 8453 0
s 8624
+ 8470 0
s 8626
= 8627 193
add0 8453
law 8629
refl 8625
law 8631
subst 8628 8624 8453 8630 8632
addS 8453 0
law 8634
subst 8472 8625 8622 8633 8635
refl 8463
law 8637
subst 8623 8463 8622 8636 8638
= 8460 193
= 8459 1
+ 1 8438
+ 1 8642
+ 51 8643
* 287 8644
+ 5 395
+ 5 8646
+ 51 8647
* 5187 8648
= 8649 1
+ 1 8448
+ 8644 8651
+ 5 8465
+ 8648 8653
= 8654 1
+ 8643 8651
+ 51 8656
+ 8647 8653
+ 51 8658
= 8659 287
= 8658 1
+ 8642 8651
+ 1 8662
+ 8646 8653
+ 5 8664
= 8665 8
= 8664 1
+ 8438 8651
+ 1 8668
+ 395 8653
+ 5 8670
= 8671 8
+ 395 8
+ 5 8509
= 8673 8674
spec 8516 1 8517
spec 8675 8448 8676
refl 8669
law 8678
subst 8672 8668 8450 8677 8679
+ 8646 1
= 8681 8674
spec 22 8438 4968
spec 8682 8651 8683
subst 8667 8669 8451 8680 8684
refl 8663
law 8686
subst 8666 8662 8451 8685 8687
+ 8647 1
+ 5 8681
= 8689 8690
spec 22 8642 4968
spec 8691 8651 8692
subst 8661 8663 8452 8688 8693
refl 8657
law 8695
subst 8660 8656 8452 8694 8696
+ 8648 1
+ 51 8689
= 8698 8699
spec 7074 8643 7075
spec 8700 8651 8701
subst 8655 8657 8453 8697 8702
* 51 8644
* 1 8644
+ 8704 8705
* 51 8648
* 5 8648
+ 8707 8708
= 8709 1
+ 8644 8705
+ 8648 8708
= 8712 8698
= 8708 1
* 1 8643
+ 52 8715
* 5 8647
+ 5019 8717
= 8718 1
+ 1 8715
+ 5 8717
= 8721 8
= 8717 1
* 1 8642
+ 8438 8724
* 5 8646
+ 395 8726
= 8727 8509
* 5 8
+ 395 59
= 8729 8730
spec 73 1 5073
spec 8731 8438 8732
refl 8725
law 8734
subst 8728 8724 8447 8733 8735
spec 8731 8642 8732
subst 8723 8725 8448 8736 8737
refl 8720
law 8739
subst 8722 8715 8448 8738 8740
+ 1 8717
= 8718 8742
refl 8716
law 8744
subst 8743 52 1 5081 8745
subst 8719 8720 8651 8741 8746
spec 5088 8643 5089
subst 8714 8716 8651 8747 8748
refl 8711
law 8750
subst 8713 8705 8651 8749 8751
+ 1 8708
= 8709 8753
= 8707 1
* 51 8643
+ 7199 8756
* 51 8647
+ 7199 8758
= 8759 1
+ 51 8756
+ 51 8758
= 8762 287
= 8758 1
* 51 8642
+ 55 8765
* 51 8646
+ 218 8767
= 8768 1
+ 1 8765
+ 5 8767
= 8771 8
= 8767 1
* 51 8438
+ 55 8774
* 51 395
+ 218 8776
= 8777 1
+ 1 8774
+ 5 8776
= 8780 8
spec 56 8438 931
refl 8779
law 8783
subst 8781 8774 8438 8782 8784
+ 1 8776
= 8777 8786
refl 8775
law 8788
subst 8787 55 1 5591 8789
subst 8778 8779 8642 8785 8790
spec 6491 1 6492
spec 6490 8438 8792
subst 8773 8775 8642 8791 8793
refl 8770
law 8795
subst 8772 8765 8642 8794 8796
+ 1 8767
= 8768 8798
refl 8766
law 8800
subst 8799 55 1 5591 8801
subst 8769 8770 8643 8797 8802
spec 6490 8642 8792
subst 8764 8766 8643 8803 8804
refl 8761
law 8806
subst 8763 8756 8643 8805 8807
+ 1 8758
= 8759 8809
refl 8757
law 8811
subst 8810 7199 51 7214 8812
subst 8760 8761 8644 8808 8813
spec 7221 8643 7222
subst 8755 8757 8644 8814 8815
refl 8706
law 8817
subst 8754 8704 8644 8816 8818
subst 8710 8711 8652 8752 8819
spec 5191 1 5192
spec 5190 8644 8821
subst 8650 8706 8652 8820 8822
subst 8650 8652 8453 8703 8823
* 287 8455
* 5187 8458
= 8826 5188
= 8458 1
* 287 287
* 5187 5187
= 8830 1
+ 287 8642
spec 7073 8642 7667
* 1 287
+ 7219 8834
* 51 5187
* 5 5187
+ 8836 8837
= 8838 1
+ 287 8834
+ 5187 8837
= 8841 7072
= 8837 1
+ 52 8438
+ 5019 395
+ 1 395
= 8845 8846
refl 8844
law 8848
subst 8847 52 1 5081 8849
spec 5088 1 5089
subst 8843 8844 8642 8850 8851
refl 8840
law 8853
subst 8842 8834 8642 8852 8854
+ 1 8837
= 8838 8856
= 8836 1
+ 7199 218
= 8859 1
+ 51 55
+ 51 218
= 8862 287
refl 8861
law 8864
subst 8863 55 1 5591 8865
+ 1 218
= 8859 8867
refl 7220
law 8869
subst 8868 7199 51 7214 8870
subst 8860 8861 287 8866 8871
spec 7221 1 7222
subst 8858 7220 287 8872 8873
refl 8835
law 8875
subst 8857 7219 287 8874 8876
subst 8839 8840 8832 8855 8877
spec 5190 287 8821
subst 8831 8835 8832 8878 8879
subst 8831 8832 8644 8833 8880
* 287 193
* 5187 6
= 8883 5188
refl 8882
law 8885
subst 8884 193 287 7690 8886
* 1 6
= 8458 8888
refl 8455
law 8890
subst 8889 193 287 7690 8891
subst 8828 8882 8829 8887 8892
subst 8828 8829 8644 8881 8893
refl 8825
law 8895
subst 8827 8455 8644 8894 8896
* 1 8458
= 8459 8898
refl 8456
law 8900
subst 8899 193 287 7690 8901
subst 8641 8825 8645 8897 8902
subst 8641 8645 8453 8824 8903
refl 8457
law 8905
subst 8640 8456 8453 8904 8906
subst 8462 8622 8463 8639 8907
subst 8462 8463 8454 8621 8908
subst 8461 8457 8454 8909 8906
+ 51 287
+ 51 8642
* 8911 8912
+ 51 5187
+ 51 8646
* 8914 8915
= 8916 1
+ 1 8651
+ 51 8918
+ 8912 8919
+ 5 8653
+ 51 8921
+ 8915 8922
= 8923 1
+ 8642 8919
+ 51 8925
+ 8646 8922
+ 51 8927
= 8928 287
= 8927 1
+ 8438 8919
+ 1 8931
+ 395 8922
+ 5 8933
= 8934 8
= 8933 1
+ 8438 8918
+ 51 8937
+ 395 8921
+ 51 8939
= 8940 287
= 8939 1
spec 8675 8651 8676
subst 8942 8669 8451 8680 8943
refl 8938
law 8945
subst 8941 8937 8451 8944 8946
spec 8511 8918 8518
subst 8936 8938 8479 8947 8948
refl 8932
law 8950
subst 8935 8931 8479 8949 8951
spec 8682 8919 8683
subst 8930 8932 8480 8952 8953
subst 8930 8480 8453 8481 8954
refl 8926
law 8956
subst 8929 8925 8453 8955 8957
+ 8915 1
+ 51 8681
= 8959 8960
spec 7074 8642 7075
spec 8961 8919 8962
subst 8924 8926 8454 8958 8963
* 51 8912
* 287 8912
+ 8965 8966
* 51 8915
* 5187 8915
+ 8968 8969
= 8970 1
+ 8912 8966
+ 8915 8969
= 8973 8959
= 8969 1
+ 1 8447
+ 8912 8976
+ 5 8464
+ 8915 8978
= 8979 1
+ 8642 8976
+ 51 8981
+ 8646 8978
+ 51 8983
= 8984 287
= 8983 1
+ 8438 8976
+ 1 8987
+ 395 8978
+ 5 8989
= 8990 8
spec 8675 8447 8676
refl 8988
law 8993
subst 8991 8987 8651 8992 8994
spec 8682 8976 8683
subst 8986 8988 8918 8995 8996
refl 8982
law 8998
subst 8985 8981 8918 8997 8999
spec 8961 8976 8962
subst 8980 8982 8919 9000 9001
* 1 8912
+ 8965 9003
* 5 8915
+ 8968 9005
= 9006 1
+ 8912 9003
+ 8915 9005
= 9009 8959
= 9005 1
+ 52 8724
+ 5019 8726
= 9013 1
+ 1 8724
+ 5 8726
= 9016 8
refl 9015
law 9018
subst 9017 8724 8447 8733 9019
+ 1 8726
= 9013 9021
refl 9012
law 9023
subst 9022 52 1 5081 9024
subst 9014 9015 8976 9020 9025
spec 5088 8642 5089
subst 9011 9012 8976 9026 9027
refl 9008
law 9029
subst 9010 9003 8976 9028 9030
+ 1 9005
= 9006 9032
= 8968 1
+ 7199 8765
+ 7199 8767
= 9036 1
+ 51 8765
+ 51 8767
= 9039 287
refl 9038
law 9041
subst 9040 8765 8642 8794 9042
= 9036 8798
refl 9035
law 9045
subst 9044 7199 51 7214 9046
subst 9037 9038 8912 9043 9047
spec 7221 8642 7222
subst 9034 9035 8912 9048 9049
refl 9004
law 9051
subst 9033 8965 8912 9050 9052
subst 9007 9008 8977 9031 9053
spec 5190 8912 8821
subst 8975 9004 8977 9054 9055
subst 8975 8977 8919 9002 9056
refl 8972
law 9058
subst 8974 8966 8919 9057 9059
+ 1 8969
= 8970 9061
refl 8967
law 9063
subst 9062 8965 8912 9050 9064
subst 8971 8972 8920 9060 9065
* 8914 1
+ 55 5188
= 9067 9068
spec 5191 287 5192
spec 9069 8912 9070
subst 8917 8967 8920 9066 9071
subst 8917 8920 8454 8964 9072
* 193 1
s 9074
* 8911 9075
* 8914 8444
= 9077 9067
= 8444 1
+ 8642 51
+ 8646 51
= 9081 1
+ 51 8438
+ 1 9083
spec 6523 8438 6525
+ 8438 51
+ 1 9086
+ 395 51
+ 5 9088
= 9089 8
= 8509 8846
spec 15 8438 931
spec 9091 51 9092
refl 9087
law 9094
subst 9090 9086 9083 9093 9095
spec 8682 51 8683
subst 9082 9087 9084 9096 9097
subst 9082 9084 8912 9085 9098
s 8642
= 1 9081
+ 8642 0
s 9102
+ 8646 0
s 9104
= 9105 193
add0 8642
law 9107
refl 9103
law 9109
subst 9106 9102 8642 9108 9110
addS 8642 0
law 9112
subst 9082 9103 9100 9111 9113
refl 9080
law 9115
subst 9101 9080 9100 9114 9116
= 8444 193
= 8443 1
* 287 1
* 5187 5
= 9121 1
+ 55 8438
+ 218 395
= 9124 8846
refl 9123
law 9126
subst 9125 55 1 5591 9127
spec 5190 1 8821
subst 9122 9123 8642 9128 9129
= 8443 64
refl 9074
law 9132
subst 9131 193 287 7690 9133
subst 9119 9120 8642 9130 9134
refl 9075
law 9136
subst 9118 9074 8642 9135 9137
subst 9079 9100 9080 9117 9138
subst 9079 9080 8912 9099 9139
refl 9076
law 9141
subst 9078 9075 8912 9140 9142
* 1 8444
= 8445 9144
s 193
= 1724 1
+ 287 51
+ 5187 51
= 9149 1
+ 51 7671
+ 51 7639
= 9152 287
refl 9151
law 9154
subst 9153 7671 287 7673 9155
spec 7073 51 7667
subst 9150 9151 8911 9156 9157
s 287
= 1 9149
+ 287 0
s 9161
+ 5187 0
s 9163
= 9164 193
add0 287
law 9166
refl 9162
law 9168
subst 9165 9161 287 9167 9169
addS 287 0
law 9171
subst 9150 9162 9159 9170 9172
refl 9148
law 9174
subst 9160 9148 9159 9173 9175
= 1724 193
refl 9146
law 9178
subst 9177 193 287 7690 9179
subst 9147 9159 9148 9176 9180
subst 9147 9148 8911 9158 9181
* 9146 9075
refl 9183
law 9184
subst 9145 9146 8911 9182 9185
subst 8446 9076 8913 9143 9186
subst 8446 8913 8454 9073 9187
subst 8446 8454 8457 8910 9188
subst 8441 193 5 8442 9189
mp 8434 8435 9190
intro 9191
mp 8431 931 9192
intro 9193
gen 9194
mp 196 8424 9195
intro 9196
dne 9197
intro 9198
gen 9199
mp 403 8422 9200
intro 9201
spec 198 1 931
= 0 1
imp 9204 89
imp 300 9205
spec 189 0 931
spec 9206 1 9207
mp 300 9208 931
subst 3773 1 0 931 3896
mp 9204 9209 9210
intro 9211
mp 192 9203 9212
intro 9213
gen 9214
mp 394 9202 9215
intro 9216
imp 381 89
all 9218
= 3558 17
imp 9220 89
all 9221
imp 9222 89
imp 9223 89
imp 672 9224
imp 9225 89
imp 9226 89
all 9227
imp 9228 89
* 193 5
spec 371 9230 931
spec 9229 17 9231
imp 680 89
all 9233
imp 9234 89
spec 9233 1 931
imp 3565 680
* 437 1
+ 9238 5
= 9239 568
imp 9240 89
all 9241
imp 9242 89
imp 9243 89
imp 1122 9244
imp 9245 89
imp 9246 1131
all 9247
= 374 575
imp 9249 89
all 9250
imp 9251 89
imp 9252 89
imp 242 9253
imp 9254 89
= 575 244
imp 9256 89
all 9257
imp 9258 89
imp 9259 89
imp 242 9260
imp 9261 89
imp 9255 9262
all 9263
all 9264
spec 385 112 931
spec 9265 17 9266
spec 9248 5 9267
spec 9237 1 9268
mp 381 9269 931
mp 251 9236 9270
intro 9271
mp 9235 931 9272
intro 9273
gen 9274
mp 9219 9232 9275
intro 9276
dne 9277
gen 9278
gen 9279
gen 9280
mp 392 9217 9281
intro 9282
mp 380 931 3704
intro 9284
dne 9285
mp 242 931 9286
mp 378 931 931
intro 9288
intro 9289
mp 380 931 9290
intro 9291
dne 9292
spec 520 1 931
= 420 1
= 1 3717
subst 9296 374 127 931 3728
subst 9295 374 244 3729 9297
mp 245 9294 9298
intro 9299
mp 522 931 9300
intro 9301
gen 9302
mp 377 9293 9303
intro 9304
dne 9305
mp 248 9287 9306
intro 9307
intro 9308
gen 9309
gen 9310
gen 9311
gen 9312
mp 386 9283 9313
intro 9314
= 360 168
imp 9316 89
all 9317
imp 9318 89
imp 9319 89
imp 358 9320
imp 9321 89
imp 9322 89
all 9323
imp 9324 89
imp 370 9325
all 9326
= 7 168
imp 9328 89
all 9329
imp 9330 89
+ 8425 5
= 9332 0
imp 9333 89
all 9334
imp 9335 89
imp 9336 89
imp 9331 9337
imp 9338 89
imp 9339 89
all 9340
imp 9341 89
ind 370
+ 58 0
= 9344 0
imp 9345 89
all 9346
imp 9347 89
imp 9348 89
imp 291 9349
imp 9350 89
spec 9340 0 931
mp 291 931 7604
* 193 0
+ 9354 0
= 9355 0
spec 9346 0 931
* 6 0
+ 9358 0
= 9359 1
mul0 193
law 9361
add0 9354
law 9363
subst 9360 9354 0 9362 9364
mp 9356 9357 9365
intro 9366
mp 9348 9353 9367
intro 9368
mp 9351 9352 9369
intro 9370
mp 9342 9343 9371
+ 627 5
= 9373 354
imp 9374 89
all 9375
imp 9376 89
imp 9377 89
imp 6692 9378
imp 9379 89
imp 9380 89
all 9381
imp 9382 89
mp 364 931 931
intro 9384
intro 9385
mp 366 931 9386
intro 9387
dne 9388
+ 3769 5
= 9390 617
imp 9391 89
all 9392
imp 9393 89
imp 9394 89
imp 6783 9395
imp 9396 89
imp 9397 89
all 9398
imp 9399 89
= 6 354
imp 9401 89
= 1400 617
imp 9403 89
all 9404
imp 9405 89
+ 627 168
= 9407 354
imp 9408 89
all 9409
imp 9410 89
imp 9411 89
imp 9406 9412
imp 9413 89
spec 9398 6 931
imp 7638 89
= 1406 5
imp 9417 89
all 9418
imp 9419 89
imp 9416 9420
imp 1451 9421
spec 210 6 931
spec 9422 354 9423
mp 2866 9424 931
mp 9402 9425 931
mp 9406 931 9426
+ 359 6
= 9428 168
spec 9409 1 931
+ 624 168
= 9431 1
s 360
s 3751
= 9434 193
refl 9433
law 9436
subst 9435 360 17 931 9437
addS 359 5
law 9439
subst 9432 9433 168 9438 9440
mp 9429 9430 9441
intro 9442
mp 9411 9427 9443
intro 9444
mp 9414 9415 9445
intro 9446
mp 9400 931 9447
intro 9448
+ 627 0
= 9450 354
imp 9451 89
all 9452
imp 9453 89
imp 9454 89
imp 4533 9455
imp 9456 89
spec 9398 0 931
spec 291 112 931
mp 4533 931 9459
* 354 193
+ 9461 0
= 9462 168
spec 9452 193 931
+ 4201 0
= 9465 1
+ 359 354
= 4042 1
+ 64 1
+ 64 168
= 9469 9470
= 1 617
= 1 168
refl 6
law 9474
subst 9473 6 354 931 9475
refl 354
law 9477
subst 9472 354 6 9476 9478
+ 58 6
refl 9480
law 9481
subst 9471 6 354 9479 9482
subst 9468 9428 168 9441 9483
mulS 354 1
law 9485
add0 9461
law 9487
subst 9466 9461 9467 9486 9488
subst 9466 9467 168 9484 9489
mp 9463 9464 9490
intro 9491
mp 9454 9460 9492
intro 9493
mp 9457 9458 9494
intro 9495
mp 9400 931 9496
intro 9497
mp 9402 9449 9498
intro 9499
dne 9500
mp 9400 931 9501
intro 9502
gen 9503
mp 363 9389 9504
intro 9505
dne 9506
intro 9507
mp 366 931 3931
intro 9509
dne 9510
mp 358 9508 9511
mp 9383 931 9512
intro 9513
gen 9514
mp 369 931 9515
intro 9516
dne 9517
intro 9518
gen 9519
mp 9327 9372 9520
gen 9521
mp 372 9315 9522
intro 9523
= 8 354
imp 9525 89
all 9526
imp 9527 89
imp 9528 339
imp 300 9529
all 9530
imp 9531 343
imp 9532 89
imp 9533 89
imp 300 9534
imp 9535 89
imp 9536 89
all 9537
imp 9538 89
imp 351 9539
all 9540
= 8 0
imp 9542 89
all 9543
imp 9544 89
imp 9545 339
imp 300 9546
all 9547
imp 9548 200
imp 9549 89
imp 9550 89
imp 300 9551
imp 9552 89
imp 9553 89
all 9554
imp 9555 89
ind 351
= 59 168
imp 9558 89
all 9559
imp 9560 89
imp 9545 9561
imp 300 9562
all 9563
imp 102 89
imp 9564 9565
imp 9566 89
imp 9567 89
imp 291 9568
imp 9569 89
spec 9554 193 931
= 287 0
imp 9572 89
all 9573
imp 9574 89
spec 181 0 931
imp 108 300
imp 296 9577
all 9578
spec 125 51 931
spec 9579 1 9580
spec 9578 0 9581
mp 300 9582 931
mp 9545 9583 931
mp 9575 9576 9584
intro 9585
dne 9586
intro 9587
intro 9588
gen 9589
mp 9564 931 9590
mp 102 9591 3540
intro 9592
mp 9567 9353 9593
intro 9594
mp 9570 9571 9595
intro 9596
mp 9556 9557 9597
= 8 617
imp 9599 89
all 9600
imp 9601 89
imp 9602 339
imp 300 9603
all 9604
imp 691 89
imp 9605 9606
imp 9607 89
imp 9608 89
imp 300 9609
imp 9610 89
imp 9611 89
all 9612
imp 9613 89
* 5 168
= 287 9615
imp 9616 89
all 9617
imp 9618 89
* 17 354
= 59 9620
imp 9621 89
all 9622
imp 9623 89
imp 9528 9624
imp 300 9625
all 9626
= 113 9615
imp 9628 89
all 9629
imp 9630 89
imp 9631 89
imp 9627 9632
imp 9633 89
imp 9634 89
imp 9619 9635
imp 9636 89
spec 9612 8888 931
= 287 168
imp 9639 89
all 9640
imp 9641 89
spec 307 1 931
spec 306 6 9643
mp 300 9644 931
spec 291 5 931
mp 9642 9645 9646
mp 9619 931 9647
imp 9473 89
= 70 112
imp 9650 89
all 9651
imp 9652 89
= 70 148
imp 9654 89
all 9655
imp 9656 89
imp 9653 9657
spec 320 1 931
spec 319 5 9659
spec 9658 168 9660
imp 419 472
imp 300 9662
spec 9663 1 931
mp 300 9664 931
spec 322 17 6906
spec 209 168 4307
mp 9528 9667 931
mp 9649 9668 931
mp 358 9666 9669
mp 335 9665 9670
mp 339 9661 9671
mp 9624 931 9672
intro 9673
= 64 9615
spec 9622 5 931
= 7027 9620
subst 3773 1 168 931 3896
* 1 354
= 359 9679
spec 66 168 931
spec 9680 5 9681
subst 9677 168 1 9678 9682
mp 9675 9676 9683
intro 9684
mp 9624 931 9685
intro 9686
mp 9649 9674 9687
intro 9688
dne 9689
intro 9690
intro 9691
gen 9692
mp 9627 931 9693
= 8 9615
imp 9695 89
all 9696
imp 9697 89
spec 2640 1 2641
spec 4474 8888 9699
mp 121 9700 931
spec 330 1 931
spec 329 6 9702
mp 9642 9703 9646
mp 9698 9701 9704
mp 9631 9694 9705
intro 9706
mp 9634 9648 9707
intro 9708
mp 9637 9638 9709
intro 9710
intro 9711
mp 121 931 931
intro 9713
intro 9714
mp 344 931 9715
intro 9716
dne 9717
mp 121 9712 9718
intro 9719
mp 342 931 931
intro 9721
intro 9722
mp 344 931 9723
intro 9724
dne 9725
mp 342 9720 9726
intro 9727
mp 345 931 931
intro 9729
intro 9730
mp 347 931 9731
intro 9732
dne 9733
mp 345 9728 9734
intro 9735
mp 347 931 2823
intro 9737
dne 9738
mp 300 9736 9739
intro 9740
mp 348 9741 931
mp 9614 931 9742
intro 9743
gen 9744
mp 350 931 9745
intro 9746
dne 9747
intro 9748
gen 9749
mp 9541 9598 9750
gen 9751
mp 353 9524 9752
intro 9753
+ 5022 1
= 9755 69
imp 9756 89
all 9757
imp 9758 89
= 25 5022
imp 9760 89
all 9761
imp 9762 89
= 113 5875
imp 9764 89
all 9765
imp 9766 89
+ 5875 1
= 9768 5
imp 9769 89
all 9770
imp 9771 89
imp 9772 121
imp 9767 9773
spec 4475 5019 4476
spec 9774 59 9775
= 5 5019
spec 4314 5019 4315
= 1 5022
refl 5019
law 9780
subst 9779 5019 5 5045 9781
mp 9777 9778 9782
mp 9763 9776 9783
= 9768 148
imp 9785 89
all 9786
imp 9787 89
imp 300 9788
imp 6714 9789
= 147 5886
imp 9791 89
all 9792
imp 9793 89
imp 108 9794
imp 4525 9795
all 9796
= 2357 112
imp 9798 89
all 9799
imp 9800 89
* 420 17
+ 9802 1
= 9803 148
imp 9804 89
all 9805
imp 9806 89
imp 108 9807
imp 9801 9808
all 9809
all 9810
spec 157 5 931
spec 9811 5 9812
spec 9797 51 9813
spec 9790 1 9814
mp 2858 9815 2860
mp 300 9816 931
mp 9759 9784 9817
intro 9818
gen 9819
gen 9820
mp 331 9754 9821
intro 9822
+ 7641 1
= 9824 7639
imp 9825 89
all 9826
imp 9827 89
= 5753 18
imp 9829 89
all 9830
imp 9831 89
imp 9832 4472
all 9833
spec 166 5 931
spec 9834 1 9835
spec 164 51 9836
= 169 7639
imp 9838 89
all 9839
imp 9840 89
= 9824 168
imp 9842 89
all 9843
imp 9844 89
+ 6038 1
= 9846 354
imp 9847 89
all 9848
imp 9849 89
= 9846 5
imp 9851 89
all 9852
imp 9853 89
imp 1451 9854
imp 9850 9855
+ 5200 1
= 9857 17
imp 9858 89
all 9859
imp 9860 89
= 9857 5
imp 9862 89
all 9863
imp 9864 89
imp 108 9865
imp 9861 9866
all 9867
spec 125 7639 931
spec 9868 6 9869
spec 9856 7671 9870
= 7639 6
imp 7643 9854
spec 110 7639 931
spec 9873 6 9874
subst 9473 6 5187 7660 9475
subst 7643 5187 6 9876 7640
mp 9872 9875 9877
mp 9845 9871 9878
= 7 7639
imp 9880 89
all 9881
imp 9882 89
= 721 168
imp 9884 89
all 9885
imp 9886 89
imp 186 1451
imp 9887 9888
spec 2921 193 2922
spec 9889 7671 9890
mp 173 9891 931
= 193 7671
imp 7670 186
spec 110 193 931
spec 9894 7671 9895
subst 7674 7671 287 7673 7688
subst 7670 287 7671 9897 7690
mp 9893 9896 9898
mp 9883 9892 9899
mp 9841 9879 9900
mp 9828 9837 9901
intro 9902
gen 9903
gen 9904
mp 324 9823 9905
intro 9906
= 5532 404
imp 9908 89
all 9909
imp 9910 89
* 112 64
= 9912 69
spec 9909 64 931
* 127 5685
= 9915 1
* 309 5
* 5886 17
= 9918 7027
refl 9917
law 9920
subst 9919 309 17 931 9921
= 1 9918
spec 6395 1 6396
spec 5921 5 9924
subst 9923 9917 9912 9925 9921
subst 9916 9917 69 9922 9926
mp 9913 9914 9927
intro 9928
mp 9911 931 9929
intro 9930
gen 9931
mp 312 931 9932
intro 9933
dne 9934
intro 9935
gen 9936
gen 9937
gen 9938
mp 321 9907 9939
intro 9940
+ 7199 1
= 9942 69
imp 9943 89
all 9944
imp 9945 89
= 287 7199
imp 9947 89
all 9948
imp 9949 89
= 9942 5
imp 9951 89
all 9952
imp 9953 89
imp 9954 300
imp 9950 9955
spec 9579 7199 9580
spec 9956 59 9957
= 51 7199
= 51 1
imp 9960 300
spec 110 51 931
spec 9961 7199 9962
= 1 7199
refl 7199
law 9965
subst 9964 7199 51 7214 9966
mp 9959 9963 9967
mp 9950 9958 9968
= 9942 148
imp 9970 89
all 9971
imp 9972 89
imp 300 9973
imp 549 9974
= 4544 5886
imp 9976 89
all 9977
imp 9978 89
imp 108 9979
imp 415 9980
all 9981
spec 4559 5 4560
spec 9982 51 9983
spec 9975 1 9984
mp 296 9985 931
mp 300 9986 931
mp 9946 9969 9987
intro 9988
intro 9989
gen 9990
gen 9991
mp 308 9941 9992
intro 9993
imp 97 291
spec 175 0 931
spec 9995 1 9996
mp 97 9997 6674
gen 9998
mp 292 9994 9999
intro 10000
= 51 225
imp 10002 89
all 10003
imp 10004 89
imp 10005 89
imp 223 10006
imp 10007 89
= 51 244
imp 10009 89
all 10010
imp 10011 89
imp 10012 89
imp 242 10013
imp 10014 89
= 51 263
imp 10016 89
all 10017
imp 10018 89
imp 10019 89
imp 261 10020
imp 10021 89
imp 10015 10022
imp 236 10023
all 10024
all 10025
imp 10008 89
imp 10026 10027
imp 10028 89
imp 10029 89
imp 10008 10030
imp 10031 89
imp 10032 89
all 10033
imp 10034 89
spec 284 51 931
s 7199
= 217 10037
imp 10038 89
all 10039
imp 10040 89
* 1 10037
+ 10042 51
= 51 10043
imp 10044 89
all 10045
imp 10046 89
imp 10047 89
imp 10041 10048
imp 10049 89
* 168 51
s 10051
= 7 10052
imp 10053 89
all 10054
imp 10055 89
* 1 10052
+ 10057 5
= 51 10058
imp 10059 89
all 10060
imp 10061 89
imp 10062 89
imp 10056 10063
imp 10064 89
* 255 51
s 10066
= 254 10067
imp 10068 89
all 10069
imp 10070 89
* 1 10067
+ 10072 252
= 51 10073
imp 10074 89
all 10075
imp 10076 89
imp 10077 89
imp 10071 10078
imp 10079 89
imp 10065 10080
imp 236 10081
all 10082
all 10083
imp 10050 89
imp 10084 10085
imp 10086 89
imp 10087 89
imp 10050 10088
imp 10089 89
spec 10033 51 931
+ 216 0
= 10092 10037
spec 10039 0 931
= 10092 1
+ 51 51
= 1 10037
= 10037 1
= 1 10096
= 10096 1
+ 51 0
s 10101
= 10102 193
add0 51
law 10104
refl 10102
law 10106
subst 10103 10101 51 10105 10107
addS 51 0
law 10109
subst 10100 10102 216 10108 10110
refl 10096
law 10112
subst 10099 10096 216 10111 10113
= 10037 193
refl 10037
law 10116
subst 10115 7199 51 7214 10117
subst 10098 216 10096 10114 10118
subst 10097 10037 10096 10119 10117
+ 10096 0
add0 10096
law 10122
= 10092 7676
refl 10092
law 10125
subst 10124 216 10096 10114 10126
subst 10095 10121 10096 10123 10127
subst 10095 10096 10037 10120 10128
mp 10093 10094 10129
intro 10130
mp 10041 931 10131
* 0 10037
+ 10133 51
= 51 10134
spec 10045 0 931
= 1 10134
= 10134 1
+ 0 51
spec 3 51 931
= 10134 7671
= 10133 1
* 0 10096
spec 49 10096 931
= 10133 48
refl 10133
law 10146
subst 10145 10037 10096 10119 10147
subst 10142 10143 0 10144 10148
refl 10134
law 10150
subst 10141 10133 0 10149 10151
subst 10138 10139 51 10140 10152
subst 10137 10134 51 10153 10151
mp 10135 10136 10154
intro 10155
mp 10047 10132 10156
intro 10157
mp 10050 931 10158
mp 10084 931 2934
mp 10050 10160 10158
intro 10161
mp 10087 10159 10162
intro 10163
mp 10090 10091 10164
intro 10165
mp 10035 10036 10166
intro 10167
mp 286 10001 10168
intro 10169
spec 2921 1 2922
spec 6668 5 10171
spec 1705 1 1706
mp 108 10173 931
mp 187 10174 931
mp 186 10172 10175
mp 204 10176 931
mp 2903 2904 10177
intro 10178
dne 10179
intro 10180
intro 10181
gen 10182
gen 10183
mp 215 10170 10184
intro 10185
mp 192 9203 931
= 618 112
imp 10188 89
all 10189
imp 10190 89
spec 10189 1 931
+ 617 5
= 10193 1
= 1 133
refl 135
law 10196
subst 10195 135 17 931 10197
subst 4836 17 135 10198 4843
= 10193 128
+ 51 2647
+ 112 193
+ 127 6
= 1 10203
= 10203 1
+ 112 287
+ 127 5187
= 10207 1
+ 51 113
+ 51 2447
= 10210 287
spec 5425 1 5426
refl 10209
law 10213
subst 10211 113 2647 10212 10214
+ 127 287
+ 51 128
= 10216 10217
spec 5437 51 5438
spec 10218 1 10219
subst 10208 10209 10201 10215 10220
= 10203 128
refl 10202
law 10223
subst 10222 193 287 7690 10224
subst 10205 10206 10201 10221 10225
subst 10204 10202 10201 10226 10224
+ 5830 1
+ 5168 5
= 10229 1
+ 5168 1
= 10231 10217
spec 7074 112 7075
spec 10232 1 10233
subst 10230 10209 10201 10215 10234
= 10193 13
refl 721
law 10237
subst 10236 354 5830 6056 10238
subst 10194 10228 10201 10235 10239
subst 10194 10201 10202 10227 10240
subst 10200 193 5 8442 10241
subst 10194 135 17 10199 10242
mp 6663 10192 10243
intro 10244
mp 10191 931 10245
intro 10246
gen 10247
mp 196 10187 10248
intro 10249
dne 10250
mp 6666 931 10251
intro 10252
= 112 1
= 112 113
= 1 6042
refl 7646
law 10257
subst 10256 7646 17 8059 10258
subst 10255 0 1 9210 10259
subst 10254 25 5 931 10260
mp 37 931 10261
intro 10262
dne 10263
mp 6666 931 10264
intro 10265
mp 192 10253 10266
intro 10267
dne 10268
mp 6666 931 10269
intro 10270
gen 10271
mp 107 931 10272
intro 10273
dne 10274
intro 10275
intro 10276
gen 10277
gen 10278
mp 211 10186 10279
intro 10280
imp 186 89
= 8 168
imp 10283 89
all 10284
imp 10285 89
imp 10282 10286
all 10287
imp 206 10288
all 10289
imp 97 89
imp 10291 9545
all 10292
ind 206
mp 97 931 6674
intro 10295
dne 10296
intro 10297
gen 10298
mp 10293 10294 10299
= 25 354
imp 10301 89
all 10302
imp 10303 89
spec 175 1 931
spec 174 17 10305
imp 9606 419
spec 10307 1 931
= 618 6
imp 10309 89
all 10310
imp 10311 89
imp 691 10312
spec 175 17 931
spec 10313 1 10314
mp 121 10315 931
subst 2918 193 5 8442 10316
mp 6666 931 10317
intro 10318
mp 343 10308 10319
mp 335 10306 10320
subst 9602 193 5 8442 10321
mp 10304 931 10322
intro 10323
gen 10324
mp 196 10187 10325
intro 10326
dne 10327
mp 10286 931 10328
intro 10329
spec 97 6 931
subst 9528 0 1 9210 10331
mp 10286 931 10332
intro 10333
mp 192 10330 10334
intro 10335
dne 10336
intro 10337
gen 10338
intro 10339
gen 10340
mp 10290 10300 10341
mp 207 10281 10342
intro 10343
= 193 0
imp 10345 89
= 6 193
imp 10347 89
all 10348
imp 10349 89
imp 10346 10350
imp 198 10351
all 10352
= 0 0
imp 10354 89
= 0 193
imp 10356 89
all 10357
imp 10358 89
imp 10355 10359
ind 198
refl 0
law 10362
mp 10354 931 10363
intro 10364
dne 10365
intro 10366
mp 10360 10361 10367
= 193 193
spec 10348 1 931
refl 193
law 10371
mp 10369 10370 10372
intro 10373
intro 10374
intro 10375
gen 10376
mp 10353 10368 10377
mp 199 10344 10378
intro 10379
mp 186 10172 931
spec 110 1 931
spec 109 5 10382
subst 1740 5 1 931 1742
mp 3773 10383 10384
mp 204 10381 10385
mp 2903 2904 10386
intro 10387
intro 10388
gen 10389
gen 10390
mp 190 10380 10391
intro 10392
nz 1
law 10394
+ 5 193
= 10396 7644
+ 1 6
= 10398 7676
= 6 0
imp 10399 10400
+ 1 168
= 10402 13
= 168 5
imp 10403 10404
all 10405
spec 46 193 931
spec 10406 0 10407
spec 10401 5 10408
+ 17 6
= 10410 1
= 1 7646
refl 7644
law 10413
subst 10412 7644 5 7650 10414
subst 7622 5 7644 10415 931
+ 17 5187
= 10417 1
+ 17 287
= 10419 7632
spec 5278 51 5279
spec 10420 1 10421
subst 10418 6522 7619 7630 10422
= 10410 25
refl 10396
law 10425
subst 10424 193 287 7690 10426
subst 10411 6521 7619 10423 10427
subst 10411 7619 7 7665 10428
subst 10411 7 7644 10416 10429
mp 10397 10409 10430
mp 10345 10395 10431
mp 89 931 10432
intro 10433
gen 10434
mp 179 931 10435
intro 10436
dne 10437
intro 10438
gen 10439
mp 182 10393 10440
intro 10441
spec 9885 1 931
+ 354 5
= 10444 193
= 1 135
refl 25
law 10447
subst 10446 25 5 931 10448
subst 1740 5 25 10449 1742
= 10444 1
+ 51 42
s 25
s 135
= 1 10454
= 10454 1
+ 42 51
+ 5 112
+ 10458 51
= 10459 1
+ 1 7623
spec 6523 17 6525
+ 1 7641
+ 5 6038
= 10464 8
refl 10463
law 10466
subst 10465 7641 7623 8054 10467
+ 10458 1
= 10469 5276
spec 22 17 4968
spec 10470 51 10471
subst 10460 10463 10461 10468 10472
subst 10460 10461 10452 10462 10473
s 42
= 1 10459
+ 42 0
s 10477
+ 10458 0
s 10479
= 10480 193
add0 42
law 10482
refl 10478
law 10484
subst 10481 10477 42 10483 10485
addS 42 0
law 10487
subst 10460 10478 10475 10486 10488
refl 10457
law 10490
subst 10476 10457 10475 10489 10491
= 10454 193
spec 2648 1 2649
refl 10453
law 10495
subst 10493 25 42 10494 10496
subst 10456 10475 10457 10492 10497
subst 10456 10457 10452 10474 10498
subst 10455 10453 10452 10499 10496
+ 5830 5
= 10501 1
+ 51 135
= 10503 287
refl 7632
law 10505
subst 10504 25 42 10494 10506
= 10228 10209
spec 7074 17 7075
spec 10508 1 10509
subst 10502 7632 10452 10507 10510
= 10444 13
refl 169
law 10513
subst 10512 168 7623 8069 10514
subst 10451 7631 10452 10511 10515
subst 10451 10452 10453 10500 10516
subst 10445 25 5 10450 10517
mp 170 10443 10518
intro 10519
mp 9887 931 10520
intro 10521
gen 10522
mp 107 931 10523
intro 10524
dne 10525
intro 10526
gen 10527
gen 10528
mp 176 10442 10529
intro 10530
spec 130 1 931
+ 113 5
= 10533 18
= 5753 113
= 2447 112
imp 10535 10536
= 2296 8
= 2295 5
imp 10538 10539
all 10540
spec 40 113 931
spec 10541 17 10542
spec 10537 5 10543
+ 2447 17
= 10545 1
+ 1 10458
+ 133 5
= 1 10548
= 10548 1
+ 17 127
+ 10551 5
= 10552 1
+ 5 2647
spec 32 112 5294
+ 17 2447
= 10556 25
refl 5276
law 10558
subst 10557 113 2647 10212 10559
+ 10551 1
+ 17 128
= 10561 10562
spec 4925 112 4926
spec 10563 1 10564
subst 10553 5276 10554 10560 10565
subst 10553 10554 10547 10555 10566
= 10548 13
spec 5425 5 5426
refl 159
law 10570
subst 10568 135 10458 10569 10571
subst 10550 10469 10547 10567 10572
subst 10549 159 10547 10573 10571
+ 2647 5
+ 5 127
+ 10576 17
= 10577 1
+ 1 135
+ 5 133
= 10580 8
refl 10579
law 10582
subst 10581 135 10458 10569 10583
+ 10576 1
= 10585 5446
spec 22 112 4968
spec 10586 5 10587
subst 10578 10579 10547 10584 10588
= 10545 42
refl 10533
law 10591
subst 10590 113 2647 10212 10592
subst 10546 10575 10547 10589 10593
subst 10546 10547 159 10574 10594
subst 10546 159 18 931 10595
mp 10534 10544 10596
mp 114 10532 10597
intro 10598
mp 132 931 10599
intro 10600
gen 10601
mp 162 931 10602
intro 10603
dne 10604
intro 10605
gen 10606
gen 10607
gen 10608
mp 167 10531 10609
intro 10610
* 420 112
+ 10612 1
= 10613 146
imp 10614 89
all 10615
imp 10616 89
* 568 127
+ 10618 1
= 10619 10612
imp 10620 89
all 10621
imp 10622 89
+ 5661 5532
+ 10612 10624
= 10625 146
spec 10621 10624 931
+ 5686 64
+ 10618 10628
= 10629 6179
= 1 4805
refl 531
law 10632
subst 10631 531 127 931 10633
subst 3719 127 531 10634 3721
* 4805 5
+ 5686 10636
+ 10618 10637
* 4805 1
= 10638 10639
= 1 2447
refl 113
law 10642
subst 10641 113 17 931 10643
subst 4836 17 113 10644 4843
= 10638 1
+ 5661 5801
+ 4849 10647
+ 64 10648
* 531 113
* 4805 2447
= 1 10651
= 10651 1
+ 5 420
* 10654 2647
+ 17 568
* 10656 10576
= 10657 1
+ 64 5661
+ 4849 5801
+ 10659 10660
+ 5685 5686
* 127 568
+ 4868 10663
+ 10662 10664
= 10665 1
+ 5661 10660
+ 64 10667
+ 5686 10664
+ 5685 10669
= 10670 5704
+ 5686 4895
+ 4868 7059
= 10672 10673
spec 8113 4849 8114
spec 10674 5801 10675
refl 10668
law 10677
subst 10671 10667 10648 10676 10678
+ 10662 1
+ 5685 7059
= 10680 10681
spec 5821 5661 5822
spec 10682 10660 10683
subst 10666 10668 10649 10679 10684
* 5 2647
* 420 2647
+ 10686 10687
* 17 10576
* 568 10576
+ 10689 10690
= 10691 1
+ 10659 10687
+ 10662 10690
= 10694 10680
= 10690 1
+ 5184 10612
+ 5505 10618
= 10698 1
+ 4849 10612
+ 4868 10618
= 10701 4895
spec 5512 112 5513
refl 10700
law 10704
subst 10702 10612 5801 10703 10705
+ 1 10618
= 10698 10707
refl 10697
law 10709
subst 10708 5184 4849 5514 10710
subst 10699 10700 10660 10706 10711
* 568 8
+ 5505 5511
= 10713 10714
* 575 8
* 575 5
+ 10717 8257
= 10716 10718
all 10719
spec 74 420 931
spec 10720 1 10721
spec 10715 112 10722
subst 10696 10697 10660 10712 10723
refl 10693
law 10725
subst 10695 10687 10660 10724 10726
+ 1 10690
= 10691 10728
= 10689 1
+ 59 5661
+ 69 5686
= 10732 7933
refl 10731
law 10734
subst 10733 59 64 7119 10735
spec 5036 1 5037
spec 72 112 10737
subst 10730 10731 10659 10736 10738
refl 10688
law 10740
subst 10729 10686 10659 10739 10741
subst 10692 10693 10661 10727 10742
* 10656 1
+ 70 5511
= 10744 10745
* 135 1
+ 309 59
= 10747 10748
all 10749
spec 80 5 931
spec 10750 420 10751
spec 10746 2647 10752
subst 10658 10688 10661 10743 10753
subst 10658 10661 10649 10685 10754
* 10654 113
* 10656 2447
= 10757 10744
refl 10756
law 10759
subst 10758 113 2647 10212 10760
* 1 2447
= 10651 10762
spec 5130 5 5131
refl 10650
law 10765
subst 10763 531 10654 10764 10766
subst 10653 10756 10655 10761 10767
subst 10653 10655 10649 10755 10768
subst 10652 10650 10649 10769 10766
+ 4849 5661
+ 64 10771
+ 5801 10772
+ 4868 5686
+ 5685 10774
+ 10663 10775
= 10776 1
+ 5801 10771
+ 64 10778
+ 10663 10774
+ 5685 10780
= 10781 5704
= 10780 1
+ 5801 5661
+ 4849 10784
+ 10663 5686
+ 4868 10786
= 10787 4895
+ 10663 1
+ 1 10663
= 10789 10790
spec 15 5801 931
spec 10791 5661 10792
refl 10785
law 10794
subst 10788 10784 10647 10793 10795
+ 10663 4895
+ 4868 10789
= 10797 10798
* 420 575
+ 10800 8
+ 10800 1
+ 5 10802
= 10801 10803
all 10804
spec 34 5801 931
spec 10805 4849 10806
spec 10799 5661 10807
subst 10783 10785 10648 10796 10808
refl 10779
law 10810
subst 10782 10778 10648 10809 10811
+ 10663 5704
+ 5685 10789
= 10813 10814
spec 10805 64 10806
spec 10815 10771 10816
subst 10777 10779 10649 10812 10817
* 531 1
+ 5661 10819
+ 5801 10820
+ 10663 10637
= 10822 10789
= 10637 1
+ 64 4849
+ 5661 10825
+ 5685 4868
+ 5686 10827
= 10828 1
+ 5661 4849
+ 64 10830
+ 5686 4868
+ 5685 10832
= 10833 5704
spec 7934 4849 7935
refl 10831
law 10836
subst 10834 10830 10771 10835 10837
+ 5686 5704
= 10839 10681
spec 8113 64 8114
spec 10840 4849 10841
subst 10829 10831 10772 10838 10842
= 10637 7059
= 10636 1
* 10654 1
* 10656 5
= 10847 1
+ 59 5184
+ 69 5505
= 10850 1
+ 64 5184
+ 5685 5505
= 10853 5704
refl 10852
law 10855
subst 10854 5184 4849 5514 10856
= 10850 5518
refl 10849
law 10859
subst 10858 59 64 7119 10860
subst 10851 10852 10825 10857 10861
spec 10746 1 10752
subst 10848 10849 10825 10862 10863
= 10636 64
refl 10819
law 10866
subst 10865 531 10654 10764 10867
subst 10845 10846 10825 10864 10868
refl 10820
law 10870
subst 10844 10819 10825 10869 10871
subst 10824 10826 10772 10843 10872
refl 10821
law 10874
subst 10823 10820 10772 10873 10875
+ 1 10637
= 10638 10877
+ 10612 10820
refl 10879
law 10880
subst 10878 10612 5801 10703 10881
subst 10646 10821 10773 10876 10882
subst 10646 10773 10649 10818 10883
subst 10646 10649 10650 10770 10884
subst 10640 113 17 10645 10885
subst 10630 531 127 10635 10886
mp 10626 10627 10887
intro 10888
mp 10623 931 10889
intro 10890
gen 10891
mp 116 931 10892
intro 10893
dne 10894
mp 10617 931 10895
intro 10896
gen 10897
mp 131 931 10898
intro 10899
dne 10900
intro 10901
intro 10902
gen 10903
gen 10904
gen 10905
gen 10906
mp 158 10611 10907
intro 10908
+ 420 112
+ 10910 1
= 10911 133
imp 10912 89
all 10913
imp 10914 89
+ 568 127
+ 10916 1
= 10917 10910
imp 10918 89
all 10919
imp 10920 89
+ 10910 8
= 10922 133
spec 10919 8 931
+ 10916 18
= 10925 2647
+ 4805 1
= 10925 10927
= 10925 1
+ 112 420
+ 5 10930
+ 1 10931
+ 531 113
+ 4805 2447
= 1 10934
= 10934 1
+ 10654 2647
+ 10656 10576
= 10938 1
+ 1 10930
+ 5 10940
spec 32 10930 5294
+ 420 2647
+ 5 10943
+ 568 10576
+ 17 10945
= 10946 25
= 10945 1
+ 1 10910
+ 5 10916
= 10950 8
spec 5130 112 5131
refl 10949
law 10953
subst 10951 10910 10930 10952 10954
+ 568 8
+ 5 2369
= 10956 10957
+ 575 8
+ 5 2384
= 10959 10960
all 10961
spec 34 420 931
spec 10962 1 10963
spec 10958 112 10964
subst 10948 10949 10940 10955 10965
refl 10944
law 10967
subst 10947 10943 10940 10966 10968
+ 10656 1
+ 17 2369
= 10970 10971
spec 4925 420 4926
spec 10972 2647 10973
subst 10939 10944 10941 10969 10974
subst 10939 10941 10932 10942 10975
+ 10654 113
+ 10656 2447
= 10978 10970
refl 10977
law 10980
subst 10979 113 2647 10212 10981
+ 1 2447
= 10934 10983
refl 10933
law 10985
subst 10984 531 10654 10764 10986
subst 10936 10977 10937 10982 10987
subst 10936 10937 10932 10976 10988
subst 10935 10933 10932 10989 10986
+ 10930 13
+ 127 568
+ 10992 4977
= 10993 1
+ 1 10654
+ 112 10995
+ 5 10656
+ 127 10997
= 10998 1
+ 112 10654
+ 1 11000
+ 127 10656
+ 5 11002
= 11003 8
+ 127 25
= 11005 10562
spec 5437 5 5438
spec 11006 420 11007
refl 11001
law 11009
subst 11004 11000 10931 11008 11010
spec 5447 10654 5448
subst 10999 11001 10932 11011 11012
+ 420 13
+ 112 11014
+ 568 4977
+ 127 11016
= 11017 128
= 11016 1
+ 1 531
+ 5 4805
= 11021 8
refl 11020
law 11023
subst 11022 531 10654 10764 11024
spec 10958 5 10964
subst 11019 11020 10995 11025 11026
refl 11015
law 11028
subst 11018 11014 10995 11027 11029
+ 10992 1
+ 127 2369
= 11031 11032
+ 531 1
= 11034 5434
all 11035
spec 23 112 931
spec 11036 420 11037
spec 11033 13 11038
subst 10994 11015 10996 11030 11039
subst 10994 10996 10932 11013 11040
+ 10930 8
+ 10992 18
= 11043 11031
refl 11042
law 11045
subst 11044 8 13 5236 11046
+ 1 18
= 10925 11048
refl 10922
law 11050
subst 11049 10910 10930 10952 11051
subst 10929 11042 10991 11047 11052
subst 10929 10991 10932 11041 11053
subst 10929 10932 10933 10990 11054
subst 10928 113 17 10645 11055
subst 10926 531 127 10635 11056
mp 10923 10924 11057
intro 11058
mp 10921 931 11059
intro 11060
gen 11061
mp 116 931 11062
intro 11063
dne 11064
mp 10915 931 11065
intro 11066
gen 11067
mp 131 931 11068
intro 11069
dne 11070
intro 11071
intro 11072
gen 11073
gen 11074
gen 11075
gen 11076
mp 145 10909 11077
intro 11078
= 5445 17
spec 9799 8 931
+ 420 18
= 11082 1
= 11082 13
= 1 2295
subst 11085 2447 112 931 2454
refl 112
law 11087
subst 6861 112 2447 11086 11088
+ 1 10576
+ 2295 5
= 1 11091
= 11091 1
+ 2644 5
= 11094 1
+ 5 3753
spec 32 127 5294
+ 17 531
= 11098 25
spec 5201 1 5202
refl 5446
law 11101
subst 11099 128 3753 11100 11102
+ 2644 1
+ 17 2357
= 11104 11105
spec 4925 127 4926
spec 11106 1 11107
subst 11095 5446 11096 11103 11108
subst 11095 11096 11090 11097 11109
= 11091 13
spec 5201 5 5202
refl 5753
law 11113
subst 11111 2447 10576 11112 11114
subst 11093 10585 11090 11110 11115
subst 11092 5753 11090 11116 11114
+ 127 13
+ 420 4977
= 11119 1
+ 5 2295
= 11121 8
refl 10983
law 11123
subst 11122 2447 10576 11112 11124
all 10958
spec 34 127 931
spec 11126 1 11127
spec 5436 5 11128
subst 11120 10983 11090 11125 11129
= 11082 2357
refl 5445
law 11132
subst 11131 8 13 5236 11133
subst 11083 11118 11090 11130 11134
subst 11083 11090 5753 11117 11135
subst 11084 2447 112 11089 11136
subst 11083 113 17 10645 11137
mp 11080 11081 11138
intro 11139
mp 9801 931 11140
intro 11141
gen 11142
mp 116 931 11143
intro 11144
dne 11145
mp 4472 931 11146
intro 11147
gen 11148
mp 116 931 11149
intro 11150
dne 11151
intro 11152
intro 11153
gen 11154
gen 11155
gen 11156
mp 126 11079 11157
intro 11158
= 7644 1
spec 106 0 931
= 7646 1
subst 11162 5 1 931 7650
mp 11160 11161 11163
intro 11164
intro 11165
gen 11166
gen 11167
mp 111 11159 11168
intro 11169
= 7671 193
spec 100 51 931
= 1 6
subst 11173 193 287 7690 10372
subst 7675 287 193 11174 7673
mp 11171 11172 11175
intro 11176
gen 11177
mp 103 11170 11178
intro 11179
spec 95 1 931
spec 3 1 931
mp 3 11181 11182
intro 11183
gen 11184
mp 98 11180 11185
intro 11186
= 7676 1
spec 90 0 931
mp 11188 11189 7680
intro 11190
gen 11191
mp 93 11187 11192
intro 11193
* 69 193
* 5 193
* 17 11196
= 11195 11197
imp 84 11198
all 11199
* 59 0
* 1 0
* 5 11202
= 11201 11203
ind 84
* 69 0
= 11206 1
* 5 0
* 17 0
= 11209 70
= 1 11208
mul0 1
law 11212
refl 11202
law 11214
subst 11211 11202 0 11213 11215
refl 11208
law 11217
subst 11210 0 11202 11216 11218
= 1 11209
mul0 5
law 11221
subst 11220 11208 0 11222 11218
subst 9204 11208 11203 11219 11223
mul0 59
law 11225
subst 11207 0 11203 11224 11226
mp 11204 11205 11227
* 404 6
= 11229 1
+ 82 69
* 404 5
+ 11232 404
= 11233 1
+ 83 69
+ 8364 404
= 11236 1
+ 59 5
* 17 11238
+ 69 17
* 112 11240
= 11241 309
* 17 6
= 1 11243
mulS 5 1
law 11245
refl 11196
law 11247
subst 11244 11196 11238 11246 11248
refl 11239
law 11250
subst 11242 11238 11196 11249 11251
= 1 11241
+ 69 1
* 112 11254
+ 8364 309
= 11255 11256
spec 5889 59 5890
spec 11257 5 11258
subst 11253 11239 11235 11259 11251
subst 11237 11239 11197 11252 11260
= 11233 7424
refl 11231
law 11263
subst 11262 82 83 931 11264
subst 11234 11235 11197 11261 11265
mulS 69 1
law 11267
subst 11230 11231 11197 11266 11268
intro 11269
gen 11270
mp 11200 11228 11271
gen 11272
gen 11273
mp 87 11194 11274
intro 11275
+ 112 17
* 11277 5
= 11278 1
* 1 18
* 5 11277
= 11281 1
+ 7027 64
+ 5661 5685
= 11284 1
+ 70 64
+ 148 5685
+ 148 1
= 11287 11288
spec 66 1 931
spec 65 5 11290
refl 11286
law 11292
subst 11289 64 59 11291 11293
+ 1 5685
= 11284 11295
spec 65 17 11290
refl 11283
law 11298
subst 11296 7027 70 11297 11299
subst 11285 11286 77 11294 11300
* 5 113
+ 5661 59
= 11302 11303
spec 73 17 5073
spec 11304 5 11305
subst 11282 11283 77 11301 11306
* 11277 1
* 1 11277
= 11308 11309
spec 66 18 931
spec 11310 1 11311
subst 11279 11280 77 11307 11312
gen 11313
gen 11314
gen 11315
mp 81 11276 11316
intro 11317
* 17 10396
* 17 193
+ 69 11320
= 11319 11321
imp 72 11322
all 11323
* 5 7676
+ 59 11208
= 11325 11326
ind 72
* 17 7644
= 11329 1
= 69 1
+ 59 0
+ 69 0
= 11333 11254
refl 11332
law 11335
subst 11334 0 11208 11223 11336
= 1 11333
add0 59
law 11339
subst 11338 11332 59 11340 11336
subst 11331 11332 11326 11337 11341
= 11329 70
refl 11325
law 11344
subst 11343 7676 1 7680 11345
subst 11330 59 11326 11342 11346
mp 11327 11328 11347
* 112 10410
= 11349 1
* 17 9
s 18
* 112 11352
= 11353 1
+ 68 17
* 112 18
+ 11356 112
= 11357 1
+ 71 17
+ 404 148
+ 11360 112
= 11361 1
+ 70 17
+ 69 11363
+ 148 112
+ 404 11365
+ 404 1
= 11366 11367
* 112 6
= 1 11369
mulS 17 1
law 11371
refl 11320
law 11373
subst 11370 11320 11363 11372 11374
refl 11364
law 11376
subst 11368 11363 11320 11375 11377
+ 11360 1
+ 404 11288
= 11379 11380
+ 5656 5
+ 11382 1
+ 5656 8
= 11383 11384
all 11385
spec 23 69 931
spec 11386 70 11387
spec 11381 17 11388
subst 11362 11364 11321 11378 11389
= 11357 2647
refl 11355
law 11392
subst 11391 68 71 931 11393
subst 11358 11359 11321 11390 11394
mulS 17 8
law 11396
subst 11354 11355 11321 11395 11397
= 11349 309
addS 5 1
law 11400
refl 11319
law 11402
subst 11399 10396 9 11401 11403
subst 11350 11351 11321 11398 11404
intro 11405
gen 11406
mp 11324 11348 11407
gen 11408
gen 11409
mp 75 11318 11410
intro 11411
= 11196 9230
imp 65 11413
all 11414
= 11202 48
ind 65
= 11208 1
* 0 5
= 1 11419
spec 49 1 931
refl 48
law 11422
subst 11420 48 0 11421 11423
subst 11418 0 48 11424 11213
mp 11416 11417 11425
= 11243 1
= 11240 1
+ 64 5
= 1 1721
spec 62 1 931
spec 61 5 11431
refl 9230
law 11433
subst 11430 9230 11429 11432 11434
= 11240 42
refl 11238
law 11437
subst 11436 59 64 931 11438
subst 11428 11429 9230 11435 11439
subst 11427 11238 9230 11440 11246
intro 11441
gen 11442
mp 11415 11426 11443
gen 11444
mp 67 11412 11445
intro 11446
* 6 193
+ 11196 193
= 11448 11449
imp 61 11450
all 11451
+ 11202 0
= 9354 11453
ind 61
= 9358 1
+ 11208 0
= 1 11457
add0 11202
law 11459
refl 11453
law 11461
subst 11458 11453 11202 11460 11462
subst 9204 11202 11453 11463 11216
subst 11456 0 11453 11464 9362
mp 11454 11455 11465
* 168 6
= 11467 1
+ 252 168
= 11469 1
+ 60 6
+ 69 5
+ 11472 168
= 11473 1
+ 60 5
s 11475
+ 11472 17
s 11477
= 11478 1
+ 11238 1
s 11480
+ 11240 5
s 11482
= 11483 1
+ 11238 193
+ 11240 6
= 11486 10398
refl 11485
law 11488
subst 11487 11238 11196 11249 11489
= 1 11486
addS 11238 1
law 11492
subst 11491 11485 11481 11493 11489
subst 11484 11485 11449 11490 11494
= 11478 193
+ 11472 1
+ 11254 5
= 11497 11498
+ 501 1
+ 11367 5
= 11500 11501
all 11502
spec 29 59 931
spec 11503 1 11504
spec 11499 5 11505
refl 11476
law 11507
subst 11496 11475 11480 11506 11508
subst 11479 11481 11449 11495 11509
addS 60 5
law 11511
subst 11474 11476 11449 11510 11512
= 11469 10402
subst 11514 58 60 931 9482
subst 11470 11471 11449 11513 11515
mulS 6 1
law 11517
subst 11468 9480 11449 11516 11518
intro 11519
gen 11520
mp 11452 11466 11521
gen 11522
mp 63 11447 11523
intro 11524
* 51 193
= 11526 193
imp 56 11527
all 11528
* 51 0
= 11530 0
ind 56
mul0 51
law 11533
mp 11531 11532 11534
* 51 6
= 11536 1
+ 55 51
+ 218 51
= 11539 1
+ 55 0
s 11541
+ 218 0
s 11543
= 11544 1
s 55
= 219 193
refl 11546
law 11548
subst 11547 55 1 931 11549
= 11544 193
add0 55
law 11552
refl 11542
law 11554
subst 11551 11541 55 11553 11555
subst 11545 11546 193 11550 11556
addS 55 0
law 11558
subst 11540 11542 193 11557 11559
mulS 51 1
law 11561
subst 11537 11538 193 11560 11562
intro 11563
gen 11564
mp 11529 11535 11565
mp 57 11525 11566
intro 11567
= 5019 1
+ 11202 1
+ 11208 5
= 11571 1
= 11571 13
refl 11570
law 11574
subst 11573 11202 0 11213 11575
subst 11572 2 1 11182 11576
mulS 1 0
law 11578
subst 11569 11570 1 11577 11579
gen 11580
mp 54 11568 11581
intro 11582
* 0 193
= 11584 0
imp 49 11585
all 11586
* 0 0
= 11588 0
ind 49
mul0 0
law 11591
mp 11589 11590 11592
* 0 6
= 11594 1
+ 48 0
+ 11419 0
= 11597 1
add0 48
law 11599
subst 11598 48 0 931 11600
mulS 0 1
law 11602
subst 11595 11596 0 11601 11603
intro 11604
gen 11605
mp 11587 11593 11606
mp 50 11583 11607
intro 11608
= 113 25
imp 11610 3750
= 128 8
= 127 5
imp 11612 11613
all 11614
spec 40 17 931
spec 11615 5 11616
spec 11611 1 11617
= 135 1
= 10458 1
spec 14 5 7672
subst 11620 13 8 11621 931
subst 11619 42 8 11622 10494
mp 36 11618 11623
intro 11624
gen 11625
gen 11626
gen 11627
mp 47 11609 11628
intro 11629
+ 17 193
= 11631 10396
imp 11632 37
imp 38 11633
all 11634
= 7644 7676
imp 11636 104
ind 38
subst 11162 7676 1 7680 931
subst 1702 7644 1 11639 10415
intro 11640
mp 11637 11638 11641
= 10453 9
inj 25 8
law 11644
+ 112 6
= 11646 1
subst 11647 10396 9 11401 931
= 1 11646
addS 17 1
law 11650
refl 11631
law 11652
subst 11649 11631 10453 11651 11653
subst 10456 11631 9 11648 11654
mp 11643 11645 11655
mp 36 931 11656
intro 11657
intro 11658
gen 11659
mp 11635 11642 11660
gen 11661
gen 11662
mp 41 11630 11663
intro 11664
+ 112 18
= 11666 1
+ 11277 5
= 11668 1
+ 4977 1
+ 17 112
+ 11671 1
= 11672 5731
spec 4925 17 4926
spec 11673 1 11674
= 11668 13
spec 2648 5 2649
refl 19
law 11678
subst 11676 18 4977 11677 11679
subst 11669 11670 31 11675 11680
= 1 11668
+ 11277 1
= 11683 5730
spec 5755 5 5756
spec 11684 1 11685
subst 11682 19 20 11686 11679
subst 11667 19 31 11681 11687
gen 11688
gen 11689
gen 11690
mp 35 11665 11691
intro 11692
+ 17 13
+ 135 17
= 1 11695
spec 5755 1 5756
spec 4924 5 11697
refl 26
law 11699
subst 11696 26 11694 11698 11700
= 11666 113
refl 20
law 11703
subst 11702 8 13 5236 11704
subst 11667 11694 26 11701 11705
subst 11669 20 26 11706 11686
gen 11707
gen 11708
gen 11709
mp 30 11693 11710
intro 11711
+ 18 193
+ 17 10396
= 11713 11714
imp 21 11715
all 11716
+ 8 0
+ 5 7676
= 11718 11719
ind 21
+ 18 0
= 11722 1
= 18 25
= 1 7644
refl 7676
law 11726
subst 11725 7676 1 7680 11727
refl 8
law 11729
subst 11724 1 7676 11728 11730
add0 8
law 11732
subst 11723 8 11719 11731 11733
mp 11720 11721 11734
+ 11277 6
= 11736 1
s 19
s 11668
= 11739 1
s 20
s 11666
= 11742 1
+ 17 9
+ 112 11352
= 11745 113
= 1 10410
subst 11747 10396 9 11401 10426
refl 11744
law 11749
subst 11746 9 10396 11748 11750
= 1 11745
addS 17 8
law 11753
subst 11752 11744 11741 11754 11750
subst 11743 11744 11714 11751 11755
= 11739 193
refl 11738
law 11758
subst 11757 19 20 931 11759
subst 11740 11741 11714 11756 11760
addS 18 1
law 11762
subst 11737 11738 11714 11761 11763
intro 11764
gen 11765
mp 11717 11735 11766
gen 11767
gen 11768
mp 24 11712 11769
intro 11770
= 10396 7614
imp 14 11772
all 11773
= 7676 2
ind 14
+ 0 5
= 1 11777
refl 2
law 11779
subst 11778 2 1 11182 11780
subst 11160 1 2 11781 7680
mp 11775 11776 11782
= 11352 1
s 13
= 1 7617
spec 11 1 931
spec 10 5 11787
subst 11786 7614 11785 11788 7692
= 11352 193
refl 9
law 11791
subst 11790 8 13 931 11792
subst 11784 11785 7614 11789 11793
subst 10411 9 7614 11794 11401
intro 11795
gen 11796
mp 11774 11783 11797
gen 11798
mp 16 11771 11799
intro 11800
+ 6 193
s 10396
= 11802 11803
imp 10 11804
all 11805
+ 193 0
= 11807 7677
ind 10
+ 6 0
= 11810 1
subst 10347 1 7676 11728 10372
add0 193
law 11813
subst 11811 193 7677 11812 11814
mp 11808 11809 11815
+ 168 6
= 11817 1
s 7
s 7620
= 11820 1
s 9
s 11352
= 11823 193
refl 11822
law 11825
subst 11824 9 10396 11748 11826
= 11820 193
refl 11819
law 11829
subst 11828 7 9 931 11830
subst 11821 11822 11803 11827 11831
addS 6 1
law 11833
subst 11818 11819 11803 11832 11834
intro 11835
gen 11836
mp 11806 11816 11837
gen 11838
mp 12 11801 11839
intro 11840
+ 0 193
= 11842 193
imp 3 11843
all 11844
+ 0 0
= 11846 0
ind 3
add0 0
law 11849
mp 11847 11848 11850
+ 0 6
= 11852 1
s 2
s 11777
= 11855 193
refl 11854
law 11857
subst 11856 2 1 931 11858
addS 0 1
law 11860
subst 11853 11854 193 11859 11861
intro 11862
gen 11863
mp 11845 11851 11864
mp 4 11841 11865"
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
    (∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Peanlib.Checked.factorial_total

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace Peanlib.Checked.factorial_total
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

end Peanlib.Checked.factorial_total


namespace Peanlib.Checked.scope_prime_count_total
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
s 0
v n0
+ 1 2
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
s 12
+ 22 2
v n6
= 23 24
imp 25 8
all 26
imp 27 8
s 4
+ 29 2
v n3
* 22 31
s 32
= 30 33
imp 34 8
all 35
imp 36 8
v n4
* 2 33
+ 39 4
= 38 40
imp 41 8
all 42
imp 43 8
imp 44 8
imp 37 45
imp 46 8
s 1
+ 48 2
= 49 12
imp 50 8
all 51
imp 52 8
* 4 2
= 54 31
imp 55 8
all 56
imp 57 8
= 2 1
imp 59 8
= 2 12
imp 60 61
imp 58 62
all 63
imp 64 8
imp 53 65
imp 66 8
s 29
+ 68 2
s 22
* 70 31
s 71
= 69 72
imp 73 8
all 74
imp 75 8
* 2 72
+ 77 29
= 38 78
imp 79 8
all 80
imp 81 8
imp 82 8
imp 76 83
imp 84 8
imp 67 85
imp 67 8
= 30 72
imp 88 8
all 89
imp 90 8
+ 77 4
= 38 92
imp 93 8
all 94
imp 95 8
imp 96 8
imp 91 97
imp 98 8
imp 87 99
imp 100 8
imp 86 101
imp 102 8
imp 47 103
imp 28 104
all 105
all 106
s 31
+ 108 2
s 38
* 110 4
s 111
= 109 112
imp 113 8
all 114
imp 115 8
* 2 112
+ 117 31
= 12 118
imp 119 8
all 120
imp 121 8
imp 122 8
imp 116 123
imp 124 8
imp 125 8
imp 107 126
imp 127 8
imp 128 8
imp 21 129
imp 130 8
imp 131 8
all 132
imp 133 8
imp 134 8
all 135
imp 136 8
imp 137 8
all 138
imp 139 8
all 140"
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
+ 51 1
* 51 5
s 217
= 216 218
imp 219 89
all 220
imp 221 89
* 1 218
+ 223 0
= 17 224
imp 225 89
all 226
imp 227 89
imp 228 89
imp 222 229
imp 230 89
= 169 0
imp 232 89
all 233
imp 234 89
* 168 112
s 236
= 7 237
imp 238 89
all 239
imp 240 89
* 1 237
+ 242 5
= 127 243
imp 244 89
all 245
imp 246 89
imp 247 89
imp 241 248
imp 249 89
s 51
+ 251 1
= 252 17
imp 253 89
all 254
imp 255 89
= 59 112
imp 257 89
all 258
imp 259 89
= 1 51
imp 261 89
= 1 17
imp 262 263
imp 260 264
all 265
imp 266 89
imp 256 267
imp 268 89
s 6
+ 270 1
s 168
* 272 112
s 273
= 271 274
imp 275 89
all 276
imp 277 89
* 1 274
+ 279 6
= 127 280
imp 281 89
all 282
imp 283 89
imp 284 89
imp 278 285
imp 286 89
imp 269 287
imp 269 89
= 7 274
imp 290 89
all 291
imp 292 89
+ 279 5
= 127 294
imp 295 89
all 296
imp 297 89
imp 298 89
imp 293 299
imp 300 89
imp 289 301
imp 302 89
imp 288 303
imp 304 89
imp 250 305
imp 235 306
all 307
all 308
imp 231 89
imp 309 310
imp 311 89
imp 312 89
imp 231 313
imp 314 89
imp 315 89
all 316
imp 317 89
imp 318 89
all 319
imp 320 89
= 216 6
imp 322 89
all 323
imp 324 89
all 325
= 216 17
imp 327 89
all 328
imp 329 89
= 216 5
imp 331 89
all 332
imp 333 89
= 216 69
imp 335 89
all 336
imp 337 89
imp 334 338
imp 330 339
all 340
all 341
* 112 1
= 343 17
imp 344 89
all 345
imp 346 89
= 343 69
imp 348 89
all 349
imp 350 89
imp 347 351
all 352
all 353
all 354
imp 173 108
all 356
all 357
= 25 69
imp 359 89
all 360
imp 361 89
imp 334 362
all 363
all 364
= 8 112
imp 366 89
all 367
imp 368 89
= 59 17
imp 370 89
all 371
imp 372 89
imp 369 373
imp 334 374
all 375
imp 121 89
imp 376 377
imp 378 89
imp 379 89
imp 334 380
imp 381 89
imp 382 89
all 383
imp 384 89
all 385
all 386
s 112
= 7 388
imp 389 89
all 390
imp 391 89
* 388 1
+ 393 5
= 394 17
imp 395 89
all 396
imp 397 89
imp 398 89
imp 392 399
imp 400 89
imp 401 89
all 402
imp 403 89
all 404
all 405
* 237 1
+ 407 5
= 408 127
imp 409 89
all 410
imp 411 89
imp 412 89
imp 241 413
imp 414 89
imp 415 250
all 416
all 417
all 418
all 419
imp 250 89
all 421
imp 422 89
all 423
all 424
all 425
imp 334 197
all 427
* 5 5
* 5 429
s 430
= 58 431
imp 432 89
all 433
imp 434 89
imp 334 435
all 436
* 112 17
* 438 59
* 148 70
= 439 440
all 441
all 442
all 443
all 444
= 216 127
imp 446 89
all 447
imp 448 89
= 8 127
imp 450 89
all 451
imp 452 89
v n5
= 59 454
imp 455 89
all 456
imp 457 89
imp 453 458
imp 334 459
all 460
= 25 112
imp 462 89
all 463
imp 464 89
= 7 17
imp 466 89
all 467
imp 468 89
* 168 454
s 470
* 471 5
* 388 454
s 473
* 474 1
s 475
= 472 476
imp 477 89
all 478
imp 479 89
imp 480 89
all 481
imp 482 89
imp 469 483
imp 465 484
imp 461 485
imp 449 486
all 487
all 488
all 489
all 490
s 70
* 5 492
+ 493 1
* 17 494
s 495
s 69
* 497 492
= 496 498
all 499
all 500
all 501
imp 204 260
imp 334 503
all 504
= 7 112
imp 506 89
all 507
imp 508 89
* 6 127
s 510
* 511 1
* 388 127
s 513
* 514 17
s 515
= 512 516
imp 517 89
all 518
imp 519 89
imp 509 520
all 521
imp 522 89
all 523
imp 524 89
imp 505 525
imp 330 526
all 527
all 528
s 393
+ 438 5
* 530 531
+ 17 532
* 1 531
+ 534 17
* 535 388
+ 536 5
= 533 537
all 538
all 539
all 540
all 541
= 169 514
imp 543 89
all 544
imp 545 89
* 1 514
+ 547 17
= 454 548
imp 549 89
all 550
imp 551 89
imp 552 89
imp 546 553
imp 554 89
* 514 1
= 556 5
imp 557 89
all 558
imp 559 89
+ 454 5
= 561 548
imp 562 89
all 563
imp 564 89
imp 565 89
imp 546 566
imp 567 89
imp 560 568
imp 555 569
all 570
all 571
all 572
all 573
all 574
= 216 112
imp 576 89
all 577
imp 578 89
= 59 127
imp 580 89
all 581
imp 582 89
imp 369 583
imp 334 584
all 585
= 5 548
imp 587 89
all 588
imp 589 89
imp 590 89
imp 546 591
imp 592 89
= 169 454
imp 594 89
all 595
imp 596 89
v n6
* 168 598
s 599
= 7 600
imp 601 89
all 602
imp 603 89
v n7
* 1 600
+ 606 5
= 605 607
imp 608 89
all 609
imp 610 89
imp 611 89
imp 604 612
imp 613 89
= 112 607
imp 615 89
all 616
imp 617 89
imp 618 89
imp 604 619
imp 620 89
imp 614 621
imp 597 622
all 623
all 624
imp 625 89
imp 593 626
imp 627 89
imp 628 89
all 629
imp 630 89
imp 369 631
imp 586 632
imp 579 633
all 634
all 635
all 636
all 637
imp 250 453
all 639
all 640
all 641
all 642
imp 200 469
all 644
all 645
s 127
+ 647 1
s 454
= 648 649
imp 650 89
all 651
imp 652 89
* 647 5
+ 654 112
= 655 454
* 647 1
+ 657 17
= 658 454
imp 659 204
imp 656 660
imp 653 661
all 662
all 663
all 664
all 665
all 666
all 667
= 169 388
imp 669 89
all 670
imp 671 89
+ 393 17
= 673 127
imp 674 89
all 675
imp 676 89
imp 677 89
imp 672 678
imp 679 89
= 394 127
imp 681 89
all 682
imp 683 89
imp 684 89
imp 392 685
imp 686 89
imp 687 104
imp 680 688
all 689
all 690
all 691
all 692
imp 250 415
all 694
all 695
all 696
all 697
= 7 514
imp 699 89
all 700
imp 701 89
+ 547 5
= 454 703
imp 704 89
all 705
imp 706 89
imp 707 89
imp 702 708
imp 709 89
imp 710 104
imp 555 711
all 712
all 713
all 714
all 715
all 716
= 128 5
imp 718 89
all 719
imp 720 89
* 168 127
s 722
= 7 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 5
= 112 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
imp 614 736
imp 597 737
all 738
all 739
imp 740 89
all 741
imp 742 89
imp 721 743
imp 376 744
imp 334 745
all 746
all 747
all 748
all 749
+ 388 1
s 654
= 751 752
imp 753 89
all 754
imp 755 89
* 1 752
+ 757 112
= 17 758
imp 759 89
all 760
imp 761 89
imp 762 89
imp 756 763
imp 764 89
= 169 598
imp 766 89
all 767
imp 768 89
* 168 605
s 770
= 7 771
imp 772 89
all 773
imp 774 89
v n8
* 1 771
+ 777 5
= 776 778
imp 779 89
all 780
imp 781 89
imp 782 89
imp 775 783
imp 784 89
imp 785 250
imp 769 786
all 787
all 788
imp 789 89
imp 765 790
imp 791 89
imp 792 89
all 793
imp 794 89
imp 795 89
all 796
imp 797 89
all 798
all 799
all 800
all 801
* 168 776
s 803
= 7 804
imp 805 89
all 806
imp 807 89
v n9
* 1 804
+ 810 5
= 809 811
imp 812 89
all 813
imp 814 89
imp 815 89
imp 808 816
imp 817 89
imp 818 614
imp 597 819
all 820
all 821
= 169 112
imp 823 89
all 824
imp 825 89
= 454 729
imp 827 89
all 828
imp 829 89
imp 830 89
imp 727 831
imp 832 89
imp 833 614
imp 826 834
imp 822 835
all 836
all 837
all 838
all 839
all 840
all 841
all 842
imp 769 306
all 844
all 845
imp 765 89
imp 846 847
imp 848 89
imp 849 89
imp 231 850
imp 851 89
imp 852 89
all 853
imp 854 89
imp 855 89
all 856
imp 857 89
s 598
= 169 859
imp 860 89
all 861
imp 862 89
imp 863 306
all 864
all 865
s 647
* 867 5
s 868
= 751 869
imp 870 89
all 871
imp 872 89
* 1 869
+ 874 112
= 17 875
imp 876 89
all 877
imp 878 89
imp 879 89
imp 873 880
imp 881 89
imp 882 89
imp 866 883
imp 884 89
imp 885 89
imp 231 886
imp 887 89
imp 888 89
all 889
imp 890 89
imp 891 89
all 892
imp 893 89
imp 289 894
imp 858 895
all 896
all 897
s 388
+ 899 1
= 900 869
imp 901 89
all 902
imp 903 89
+ 874 388
= 17 905
imp 906 89
all 907
imp 908 89
imp 909 89
imp 904 910
imp 911 89
imp 912 89
imp 866 913
imp 914 89
imp 915 89
imp 231 916
imp 917 89
imp 918 89
all 919
imp 920 89
imp 921 89
all 922
imp 923 89
imp 269 924
imp 858 925
all 926
all 927
imp 858 89
all 929
imp 930 89
imp 894 89
all 932
imp 933 89
imp 931 934
all 935
= 751 218
imp 937 89
all 938
imp 939 89
+ 223 112
= 17 941
imp 942 89
all 943
imp 944 89
imp 945 89
imp 940 946
imp 947 89
imp 948 89
imp 309 949
imp 950 89
imp 951 89
imp 231 952
imp 953 89
imp 954 89
all 955
imp 956 89
imp 957 89
all 958
imp 959 89
imp 960 89
all 961
imp 962 89
ind 931
hyp
spec 961 0 965
mp 321 966 965
intro 967
mp 963 964 968
s 605
= 169 970
imp 971 89
all 972
imp 973 89
imp 974 306
all 975
all 976
s 649
* 978 5
s 979
= 751 980
imp 981 89
all 982
imp 983 89
* 1 980
+ 985 112
= 17 986
imp 987 89
all 988
imp 989 89
imp 990 89
imp 984 991
imp 992 89
imp 993 89
imp 977 994
imp 995 89
imp 996 89
imp 231 997
imp 998 89
imp 999 89
all 1000
imp 1001 89
imp 1002 89
all 1003
imp 1004 89
imp 1005 89
all 1006
imp 1007 89
spec 1006 1 965
= 169 605
imp 1010 89
all 1011
imp 1012 89
imp 1013 306
all 1014
all 1015
* 649 5
s 1017
= 751 1018
imp 1019 89
all 1020
imp 1021 89
* 1 1018
+ 1023 112
= 17 1024
imp 1025 89
all 1026
imp 1027 89
imp 1028 89
imp 1022 1029
imp 1030 89
imp 1031 89
imp 1016 1032
imp 1033 89
imp 1034 89
imp 231 1035
imp 1036 89
imp 1037 89
all 1038
imp 1039 89
imp 1040 89
all 1041
imp 1042 89
= 252 112
imp 1044 89
all 1045
imp 1046 89
= 1 112
imp 262 1048
imp 583 1049
all 1050
imp 1051 89
imp 1047 1052
imp 1053 89
imp 1054 89
imp 1055 1005
imp 1043 1056
spec 897 5 965
spec 1057 1 1058
mp 858 1059 965
mp 289 1060 965
mp 894 1009 1061
intro 1062
mp 1008 965 1063
intro 1064
spec 1006 193 965
= 900 980
imp 1067 89
all 1068
imp 1069 89
+ 985 388
= 17 1071
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
imp 1070 1076
imp 1077 89
imp 1078 89
imp 977 1079
imp 1080 89
imp 1081 89
imp 231 1082
imp 1083 89
imp 1084 89
all 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
imp 1054 1090
imp 1043 1091
spec 927 5 965
spec 1092 1 1093
mp 858 1094 965
mp 269 1095 965
mp 924 1066 1096
intro 1097
mp 1008 965 1098
intro 1099
mp 289 1065 1100
intro 1101
dne 1102
mp 1008 965 1103
intro 1104
gen 1105
mp 930 965 1106
intro 1107
dne 1108
intro 1109
gen 1110
mp 936 969 1111
intro 1112
+ 867 1
= 1114 980
imp 1115 89
all 1116
imp 1117 89
+ 985 647
= 17 1119
imp 1120 89
all 1121
imp 1122 89
imp 1123 89
imp 1118 1124
imp 1125 89
imp 1126 89
imp 977 1127
imp 1128 89
imp 1129 89
imp 231 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
s 776
= 169 1139
imp 1140 89
all 1141
imp 1142 89
imp 1143 306
all 1144
all 1145
+ 978 1
s 859
* 1148 5
s 1149
= 1147 1150
imp 1151 89
all 1152
imp 1153 89
* 1 1150
+ 1155 649
= 17 1156
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
imp 1154 1161
imp 1162 89
imp 1163 89
imp 1146 1164
imp 1165 89
imp 1166 89
imp 231 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
all 1173
imp 1174 89
= 7 471
imp 1176 89
all 1177
imp 1178 89
* 1 471
+ 1180 5
= 598 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1179 1186
imp 1187 89
imp 1188 250
imp 1143 1189
all 1190
all 1191
imp 1192 89
imp 1163 1193
imp 1194 89
imp 1195 89
all 1196
imp 1197 89
imp 1198 89
all 1199
s 970
* 1201 5
s 1202
= 751 1203
imp 1204 89
all 1205
imp 1206 89
* 1 1203
+ 1208 112
= 17 1209
imp 1210 89
all 1211
imp 1212 89
imp 1213 89
imp 1207 1214
imp 1215 89
s 809
= 169 1217
imp 1218 89
all 1219
imp 1220 89
imp 614 250
imp 1221 1222
all 1223
all 1224
imp 1225 89
imp 1216 1226
imp 1227 89
imp 1228 89
all 1229
imp 1230 89
imp 1231 89
all 1232
imp 1233 89
= 809 778
imp 1235 89
all 1236
imp 1237 89
imp 1238 89
imp 775 1239
imp 1240 89
imp 1241 250
imp 769 1242
all 1243
all 1244
imp 1245 89
imp 765 1246
imp 1247 89
imp 1248 89
all 1249
imp 1250 89
imp 1251 89
all 1252
imp 1253 89
all 1254
all 1255
spec 801 5 965
spec 1256 1 1257
spec 799 388 1258
spec 1234 168 1259
imp 1221 306
all 1261
all 1262
+ 1148 1
= 1264 1203
imp 1265 89
all 1266
imp 1267 89
+ 1208 859
= 17 1269
imp 1270 89
all 1271
imp 1272 89
imp 1273 89
imp 1268 1274
imp 1275 89
imp 1276 89
imp 1263 1277
imp 1278 89
imp 1279 89
imp 231 1280
imp 1281 89
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
all 1286
imp 1287 89
v n10
s 1289
= 169 1290
imp 1291 89
all 1292
imp 1293 89
imp 1294 306
all 1295
all 1296
+ 1201 1
s 1139
* 1299 5
s 1300
= 1298 1301
imp 1302 89
all 1303
imp 1304 89
* 1 1301
+ 1306 970
= 17 1307
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
imp 1305 1312
imp 1313 89
imp 1314 89
imp 1297 1315
imp 1316 89
imp 1317 89
imp 231 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
= 252 598
imp 1327 89
all 1328
imp 1329 89
= 59 605
imp 1331 89
all 1332
imp 1333 89
= 1 598
imp 262 1335
imp 1334 1336
all 1337
imp 1338 89
imp 1330 1339
imp 1340 89
imp 1341 1163
imp 1341 89
+ 649 1
= 1344 1150
imp 1345 89
all 1346
imp 1347 89
+ 1155 454
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1343 1356
imp 1357 89
imp 1342 1358
imp 1359 89
= 112 224
imp 1361 89
all 1362
imp 1363 89
imp 1364 89
imp 222 1365
imp 1366 89
= 454 243
imp 1368 89
all 1369
imp 1370 89
imp 1371 89
imp 241 1372
imp 1373 89
= 454 280
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
imp 278 1379
imp 1380 89
imp 269 1381
= 454 294
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
imp 293 1387
imp 1388 89
imp 289 1389
imp 1390 89
imp 1382 1391
imp 1392 89
imp 1374 1393
imp 1221 1394
all 1395
all 1396
= 112 1269
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
imp 1268 1402
imp 1403 89
imp 1404 89
imp 1397 1405
imp 1406 89
imp 1407 89
imp 1367 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
spec 1324 5 965
spec 1411 1 965
* 51 112
s 1416
= 216 1417
imp 1418 89
all 1419
imp 1420 89
* 1 1417
+ 1422 0
= 127 1423
imp 1424 89
all 1425
imp 1426 89
imp 1427 89
imp 1421 1428
imp 1429 89
= 216 859
imp 1431 89
all 1432
imp 1433 89
= 216 970
imp 1435 89
all 1436
imp 1437 89
* 51 127
s 1439
= 7 1440
imp 1441 89
all 1442
imp 1443 89
* 1 1440
+ 1445 5
= 454 1446
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
imp 1444 1451
imp 1452 89
* 51 17
s 1454
= 7 1455
imp 1456 89
all 1457
imp 1458 89
* 1 1455
+ 1460 5
= 112 1461
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
imp 1459 1466
imp 1467 89
imp 1453 1468
imp 1438 1469
spec 1191 0 965
spec 1470 0 1471
spec 325 454 965
mp 1434 1472 1473
mp 1430 1474 965
mp 231 965 1475
= 5 605
imp 1477 89
= 169 776
imp 1479 89
all 1480
imp 1481 89
* 272 454
s 1483
= 271 1484
imp 1485 89
all 1486
imp 1487 89
* 1 1484
+ 1489 6
= 598 1490
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
imp 1488 1495
imp 1496 89
+ 272 1
= 1498 1139
imp 1499 89
all 1500
imp 1501 89
= 900 1217
imp 1503 89
all 1504
imp 1505 89
* 899 598
s 1507
= 7 1508
imp 1509 89
all 1510
imp 1511 89
* 1 1508
+ 1513 5
= 605 1514
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
imp 1512 1519
imp 1520 89
* 899 127
s 1522
= 7 1523
imp 1524 89
all 1525
imp 1526 89
* 1 1523
+ 1528 5
= 454 1529
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
imp 1527 1534
imp 1535 89
imp 1521 1536
imp 1506 1537
imp 785 1188
imp 1294 1539
all 1540
spec 1541 6 965
spec 1538 193 1542
= 751 5
imp 1544 89
all 1545
imp 1546 89
= 900 6
imp 1548 89
all 1549
imp 1550 89
imp 1547 1551
spec 175 6 965
spec 1552 605 1553
mp 1482 1554 965
mp 1502 1543 1555
imp 269 1497
= 7 1484
imp 1558 89
all 1559
imp 1560 89
+ 1489 5
= 598 1562
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
imp 1561 1567
imp 1568 89
imp 289 1569
imp 1570 89
imp 1557 1571
= 751 809
imp 1573 89
all 1574
imp 1575 89
* 388 598
s 1577
= 7 1578
imp 1579 89
all 1580
imp 1581 89
* 1 1578
+ 1583 5
= 605 1584
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
imp 1582 1589
imp 1590 89
= 271 1508
imp 1592 89
all 1593
imp 1594 89
+ 1513 6
= 605 1596
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
imp 1595 1601
imp 1602 89
imp 1054 1603
imp 1055 1521
imp 1605 89
imp 1604 1606
imp 1607 89
imp 1591 1608
imp 1576 1609
= 169 1289
imp 1611 89
all 1612
imp 1613 89
* 272 605
s 1615
= 271 1616
imp 1617 89
all 1618
imp 1619 89
* 1 1616
+ 1621 6
= 776 1622
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
imp 1620 1627
imp 1628 89
imp 269 1629
= 7 1616
imp 1631 89
all 1632
imp 1633 89
+ 1621 5
= 776 1635
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
imp 1634 1640
imp 1641 89
imp 289 1642
imp 1643 89
imp 1630 1644
imp 1645 89
imp 785 1646
imp 1614 1647
all 1648
spec 1649 5 965
spec 1610 1 1650
mp 1482 1651 965
all 1541
v n11
s 1654
= 169 1655
imp 1656 89
all 1657
imp 1658 89
imp 1659 819
all 1660
all 1661
= 751 1217
imp 1663 89
all 1664
imp 1665 89
imp 710 1591
imp 1666 1667
imp 1662 1668
v n12
s 1670
= 169 1671
imp 1672 89
all 1673
imp 1674 89
* 168 809
s 1676
= 7 1677
imp 1678 89
all 1679
imp 1680 89
* 1 1677
+ 1682 5
= 1289 1683
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
imp 1681 1688
imp 1689 89
imp 1690 785
imp 1675 1691
all 1692
all 1693
imp 1188 785
imp 1294 1695
imp 1694 1696
all 1697
* 168 1289
s 1699
= 7 1700
imp 1701 89
all 1702
imp 1703 89
* 1 1700
+ 1705 5
= 1654 1706
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
imp 1704 1711
imp 1712 89
imp 1713 818
imp 597 1714
all 1715
all 1716
imp 614 818
imp 826 1718
imp 1717 1719
all 1720
all 1721
* 168 1654
s 1723
= 7 1724
imp 1725 89
all 1726
imp 1727 89
* 1 1724
+ 1729 5
= 1670 1730
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
imp 1728 1735
imp 1736 89
= 1289 607
imp 1738 89
all 1739
imp 1740 89
imp 1741 89
imp 604 1742
imp 1743 89
imp 1737 1744
imp 597 1745
all 1746
all 1747
= 776 729
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
imp 727 1753
imp 1754 89
imp 1755 1690
imp 826 1756
imp 1748 1757
all 1758
all 1759
all 1760
* 168 1670
s 1762
= 7 1763
imp 1764 89
all 1765
imp 1766 89
v n13
* 1 1763
+ 1769 5
= 1768 1770
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
imp 1767 1775
imp 1776 89
imp 1777 614
imp 597 1778
all 1779
all 1780
imp 833 1713
imp 826 1782
imp 1781 1783
all 1784
all 1785
all 1786
all 1787
v n14
= 1789 811
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
imp 808 1794
imp 1795 89
imp 1796 614
imp 597 1797
all 1798
all 1799
= 1670 607
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
imp 604 1805
imp 1806 89
imp 833 1807
imp 826 1808
imp 1800 1809
all 1810
all 1811
all 1812
all 1813
all 1814
spec 842 454 965
spec 1815 127 1816
spec 1788 112 1817
spec 1761 17 1818
spec 1722 970 1819
spec 1698 5 1820
spec 1669 1 1821
mp 1653 1822 965
mp 1143 1823 965
mp 250 1824 965
mp 1188 1652 1825
mp 1557 965 965
intro 1827
intro 1828
mp 1572 1826 1829
intro 1830
dne 1831
mp 269 1832 965
mp 1497 1556 1833
intro 1834
mp 288 965 1835
spec 1538 1 1542
mp 1502 1837 1555
mp 1570 965 965
intro 1839
intro 1840
mp 1572 1826 1841
intro 1842
dne 1843
mp 289 1844 965
mp 1569 1838 1845
intro 1846
mp 302 1836 1847
intro 1848
intro 1849
= 25 776
imp 1851 89
all 1852
imp 1853 89
= 17 1
imp 1855 89
imp 1856 1547
imp 121 1857
spec 210 5 965
spec 1858 605 1859
= 751 6
imp 1861 89
all 1862
imp 1863 89
imp 1864 121
spec 357 5 965
spec 1865 605 1866
mp 1143 1867 965
mp 1854 1860 1868
mp 1478 1869 965
mp 1482 1850 1870
mp 305 965 1871
intro 1872
= 252 5
imp 1874 89
all 1875
imp 1876 89
= 1 5
imp 262 1878
imp 373 1879
all 1880
imp 1881 89
imp 1877 1882
imp 1883 89
* 270 127
s 1885
= 1498 1886
imp 1887 89
all 1888
imp 1889 89
* 1 1886
+ 1891 168
= 454 1892
imp 1893 89
all 1894
imp 1895 89
imp 1896 89
imp 1890 1897
imp 1898 89
imp 1884 1899
imp 1884 89
= 169 1886
imp 1902 89
all 1903
imp 1904 89
+ 1891 17
= 454 1906
imp 1907 89
all 1908
imp 1909 89
imp 1910 89
imp 1905 1911
imp 1912 89
imp 1901 1913
imp 1914 89
imp 1900 1915
imp 1916 89
refl 5
law 1918
subst 263 5 605 965 1919
= 252 809
imp 1921 89
all 1922
imp 1923 89
= 59 1289
imp 1925 89
all 1926
imp 1927 89
= 1 809
imp 262 1929
imp 1928 1930
all 1931
imp 1932 89
imp 1924 1933
imp 1934 89
s 1217
* 1936 127
s 1937
= 271 1938
imp 1939 89
all 1940
imp 1941 89
* 1 1938
+ 1943 6
= 454 1944
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
imp 1942 1949
imp 1950 89
imp 1935 1951
imp 1935 89
= 7 1938
imp 1954 89
all 1955
imp 1956 89
+ 1943 5
= 454 1958
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
imp 1957 1963
imp 1964 89
imp 1953 1965
imp 1966 89
imp 1952 1967
imp 1968 89
* 1139 112
s 1970
= 7 1971
imp 1972 89
all 1973
imp 1974 89
* 1 1971
+ 1976 5
= 127 1977
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
imp 1975 1982
imp 1983 89
+ 970 1
= 1985 1971
imp 1986 89
all 1987
imp 1988 89
+ 1976 605
= 127 1990
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
imp 1989 1995
imp 1996 89
+ 1139 1
* 1217 127
s 1999
= 1998 2000
imp 2001 89
all 2002
imp 2003 89
* 1 2000
+ 2005 776
= 454 2006
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
imp 2004 2011
imp 2012 89
= 7 2000
imp 2014 89
all 2015
imp 2016 89
+ 2005 5
= 454 2018
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
imp 2017 2023
imp 2024 89
= 605 1
imp 2025 2026
imp 2013 2027
* 1290 454
s 2029
= 169 2030
imp 2031 89
all 2032
imp 2033 89
* 1 2030
+ 2035 17
= 598 2036
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
imp 2034 2041
imp 2042 89
= 7 2030
imp 2044 89
all 2045
imp 2046 89
+ 2035 5
= 598 2048
imp 2049 89
all 2050
imp 2051 89
imp 2052 89
imp 2047 2053
imp 2054 89
imp 2055 104
imp 2043 2056
all 2057
= 169 1578
imp 2059 89
all 2060
imp 2061 89
+ 1583 17
= 605 2063
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
imp 2062 2068
imp 2069 89
imp 1591 104
imp 2070 2071
all 2072
all 2073
= 776 548
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
imp 546 2079
imp 2080 89
= 776 703
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
imp 702 2086
imp 2087 89
imp 2088 104
imp 2081 2089
all 2090
all 2091
all 2092
spec 716 112 965
spec 2093 17 2094
spec 2074 605 2095
spec 2058 598 2096
spec 2028 1 2097
* 1139 454
s 2099
= 1985 2100
imp 2101 89
all 2102
imp 2103 89
* 1 2100
+ 2105 605
= 598 2106
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
imp 2104 2111
imp 2112 89
= 1998 1139
imp 2114 89
all 2115
imp 2116 89
+ 1217 1
= 2118 1217
imp 2119 89
all 2120
imp 2121 89
* 1217 598
s 2123
= 7 2124
imp 2125 89
all 2126
imp 2127 89
* 1 2124
+ 2129 5
= 605 2130
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
imp 2128 2135
imp 2136 89
imp 2137 2025
imp 2122 2138
spec 1541 605 965
spec 2139 598 2140
spec 92 970 965
mp 2117 2141 2142
mp 2113 2143 965
mp 1997 2098 2144
= 169 511
imp 2146 89
all 2147
imp 2148 89
* 1 511
+ 2150 17
= 454 2151
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
imp 2149 2156
imp 2157 89
subst 2158 5 605 965 965
mp 1984 2145 2159
subst 1969 598 1 2160 965
subst 1917 605 5 1920 2161
mp 305 965 2162
intro 2163
mp 1478 1873 2164
intro 2165
dne 2166
intro 2167
intro 2168
gen 2169
gen 2170
mp 1146 965 2171
mp 1163 2172 965
intro 2173
mp 1166 1476 2174
intro 2175
mp 1169 1415 2176
intro 2177
mp 1413 1414 2178
intro 2179
intro 2180
intro 965
mp 1342 965 2182
mp 1341 965 965
intro 2184
dne 2185
intro 2186
mp 1357 2183 2187
intro 2188
mp 1360 2181 2189
intro 2190
mp 1192 965 965
intro 2192
intro 2193
mp 1194 965 2194
intro 2195
dne 2196
mp 1192 2191 2197
intro 2198
mp 1163 965 965
intro 2200
intro 2201
mp 1194 965 2202
intro 2203
dne 2204
mp 1163 2199 2205
intro 2206
mp 1195 2207 965
mp 1326 965 2208
intro 2209
gen 2210
mp 1197 965 2211
intro 2212
dne 2213
mp 1288 965 2214
intro 2215
gen 2216
mp 1200 1260 2217
intro 2218
dne 2219
intro 2220
mp 765 965 965
intro 2222
intro 2223
mp 848 965 2224
intro 2225
dne 2226
mp 765 2221 2227
intro 2228
mp 846 965 965
intro 2230
intro 2231
mp 848 965 2232
intro 2233
dne 2234
mp 846 2229 2235
intro 2236
mp 849 965 965
intro 2238
intro 2239
mp 851 965 2240
intro 2241
dne 2242
mp 849 2237 2243
intro 2244
mp 231 965 965
intro 2246
intro 2247
mp 851 965 2248
intro 2249
dne 2250
mp 231 2245 2251
intro 2252
mp 852 2253 965
mp 1175 965 2254
intro 2255
gen 2256
mp 854 965 2257
intro 2258
dne 2259
mp 1138 965 2260
intro 2261
gen 2262
mp 857 965 2263
intro 2264
dne 2265
intro 2266
intro 2267
gen 2268
gen 2269
mp 928 1113 2270
intro 2271
= 648 980
imp 2273 89
all 2274
imp 2275 89
+ 985 127
= 17 2277
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
imp 2276 2282
imp 2283 89
imp 2284 89
imp 977 2285
imp 2286 89
imp 2287 89
imp 231 2288
imp 2289 89
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
imp 1356 89
imp 1146 2297
imp 2298 89
imp 2299 89
imp 231 2300
imp 2301 89
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
imp 1356 1193
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
all 2314
spec 1234 17 1259
+ 859 1
= 2317 1203
imp 2318 89
all 2319
imp 2320 89
+ 1208 598
= 17 2322
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
imp 2321 2327
imp 2328 89
imp 2329 89
imp 1263 2330
imp 2331 89
imp 2332 89
imp 231 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
= 1985 1301
imp 2342 89
all 2343
imp 2344 89
+ 1306 605
= 17 2346
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
imp 2345 2351
imp 2352 89
imp 2353 89
imp 1297 2354
imp 2355 89
imp 2356 89
imp 231 2357
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
= 112 2322
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
imp 2321 2370
imp 2371 89
imp 2372 89
imp 1397 2373
imp 2374 89
imp 2375 89
imp 1367 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
spec 2363 5 965
spec 2379 1 965
mp 1356 2172 965
intro 2384
mp 2299 1476 2385
intro 2386
mp 2302 2383 2387
intro 2388
mp 2381 2382 2389
intro 2390
intro 2391
mp 1342 965 2187
mp 1357 2393 2182
intro 2394
mp 1360 2392 2395
intro 2396
mp 2309 965 2194
intro 2398
dne 2399
mp 1192 2397 2400
intro 2401
mp 1356 965 965
intro 2403
intro 2404
mp 2309 965 2405
intro 2406
dne 2407
mp 1356 2402 2408
intro 2409
mp 2310 2410 965
mp 2365 965 2411
intro 2412
gen 2413
mp 2312 965 2414
intro 2415
dne 2416
mp 2341 965 2417
intro 2418
gen 2419
mp 2315 2316 2420
intro 2421
dne 2422
intro 2423
mp 765 2424 2227
intro 2425
mp 846 2426 2235
intro 2427
mp 849 2428 2243
intro 2429
mp 231 2430 2251
intro 2431
mp 852 2432 965
mp 2308 965 2433
intro 2434
gen 2435
mp 854 965 2436
intro 2437
dne 2438
mp 2296 965 2439
intro 2440
gen 2441
mp 857 965 2442
intro 2443
dne 2444
intro 2445
intro 2446
gen 2447
gen 2448
mp 898 2272 2449
intro 2450
* 388 605
s 2452
= 7 2453
imp 2454 89
all 2455
imp 2456 89
* 1 2453
+ 2458 5
= 776 2459
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
imp 2457 2464
imp 2465 89
imp 2466 89
all 2467
imp 818 89
all 2469
imp 2470 89
= 1289 243
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
imp 241 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
all 2481
spec 425 598 965
spec 2482 454 2483
spec 2471 5 2484
= 169 2453
imp 2486 89
all 2487
imp 2488 89
+ 2458 17
= 776 2490
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
imp 2489 2495
imp 2496 89
* 647 776
s 2498
= 7 2499
imp 2500 89
all 2501
imp 2502 89
* 1 2499
+ 2504 5
= 809 2505
imp 2506 89
all 2507
imp 2508 89
imp 2509 89
imp 2503 2510
imp 2511 89
= 169 474
imp 2513 89
all 2514
imp 2515 89
* 1 474
+ 2517 17
= 598 2518
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
imp 2516 2523
imp 2524 89
= 7 474
imp 2526 89
all 2527
imp 2528 89
+ 2517 5
= 598 2530
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
imp 2529 2535
imp 2536 89
* 647 598
s 2538
= 169 2539
imp 2540 89
all 2541
imp 2542 89
* 1 2539
+ 2544 17
= 605 2545
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
imp 2543 2550
imp 2551 89
= 7 2539
imp 2553 89
all 2554
imp 2555 89
+ 2544 5
= 605 2557
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
imp 2556 2562
imp 2563 89
imp 2564 104
imp 2552 2565
* 649 605
s 2567
= 169 2568
imp 2569 89
all 2570
imp 2571 89
* 1 2568
+ 2573 17
= 776 2574
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
imp 2572 2579
imp 2580 89
= 7 2568
imp 2582 89
all 2583
imp 2584 89
+ 2573 5
= 776 2586
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
imp 2585 2591
imp 2592 89
imp 2593 104
imp 2581 2594
all 2595
* 388 776
s 2597
= 169 2598
imp 2599 89
all 2600
imp 2601 89
* 1 2598
+ 2603 17
= 809 2604
imp 2605 89
all 2606
imp 2607 89
imp 2608 89
imp 2602 2609
imp 2610 89
= 7 2598
imp 2612 89
all 2613
imp 2614 89
+ 2603 5
= 809 2616
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
imp 2615 2621
imp 2622 89
imp 2623 104
imp 2611 2624
all 2625
all 2626
= 1289 548
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
imp 546 2632
imp 2633 89
= 1289 703
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
imp 702 2639
imp 2640 89
imp 2641 104
imp 2634 2642
all 2643
all 2644
all 2645
spec 716 454 965
spec 2646 127 2647
spec 2627 17 2648
spec 2596 1 2649
spec 2566 5 2650
= 751 127
imp 2652 89
all 2653
imp 2654 89
= 648 454
imp 2656 89
all 2657
imp 2658 89
imp 2512 2564
imp 2659 2660
imp 769 1691
all 2662
spec 2663 17 965
spec 2661 1 2664
mp 2655 2665 965
mp 2466 2666 965
mp 2537 2651 2667
mp 2525 2668 965
subst 2512 1 5 2669 965
mp 2497 965 2670
intro 2671
gen 2672
mp 2468 2485 2673
intro 2674
dne 2675
intro 2676
intro 2677
intro 2678
gen 2679
gen 2680
gen 2681
gen 2682
gen 2683
gen 2684
gen 2685
mp 843 2451 2686
intro 2687
imp 453 373
imp 334 2689
all 2690
+ 454 17
+ 2692 1
= 2693 5
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
imp 2691 2698
imp 2699 89
imp 2700 89
imp 334 2701
imp 2702 89
imp 2703 89
all 2704
+ 598 112
+ 2706 1
= 2707 5
imp 2708 89
all 2709
imp 2710 89
imp 2711 89
imp 376 2712
imp 2713 89
imp 2714 89
imp 334 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
spec 386 113 965
spec 2720 5 2721
= 648 1018
imp 2723 89
all 2724
imp 2725 89
+ 1023 127
= 17 2727
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
imp 2726 2732
imp 2733 89
imp 818 250
imp 1013 2735
all 2736
all 2737
imp 2738 89
imp 2734 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 785 736
imp 769 2748
all 2749
all 2750
imp 2751 89
all 2752
+ 454 1
= 2754 5
imp 2755 89
all 2756
imp 2757 89
= 8 454
imp 2759 89
all 2760
imp 2761 89
imp 2762 373
imp 334 2763
all 2764
+ 598 1
= 2766 5
imp 2767 89
all 2768
imp 2769 89
imp 818 736
imp 1013 2771
all 2772
all 2773
imp 2774 89
all 2775
imp 2776 89
imp 2770 2777
imp 2765 2778
imp 334 2779
+ 605 1
= 2781 5
imp 2782 89
all 2783
imp 2784 89
imp 1690 736
imp 597 2786
all 2787
all 2788
imp 2789 89
all 2790
imp 2791 89
imp 2785 2792
imp 376 2793
imp 334 2794
all 2795
+ 776 1
= 2797 5
imp 2798 89
all 2799
imp 2800 89
= 1654 607
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
imp 604 2806
imp 2807 89
imp 2808 736
imp 597 2809
all 2810
all 2811
imp 2812 89
all 2813
imp 2814 89
imp 2801 2815
imp 376 2816
imp 334 2817
all 2818
all 2819
spec 749 127 965
spec 2820 112 2821
spec 2796 17 2822
spec 2780 1 2823
mp 334 2824 965
mp 2691 2825 965
= 2754 2692
imp 2827 89
all 2828
imp 2829 89
= 2766 2706
imp 2831 89
all 2832
imp 2833 89
imp 2711 2770
imp 2834 2835
= 2781 17
imp 2837 89
all 2838
imp 2839 89
imp 108 2785
imp 2840 2841
all 2842
+ 127 5
spec 125 127 965
spec 2843 2844 2845
spec 2836 1 2846
= 2844 2844
spec 2828 5 965
refl 2844
law 2850
mp 2848 2849 2851
intro 2852
mp 2830 2847 2853
mp 2697 2854 965
mp 2758 2826 2855
* 859 5
s 2857
= 1344 2858
imp 2859 89
all 2860
imp 2861 89
* 1 2858
+ 2863 454
= 17 2864
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
imp 2862 2869
imp 2870 89
imp 1690 250
imp 1482 2872
all 2873
all 2874
imp 2875 89
imp 2871 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
* 649 112
s 2885
= 648 2886
imp 2887 89
all 2888
imp 2889 89
* 1 2886
+ 2891 127
= 5 2892
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
imp 2890 2897
imp 2898 89
= 127 1181
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
imp 1179 2904
imp 2905 89
= 112 1181
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
imp 1179 2911
imp 2912 89
imp 2906 2913
imp 1013 2914
all 2915
all 2916
imp 2917 89
imp 2899 2918
imp 2919 89
imp 2920 89
all 2921
imp 2762 260
imp 334 2923
all 2924
= 8 598
imp 2926 89
all 2927
imp 2928 89
imp 2929 583
imp 334 2930
all 2931
* 859 127
s 2933
= 169 2934
imp 2935 89
all 2936
imp 2937 89
* 1 2934
+ 2939 17
= 5 2940
imp 2941 89
all 2942
imp 2943 89
imp 2944 89
imp 2938 2945
imp 2946 89
= 454 607
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
imp 604 2952
imp 2953 89
imp 2954 621
imp 1482 2955
all 2956
all 2957
imp 2958 89
imp 2947 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
imp 369 2964
imp 2932 2965
imp 579 2966
imp 369 458
imp 334 2968
all 2969
= 5 2518
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
imp 2516 2975
imp 2976 89
= 598 778
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
imp 775 2982
imp 2983 89
= 112 778
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
imp 775 2989
imp 2990 89
imp 2984 2991
imp 597 2992
all 2993
all 2994
imp 2995 89
imp 2977 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
imp 453 3001
imp 2970 3002
imp 449 3003
all 3004
spec 637 1 965
spec 636 5 3006
spec 3005 112 3007
spec 2967 17 3008
mp 330 3009 965
mp 2925 3010 965
= 2707 17
imp 3012 89
all 3013
imp 3014 89
= 113 2706
imp 3016 89
all 3017
imp 3018 89
+ 605 127
= 128 3020
imp 3021 89
all 3022
imp 3023 89
+ 3020 1
= 3025 5
imp 3026 89
all 3027
imp 3028 89
imp 3029 721
imp 3024 3030
= 2754 17
imp 3032 89
all 3033
imp 3034 89
imp 108 2758
imp 3035 3036
all 3037
spec 125 17 965
spec 3038 2692 3039
spec 3031 5 3040
+ 17 454
= 3042 2692
spec 3017 454 965
+ 1 112
= 113 3045
spec 15 17 965
spec 3046 454 3047
mp 3043 3044 3048
intro 3049
mp 3019 3041 3050
mp 3015 3051 965
mp 117 3011 3052
* 970 5
s 3054
= 2317 3055
imp 3056 89
all 3057
imp 3058 89
* 1 3055
+ 3060 598
= 17 3061
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
imp 3059 3066
imp 3067 89
= 169 809
imp 3069 89
all 3070
imp 3071 89
imp 1713 250
imp 3072 3073
all 3074
all 3075
imp 3076 89
imp 3068 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
spec 3083 1 965
imp 818 2913
imp 1013 3087
all 3088
all 3089
imp 3090 89
imp 2899 3091
imp 3092 89
spec 2879 17 965
mp 2899 965 965
= 751 776
imp 3096 89
all 3097
imp 3098 89
= 454 1584
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
imp 1582 3104
imp 3105 89
= 127 1584
imp 3107 89
all 3108
imp 3109 89
imp 3110 89
imp 1582 3111
imp 3112 89
imp 3106 3113
imp 3099 3114
= 454 778
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
imp 775 3120
imp 3121 89
imp 2984 3122
imp 3072 3123
all 3124
spec 3125 5 965
spec 3115 1 3126
mp 1013 3127 965
* 388 809
s 3129
= 7 3130
imp 3131 89
all 3132
imp 3133 89
* 1 3130
+ 3135 5
= 1289 3136
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
imp 3134 3141
imp 3142 89
imp 3143 3106
imp 3099 3144
imp 1713 2984
imp 3072 3146
all 3147
spec 3148 5 965
spec 3145 1 3149
mp 1013 3150 965
mp 818 3151 965
mp 2906 3128 3152
intro 3153
intro 3154
gen 3155
gen 3156
mp 3090 3095 3157
intro 3158
mp 3093 3094 3159
intro 3160
mp 2881 3086 3161
intro 3162
intro 3163
mp 2917 965 965
intro 3165
intro 3166
mp 2919 965 3167
intro 3168
dne 3169
mp 2917 3164 3170
intro 3171
intro 3095
intro 3173
mp 2919 965 3174
intro 3175
dne 3176
mp 2899 3172 3177
intro 3178
mp 2920 3179 965
mp 3085 965 3180
intro 3181
gen 3182
mp 2922 3053 3183
intro 3184
dne 3185
mp 2884 965 3186
intro 3187
gen 3188
mp 2753 2856 3189
intro 3190
dne 3191
intro 3192
mp 2697 965 965
intro 3194
intro 3195
mp 2699 965 3196
intro 3197
dne 3198
mp 2697 3193 3199
intro 3200
mp 2691 965 965
intro 3202
intro 3203
mp 2699 965 3204
intro 3205
dne 3206
mp 2691 3201 3207
intro 3208
mp 2700 965 965
intro 3210
intro 3211
mp 2702 965 3212
intro 3213
dne 3214
mp 2700 3209 3215
intro 3216
mp 334 965 965
intro 3218
intro 3219
mp 2702 965 3220
intro 3221
dne 3222
mp 334 3217 3223
intro 3224
mp 2703 3225 965
mp 2747 965 3226
intro 3227
gen 3228
mp 2705 2722 3229
intro 3230
dne 3231
gen 3232
gen 3233
gen 3234
gen 3235
mp 802 2688 3236
intro 3237
= 169 127
imp 3239 89
all 3240
imp 3241 89
imp 785 2913
imp 3242 3243
all 3244
all 3245
imp 3246 89
all 3247
imp 3248 89
imp 369 3249
all 3250
= 25 17
imp 3252 89
all 3253
imp 3254 89
spec 3250 5 965
spec 92 5 965
mp 3255 3256 3257
intro 3258
= 169 647
imp 3260 89
all 3261
imp 3262 89
imp 3263 3243
all 3264
all 3265
imp 3266 89
all 3267
imp 3268 89
imp 509 3269
imp 3250 3270
all 3271
= 2 17
imp 3273 89
all 3274
imp 3275 89
imp 235 737
all 3277
all 3278
imp 3279 89
all 3280
imp 3281 89
imp 3276 3282
ind 3250
= 0 243
imp 3285 89
all 3286
imp 3287 89
imp 3288 89
imp 241 3289
imp 3290 89
imp 1188 3291
imp 235 3292
all 3293
all 3294
spec 3280 0 965
= 169 17
imp 3297 89
all 3298
imp 3299 89
spec 181 5 965
= 751 0
imp 3302 89
all 3303
imp 3304 89
imp 97 1547
imp 3305 3306
= 648 17
imp 3308 89
all 3309
imp 3310 89
= 648 5
imp 3312 89
all 3313
imp 3314 89
imp 108 3315
imp 3311 3316
all 3317
spec 125 6 965
spec 3318 0 3319
spec 3307 5 3320
mp 235 3321 965
spec 97 5 965
mp 3276 3322 3323
mp 3300 3301 3324
intro 3325
dne 3326
intro 3327
intro 3328
gen 3329
gen 3330
mp 3295 3296 3331
intro 3332
intro 3333
mp 3283 3284 3334
mp 369 965 965
= 169 649
imp 3337 89
all 3338
imp 3339 89
imp 818 621
imp 3340 3341
all 3342
all 3343
imp 3344 89
all 3345
imp 3346 89
imp 1591 89
all 3348
imp 785 89
all 3350
imp 3351 89
= 809 243
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
imp 241 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
all 3362
spec 425 454 965
spec 3363 127 3364
spec 3352 5 3365
imp 1690 2991
imp 863 3367
all 3368
all 3369
imp 3370 89
all 3371
imp 3372 89
* 647 454
s 3374
= 169 3375
imp 3376 89
all 3377
imp 3378 89
* 1 3375
+ 3380 17
= 5 3381
imp 3382 89
all 3383
imp 3384 89
imp 3385 89
imp 3379 3386
imp 3387 89
imp 3122 2991
imp 769 3389
all 3390
all 3391
imp 3392 89
imp 3388 3393
imp 3394 89
imp 3395 89
all 3396
= 216 454
imp 3398 89
all 3399
imp 3400 89
= 59 598
imp 3402 89
all 3403
imp 3404 89
imp 2762 3405
imp 334 3406
all 3407
* 649 598
s 3409
= 169 3410
imp 3411 89
all 3412
imp 3413 89
* 1 3410
+ 3415 17
= 5 3416
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
imp 3414 3421
imp 3422 89
= 598 811
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
imp 808 3428
imp 3429 89
= 112 811
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
imp 808 3435
imp 3436 89
imp 3430 3437
imp 1013 3438
all 3439
all 3440
imp 3441 89
imp 3423 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 2762 3447
imp 3408 3448
imp 3401 3449
= 216 598
imp 3451 89
all 3452
imp 3453 89
imp 369 1334
imp 334 3455
all 3456
= 5 2490
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
imp 2489 3462
imp 3463 89
= 605 1683
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
imp 1681 3469
imp 3470 89
= 112 1683
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
imp 1681 3476
imp 3477 89
imp 3471 3478
imp 597 3479
all 3480
all 3481
imp 3482 89
imp 3464 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
imp 2929 3488
imp 3457 3489
imp 3454 3490
all 3491
= 776 607
imp 3493 89
all 3494
imp 3495 89
imp 3496 89
imp 604 3497
imp 3498 89
imp 3499 621
imp 597 3500
all 3501
all 3502
imp 3503 89
imp 593 3504
imp 3505 89
imp 3506 89
all 3507
imp 3508 89
imp 369 3509
imp 586 3510
imp 579 3511
all 3512
all 3513
spec 637 5 965
spec 3514 112 3515
spec 3492 17 3516
spec 3450 1 3517
mp 449 3518 965
= 8 605
imp 3520 89
all 3521
imp 3522 89
imp 3523 3405
imp 334 3524
spec 3525 1 965
mp 334 3526 965
= 128 598
imp 3528 89
all 3529
imp 3530 89
= 25 454
imp 3532 89
all 3533
imp 3534 89
imp 2758 108
imp 3535 3536
spec 125 1 965
spec 124 112 3538
spec 3537 454 3539
mp 453 3540 965
mp 3531 3541 965
mp 2929 3527 3542
intro 3543
intro 3544
gen 3545
mp 461 3519 3546
= 2781 127
imp 3548 89
all 3549
imp 3550 89
imp 2801 108
imp 1854 3552
spec 124 598 3538
spec 3553 112 3554
* 647 605
s 3556
= 7 3557
imp 3558 89
all 3559
imp 3560 89
* 1 3557
+ 3562 5
= 776 3563
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
imp 3561 3568
imp 3569 89
= 8 776
imp 3571 89
all 3572
imp 3573 89
imp 3570 3574
= 8 809
imp 3576 89
all 3577
imp 3578 89
imp 818 3579
all 3580
= 8 1289
imp 3582 89
all 3583
imp 3584 89
imp 2478 3585
all 3586
all 3587
spec 642 598 965
spec 3588 454 3589
spec 3581 17 3590
spec 3575 1 3591
mp 1591 3592 965
mp 3523 3555 3593
mp 3551 3594 965
mp 453 3547 3595
imp 1713 3437
imp 974 3597
all 3598
all 3599
imp 3600 89
all 3601
imp 3602 89
spec 3601 1 965
= 5 454
imp 3605 89
= 751 605
imp 3607 89
all 3608
imp 3609 89
= 598 2616
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
imp 2615 3615
imp 3616 89
= 127 2616
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
imp 2615 3622
imp 3623 89
imp 3617 3624
imp 3610 3625
= 454 1683
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
imp 1681 3631
imp 3632 89
imp 3471 3633
imp 1482 3634
all 3635
spec 3636 5 965
spec 3626 1 3637
mp 769 3638 965
* 388 1289
s 3640
= 7 3641
imp 3642 89
all 3643
imp 3644 89
* 1 3641
+ 3646 5
= 1654 3647
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
imp 3645 3652
imp 3653 89
imp 3654 3617
imp 3610 3655
imp 1737 3471
imp 1482 3657
all 3658
spec 3659 5 965
spec 3656 1 3660
mp 769 3661 965
mp 1690 3662 965
mp 3122 3639 3663
intro 3664
= 25 598
imp 3666 89
all 3667
imp 3668 89
spec 1858 454 1859
spec 1865 454 1866
mp 863 3671 965
mp 3669 3670 3672
mp 3606 3673 965
mp 769 3665 3674
mp 2991 965 3675
intro 3676
* 6 776
s 3678
= 169 3679
imp 3680 89
all 3681
imp 3682 89
* 1 3679
+ 3684 17
= 127 3685
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
imp 3683 3690
imp 3691 89
subst 263 5 454 965 1919
* 859 809
s 3694
= 7 3695
imp 3696 89
all 3697
imp 3698 89
* 1 3695
+ 3700 5
= 1289 3701
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
imp 3699 3706
imp 3707 89
* 970 776
s 3709
= 7 3710
imp 3711 89
all 3712
imp 3713 89
* 1 3710
+ 3715 5
= 127 3716
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
imp 3714 3721
imp 3722 89
= 648 3695
imp 3724 89
all 3725
imp 3726 89
+ 3700 127
= 1289 3728
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
imp 3727 3733
imp 3734 89
* 970 1289
s 3736
= 1344 3737
imp 3738 89
all 3739
imp 3740 89
* 1 3737
+ 3742 454
= 1654 3743
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
imp 3741 3748
imp 3749 89
= 7 3737
imp 3751 89
all 3752
imp 3753 89
+ 3742 5
= 1654 3755
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
imp 3754 3760
imp 3761 89
= 127 1
imp 3762 3763
imp 3750 3764
* 1139 1654
s 3766
= 169 3767
imp 3768 89
all 3769
imp 3770 89
* 1 3767
+ 3772 17
= 1670 3773
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
imp 3771 3778
imp 3779 89
= 7 3767
imp 3781 89
all 3782
imp 3783 89
+ 3772 5
= 1670 3785
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
imp 3784 3790
imp 3791 89
imp 3792 104
imp 3780 3793
all 3794
* 388 1670
s 3796
= 169 3797
imp 3798 89
all 3799
imp 3800 89
* 1 3797
+ 3802 17
= 1768 3803
imp 3804 89
all 3805
imp 3806 89
imp 3807 89
imp 3801 3808
imp 3809 89
= 7 3797
imp 3811 89
all 3812
imp 3813 89
+ 3802 5
= 1768 3815
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
imp 3814 3820
imp 3821 89
imp 3822 104
imp 3810 3823
all 3824
all 3825
= 1789 548
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
imp 546 3831
imp 3832 89
= 1789 703
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
imp 702 3838
imp 3839 89
imp 3840 104
imp 3833 3841
all 3842
all 3843
all 3844
spec 716 809 965
spec 3845 776 3846
spec 3826 454 3847
spec 3795 112 3848
spec 3765 1 3849
mp 3735 3850 965
mp 3708 3851 965
subst 3723 112 1 3852 965
intro 3853
* 6 1289
s 3855
= 169 3856
imp 3857 89
all 3858
imp 3859 89
* 1 3856
+ 3861 17
= 1654 3862
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
imp 3860 3867
imp 3868 89
refl 454
law 3870
subst 1335 454 5 3693 3871
subst 3869 5 454 3872 965
mp 3708 3854 3873
subst 3692 454 5 3693 3874
mp 2991 965 3875
intro 3876
mp 3606 3677 3877
intro 3878
dne 3879
intro 3880
intro 3881
gen 3882
gen 3883
mp 3370 3604 3884
intro 3885
intro 3886
mp 3392 965 965
intro 3888
intro 3889
mp 3394 965 3890
intro 3891
dne 3892
mp 3392 3887 3893
intro 3894
mp 3388 965 965
intro 3896
intro 3897
mp 3394 965 3898
intro 3899
dne 3900
mp 3388 3895 3901
intro 3902
mp 3395 3903 965
mp 3603 965 3904
intro 3905
gen 3906
mp 3397 3596 3907
intro 3908
dne 3909
mp 3373 965 3910
intro 3911
gen 3912
mp 3349 3366 3913
intro 3914
dne 3915
mp 3347 965 3916
intro 3917
gen 3918
mp 3248 3336 3919
intro 3920
dne 3921
intro 3922
= 25 168
imp 3924 89
all 3925
imp 3926 89
imp 186 108
imp 3927 3928
spec 124 193 3538
spec 3929 17 3930
spec 102 1 965
mp 102 3931 3932
mp 509 3933 965
mp 369 3923 3934
intro 3935
intro 3936
gen 3937
mp 3272 3335 3938
mp 3251 3259 3939
intro 3940
intro 3941
intro 3942
gen 3943
gen 3944
gen 3945
gen 3946
mp 750 3238 3947
intro 3948
+ 556 5
= 3950 454
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
imp 702 3955
imp 3956 89
+ 556 17
= 3958 454
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
imp 546 3963
imp 3964 89
= 751 3375
imp 3966 89
all 3967
imp 3968 89
* 3375 1
+ 3970 112
= 3971 598
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
imp 3969 3976
imp 3977 89
= 7 3375
imp 3979 89
all 3980
imp 3981 89
+ 3970 5
= 3983 598
imp 3984 89
all 3985
imp 3986 89
imp 3987 89
imp 3982 3988
imp 3989 89
imp 3990 1855
imp 3978 3991
* 3410 1
+ 3993 17
= 3994 605
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
imp 3414 3999
imp 4000 89
= 7 3410
imp 4002 89
all 4003
imp 4004 89
+ 3993 5
= 4006 605
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
imp 4005 4011
imp 4012 89
imp 4013 104
imp 4001 4014
all 4015
= 673 776
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
imp 672 4021
imp 4022 89
= 394 776
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
imp 392 4028
imp 4029 89
imp 4030 104
imp 4023 4031
all 4032
all 4033
spec 692 127 965
spec 4034 236 4035
spec 4016 5 4036
spec 3992 1 4037
+ 3380 5
= 598 4039
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
imp 3982 4044
imp 4045 89
imp 4046 3990
* 600 1
+ 4048 5
= 4049 605
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
imp 604 4054
imp 4055 89
imp 614 4056
all 4057
= 776 243
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
imp 241 4063
imp 4064 89
= 408 776
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
imp 241 4070
imp 4071 89
imp 4065 4072
all 4073
all 4074
spec 697 127 965
spec 4075 112 4076
spec 4058 17 4077
spec 4047 5 4078
mp 555 4079 965
mp 3965 4038 4080
spec 4047 1 4078
mp 710 4082 965
mp 3957 4081 4083
intro 4084
intro 4085
gen 4086
gen 4087
gen 4088
gen 4089
gen 4090
mp 717 3949 4091
intro 4092
mp 241 965 965
intro 4094
intro 4095
mp 249 965 4096
intro 4097
dne 4098
mp 241 965 4099
mp 247 965 965
intro 4101
intro 4102
mp 249 965 4103
intro 4104
dne 4105
spec 3960 1 965
* 514 5
+ 4108 17
= 4109 1
= 1 454
refl 127
law 4112
subst 4111 127 243 965 4113
= 4109 42
= 556 547
spec 66 237 965
spec 4116 1 4117
refl 408
law 4119
subst 4115 407 242 4118 4120
subst 4110 243 127 4114 4121
mp 409 4107 4122
intro 4123
mp 3962 965 4124
intro 4125
gen 4126
mp 246 4106 4127
intro 4128
dne 4129
mp 412 4100 4130
intro 4131
intro 4132
gen 4133
gen 4134
gen 4135
gen 4136
mp 698 4093 4137
intro 4138
imp 659 89
all 4140
= 112 17
+ 654 17
= 655 4143
+ 1 127
= 4145 3045
= 127 112
imp 4146 4147
+ 1 454
= 4149 13
= 454 5
imp 4150 4151
all 4152
spec 46 112 965
spec 4153 17 4154
spec 4148 654 4155
* 649 17
+ 4157 127
= 4158 1
= 598 1
* 649 1
+ 4161 112
+ 4157 112
= 4162 4163
imp 369 1855
imp 121 4165
spec 214 5 965
spec 4166 1 4167
= 751 649
imp 4169 89
all 4170
imp 4171 89
= 648 859
imp 4173 89
all 4174
imp 4175 89
+ 1017 112
= 4177 598
+ 4161 127
= 4179 598
imp 4180 204
imp 4178 4181
imp 4176 4182
= 1344 970
imp 4184 89
all 4185
imp 4186 89
+ 2857 127
= 4188 605
* 859 1
+ 4190 454
= 4191 605
imp 4192 204
imp 4189 4193
imp 4187 4194
all 4195
= 2317 1139
imp 4197 89
all 4198
imp 4199 89
+ 3054 454
= 4201 776
* 970 1
+ 4203 17
= 4204 776
imp 4205 204
imp 4202 4206
imp 4200 4207
all 4208
all 4209
= 648 1217
imp 4211 89
all 4212
imp 4213 89
* 1139 5
+ 4215 112
= 4216 809
* 1139 1
+ 4218 17
= 4219 809
imp 4220 204
imp 4217 4221
imp 4214 4222
all 4223
all 4224
all 4225
= 655 1289
= 658 1289
imp 4228 204
imp 4227 4229
imp 653 4230
all 4231
all 4232
all 4233
all 4234
spec 667 454 965
spec 4235 127 4236
spec 4226 17 4237
spec 4210 112 4238
spec 4196 1 4239
spec 4183 5 4240
mp 4172 4241 965
mp 659 4242 965
mp 656 4243 965
mp 108 4168 4244
= 1344 859
imp 4246 89
all 4247
imp 4248 89
= 4158 598
= 4162 598
imp 4251 369
imp 4250 4252
imp 4249 4253
= 2317 970
imp 4255 89
all 4256
imp 4257 89
+ 2857 454
= 4259 605
+ 4190 127
= 4261 605
imp 4262 204
imp 4260 4263
imp 4258 4264
all 4265
= 1985 1139
imp 4267 89
all 4268
imp 4269 89
+ 3054 598
= 4271 776
imp 4272 4206
imp 4270 4273
all 4274
all 4275
spec 4226 112 4237
spec 4276 17 4277
spec 4266 5 4278
spec 4254 1 4279
mp 653 4280 965
mp 656 4281 965
mp 659 4282 965
mp 204 4245 4283
subst 263 5 1 4284 1919
refl 1
law 4286
subst 1878 1 5 4285 4287
refl 4143
law 4289
subst 4164 5 1 4288 4290
= 1 4177
refl 658
law 4293
subst 4292 658 454 965 4294
subst 4160 658 4143 4291 4295
subst 4159 454 4143 4296 965
mp 4144 4156 4297
mp 4142 965 4298
intro 4299
gen 4300
mp 4141 965 4301
intro 4302
dne 4303
mp 37 965 4304
intro 4305
gen 4306
mp 676 965 4307
intro 4308
dne 4309
intro 4310
mp 684 965 965
intro 4312
intro 4313
mp 686 965 4314
intro 4315
dne 4316
mp 684 4311 4317
intro 4318
mp 392 965 965
intro 4320
intro 4321
mp 686 965 4322
intro 4323
dne 4324
mp 392 4319 4325
intro 4326
mp 687 4327 965
intro 4328
mp 677 965 965
intro 4330
intro 4331
mp 679 965 4332
intro 4333
dne 4334
mp 677 4329 4335
intro 4336
mp 672 965 965
intro 4338
intro 4339
mp 679 965 4340
intro 4341
dne 4342
mp 672 4337 4343
intro 4344
mp 680 4345 965
intro 4346
intro 4347
gen 4348
gen 4349
gen 4350
gen 4351
mp 693 4139 4352
intro 4353
s 4158
+ 4355 1
= 4356 4158
imp 4357 89
all 4358
imp 4359 89
spec 181 655 965
+ 4177 1
= 4362 4158
imp 4363 89
all 4364
imp 4365 89
= 4356 4177
imp 4367 89
all 4368
imp 4369 89
* 859 112
+ 4371 454
s 4372
+ 4373 1
* 859 17
+ 4375 127
= 4374 4376
imp 4377 89
all 4378
imp 4379 89
+ 4376 1
= 4381 5
imp 4382 89
all 4383
imp 4384 89
= 4374 5
imp 4386 89
all 4387
imp 4388 89
imp 4385 4389
imp 4380 4390
* 970 127
+ 4392 598
s 4393
+ 4394 1
= 4395 17
imp 4396 89
all 4397
imp 4398 89
= 4395 5
imp 4400 89
all 4401
imp 4402 89
imp 108 4403
imp 4399 4404
all 4405
s 655
spec 125 4407 965
spec 4406 658 4408
spec 4391 655 4409
+ 4157 649
+ 4411 1
= 4412 4177
imp 4413 89
all 4414
imp 4415 89
= 4356 4411
imp 4417 89
all 4418
imp 4419 89
+ 4371 859
= 4374 4421
imp 4422 89
all 4423
imp 4424 89
+ 4421 1
= 4426 5
imp 4427 89
all 4428
imp 4429 89
imp 4430 4389
imp 4425 4431
+ 654 647
spec 4406 4433 4408
spec 4432 658 4434
+ 4157 647
+ 4436 1
= 4437 4411
imp 4438 89
all 4439
imp 4440 89
= 4356 4436
imp 4442 89
all 4443
imp 4444 89
+ 4371 649
= 4374 4446
imp 4447 89
all 4448
imp 4449 89
+ 4446 1
= 4451 5
imp 4452 89
all 4453
imp 4454 89
imp 4455 4389
imp 4450 4456
+ 654 388
spec 4406 4458 4408
spec 4457 4433 4459
= 4407 4458
= 4355 1
imp 4462 4389
spec 110 4407 965
spec 4463 4458 4464
= 1 4436
addS 654 112
law 4467
refl 4458
law 4469
subst 4466 4458 4407 4468 4470
mp 4461 4465 4471
mp 4445 4460 4472
+ 4157 1
= 4474 4157
imp 4475 89
all 4476
imp 4477 89
+ 4371 1
= 4479 4371
imp 4480 89
all 4481
imp 4482 89
= 1344 5
imp 4484 89
all 4485
imp 4486 89
+ 4371 5
= 4451 4488
imp 4489 89
all 4490
imp 4491 89
imp 4487 4492
imp 4483 4493
+ 4392 1
= 4495 4392
imp 4496 89
all 4497
imp 4498 89
+ 4392 17
+ 4500 1
+ 4392 5
= 4501 4502
imp 4503 89
all 4504
imp 4505 89
imp 108 4506
imp 4499 4507
all 4508
+ 2099 1
= 4510 112
imp 4511 89
all 4512
imp 4513 89
+ 2099 17
+ 4515 1
= 4516 135
imp 4517 89
all 4518
imp 4519 89
imp 108 4520
imp 4514 4521
all 4522
all 4523
spec 144 654 965
spec 4524 654 4525
spec 4509 388 4526
spec 4494 647 4527
spec 92 654 965
mp 4478 4528 4529
mp 653 4530 965
mp 4441 4473 4531
mp 4420 4435 4532
+ 1017 1
= 4534 4177
imp 4535 89
all 4536
imp 4537 89
= 4412 1017
imp 4539 89
all 4540
imp 4541 89
= 4426 4375
imp 4543 89
all 4544
imp 4545 89
+ 4375 1
= 4547 5
imp 4548 89
all 4549
imp 4550 89
imp 4551 4430
imp 4546 4552
+ 4392 970
+ 4554 1
= 4555 17
imp 4556 89
all 4557
imp 4558 89
= 4555 5
imp 4560 89
all 4561
imp 4562 89
imp 108 4563
imp 4559 4564
all 4565
spec 125 4433 965
spec 4566 657 4567
spec 4553 658 4568
* 649 168
+ 4570 1
= 4571 1017
imp 4572 89
all 4573
imp 4574 89
= 4412 4570
imp 4576 89
all 4577
imp 4578 89
* 859 388
= 4426 4580
imp 4581 89
all 4582
imp 4583 89
+ 4580 1
= 4585 5
imp 4586 89
all 4587
imp 4588 89
imp 4589 4430
imp 4584 4590
* 647 6
spec 4566 4592 4567
spec 4591 657 4593
= 4433 4592
= 4411 1
imp 4596 4430
spec 110 4433 965
spec 4597 4592 4598
= 1 4570
mulS 647 5
law 4601
refl 4592
law 4603
subst 4600 4592 4433 4602 4604
mp 4595 4599 4605
mp 4579 4594 4606
= 1344 649
imp 4608 89
all 4609
imp 4610 89
= 2317 859
imp 4612 89
all 4613
imp 4614 89
= 4585 2857
imp 4616 89
all 4617
imp 4618 89
imp 1547 4619
imp 4615 4620
= 1985 970
imp 4622 89
all 4623
imp 4624 89
* 970 17
+ 4626 1
= 4627 3054
imp 4628 89
all 4629
imp 4630 89
imp 108 4631
imp 4625 4632
all 4633
= 1998 112
imp 4635 89
all 4636
imp 4637 89
* 1139 17
+ 4639 1
= 4640 148
imp 4641 89
all 4642
imp 4643 89
imp 108 4644
imp 4638 4645
all 4646
all 4647
spec 157 647 965
spec 4648 647 4649
spec 4634 6 4650
spec 4621 1 4651
spec 92 647 965
mp 4611 4652 4653
mp 186 4654 965
mp 4575 4607 4655
mp 4542 4569 4656
= 658 658
spec 4536 17 965
mp 4658 4659 4294
intro 4660
mp 4538 4657 4661
mp 4416 4533 4662
mp 4370 4410 4663
= 658 655
= 4177 1
imp 4666 4385
spec 110 658 965
spec 4667 655 4668
= 1 4158
refl 655
law 4671
subst 4670 655 454 965 4672
subst 4666 454 655 4673 965
mp 4665 4669 4674
mp 4366 4664 4675
mp 4360 4361 4676
intro 4677
imp 204 89
spec 645 1 965
spec 644 5 4680
mp 4679 4681 965
mp 186 4678 4682
intro 4683
dne 4684
intro 4685
intro 4686
intro 4687
gen 4688
gen 4689
gen 4690
gen 4691
gen 4692
gen 4693
mp 668 4354 4694
intro 4695
imp 1878 89
spec 210 1 965
spec 209 5 4698
imp 377 369
spec 206 5 965
spec 4700 1 4701
mp 200 4702 965
mp 204 4699 4703
imp 1855 121
spec 110 5 965
spec 4705 1 4706
subst 1878 1 5 965 4287
mp 104 4707 4708
mp 108 965 4709
intro 4710
mp 4697 4704 4711
intro 4712
gen 4713
gen 4714
mp 646 4696 4715
intro 4716
+ 5 242
= 4718 127
spec 3533 242 965
* 5 514
+ 17 4721
= 4722 1
= 25 42
spec 15 5 965
spec 4724 242 4725
subst 4723 243 127 4114 4726
mp 4719 4720 4727
intro 4728
mp 3535 965 4729
intro 4730
gen 4731
mp 246 4106 4732
intro 4733
dne 4734
intro 4735
gen 4736
gen 4737
gen 4738
gen 4739
mp 643 4717 4740
intro 4741
= 7 127
imp 4743 89
all 4744
imp 4745 89
* 6 454
s 4747
* 4748 1
* 3375 17
s 4750
= 4749 4751
imp 4752 89
all 4753
imp 4754 89
imp 4746 4755
all 4756
imp 4757 89
all 4758
imp 204 458
imp 334 4760
all 4761
* 6 598
s 4763
* 4764 1
* 1578 17
s 4766
= 4765 4767
imp 4768 89
all 4769
imp 4770 89
imp 509 4771
all 4772
imp 4773 89
all 4774
imp 4775 89
imp 4762 4776
imp 449 4777
spec 528 17 965
spec 4778 5 4779
mp 579 4780 965
mp 586 4781 965
+ 3380 112
= 5 4783
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
imp 3969 4788
imp 4789 89
imp 785 2991
imp 769 4791
all 4792
all 4793
imp 4794 89
imp 4790 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
s 4108
* 513 454
+ 4802 17
* 4801 4803
+ 454 4804
= 4805 548
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
imp 546 4810
imp 4811 89
* 3410 112
s 4813
* 3409 605
+ 4815 127
* 4814 4816
+ 605 4817
= 4818 607
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
imp 604 4823
imp 4824 89
imp 614 4825
imp 597 4826
all 4827
all 4828
imp 4829 89
imp 4812 4830
imp 4831 89
s 407
* 236 127
+ 4834 5
* 4833 4835
+ 127 4836
spec 4798 4837 965
= 25 513
imp 4839 89
all 4840
imp 4841 89
imp 121 1864
spec 175 5 965
spec 4843 236 4844
= 128 513
imp 4846 89
all 4847
imp 4848 89
= 25 127
imp 4850 89
all 4851
imp 4852 89
= 113 454
imp 4854 89
all 4855
imp 4856 89
imp 2758 121
imp 4857 4858
= 128 17
imp 4860 89
all 4861
imp 4862 89
imp 108 721
imp 4863 4864
all 4865
spec 125 5 965
spec 4866 112 4867
spec 4859 236 4868
mp 4853 4869 965
+ 1439 1
= 4871 513
imp 4872 89
all 4873
imp 4874 89
= 128 1439
imp 4876 89
all 4877
imp 4878 89
* 51 454
= 2754 4880
imp 4881 89
all 4882
imp 4883 89
+ 4880 1
= 4885 5
imp 4886 89
all 4887
imp 4888 89
imp 4889 2758
imp 4884 4890
= 2766 17
imp 4892 89
all 4893
imp 4894 89
imp 108 2770
imp 4895 4896
all 4897
spec 125 112 965
spec 4898 1416 4899
spec 4891 236 4900
= 112 1416
imp 3763 2758
spec 110 112 965
spec 4903 1416 4904
= 1 1439
spec 56 112 965
refl 1416
law 4908
subst 4906 1416 112 4907 4909
mp 4902 4905 4910
mp 4879 4901 4911
= 128 127
imp 4913 89
all 4914
imp 4915 89
= 216 388
imp 4917 89
all 4918
imp 4919 89
= 216 647
imp 4921 89
all 4922
imp 4923 89
= 4885 654
imp 4925 89
all 4926
imp 4927 89
imp 2758 4928
imp 4924 4929
= 216 649
imp 4931 89
all 4932
imp 4933 89
+ 1454 1
= 4935 1017
imp 4936 89
all 4937
imp 4938 89
imp 108 4939
imp 4934 4940
all 4941
= 4935 148
imp 4943 89
all 4944
imp 4945 89
imp 108 4946
imp 579 4947
all 4948
all 4949
spec 157 51 965
spec 4950 168 4951
spec 4942 112 4952
spec 4930 112 4953
spec 325 17 965
mp 4920 4954 4955
spec 92 112 965
mp 4916 4956 4957
mp 4875 4912 4958
mp 4849 4870 4959
mp 4842 4845 4960
mp 546 965 4961
* 1 4835
+ 4963 127
* 4964 237
+ 4965 5
= 4837 4966
spec 4807 4964 965
s 556
* 4969 4803
+ 454 4970
* 1 4803
+ 4972 454
* 4973 514
+ 4974 17
= 4971 4975
s 3970
* 3374 598
+ 4978 5
* 4977 4979
+ 598 4980
* 1 4979
+ 4982 598
* 4983 3375
+ 4984 5
= 4981 4985
all 4986
s 3993
* 3409 17
+ 4989 5
* 4988 4990
+ 17 4991
* 1 4990
+ 4993 17
* 4994 3410
+ 4995 5
= 4992 4996
all 4997
all 4998
spec 541 236 965
spec 4999 127 5000
spec 4987 5 5001
spec 4976 1 5002
mp 4967 4968 5003
intro 5004
mp 4809 4962 5005
intro 5006
mp 4812 965 5007
= 4048 4817
imp 5009 89
all 5010
imp 5011 89
* 2453 1
= 5013 5
imp 5014 89
all 5015
imp 5016 89
+ 776 5
= 5018 2490
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
imp 2489 5023
imp 5024 89
imp 5017 5025
imp 2497 5026
+ 4978 112
* 4751 5028
= 169 2499
imp 5030 89
all 5031
imp 5032 89
+ 2504 17
= 809 5034
imp 5035 89
all 5036
imp 5037 89
imp 5038 89
imp 5033 5039
imp 5040 89
* 2499 1
= 5042 5
imp 5043 89
all 5044
imp 5045 89
+ 809 5
= 5047 5034
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
imp 5033 5052
imp 5053 89
imp 5046 5054
imp 5041 5055
all 5056
= 169 3130
imp 5058 89
all 5059
imp 5060 89
+ 3135 17
= 1289 5062
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
imp 5061 5067
imp 5068 89
* 3130 1
= 5070 5
imp 5071 89
all 5072
imp 5073 89
+ 1289 5
= 5075 5062
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
imp 5061 5080
imp 5081 89
imp 5074 5082
imp 5069 5083
all 5084
all 5085
= 1654 548
imp 5087 89
all 5088
imp 5089 89
imp 5090 89
imp 546 5091
imp 5092 89
+ 1654 5
= 5094 548
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
imp 546 5099
imp 5100 89
imp 560 5101
imp 5093 5102
all 5103
all 5104
all 5105
spec 574 598 965
spec 5106 454 5107
spec 5086 5 5108
spec 5057 1 5109
spec 5027 5029 5110
mp 614 5111 965
= 4048 4814
imp 5113 89
all 5114
imp 5115 89
* 859 605
s 5117
* 5118 127
s 5119
= 5013 5120
imp 5121 89
all 5122
imp 5123 89
* 5120 5
= 5013 5125
imp 5126 89
all 5127
imp 5128 89
imp 5124 5129
= 5042 17
imp 5131 89
all 5132
imp 5133 89
= 5042 69
imp 5135 89
all 5136
imp 5137 89
imp 5134 5138
all 5139
spec 354 4748 965
spec 5140 4751 5141
spec 5130 5028 5142
= 7 598
imp 5144 89
all 5145
imp 5146 89
* 6 605
s 5148
* 5149 1
= 5150 5120
imp 5151 89
all 5152
imp 5153 89
imp 5147 5154
spec 5155 5 965
mp 597 5156 965
mp 5116 5143 5157
mp 5012 5112 5158
intro 5159
intro 5160
gen 5161
gen 5162
mp 4829 5008 5163
intro 5164
mp 4832 4838 5165
intro 5166
mp 4800 965 5167
intro 5168
gen 5169
mp 4759 4782 5170
intro 5171
dne 5172
intro 5173
intro 5174
intro 5175
gen 5176
gen 5177
gen 5178
gen 5179
mp 638 4742 5180
intro 5181
mp 546 965 965
intro 5183
intro 5184
mp 554 965 5185
intro 5186
dne 5187
mp 546 965 5188
mp 552 965 965
intro 5190
intro 5191
mp 554 965 5192
intro 5193
dne 5194
+ 598 17
= 5196 4783
imp 5197 89
all 5198
imp 5199 89
= 3970 17
imp 5201 89
all 5202
+ 605 112
+ 3415 127
= 5204 5205
imp 5206 89
all 5207
imp 5208 89
* 8 3375
+ 5210 112
= 5196 5211
spec 5207 8 965
* 18 3410
+ 5214 127
= 3045 5215
* 5 3375
+ 5217 112
= 1 605
refl 598
law 5220
subst 5219 598 5218 965 5221
* 17 3410
+ 5223 127
+ 5224 1
= 5225 5215
* 3410 5
= 1 5227
refl 3970
law 5229
subst 5228 3970 17 965 5230
refl 17
law 5232
subst 1048 17 3970 5231 5233
+ 5224 5227
= 5235 1
* 127 454
* 1 5237
* 1 454
* 5 5237
* 5 454
+ 5241 112
+ 5240 5242
+ 5 5243
+ 5239 5244
+ 5238 5245
+ 1 5246
= 1 5215
= 5215 1
+ 5240 5241
+ 5 5250
+ 5239 5251
+ 5238 5252
+ 1 5253
+ 5254 112
* 454 598
* 5 5256
* 5 598
* 17 5256
* 17 598
+ 5259 5260
+ 17 5261
+ 5258 5262
+ 5257 5263
+ 5 5264
+ 5265 127
= 5266 1
+ 5253 112
+ 1 5268
+ 5264 127
+ 5 5270
= 5271 8
= 5270 1
+ 5252 112
+ 5238 5274
+ 5263 127
+ 5257 5276
+ 5257 1
= 5277 5278
= 5276 1
+ 5251 112
+ 5239 5281
+ 5262 127
+ 5258 5283
+ 5258 1
= 5284 5285
= 5283 1
+ 5250 112
+ 5 5288
+ 5261 127
+ 17 5290
= 5291 25
+ 5261 1
+ 5260 1
+ 5259 5294
= 5293 5295
* 598 605
* 112 5297
+ 5298 5
+ 5299 1
+ 5298 8
= 5300 5301
all 5302
spec 23 5240 965
spec 5303 5241 5304
spec 5296 112 5305
refl 5289
law 5307
subst 5292 5288 5243 5306 5308
+ 5262 1
+ 17 5293
= 5310 5311
+ 112 8
= 159 5313
all 5314
spec 23 5 965
spec 5315 5250 5316
spec 5312 112 5317
subst 5287 5289 5244 5309 5318
refl 5282
law 5320
subst 5286 5281 5244 5319 5321
+ 5263 1
+ 5258 5310
= 5323 5324
* 17 605
+ 5326 5
+ 5327 1
+ 5326 8
= 5328 5329
all 5330
spec 23 5239 965
spec 5331 5251 5332
spec 5325 112 5333
subst 5280 5282 5245 5322 5334
refl 5275
law 5336
subst 5279 5274 5245 5335 5337
+ 5264 1
+ 5257 5323
= 5339 5340
* 17 5297
+ 5342 5
+ 5343 1
+ 5342 8
= 5344 5345
all 5346
spec 23 5238 965
spec 5347 5252 5348
spec 5341 112 5349
subst 5273 5275 5246 5338 5350
refl 5269
law 5352
subst 5272 5268 5246 5351 5353
+ 5265 1
+ 5 5339
= 5355 5356
spec 23 1 965
spec 22 5253 5358
spec 5357 112 5359
subst 5267 5269 5247 5354 5360
= 5215 4145
= 5214 1
+ 5237 454
+ 51 5364
* 13 5365
+ 5 17
+ 5256 598
+ 51 5368
* 5367 5369
= 5370 1
+ 5238 5239
+ 1 5372
+ 5373 5251
+ 5257 5258
+ 5 5375
+ 5376 5262
= 5377 1
+ 5372 5251
+ 1 5379
+ 5375 5262
+ 5 5381
= 5382 8
+ 5375 1
+ 5257 5285
= 5384 5385
spec 5347 5239 5348
spec 5386 5251 5387
refl 5380
law 5389
subst 5383 5379 5253 5388 5390
+ 5376 1
+ 5 5384
= 5392 5393
spec 22 5372 5358
spec 5394 5251 5395
subst 5378 5380 5254 5391 5396
* 1 5365
* 5 5365
+ 5398 5399
* 5 5369
* 17 5369
+ 5401 5402
= 5403 1
+ 5373 5399
+ 5376 5402
= 5406 5392
= 5402 1
* 5 51
* 5 5364
+ 5409 5410
* 17 51
* 17 5368
+ 5412 5413
= 5414 1
+ 5 5410
+ 17 5413
= 5417 25
+ 5256 1
* 17 5419
+ 5259 70
= 5420 5421
* 112 8
+ 148 343
= 5423 5424
all 5425
spec 74 5 965
spec 5426 5237 5427
spec 5422 454 5428
refl 5416
law 5430
subst 5418 5410 5250 5429 5431
+ 1 5413
= 5414 5433
spec 53 5 965
refl 5411
law 5436
subst 5434 5409 5 5435 5437
subst 5415 5416 5251 5432 5438
* 17 216
+ 5412 70
= 5440 5441
spec 5426 51 5427
spec 5442 5364 5443
subst 5408 5411 5251 5439 5444
refl 5405
law 5446
subst 5407 5399 5251 5445 5447
+ 1 5402
= 5403 5449
= 5401 1
* 1 5364
+ 52 5452
* 5 5368
+ 5409 5454
= 5455 1
+ 1 5452
+ 5 5454
= 5458 8
* 5 5419
+ 5257 59
= 5460 5461
spec 74 1 965
spec 73 5237 5463
spec 5462 454 5464
refl 5457
law 5466
subst 5459 5452 5372 5465 5467
+ 1 5454
= 5455 5469
spec 53 1 965
refl 5453
law 5472
subst 5470 52 1 5471 5473
subst 5456 5457 5373 5468 5474
* 5 216
+ 5409 59
= 5476 5477
spec 73 51 5463
spec 5478 5364 5479
subst 5451 5453 5373 5475 5480
refl 5400
law 5482
subst 5450 5398 5373 5481 5483
subst 5404 5405 5374 5448 5484
* 5367 1
+ 59 70
= 5486 5487
spec 80 1 965
spec 79 5 5489
spec 5488 5365 5490
subst 5371 5400 5374 5485 5491
subst 5371 5374 5254 5397 5492
* 13 3375
* 5367 3410
= 5495 5486
= 3410 1
+ 5364 51
+ 5368 51
= 5499 1
+ 51 454
+ 5237 5501
+ 5256 216
+ 51 5419
= 5503 5504
+ 5297 8
+ 5297 1
+ 5 5507
= 5506 5508
all 5509
spec 34 5237 965
spec 5510 51 5511
spec 5505 454 5512
+ 454 51
+ 5237 5514
+ 598 51
+ 5256 5516
= 5517 5419
+ 1 598
= 2766 5519
spec 15 454 965
spec 5520 51 5521
refl 5515
law 5523
subst 5518 5514 5501 5522 5524
+ 5368 1
+ 5256 2766
= 5526 5527
+ 5297 5
+ 5529 1
= 5530 5506
all 5531
spec 23 5237 965
spec 5532 454 5533
spec 5528 51 5534
subst 5500 5515 5502 5525 5535
subst 5500 5502 5365 5513 5536
s 5364
= 1 5499
+ 5364 0
s 5540
+ 5368 0
s 5542
= 5543 193
add0 5364
law 5545
refl 5541
law 5547
subst 5544 5540 5364 5546 5548
addS 5364 0
law 5550
subst 5500 5541 5538 5549 5551
refl 5498
law 5553
subst 5539 5498 5538 5552 5554
= 3410 193
= 3409 1
+ 51 127
* 5558 454
* 5501 598
= 5560 1
+ 454 5237
spec 5520 5237 5521
+ 4880 5237
* 51 598
+ 5565 5256
+ 1 5256
= 5566 5567
spec 56 454 965
refl 5564
law 5570
subst 5568 4880 454 5569 5571
* 5501 1
* 454 1
+ 55 5574
= 5573 5575
+ 51 5
* 5577 1
+ 55 59
= 5578 5579
all 5580
spec 80 51 965
spec 5581 127 5582
spec 5576 454 5583
subst 5561 5564 5562 5572 5584
subst 5561 5562 5364 5563 5585
* 1 598
= 3409 5587
= 649 1
+ 127 51
= 2754 4149
spec 15 127 965
spec 5591 51 5592
= 1 5514
= 5514 1
+ 127 0
s 5596
+ 454 0
s 5598
= 5599 193
add0 127
law 5601
refl 5597
law 5603
subst 5600 5596 127 5602 5604
addS 127 0
law 5606
subst 5595 5597 647 5605 5607
refl 5590
law 5609
subst 5594 5590 647 5608 5610
subst 5589 5590 5558 5593 5611
refl 3374
law 5613
subst 5588 647 5558 5612 5614
subst 5557 5559 5364 5586 5615
refl 3375
law 5617
subst 5556 3374 5364 5616 5618
subst 5497 5538 5498 5555 5619
subst 5497 5498 5365 5537 5620
refl 5494
law 5622
subst 5496 3375 5365 5621 5623
= 5214 3415
spec 4724 1 4725
refl 5210
law 5627
subst 5625 8 13 5626 5628
subst 5363 5494 5366 5624 5629
subst 5363 5366 5254 5493 5630
refl 5211
law 5632
subst 5362 5210 5254 5631 5633
subst 5249 5255 5247 5361 5634
subst 5248 5211 5247 5635 5633
+ 5244 5373
+ 5260 127
+ 5259 5638
+ 17 5639
+ 5640 5376
= 5641 1
+ 5239 5243
+ 5238 5643
+ 1 5644
+ 5 5645
+ 5258 5639
+ 5257 5647
+ 5 5648
+ 17 5649
= 5650 1
+ 5 5644
+ 1 5652
+ 17 5648
+ 5 5654
= 5655 8
= 5654 1
+ 5 5643
+ 5238 5658
+ 17 5647
+ 5257 5660
= 5661 5278
+ 17 5285
+ 5258 25
= 5663 5664
+ 5 113
= 5313 5666
all 5667
spec 34 5 965
spec 5668 5239 5669
spec 5665 5243 5670
refl 5659
law 5672
subst 5662 5658 5245 5671 5673
+ 17 5278
+ 5257 25
= 5675 5676
spec 5668 5238 5669
spec 5677 5643 5678
subst 5657 5659 5246 5674 5679
refl 5653
law 5681
subst 5656 5652 5246 5680 5682
spec 5668 1 5669
spec 32 5644 5684
subst 5651 5653 5247 5683 5685
+ 5243 5373
+ 5 5687
+ 5639 5376
+ 17 5689
= 5690 25
= 5689 1
+ 5239 5242
+ 5238 5693
+ 1 5694
+ 5240 5695
+ 5258 5638
+ 5257 5697
+ 5 5698
+ 5259 5699
= 5700 1
+ 5240 5694
+ 1 5702
+ 5259 5698
+ 5 5704
= 5705 8
= 5704 1
+ 5240 5693
+ 5238 5708
+ 5259 5697
+ 5257 5710
= 5711 5278
+ 5259 5285
+ 5259 1
+ 5258 5714
= 5713 5715
+ 5298 1
+ 5 5717
= 5301 5718
all 5719
spec 34 5240 965
spec 5720 5239 5721
spec 5716 5242 5722
refl 5709
law 5724
subst 5712 5708 5643 5723 5725
+ 5259 5278
+ 5257 5714
= 5727 5728
spec 5720 5238 5721
spec 5729 5693 5730
subst 5707 5709 5644 5726 5731
refl 5703
law 5733
subst 5706 5702 5644 5732 5734
+ 5259 8
+ 5 5714
= 5736 5737
spec 5720 1 5721
spec 5738 5694 5739
subst 5701 5703 5645 5735 5740
+ 5242 5373
+ 5240 5742
+ 5638 5376
+ 5259 5744
= 5745 5714
= 5744 1
+ 5239 112
+ 5238 5748
+ 1 5749
+ 5241 5750
+ 5258 127
+ 5257 5752
+ 5 5753
+ 5260 5754
= 5755 1
+ 5241 5749
+ 1 5757
+ 5260 5753
+ 5 5759
= 5760 8
= 5759 1
+ 5241 5748
+ 5238 5763
+ 5260 5752
+ 5257 5765
= 5766 5278
+ 5260 5285
+ 5258 5294
= 5768 5769
* 112 605
+ 5771 8
+ 5771 1
+ 5 5773
= 5772 5774
all 5775
spec 34 5241 965
spec 5776 5239 5777
spec 5770 112 5778
refl 5764
law 5780
subst 5767 5763 5693 5779 5781
+ 5260 5278
+ 5257 5294
= 5783 5784
spec 5776 5238 5777
spec 5785 5748 5786
subst 5762 5764 5694 5782 5787
refl 5758
law 5789
subst 5761 5757 5694 5788 5790
+ 5260 8
+ 5 5294
= 5792 5793
spec 5776 1 5777
spec 5794 5749 5795
subst 5756 5758 5695 5791 5796
+ 112 5373
+ 5241 5798
+ 127 5376
+ 5260 5800
= 5801 5294
= 5800 1
+ 112 5372
+ 1 5804
+ 127 5375
+ 5 5806
= 5807 8
= 5806 1
+ 112 5239
+ 5238 5810
+ 127 5258
+ 5257 5812
= 5813 5278
= 128 4145
spec 15 112 965
spec 5815 5239 5816
refl 5811
law 5818
subst 5814 5810 5748 5817 5819
+ 127 5278
+ 5257 128
= 5821 5822
+ 454 8
+ 5 2754
= 5824 5825
all 5826
spec 34 112 965
spec 5827 5238 5828
spec 5823 5239 5829
subst 5809 5811 5749 5820 5830
refl 5805
law 5832
subst 5808 5804 5749 5831 5833
+ 127 8
+ 5 128
= 5835 5836
spec 5827 1 5828
spec 5837 5372 5838
subst 5803 5805 5750 5834 5839
refl 5799
law 5841
subst 5802 5798 5750 5840 5842
+ 5638 1
+ 5260 128
= 5844 5845
+ 5771 5
+ 5847 1
= 5848 5772
all 5849
spec 23 5241 965
spec 5850 112 5851
spec 5846 5373 5852
subst 5747 5799 5751 5843 5853
subst 5747 5751 5695 5797 5854
refl 5743
law 5856
subst 5746 5742 5695 5855 5857
+ 5639 1
+ 5259 5844
= 5859 5860
spec 5303 5242 5304
spec 5861 5373 5862
subst 5692 5743 5696 5858 5863
subst 5692 5696 5645 5741 5864
refl 5688
law 5866
subst 5691 5687 5645 5865 5867
+ 5640 1
+ 17 5859
= 5869 5870
spec 5315 5243 5316
spec 5871 5373 5872
subst 5642 5688 5646 5868 5873
subst 5642 5646 5247 5686 5874
+ 5244 3970
+ 5640 5227
= 5877 5869
= 5227 1
* 5365 1
* 5369 5
= 5881 1
* 5364 1
+ 55 5883
* 5368 5
+ 217 5885
= 5886 1
+ 1 5883
+ 5 5885
= 5889 8
= 5885 1
* 5237 1
+ 5892 5574
* 5256 5
* 598 5
+ 5894 5895
= 5896 1
+ 5238 5574
+ 5257 5895
= 5899 5278
* 598 1
= 5901 5587
spec 66 454 965
spec 5902 1 5903
refl 5898
law 5905
subst 5900 5574 5239 5904 5906
+ 1 5895
= 5896 5908
= 5894 1
* 127 5239
* 454 5258
= 5912 1
* 1 127
* 5914 454
* 5241 1
* 5 5574
= 5916 5917
spec 86 1 965
spec 85 127 5919
spec 5918 454 5920
* 127 1
* 5922 454
* 454 5
* 5924 598
= 5925 5587
= 5574 5239
spec 66 127 965
spec 5927 1 5928
refl 5923
law 5930
subst 5926 5922 5914 5929 5931
= 1 5925
* 5924 1
* 454 59
= 5934 5935
* 5895 1
* 598 59
= 5937 5938
all 5939
spec 86 127 965
spec 5940 1 5941
spec 5936 454 5942
subst 5933 5923 5911 5943 5931
subst 5913 5923 5915 5932 5944
subst 5913 5915 5238 5921 5945
* 127 5574
* 454 5895
= 5948 5574
refl 5947
law 5950
subst 5949 5574 5239 5904 5951
* 5256 1
* 454 5901
= 5953 5954
spec 5940 454 5941
spec 5955 1 5956
subst 5910 5947 5911 5952 5957
subst 5910 5911 5238 5946 5958
refl 5893
law 5960
subst 5909 5892 5238 5959 5961
subst 5897 5898 5372 5907 5962
* 5368 1
+ 5953 5901
= 5964 5965
* 5529 1
* 5297 1
+ 5968 59
= 5967 5969
all 5970
spec 80 5237 965
spec 5971 454 5972
spec 5966 1 5973
subst 5891 5893 5372 5963 5974
refl 5888
law 5976
subst 5890 5883 5372 5975 5977
+ 1 5885
= 5886 5979
spec 56 1 965
refl 5884
law 5982
subst 5980 55 1 5981 5983
subst 5887 5888 5373 5978 5984
* 5369 1
+ 55 5964
= 5986 5987
spec 5581 5364 5582
spec 5988 1 5989
subst 5882 5884 5373 5985 5990
= 5227 64
subst 5992 3375 5365 5621 5230
subst 5879 5880 5373 5991 5993
refl 5876
law 5995
subst 5878 3970 5373 5994 5996
+ 1 5227
= 5235 5998
= 5224 1
= 5224 4145
= 5223 1
= 5223 70
refl 5217
law 6004
subst 6003 3375 5365 5621 6005
subst 6002 5399 5251 5445 6006
refl 5218
law 6008
subst 6001 5217 5251 6007 6009
subst 6000 5281 5244 5319 6010
+ 5218 3970
refl 6012
law 6013
subst 5999 5218 5244 6011 6014
subst 5236 5876 5637 5997 6015
subst 5236 5637 5247 5875 6016
subst 5236 5247 5211 5636 6017
subst 5226 3970 17 5234 6018
subst 5216 5218 598 5222 6019
mp 5212 5213 6020
intro 6021
mp 5209 965 6022
intro 6023
gen 6024
mp 5203 965 6025
intro 6026
dne 6027
mp 5200 965 6028
intro 6029
gen 6030
mp 551 5195 6031
intro 6032
dne 6033
mp 565 5189 6034
intro 6035
intro 6036
intro 6037
gen 6038
gen 6039
gen 6040
gen 6041
gen 6042
mp 575 5182 6043
intro 6044
* 127 112
+ 6046 17
* 752 6047
+ 112 6048
= 6049 1
* 5 112
* 1 6051
* 17 112
* 1 6053
* 112 112
* 17 6055
* 1 6056
+ 17 6053
+ 5 6058
+ 6057 6059
+ 6054 6060
+ 6052 6061
+ 64 6062
* 5 6047
+ 6064 112
* 6065 647
+ 6066 17
= 1 6067
= 6067 1
+ 6057 6058
+ 6054 6070
+ 6052 6071
+ 64 6072
+ 6073 5
* 5 17
* 17 127
* 5 6076
* 112 127
* 5 6078
* 127 127
* 112 6080
* 5 6081
+ 112 6078
+ 6082 6083
+ 6079 6084
+ 6077 6085
+ 6075 6086
+ 6087 17
= 6088 1
+ 6072 5
+ 64 6090
+ 6086 17
+ 6075 6092
+ 6075 1
= 6093 6094
= 6092 1
+ 6071 5
+ 6052 6097
+ 6085 17
+ 6077 6099
+ 6077 1
= 6100 6101
= 6099 1
+ 6070 5
+ 6054 6104
+ 6084 17
+ 6079 6106
+ 6079 1
= 6107 6108
= 6106 1
+ 6058 5
+ 6057 6111
+ 6083 17
+ 6082 6113
+ 6082 1
= 6114 6115
= 6113 1
+ 5 6053
+ 17 6118
+ 112 25
+ 17 113
= 6120 6121
all 5837
spec 34 17 965
spec 6123 5 6124
spec 6122 6053 6125
+ 6053 5
+ 17 6127
+ 6078 17
+ 112 6129
= 6130 113
+ 6078 1
+ 1 6078
= 6132 6133
spec 15 6053 965
spec 6134 5 6135
refl 6128
law 6137
subst 6131 6127 6118 6136 6138
+ 6083 1
+ 112 6132
= 6140 6141
+ 2844 1
= 6143 5835
all 6144
spec 23 17 965
spec 6145 6053 6146
spec 6142 5 6147
subst 6117 6128 6119 6139 6148
subst 6117 6119 6059 6126 6149
refl 6112
law 6151
subst 6116 6111 6059 6150 6152
+ 6084 1
+ 6082 6140
= 6154 6155
* 454 454
* 127 6157
* 17 6158
+ 6159 5
+ 6160 1
+ 6159 8
= 6161 6162
all 6163
spec 23 6057 965
spec 6164 6058 6165
spec 6156 5 6166
subst 6110 6112 6060 6153 6167
refl 6105
law 6169
subst 6109 6104 6060 6168 6170
+ 6085 1
+ 6079 6154
= 6172 6173
* 17 5237
+ 6175 5
+ 6176 1
+ 6175 8
= 6177 6178
all 6179
spec 23 6054 965
spec 6180 6070 6181
spec 6174 5 6182
subst 6103 6105 6061 6171 6183
refl 6098
law 6185
subst 6102 6097 6061 6184 6186
+ 6086 1
+ 6077 6172
= 6188 6189
* 112 454
* 17 6191
+ 6192 5
+ 6193 1
+ 6192 8
= 6194 6195
all 6196
spec 23 6052 965
spec 6197 6071 6198
spec 6190 5 6199
subst 6096 6098 6062 6187 6200
refl 6091
law 6202
subst 6095 6090 6062 6201 6203
+ 6087 1
+ 6075 6188
= 6205 6206
+ 6127 1
+ 6053 8
= 6208 6209
all 6210
spec 23 64 965
spec 6211 6072 6212
spec 6207 5 6213
subst 6089 6091 6063 6204 6214
= 6067 42
= 6066 1
+ 6054 17
+ 64 6218
+ 51 112
* 6219 6220
+ 6079 112
+ 6075 6222
* 6223 5558
= 6224 1
+ 64 6052
+ 6226 6071
+ 6075 6077
+ 6228 1
+ 6075 6101
= 6229 6230
spec 6211 6052 6212
spec 6231 6071 6232
* 64 6220
* 6218 6220
+ 6234 6235
* 6075 5558
* 6222 5558
+ 6237 6238
= 6239 1
+ 6226 6235
+ 6228 6238
= 6242 6229
= 6238 1
+ 6054 6057
+ 6245 6058
+ 6079 6082
+ 6247 1
+ 6079 6115
= 6248 6249
spec 6180 6057 6181
spec 6250 6058 6251
* 6054 6220
* 17 6220
+ 6253 6254
* 6079 5558
* 112 5558
+ 6256 6257
= 6258 1
+ 6245 6254
+ 6247 6257
= 6261 6248
= 6257 1
+ 5412 6053
* 112 51
+ 6265 6078
= 6266 6133
spec 53 17 965
refl 6264
law 6269
subst 6267 5412 17 6268 6270
* 112 216
+ 6265 343
= 6272 6273
* 127 8
* 127 5
+ 6276 5922
= 6275 6277
all 6278
spec 74 17 965
spec 6279 51 6280
spec 6274 112 6281
subst 6263 6264 6058 6271 6282
refl 6260
law 6284
subst 6262 6254 6058 6283 6285
+ 1 6257
= 6258 6287
= 6256 1
* 6054 51
* 6054 112
+ 6290 6291
* 6079 51
* 6079 127
+ 6293 6294
= 6295 1
+ 6054 6291
+ 6079 6294
= 6298 6108
= 6294 1
* 6053 112
* 1 6301
* 6078 127
* 5 6303
= 6304 59
* 6078 1
* 112 5922
= 6306 6307
* 6276 1
* 127 59
= 6309 6310
all 6311
spec 86 17 965
spec 6312 112 6313
spec 6308 112 6314
refl 6302
law 6316
subst 6305 6301 6056 6315 6317
* 6079 1
* 5 6306
= 6319 6320
spec 85 6053 5919
spec 6321 112 6322
subst 6300 6302 6057 6318 6323
refl 6297
law 6325
subst 6299 6291 6057 6324 6326
+ 1 6294
= 6295 6328
spec 53 6054 965
refl 6292
law 6331
subst 6329 6290 6054 6330 6332
subst 6296 6297 6245 6327 6333
* 6079 216
+ 6293 6319
= 6335 6336
* 6175 8
* 6175 5
* 6175 1
+ 6339 6340
= 6338 6341
all 6342
spec 74 6054 965
spec 6343 51 6344
spec 6337 112 6345
subst 6289 6292 6245 6334 6346
refl 6255
law 6348
subst 6288 6253 6245 6347 6349
subst 6259 6260 6246 6286 6350
* 6222 1
+ 6319 343
= 6352 6353
* 6176 1
+ 6340 59
= 6355 6356
all 6357
spec 80 6054 965
spec 6358 17 6359
spec 6354 6220 6360
subst 6244 6255 6246 6351 6361
subst 6244 6246 6071 6252 6362
refl 6241
law 6364
subst 6243 6235 6071 6363 6365
+ 1 6238
= 6239 6367
= 6237 1
* 64 51
* 64 112
+ 6370 6371
* 6075 51
* 6075 127
+ 6373 6374
= 6375 1
+ 64 6371
+ 6075 6374
= 6378 6094
* 6075 1
* 5 70
= 6380 6381
spec 85 5 5919
spec 6382 112 6383
refl 6377
law 6385
subst 6379 6371 6052 6384 6386
+ 1 6374
= 6375 6388
spec 53 64 965
refl 6372
law 6391
subst 6389 6370 64 6390 6392
subst 6376 6377 6226 6387 6393
* 6075 216
+ 6373 6380
= 6395 6396
* 6053 8
* 6053 5
* 6053 1
+ 6399 6400
= 6398 6401
all 6402
spec 74 64 965
spec 6403 51 6404
spec 6397 112 6405
subst 6369 6372 6226 6394 6406
refl 6236
law 6408
subst 6368 6234 6226 6407 6409
subst 6240 6241 6227 6366 6410
* 6223 1
+ 6380 6352
= 6412 6413
* 6127 1
+ 6400 59
= 6415 6416
all 6417
spec 80 64 965
spec 6418 6218 6419
spec 6414 6220 6420
subst 6225 6236 6227 6411 6421
subst 6225 6227 6073 6233 6422
* 6219 388
* 6223 647
= 6425 6412
= 647 1
+ 112 51
spec 5815 51 5816
= 1 5590
= 5590 1
+ 112 0
s 6432
= 5597 193
add0 112
law 6435
refl 6433
law 6437
subst 6434 6432 112 6436 6438
addS 112 0
law 6440
subst 6431 6433 388 6439 6441
refl 6428
law 6443
subst 6430 6428 388 6442 6444
subst 6427 6428 6220 6429 6445
refl 6424
law 6447
subst 6426 388 6220 6446 6448
* 1 647
= 6066 6450
= 6065 1
+ 64 6054
+ 6453 17
+ 6075 6079
+ 6455 1
+ 6075 6108
= 6456 6457
spec 6211 6054 6212
spec 6458 17 6459
= 6065 3045
= 6064 1
* 1 6118
* 5 25
+ 6075 59
= 6464 6465
spec 73 5 5463
spec 6466 6053 6467
= 6064 59
= 6047 1
= 6047 42
= 5922 5914
spec 66 112 965
spec 6472 17 6473
refl 531
law 6475
subst 6471 438 6053 6474 6476
subst 6470 6127 6118 6136 6477
refl 534
law 6479
subst 6469 531 6118 6478 6480
subst 6462 6463 6453 6468 6481
refl 535
law 6483
subst 6461 534 6453 6482 6484
subst 6452 6454 6219 6460 6485
refl 536
law 6487
subst 6451 535 6219 6486 6488
subst 6217 6424 6221 6449 6489
subst 6217 6221 6073 6423 6490
refl 537
law 6492
subst 6216 536 6073 6491 6493
subst 6069 6074 6063 6215 6494
subst 6068 537 6063 6495 6493
+ 6057 6118
+ 6054 6497
+ 6052 6498
+ 64 6499
+ 17 6500
+ 17 6078
+ 6082 6502
+ 6079 6503
+ 6077 6504
+ 6075 6505
+ 112 6506
= 6507 1
+ 17 6499
+ 64 6509
+ 112 6505
+ 6075 6511
= 6512 6094
= 6511 1
+ 17 6498
+ 6052 6515
+ 112 6504
+ 6077 6517
= 6518 6101
= 6517 1
+ 17 6497
+ 6054 6521
+ 112 6503
+ 6079 6523
= 6524 6108
= 6523 1
+ 6057 6119
+ 112 6502
+ 6082 6528
= 6529 6115
refl 6527
law 6531
subst 6530 6119 6059 6126 6532
+ 112 6115
+ 6082 113
= 6534 6535
spec 6123 6057 6124
spec 6536 6118 6537
subst 6526 6527 6060 6533 6538
refl 6522
law 6540
subst 6525 6521 6060 6539 6541
+ 112 6108
+ 6079 113
= 6543 6544
spec 6123 6054 6124
spec 6545 6497 6546
subst 6520 6522 6061 6542 6547
refl 6516
law 6549
subst 6519 6515 6061 6548 6550
+ 112 6101
+ 6077 113
= 6552 6553
spec 6123 6052 6124
spec 6554 6498 6555
subst 6514 6516 6062 6551 6556
refl 6510
law 6558
subst 6513 6509 6062 6557 6559
+ 112 6094
+ 6075 113
= 6561 6562
spec 6123 64 6124
spec 6563 6499 6564
subst 6508 6510 6063 6560 6565
= 6049 113
= 6048 1
* 1 112
+ 1 6569
+ 51 6570
* 6571 6118
* 5 127
+ 5 6573
+ 51 6574
* 6575 6502
= 6576 1
+ 6052 6245
+ 64 6578
+ 6118 6579
+ 6077 6247
+ 6075 6581
+ 6502 6582
= 6583 1
+ 6057 6053
+ 6054 6585
+ 6052 6586
+ 64 6587
+ 5 6588
+ 6082 6078
+ 6079 6590
+ 6077 6591
+ 6075 6592
+ 17 6593
= 6594 1
+ 5 6587
+ 64 6596
+ 17 6592
+ 6075 6598
= 6599 6094
= 6598 1
+ 5 6586
+ 6052 6602
+ 17 6591
+ 6077 6604
= 6605 6101
= 6604 1
+ 5 6585
+ 6054 6608
+ 17 6590
+ 6079 6610
= 6611 6108
+ 17 6115
+ 6082 25
= 6613 6614
spec 5668 6057 5669
spec 6615 6053 6616
refl 6609
law 6618
subst 6612 6608 6497 6617 6619
+ 17 6108
+ 6079 25
= 6621 6622
spec 5668 6054 5669
spec 6623 6585 6624
subst 6607 6609 6498 6620 6625
refl 6603
law 6627
subst 6606 6602 6498 6626 6628
+ 17 6101
+ 6077 25
= 6630 6631
spec 5668 6052 5669
spec 6632 6586 6633
subst 6601 6603 6499 6629 6634
refl 6597
law 6636
subst 6600 6596 6499 6635 6637
+ 17 6094
+ 6075 25
= 6639 6640
spec 5668 64 5669
spec 6641 6587 6642
subst 6595 6597 6500 6638 6643
+ 6053 6579
+ 5 6645
+ 6078 6582
+ 17 6647
= 6648 25
= 6647 1
+ 6053 6578
+ 64 6651
+ 6078 6581
+ 6075 6653
= 6654 6094
= 6653 1
+ 6053 6245
+ 6052 6657
+ 6078 6247
+ 6077 6659
= 6660 6101
= 6659 1
+ 6053 6057
+ 6054 6663
+ 6078 6082
+ 6079 6665
= 6666 6108
spec 6134 6057 6135
refl 6664
law 6669
subst 6667 6663 6585 6668 6670
+ 6078 6108
+ 6079 6132
= 6672 6673
+ 5237 8
+ 5237 1
+ 5 6676
= 6675 6677
all 6678
spec 34 6053 965
spec 6679 6054 6680
spec 6674 6057 6681
subst 6662 6664 6586 6671 6682
refl 6658
law 6684
subst 6661 6657 6586 6683 6685
+ 6078 6101
+ 6077 6132
= 6687 6688
spec 6679 6052 6680
spec 6689 6245 6690
subst 6656 6658 6587 6686 6691
refl 6652
law 6693
subst 6655 6651 6587 6692 6694
+ 6078 6094
+ 6075 6132
= 6696 6697
spec 6679 64 6680
spec 6698 6578 6699
subst 6650 6652 6588 6695 6700
refl 6646
law 6702
subst 6649 6645 6588 6701 6703
+ 6502 1
+ 17 6132
= 6705 6706
spec 5315 6053 5316
spec 6707 6579 6708
subst 6584 6646 6589 6704 6709
subst 6584 6589 6500 6644 6710
* 51 6118
* 6570 6118
+ 6712 6713
* 51 6502
* 6574 6502
+ 6715 6716
= 6717 1
+ 6118 6713
+ 6502 6716
= 6720 6705
= 6716 1
+ 6052 6057
+ 6453 6723
+ 6077 6082
+ 6455 6725
= 6726 1
+ 6054 6723
+ 64 6728
+ 6079 6725
+ 6075 6730
= 6731 6094
+ 6079 6101
+ 6077 6108
= 6733 6734
+ 6175 1
+ 5 6736
= 6178 6737
all 6738
spec 34 6054 965
spec 6739 6052 6740
spec 6735 6057 6741
refl 6729
law 6743
subst 6732 6728 6578 6742 6744
spec 6458 6723 6459
subst 6727 6729 6579 6745 6746
* 6569 6118
+ 6463 6748
* 5 6502
* 6573 6502
+ 6750 6751
= 6752 1
+ 6453 6748
+ 6455 6751
= 6755 6456
= 6751 1
* 6569 5
* 6569 6053
+ 6758 6759
* 6573 17
* 6573 6078
+ 6761 6762
= 6763 1
+ 6052 6759
+ 6077 6762
= 6766 6101
= 6762 1
* 112 6053
* 1 6769
* 127 6078
* 5 6771
= 6772 59
= 6771 1
* 438 112
* 6046 127
= 6776 5914
refl 6775
law 6778
subst 6777 438 6053 6474 6779
= 1 6776
* 6046 1
* 127 343
= 6782 6783
all 5936
spec 86 112 965
spec 6785 17 6786
spec 6784 112 6787
subst 6781 6775 6769 6788 6779
subst 6774 6775 6301 6780 6789
subst 6774 6301 6056 6315 6790
refl 6770
law 6792
subst 6773 6769 6056 6791 6793
* 6573 1
* 5 5922
= 6795 6796
spec 85 112 5919
spec 6797 6053 6798
subst 6768 6770 6057 6794 6799
refl 6765
law 6801
subst 6767 6759 6057 6800 6802
+ 1 6762
= 6763 6804
= 6761 1
* 1 148
* 5 146
= 6808 59
spec 6472 5 6473
refl 6807
law 6811
subst 6809 148 6051 6810 6812
spec 6797 5 6798
subst 6806 6807 6052 6813 6814
refl 6760
law 6816
subst 6805 6758 6052 6815 6817
subst 6764 6765 6723 6803 6818
* 6573 25
+ 6761 6795
= 6820 6821
* 17 454
* 6823 8
* 6823 5
* 6823 1
+ 6825 6826
= 6824 6827
all 6828
spec 74 6569 965
spec 6829 5 6830
spec 6822 6053 6831
subst 6757 6760 6723 6819 6832
refl 6754
law 6834
subst 6756 6748 6723 6833 6835
+ 1 6751
= 6752 6837
refl 6749
law 6839
subst 6838 6463 6453 6468 6840
subst 6753 6754 6724 6836 6841
* 6574 1
+ 59 6795
= 6843 6844
spec 79 6569 5489
spec 6845 6118 6846
subst 6722 6749 6724 6842 6847
subst 6722 6724 6579 6747 6848
refl 6719
law 6850
subst 6721 6713 6579 6849 6851
+ 1 6716
= 6717 6853
= 6715 1
* 51 6053
+ 217 6856
* 51 6078
+ 1454 6858
= 6859 1
+ 5 6856
+ 17 6858
= 6862 25
spec 56 6053 965
refl 6861
law 6865
subst 6863 6856 6053 6864 6866
+ 1 6858
= 6859 6868
spec 56 5 965
refl 6857
law 6871
subst 6869 217 5 6870 6872
subst 6860 6861 6118 6867 6873
* 51 25
+ 1454 55
= 6875 6876
* 51 8
+ 217 55
= 6878 6879
all 6880
spec 74 51 965
spec 6881 5 6882
spec 6877 6053 6883
subst 6855 6857 6118 6874 6884
refl 6714
law 6886
subst 6854 6712 6118 6885 6887
subst 6718 6719 6580 6852 6888
* 6575 1
+ 55 6843
= 6890 6891
spec 5581 6570 5582
spec 6892 6118 6893
subst 6577 6714 6580 6889 6894
subst 6577 6580 6500 6711 6895
* 6571 531
* 6575 6047
= 6898 6890
refl 6897
law 6900
subst 6899 531 6118 6478 6901
* 1 6047
= 6048 6903
= 752 1
+ 6570 51
+ 6574 51
= 6907 1
+ 51 6569
+ 1 6909
+ 5 216
+ 51 8
= 6911 6912
spec 34 1 965
spec 33 51 6914
spec 6913 6569 6915
+ 6569 51
+ 1 6917
+ 6573 51
+ 5 6919
= 6920 8
+ 6573 1
+ 1 6573
= 6922 6923
spec 15 6569 965
spec 6924 51 6925
refl 6918
law 6927
subst 6921 6917 6909 6926 6928
+ 6574 1
+ 5 6922
= 6930 6931
spec 22 6569 5358
spec 6932 51 6933
subst 6908 6918 6910 6929 6934
subst 6908 6910 6571 6916 6935
s 6570
= 1 6907
+ 6570 0
s 6939
+ 6574 0
s 6941
= 6942 193
add0 6570
law 6944
refl 6940
law 6946
subst 6943 6939 6570 6945 6947
addS 6570 0
law 6949
subst 6908 6940 6937 6948 6950
refl 6906
law 6952
subst 6938 6906 6937 6951 6953
= 752 193
= 654 1
* 6220 1
* 5558 5
= 6958 1
+ 55 343
+ 217 6276
= 6961 1
+ 1 343
+ 5 6276
= 6964 8
spec 6472 1 6473
refl 6963
law 6967
subst 6965 343 6569 6966 6968
+ 1 6276
= 6961 6970
refl 6960
law 6972
subst 6971 55 1 5981 6973
subst 6962 6963 6570 6969 6974
* 5558 1
+ 55 5922
= 6976 6977
spec 5581 112 5582
spec 6978 1 6979
subst 6959 6960 6570 6975 6980
= 654 64
refl 393
law 6983
subst 6982 388 6220 6446 6984
subst 6956 6957 6570 6981 6985
refl 530
law 6987
subst 6955 393 6570 6986 6988
subst 6905 6937 6906 6954 6989
subst 6905 6906 6571 6936 6990
refl 532
law 6992
subst 6904 530 6571 6991 6993
subst 6568 6897 6572 6902 6994
subst 6568 6572 6500 6896 6995
refl 533
law 6997
subst 6567 532 6500 6996 6998
subst 6050 6501 6063 6566 6999
subst 6050 6063 537 6496 7000
gen 7001
gen 7002
gen 7003
gen 7004
mp 542 6045 7005
intro 7006
imp 509 4755
all 7008
imp 7009 89
all 7010
imp 7011 89
imp 204 7012
all 7013
spec 7013 1 965
spec 92 1 965
mp 92 7015 7016
intro 7017
imp 392 4755
all 7019
imp 7020 89
all 7021
imp 7022 89
imp 469 7023
imp 7013 7024
all 7025
= 7 0
imp 7027 89
all 7028
imp 7029 89
imp 7030 520
all 7031
imp 7032 89
all 7033
imp 7034 89
imp 97 7035
ind 7013
* 6 112
s 7038
* 7039 1
* 237 0
s 7041
= 7040 7042
imp 7043 89
all 7044
imp 7045 89
imp 7030 7046
all 7047
spec 7033 0 965
spec 181 1 965
imp 97 186
imp 235 7051
= 751 17
imp 7053 89
all 7054
imp 7055 89
imp 108 1547
imp 7056 7057
all 7058
spec 125 193 965
spec 7059 0 7060
spec 7052 1 7061
mp 7030 7062 965
spec 97 1 965
mp 97 7063 7064
mp 180 7050 7065
intro 7066
dne 7067
intro 7068
gen 7069
mp 7048 7049 7070
intro 7071
intro 7072
mp 7036 7037 7073
spec 3929 5 3930
mp 102 7075 3932
mp 469 7076 965
mp 204 965 7077
= 7 647
imp 7079 89
all 7080
imp 7081 89
* 3410 17
s 7083
= 4765 7084
imp 7085 89
all 7086
imp 7087 89
imp 7082 7088
all 7089
imp 7090 89
all 7091
imp 7092 89
* 474 5
= 7094 4977
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
all 7099
= 113 112
imp 7101 89
all 7102
imp 7103 89
* 600 5
= 7105 4988
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
all 7110
imp 7111 89
imp 4746 7112
imp 4916 7113
imp 3408 7114
imp 3401 7115
imp 2929 1334
imp 334 7117
all 7118
* 771 5
s 5013
= 7120 7121
imp 7122 89
all 7123
imp 7124 89
imp 7125 89
all 7126
imp 7127 89
imp 469 7128
imp 3535 7129
imp 7119 7130
imp 3454 7131
all 7132
= 216 605
imp 7134 89
all 7135
imp 7136 89
= 59 776
imp 7138 89
all 7139
imp 7140 89
imp 453 7141
imp 334 7142
all 7143
* 804 5
* 2598 1
s 7146
= 7145 7147
imp 7148 89
all 7149
imp 7150 89
imp 7151 89
all 7152
imp 7153 89
imp 469 7154
imp 465 7155
imp 7144 7156
imp 7137 7157
all 7158
all 7159
spec 490 112 965
spec 7160 17 7161
spec 7133 17 7162
spec 7116 5 7163
mp 449 7164 965
mp 461 7165 965
spec 92 17 965
mp 7104 7166 7167
mp 826 7168 965
= 7 649
imp 7170 89
all 7171
imp 7172 89
* 5118 17
s 7174
= 5150 7175
imp 7176 89
all 7177
imp 7178 89
imp 7173 7179
all 7180
imp 7181 89
all 7182
imp 7183 89
= 7 859
imp 7185 89
all 7186
imp 7187 89
* 3679 1
* 3710 17
s 7190
= 7189 7191
imp 7192 89
all 7193
imp 7194 89
imp 7188 7195
all 7196
imp 7197 89
all 7198
imp 7199 89
* 127 7175
+ 7201 17
* 5118 7202
s 7203
= 5150 7204
imp 7205 89
all 7206
imp 7207 89
imp 7173 7208
all 7209
* 17 4977
+ 7211 1
spec 7198 7212 965
* 804 1
= 7214 5
imp 7215 89
all 7216
imp 7217 89
s 5227
* 4814 7219
* 112 7219
+ 7221 5
* 3410 7222
s 7223
= 1 7204
* 5118 1
s 7226
* 127 7227
+ 7228 1
* 5118 7229
s 7230
* 5120 7227
= 7231 7232
* 3710 1
s 7234
* 5 7235
+ 7236 1
* 3710 7237
s 7238
* 3710 5
s 7240
* 7241 7235
= 7239 7242
all 7243
spec 501 3410 965
spec 7244 112 7245
spec 7233 5 7246
refl 7224
law 7248
subst 7225 7224 7220 7247 7249
= 1 127
imp 7251 89
* 5120 7175
= 5150 7253
imp 7254 89
all 7255
imp 7256 89
* 3710 454
s 7258
= 7214 7259
imp 7260 89
all 7261
imp 7262 89
* 7259 5
= 7214 7264
imp 7265 89
all 7266
imp 7267 89
imp 7263 7268
= 5070 17
imp 7270 89
all 7271
imp 7272 89
= 5070 69
imp 7274 89
all 7275
imp 7276 89
imp 7273 7277
all 7278
* 193 598
s 7280
spec 354 7281 965
spec 7279 4814 7282
spec 7269 7219 7283
= 7 454
imp 7285 89
all 7286
imp 7287 89
= 7189 7259
imp 7289 89
all 7290
imp 7291 89
imp 5147 7292
spec 7293 1 965
spec 209 127 4698
spec 357 1 965
spec 356 127 7296
mp 7173 7297 965
mp 2762 7295 7298
mp 7252 7299 965
mp 7288 7294 7300
mp 5154 7284 7301
mp 7257 965 7302
intro 7303
* 3710 112
s 7305
* 7259 7306
= 7189 7307
imp 7308 89
all 7309
imp 7310 89
subst 1878 1 127 965 4287
* 859 776
s 7313
* 7314 1
= 7315 5
imp 7316 89
all 7317
imp 7318 89
* 7219 4814
= 1 7253
* 5120 1
* 1 5120
= 7322 7323
spec 66 4814 965
spec 7324 7219 7325
refl 7220
law 7327
subst 7321 7220 7320 7326 7328
* 2568 1
= 7330 7175
imp 7331 89
all 7332
imp 7333 89
= 7315 7306
imp 7335 89
all 7336
imp 7337 89
* 7306 5
= 7315 7339
imp 7340 89
all 7341
imp 7342 89
imp 7338 7343
* 970 809
s 7345
* 7346 1
= 7347 17
imp 7348 89
all 7349
imp 7350 89
= 7347 69
imp 7352 89
all 7353
imp 7354 89
imp 7351 7355
all 7356
spec 354 2539 965
spec 7357 7219 7358
spec 7344 4814 7359
* 2539 17
= 7361 7219
spec 7332 17 965
mp 7362 7363 965
intro 7364
mp 7334 7360 7365
subst 7319 7320 7220 7329 7366
subst 7311 127 1 7312 7367
mp 7257 965 7368
intro 7369
mp 7252 7304 7370
intro 7371
dne 7372
subst 7218 7220 7224 7250 7373
intro 7374
gen 7375
mp 7210 7213 7376
intro 7377
mp 7200 965 7378
intro 7379
gen 7380
mp 7097 965 7381
intro 7382
dne 7383
mp 7184 965 7384
intro 7385
gen 7386
mp 7100 7169 7387
intro 7388
dne 7389
mp 7093 965 7390
intro 7391
gen 7392
mp 7011 7078 7393
intro 7394
dne 7395
intro 7396
intro 7397
gen 7398
mp 7026 7074 7399
mp 7014 7018 7400
intro 7401
intro 7402
gen 7403
gen 7404
mp 529 7007 7405
intro 7406
s 148
* 17 7408
+ 7409 5
* 112 7410
s 7411
= 7412 1
* 17 17
* 5 7414
* 1 7415
* 1 17
+ 7417 6075
+ 7416 7418
+ 51 7419
s 438
* 7421 7408
= 1 7422
= 7422 1
+ 51 6075
+ 51 7417
* 7425 7426
+ 51 6053
+ 51 6051
* 7428 7429
= 7430 1
+ 7416 6075
+ 7426 7432
* 5 6056
+ 7434 6053
+ 7429 7435
= 7436 1
+ 7417 7432
+ 51 7438
+ 6051 7435
+ 51 7440
= 7441 216
+ 7434 1
+ 6051 7443
+ 6051 1
+ 7434 7445
= 7444 7446
+ 6076 8
+ 6076 1
+ 5 7449
= 7448 7450
all 7451
spec 34 7417 965
spec 7452 7416 7453
spec 7447 6075 7454
refl 7439
law 7456
subst 7442 7438 7419 7455 7457
+ 7429 1
+ 51 7445
= 7459 7460
+ 5577 1
= 7462 6912
all 7463
spec 23 51 965
spec 7464 7417 7465
spec 7461 7432 7466
subst 7437 7439 7420 7458 7467
* 51 7426
* 6075 7426
+ 7469 7470
* 51 7429
* 6053 7429
+ 7472 7473
= 7474 1
+ 7426 7470
+ 7429 7473
= 7477 7459
= 7473 1
+ 6075 7416
+ 6053 1
+ 1 6053
= 7481 7482
spec 15 6075 965
spec 7483 7416 7484
* 6075 7417
+ 6373 7486
* 6053 51
* 6053 6051
+ 7488 7489
= 7490 1
+ 6075 7486
+ 6053 7489
= 7493 7481
= 7489 1
* 1 7414
* 5 7496
* 5 6055
* 17 7498
= 7499 1
* 64 7414
spec 6382 7414 6383
* 59 7414
* 69 6055
* 1 6055
= 7504 7505
= 70 7417
spec 66 5 965
spec 7507 1 7508
refl 7503
law 7510
subst 7506 59 64 7509 7511
= 1 7504
* 148 1
* 112 59
= 7514 7515
all 7516
spec 86 5 965
spec 7517 1 7518
spec 84 7414 7519
subst 7513 7503 7497 7520 7511
subst 7500 7503 7501 7512 7521
subst 7500 7501 7416 7502 7522
* 17 7417
* 5 7524
* 112 6051
* 17 7526
= 7527 70
= 7526 1
* 7417 17
* 6051 1
* 5 343
= 7531 7532
spec 85 17 5919
spec 7533 17 7534
* 70 17
* 148 112
= 7537 6569
= 343 6569
spec 66 17 965
spec 7539 1 7540
refl 7536
law 7542
subst 7538 70 7417 7541 7543
= 1 7537
spec 6312 1 6313
spec 7516 17 7546
subst 7545 7536 7524 7547 7543
subst 7529 7536 7530 7544 7548
subst 7529 7530 7496 7535 7549
refl 7525
law 7551
subst 7528 7524 7496 7550 7552
* 17 343
= 6400 7554
spec 7517 17 7518
spec 7555 7417 7556
subst 7495 7525 7497 7553 7557
subst 7495 7497 7416 7523 7558
refl 7492
law 7560
subst 7494 7486 7416 7559 7561
+ 1 7489
= 7490 7563
spec 53 6075 965
refl 7487
law 7566
subst 7564 6373 6075 7565 7567
subst 7491 7492 7480 7562 7568
* 6053 216
+ 7488 6400
= 7570 7571
* 6078 8
* 6078 5
+ 7574 6306
= 7573 7575
all 7576
spec 74 6075 965
spec 7577 51 7578
spec 7572 7417 7579
subst 7479 7487 7480 7569 7580
subst 7479 7480 7432 7485 7581
refl 7476
law 7583
subst 7478 7470 7432 7582 7584
+ 1 7473
= 7474 7586
= 7472 1
* 51 51
* 51 7417
+ 7589 7590
* 51 6051
+ 7589 7592
= 7593 1
+ 51 7590
+ 51 7592
= 7596 216
spec 56 7417 965
refl 7595
law 7599
subst 7597 7590 7417 7598 7600
+ 1 7592
= 7593 7602
spec 56 51 965
refl 7591
law 7605
subst 7603 7589 51 7604 7606
subst 7594 7595 7426 7601 7607
* 51 216
+ 7589 55
= 7609 7610
spec 6881 51 6882
spec 7611 7417 7612
subst 7588 7591 7426 7608 7613
refl 7471
law 7615
subst 7587 7469 7426 7614 7616
subst 7475 7476 7433 7585 7617
* 7428 1
+ 55 6400
= 7619 7620
spec 5581 6075 5582
spec 7621 7426 7622
subst 7431 7471 7433 7618 7623
subst 7431 7433 7420 7468 7624
* 7425 492
* 7428 7408
= 7627 7619
= 7408 1
+ 7417 51
+ 1 6051
= 7445 7631
spec 15 7417 965
spec 7632 51 7633
s 7417
+ 6051 51
= 1 7636
= 7636 1
+ 7417 0
s 7639
+ 6051 0
s 7641
= 7642 193
add0 7417
law 7644
refl 7640
law 7646
subst 7643 7639 7417 7645 7647
addS 7417 0
law 7649
subst 7638 7640 7635 7648 7650
refl 7630
law 7652
subst 7637 7630 7635 7651 7653
= 7408 193
refl 492
law 7656
subst 7655 70 7417 7541 7657
subst 7629 7635 7630 7654 7658
subst 7629 7630 7426 7634 7659
refl 7626
law 7661
subst 7628 492 7426 7660 7662
* 1 7408
= 7422 7664
= 7421 1
+ 6075 51
spec 7483 51 7484
s 6075
+ 6053 51
= 1 7670
= 7670 1
+ 6075 0
s 7673
+ 6053 0
s 7675
= 7676 193
add0 6075
law 7678
refl 7674
law 7680
subst 7677 7673 6075 7679 7681
addS 6075 0
law 7683
subst 7672 7674 7669 7682 7684
refl 7667
law 7686
subst 7671 7667 7669 7685 7687
= 7421 193
spec 7539 5 7540
refl 497
law 7691
subst 7689 69 6075 7690 7692
subst 7666 7669 7667 7688 7693
subst 7666 7667 7425 7668 7694
refl 498
law 7696
subst 7665 497 7425 7695 7697
subst 7424 7626 7427 7663 7698
subst 7424 7427 7420 7625 7699
subst 7423 498 7420 7700 7697
+ 7419 51
+ 6051 6053
+ 7434 7703
+ 7704 51
= 7705 1
+ 51 7418
+ 7416 7707
+ 7434 216
+ 51 7443
= 7709 7710
* 17 6081
+ 7712 8
+ 7712 1
+ 5 7714
= 7713 7715
all 7716
spec 34 7416 965
spec 7717 51 7718
spec 7711 7418 7719
+ 7418 51
+ 7416 7721
+ 7703 51
+ 7434 7723
= 7724 7443
= 7723 1
+ 7417 7425
+ 6051 216
= 7728 7460
spec 7452 51 7453
spec 7729 6075 7730
+ 7417 7667
+ 6051 7670
= 7733 7445
refl 7732
law 7735
subst 7734 7667 7425 7668 7736
+ 7703 1
+ 6051 7481
= 7738 7739
+ 6076 5
+ 7741 1
= 7742 7448
all 7743
spec 23 7417 965
spec 7744 6075 7745
spec 7740 51 7746
subst 7726 7732 7727 7737 7747
subst 7726 7727 7707 7731 7748
refl 7722
law 7750
subst 7725 7721 7707 7749 7751
+ 7704 1
+ 7434 7738
= 7753 7754
+ 7712 5
+ 7756 1
= 7757 7713
all 7758
spec 23 7416 965
spec 7759 7418 7760
spec 7755 51 7761
subst 7706 7722 7708 7752 7762
subst 7706 7708 7420 7720 7763
s 7419
= 1 7705
+ 7419 0
s 7767
+ 7704 0
s 7769
= 7770 193
add0 7419
law 7772
refl 7768
law 7774
subst 7771 7767 7419 7773 7775
addS 7419 0
law 7777
subst 7706 7768 7765 7776 7778
refl 7702
law 7780
subst 7766 7702 7765 7779 7781
= 7412 193
= 7411 1
* 1 6075
+ 7785 5
+ 1 7786
* 17 7787
* 5 6053
+ 7789 17
+ 5 7790
* 112 7791
= 7792 1
* 17 7786
+ 70 7794
* 112 7790
+ 148 7796
= 7797 1
+ 7417 7794
+ 6051 7796
= 7800 7445
= 7796 1
* 17 7785
+ 7803 69
* 112 7789
+ 7805 438
= 7806 1
+ 7416 69
+ 7434 438
= 7809 7443
refl 7808
law 7811
subst 7810 69 6075 7690 7812
+ 1 438
= 7806 7814
= 7805 1
* 17 6075
* 1 7817
* 5 6769
= 7819 59
= 6769 1
* 6075 17
spec 7555 17 7556
* 69 17
= 6775 6569
refl 7824
law 7826
subst 7825 69 6075 7690 7827
= 1 6775
* 438 1
* 112 70
= 7830 7831
spec 6312 5 6313
spec 7832 17 7833
subst 7829 7824 7817 7834 7827
subst 7821 7824 7822 7828 7835
subst 7821 7822 7415 7823 7836
refl 7818
law 7838
subst 7820 7817 7415 7837 7839
* 7417 6075
spec 7533 6075 7534
* 70 6075
* 148 6053
= 7844 6054
refl 7843
law 7846
subst 7845 70 7417 7541 7847
= 1 7844
spec 7516 6075 7546
subst 7849 7843 7803 7850 7847
subst 7816 7843 7841 7848 7851
subst 7816 7841 7818 7842 7852
subst 7816 7818 7416 7840 7853
refl 7804
law 7855
subst 7815 7803 7416 7854 7856
subst 7807 7808 7432 7813 7857
+ 7789 1
* 112 7859
+ 7805 343
= 7860 7861
spec 6279 7785 6280
spec 7862 5 7863
subst 7802 7804 7432 7858 7864
refl 7799
law 7866
subst 7801 7794 7432 7865 7867
+ 1 7796
= 7797 7869
refl 7795
law 7871
subst 7870 70 7417 7541 7872
subst 7798 7799 7438 7868 7873
spec 6279 1 6280
spec 5425 7786 7875
subst 7793 7795 7438 7874 7876
subst 7793 7438 7419 7455 7877
= 7411 343
= 7410 1
+ 7786 1
+ 7790 5
= 7882 1
+ 7785 13
+ 7789 8
+ 5 7859
= 7885 7886
* 17 6078
+ 7888 8
+ 7888 1
+ 5 7890
= 7889 7891
all 7892
spec 34 7785 965
spec 7893 1 7894
spec 7887 5 7895
+ 7785 8
+ 7789 18
= 7898 7859
refl 7897
law 7900
subst 7899 8 13 5626 7901
+ 7790 1
+ 7789 25
= 7903 7904
+ 7888 5
+ 7906 1
= 7907 7889
all 7908
spec 23 7785 965
spec 7909 5 7910
spec 7905 1 7911
subst 7883 7897 7884 7902 7912
subst 7883 7884 7787 7896 7913
= 7410 13
= 7409 1
* 5 7426
* 17 7429
= 7918 1
+ 5 7785
spec 4724 7785 4725
* 5 7417
+ 5409 7922
* 17 6051
+ 5412 7924
= 7925 1
+ 5 7922
+ 17 7924
= 7928 25
= 7924 1
* 64 17
spec 6382 17 6383
* 59 17
* 69 112
= 7934 6569
refl 7933
law 7936
subst 7935 59 64 7509 7937
= 1 7934
spec 84 17 7519
subst 7939 7933 7922 7940 7937
subst 7930 7933 7931 7938 7941
subst 7930 7931 7785 7932 7942
refl 7927
law 7944
subst 7929 7922 7785 7943 7945
+ 1 7924
= 7925 7947
refl 7923
law 7949
subst 7948 5409 5 5435 7950
subst 7926 7927 7920 7946 7951
spec 5442 7417 5443
subst 7919 7923 7920 7952 7953
subst 7919 7920 7786 7921 7954
= 7409 70
refl 493
law 7957
subst 7956 492 7426 7660 7958
subst 7916 7917 7786 7955 7959
refl 494
law 7961
subst 7915 493 7786 7960 7962
subst 7880 7881 7787 7914 7963
refl 495
law 7965
subst 7879 494 7787 7964 7966
subst 7784 7788 7419 7878 7967
refl 496
law 7969
subst 7783 495 7419 7968 7970
subst 7413 7765 7702 7782 7971
subst 7413 7702 7420 7764 7972
subst 7413 7420 498 7701 7973
gen 7974
gen 7975
gen 7976
mp 502 7407 7977
intro 7978
* 1578 5
* 2539 1
s 7981
= 7980 7982
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
all 7987
imp 7988 89
= 58 454
imp 7990 89
all 7991
spec 3407 193 965
spec 325 1 965
mp 325 7993 7994
= 113 127
imp 7996 89
all 7997
imp 7998 89
imp 721 186
imp 3242 8000
spec 7059 17 7060
spec 8001 112 8002
+ 193 5
= 8004 17
spec 507 5 965
+ 6 17
= 8007 1
+ 51 13
+ 168 5
= 1 8010
= 8010 1
+ 51 17
+ 8013 5
= 8014 1
+ 51 18
= 8016 216
refl 6912
law 8018
subst 8017 8 13 5626 8019
+ 8013 1
+ 51 25
= 8021 8022
spec 7464 5 7465
spec 8023 1 8024
subst 8015 6912 8009 8020 8025
= 8010 13
= 168 1
+ 5 51
spec 4724 51 4725
+ 17 51
= 1 8031
= 8031 1
+ 5 0
s 8034
+ 17 0
s 8036
= 8037 193
add0 5
law 8039
refl 8035
law 8041
subst 8038 8034 5 8040 8042
addS 5 0
law 8044
subst 8033 8035 6 8043 8045
refl 8029
law 8047
subst 8032 8029 6 8046 8048
subst 8028 8029 5577 8030 8049
refl 7
law 8051
subst 8027 6 5577 8050 8052
subst 8012 7462 8009 8026 8053
subst 8011 7 8009 8054 8052
+ 216 5
spec 7464 1 7465
spec 7463 5 8057
= 8007 42
= 6 1
+ 1 51
spec 15 1 965
spec 14 51 8062
= 1 8029
= 8029 1
+ 1 0
s 8066
= 8035 193
add0 1
law 8069
refl 8067
law 8071
subst 8068 8066 1 8070 8072
addS 1 0
law 8074
subst 8065 8067 193 8073 8075
refl 8061
law 8077
subst 8064 8061 193 8076 8078
subst 8060 8061 216 8063 8079
refl 8004
law 8081
subst 8059 193 216 8080 8082
subst 8008 8056 8009 8058 8083
subst 8008 8009 7 8055 8084
subst 8008 7 17 965 8085
mp 8005 8006 8086
intro 8087
mp 509 8003 8088
mp 7999 8089 965
mp 4746 7995 8090
* 3557 5
s 7330
= 8092 8093
imp 8094 89
all 8095
imp 8096 89
imp 8097 89
all 8098
imp 8099 89
* 1578 1
* 1577 1577
* 1577 8102
s 8103
= 8101 8104
imp 8105 89
all 8106
= 216 1577
imp 8108 89
all 8109
imp 8110 89
spec 436 470 965
= 216 654
imp 8113 89
all 8114
imp 8115 89
imp 334 8116
imp 4924 8117
spec 341 168 965
spec 8118 454 8119
mp 4920 8120 4955
mp 3454 8121 965
mp 8111 8112 8122
* 649 776
s 8124
* 8125 5
s 7315
= 8126 8127
imp 8128 89
all 8129
imp 8130 89
imp 8131 89
all 8132
imp 8133 89
* 647 17
* 647 3556
* 8135 8136
+ 8137 5
* 3557 8138
= 8139 8093
imp 8140 89
all 8141
imp 8142 89
* 388 5
* 388 1577
* 8144 8145
+ 8146 1
spec 8132 8147 965
* 1578 8147
* 2539 8146
s 8150
= 8149 8151
spec 8141 8146 965
= 8139 1
* 1578 8146
+ 8155 8101
* 3557 8137
+ 8157 8092
= 8158 1
+ 8155 8104
* 3556 3556
* 3556 8161
s 8162
+ 8157 8163
= 8164 1
* 599 8146
s 8166
+ 8155 8167
* 2452 8137
s 8169
+ 8157 8170
= 8171 1
+ 1578 599
* 8173 8146
s 8174
+ 3557 2452
* 8176 8137
s 8177
* 1 8137
s 8179
= 8178 8180
= 1 2568
= 2568 1
+ 388 168
* 8184 598
s 8185
+ 647 388
* 8187 605
s 8188
= 8189 1
+ 1577 599
s 8191
= 1 8176
+ 3557 1
+ 3556 1
s 8195
= 8194 8196
spec 11 1577 965
spec 8197 599 8198
refl 8173
law 8200
subst 8193 8173 8192 8199 8201
= 8189 193
* 8187 1
+ 657 393
= 8204 8205
+ 649 5
* 8207 1
+ 4161 59
= 8208 8209
all 8210
spec 80 388 965
spec 8211 168 8212
spec 8206 598 8213
refl 8186
law 8215
subst 8203 8185 8191 8214 8216
subst 8190 8192 8173 8202 8217
* 1 605
s 8219
= 2568 8220
+ 388 17
s 8222
= 1 8187
addS 388 17
law 8225
refl 8184
law 8227
subst 8224 8184 8223 8226 8228
= 649 193
+ 647 112
= 1 8231
refl 8222
law 8233
subst 8232 8222 127 965 8234
refl 647
law 8236
subst 8230 127 8222 8235 8237
subst 5589 8223 8184 8229 8238
refl 2539
law 8240
subst 8221 647 8184 8239 8241
subst 8183 8186 8173 8218 8242
subst 8182 2539 8173 8243 8241
refl 8175
law 8245
subst 8181 8173 2539 8244 8246
+ 8155 8166
s 8248
+ 8157 8169
s 8250
= 8251 193
= 1 8177
* 8176 1
* 3557 1
* 2452 1
+ 8255 8256
= 8254 8257
+ 8125 5
* 8259 1
* 8125 1
+ 8261 59
= 8260 8262
all 8263
spec 80 1578 965
spec 8264 599 8265
spec 8258 8146 8266
refl 8174
law 8268
subst 8253 8174 8248 8267 8269
refl 8249
law 8271
subst 8252 8248 8174 8270 8272
addS 8155 8166
law 8274
subst 8172 8249 8175 8273 8275
subst 8172 8175 8151 8247 8276
+ 8157 193
= 8164 8278
= 1 8169
= 8169 1
* 168 8144
* 598 8145
* 8282 8283
* 605 8136
* 1 8285
= 8286 8162
* 388 8135
= 1 8288
= 8288 1
* 168 5
* 388 8291
* 388 17
* 647 8293
= 8294 657
refl 8292
law 8296
subst 8295 8291 598 965 8297
+ 7789 6051
+ 6075 8299
+ 5 8300
= 1 8294
= 8294 1
+ 5 6075
* 6220 8304
* 5558 6058
= 8306 1
+ 8304 8299
+ 6058 1
+ 17 7481
= 8309 8310
spec 5315 6075 5316
spec 8311 8299 8312
* 51 8304
* 112 8304
+ 8314 8315
* 51 6058
* 127 6058
+ 8317 8318
= 8319 1
+ 8304 8315
+ 6058 8318
= 8322 8309
= 8318 1
+ 6051 7789
+ 1 6076
= 7449 8326
spec 15 6051 965
spec 8327 7789 8328
* 112 6075
+ 148 8330
* 127 6053
+ 146 8332
= 8333 1
+ 6051 8330
+ 6076 8332
= 8336 7449
= 8332 1
* 5 438
* 17 6046
= 8340 70
refl 8339
law 8342
subst 8341 438 6053 6474 8343
* 6051 17
* 6076 1
* 17 5922
= 8346 8347
spec 7517 112 7518
spec 8348 17 8349
* 148 17
* 146 112
= 8352 6569
refl 8351
law 8354
subst 8353 148 6051 6810 8355
= 1 8352
* 146 1
* 127 70
= 8358 8359
spec 6785 5 6786
spec 8360 17 8361
subst 8357 8351 8330 8362 8355
subst 8338 8351 8345 8356 8363
subst 8338 8345 8339 8350 8364
subst 8338 8339 7789 8344 8365
refl 8335
law 8367
subst 8337 8330 7789 8366 8368
+ 1 8332
= 8333 8370
refl 8331
law 8372
subst 8371 148 6051 6810 8373
subst 8334 8335 8325 8369 8374
* 127 25
+ 146 5922
= 8376 8377
* 454 8
+ 5924 5574
= 8379 8380
all 8381
spec 74 112 965
spec 8382 5 8383
spec 8378 6075 8384
subst 8324 8331 8325 8375 8385
subst 8324 8325 8299 8329 8386
refl 8321
law 8388
subst 8323 8315 8299 8387 8389
+ 1 8318
= 8319 8391
= 8317 1
* 51 6075
+ 217 8394
+ 1454 6856
= 8396 1
+ 5 8394
+ 17 6856
= 8399 25
spec 56 6075 965
refl 8398
law 8402
subst 8400 8394 6075 8401 8403
+ 1 6856
= 8396 8405
refl 8395
law 8407
subst 8406 217 5 6870 8408
subst 8397 8398 8304 8404 8409
spec 6877 6075 6883
subst 8393 8395 8304 8410 8411
refl 8316
law 8413
subst 8392 8314 8304 8412 8414
subst 8320 8321 8308 8390 8415
spec 6978 8304 6979
subst 8307 8316 8308 8416 8417
subst 8307 8308 8301 8313 8418
* 6220 8291
* 5558 8293
= 8421 6976
= 8293 1
* 8013 5
* 6220 17
= 8425 1
+ 217 69
+ 1454 438
= 8428 1
+ 5 69
+ 17 438
= 8431 25
refl 8430
law 8433
subst 8432 69 6075 7690 8434
= 8428 7814
refl 8427
law 8437
subst 8436 217 5 6870 8438
subst 8429 8430 8304 8435 8439
= 6957 6960
spec 5581 17 5582
spec 8441 5 8442
subst 8426 8427 8304 8440 8443
= 8293 7417
= 388 1
spec 3046 51 3047
= 1 6428
= 6428 1
= 6433 193
add0 17
law 8451
refl 8037
law 8453
subst 8450 8036 17 8452 8454
addS 17 0
law 8456
subst 8449 8037 168 8455 8457
refl 8031
law 8459
subst 8448 8031 168 8458 8460
subst 8446 8031 8013 8447 8461
refl 8291
law 8463
subst 8445 168 8013 8462 8464
subst 8423 8424 8304 8444 8465
refl 8420
law 8467
subst 8422 8291 8304 8466 8468
* 1 8293
= 8294 8470
subst 8471 388 6220 6446 8297
subst 8303 8420 8305 8469 8472
subst 8303 8305 8301 8419 8473
subst 8302 8292 8301 8474 8297
+ 5 6051
* 8013 8476
+ 17 6076
* 6220 8478
= 8479 1
+ 6075 7789
+ 8476 8481
+ 6053 7888
+ 8478 8483
= 8484 1
+ 6051 8481
+ 5 8486
+ 6076 8483
+ 17 8488
= 8489 25
= 8488 1
+ 6075 8325
+ 6076 7888
+ 6053 8493
= 8494 7481
refl 8492
law 8496
subst 8495 8325 8299 8329 8497
+ 6076 7481
+ 6053 7449
= 8499 8500
+ 6191 8
+ 6191 1
+ 5 8503
= 8502 8504
all 8505
spec 34 6051 965
spec 8506 6075 8507
spec 8501 7789 8508
subst 8491 8492 8300 8498 8509
refl 8487
law 8511
subst 8490 8486 8300 8510 8512
+ 8478 1
+ 17 7449
= 8514 8515
spec 5315 6051 5316
spec 8516 8481 8517
subst 8485 8487 8301 8513 8518
* 51 8476
* 17 8476
+ 8520 8521
* 51 8478
* 112 8478
+ 8523 8524
= 8525 1
+ 8476 8521
+ 8478 8524
= 8528 8514
= 8524 1
+ 69 7924
* 112 6076
+ 438 8532
= 8533 1
+ 6075 7924
+ 6053 8532
= 8536 7481
= 8532 1
* 6075 112
spec 7555 112 7556
* 438 127
= 8541 5914
refl 7934
law 8543
subst 8542 69 6075 7690 8544
= 1 8541
spec 7832 112 7833
subst 8546 7934 7924 8547 8544
subst 8538 7934 8539 8545 8548
subst 8538 8539 7789 8540 8549
refl 8535
law 8551
subst 8537 7924 7789 8550 8552
+ 1 8532
= 8533 8554
refl 8531
law 8556
subst 8555 69 6075 7690 8557
subst 8534 8535 8481 8553 8558
* 112 25
+ 438 343
= 8560 8561
spec 6279 5 6280
spec 8562 6051 8563
subst 8530 8531 8481 8559 8564
refl 8527
law 8566
subst 8529 8521 8481 8565 8567
+ 1 8524
= 8525 8569
= 8523 1
+ 217 7592
* 51 6076
+ 1454 8573
= 8574 1
+ 5 7592
+ 17 8573
= 8577 25
spec 56 6051 965
refl 8576
law 8580
subst 8578 7592 6051 8579 8581
+ 1 8573
= 8574 8583
refl 8572
law 8585
subst 8584 217 5 6870 8586
subst 8575 8576 8476 8582 8587
spec 6877 6051 6883
subst 8571 8572 8476 8588 8589
refl 8522
law 8591
subst 8570 8520 8476 8590 8592
subst 8526 8527 8482 8568 8593
spec 8441 8476 8442
subst 8480 8522 8482 8594 8595
subst 8480 8482 8301 8519 8596
* 8013 8144
* 6220 8135
= 8599 6957
= 8135 1
* 6220 5
* 5558 17
= 8603 1
+ 217 148
+ 1454 146
= 8606 1
+ 5 148
+ 17 146
= 8609 25
refl 8608
law 8611
subst 8610 148 6051 6810 8612
+ 1 146
= 8606 8614
refl 8605
law 8616
subst 8615 217 5 6870 8617
subst 8607 8608 8476 8613 8618
spec 6978 5 6979
subst 8604 8605 8476 8619 8620
= 8135 7417
refl 8144
law 8623
subst 8622 388 6220 6446 8624
subst 8601 8602 8476 8621 8625
refl 8598
law 8627
subst 8600 8144 8476 8626 8628
* 1 8135
= 8288 8630
refl 8282
law 8632
subst 8631 168 8013 8462 8633
subst 8290 8598 8477 8629 8634
subst 8290 8477 8301 8597 8635
subst 8290 8301 8292 8475 8636
subst 8290 8292 1577 8298 8637
subst 8289 8282 1577 8638 8633
* 3556 1
= 8640 8162
= 1 8285
= 8285 1
* 598 388
* 8644 1577
* 605 647
* 8646 3556
* 1 3556
= 8647 8648
* 605 1
= 8650 8219
spec 66 598 965
spec 8651 388 8652
refl 8645
law 8654
subst 8649 8644 1577 8653 8655
= 1 8647
* 8646 1
* 605 657
= 8658 8659
* 776 5
* 8661 1
* 776 59
= 8662 8663
all 8664
spec 86 598 965
spec 8665 388 8666
spec 8660 1577 8667
subst 8657 8645 8283 8668 8655
subst 8643 8645 8102 8656 8669
refl 8283
law 8671
subst 8642 8283 8102 8670 8672
refl 8103
law 8674
subst 8641 8102 8283 8673 8675
subst 8287 1577 8282 8639 8676
* 8135 1
* 2452 8678
* 8288 8650
= 8679 8680
* 2498 59
* 776 1
* 654 8683
= 8682 8684
all 8685
* 4157 59
* 1017 70
= 8687 8688
all 8689
all 8690
spec 444 168 965
spec 8691 598 8692
spec 8686 8144 8693
spec 8681 8145 8694
subst 8281 8284 8103 8677 8695
refl 8166
law 8697
subst 8280 8166 8103 8696 8698
refl 8160
law 8700
subst 8279 8103 8166 8699 8701
subst 8165 8168 8151 8277 8702
+ 8157 1
= 8158 8704
refl 8156
law 8706
subst 8705 8101 8104 965 8707
subst 8159 8160 8151 8703 8708
+ 8137 1
* 3557 8710
+ 8157 8255
= 8711 8712
* 8125 8
+ 8126 8261
= 8714 8715
all 8716
spec 74 1578 965
spec 8717 8146 8718
spec 8713 1 8719
subst 8154 8156 8151 8709 8720
mp 8152 8153 8721
intro 8722
mp 8143 8148 8723
intro 8724
mp 8134 965 8725
intro 8726
gen 8727
mp 8107 8123 8728
intro 8729
dne 8730
mp 8100 965 8731
intro 8732
gen 8733
mp 7992 8091 8734
intro 8735
dne 8736
mp 7989 965 8737
intro 8738
gen 8739
mp 468 965 8740
intro 8741
dne 8742
intro 8743
intro 8744
intro 8745
intro 8746
gen 8747
gen 8748
gen 8749
gen 8750
mp 491 7979 8751
intro 8752
* 6046 69
= 8754 1
* 112 83
* 112 69
* 127 8757
= 8758 1
* 112 6381
* 146 148
= 1 8761
spec 8360 70 8361
refl 440
law 8764
subst 8762 440 8760 8763 8765
= 8758 5922
= 8757 1
* 17 148
= 1 8769
= 8769 1
= 8769 70
refl 6381
law 8773
subst 8772 70 7417 7541 8774
subst 8771 7922 7785 7943 8775
subst 8770 6381 7785 8776 8774
* 17 64
= 8330 1
* 1 69
= 8339 59
refl 8780
law 8782
subst 8781 69 6075 7690 8783
* 7417 5
spec 7533 5 7534
* 70 5
= 8351 7417
refl 8787
law 8789
subst 8788 70 7417 7541 8790
= 1 8351
spec 7516 5 7546
subst 8792 8787 8778 8793 8790
subst 8779 8787 8785 8791 8794
subst 8779 8785 8780 8786 8795
subst 8779 8780 7785 8784 8796
= 8757 343
refl 83
law 8799
subst 8798 59 64 7509 8800
subst 8768 8778 7785 8797 8801
subst 8768 7785 6381 8777 8802
refl 8756
law 8804
subst 8767 83 6381 8803 8805
subst 8759 8760 440 8766 8806
spec 6784 59 6787
subst 8755 8756 440 8807 8808
gen 8809
gen 8810
gen 8811
gen 8812
mp 445 8753 8813
intro 8814
spec 427 1 965
mp 334 8816 965
* 168 1
* 17 7414
s 8819
= 8818 8820
imp 8821 89
all 8822
imp 8823 89
s 59
* 6 8825
= 8826 431
spec 8822 8825 965
s 64
* 193 8829
* 1 1
* 1 8831
s 8832
= 8830 8833
subst 263 5 193 965 1919
* 6 5
s 8836
* 270 8837
= 8838 1
+ 8831 8832
+ 8831 8840
+ 8831 8841
+ 1 8842
+ 1 8843
+ 1 8844
+ 51 8845
+ 51 8846
* 193 193
* 193 8848
s 8849
* 6 6
* 6 8851
s 8852
= 1 8853
= 8853 1
+ 8846 51
+ 429 430
+ 429 8857
+ 429 8858
+ 5 8859
+ 5 8860
+ 5 8861
+ 51 8862
+ 8863 51
= 8864 1
+ 8845 51
+ 51 8866
+ 8862 51
+ 51 8868
= 8869 216
= 8868 1
+ 51 8844
+ 1 8872
spec 6913 8844 6915
+ 8844 51
+ 1 8875
+ 8861 51
+ 5 8877
= 8878 8
= 8877 1
+ 51 8843
+ 1 8881
spec 6913 8843 6915
+ 8843 51
+ 1 8884
+ 8860 51
+ 5 8886
= 8887 8
= 8886 1
+ 51 8842
+ 1 8890
spec 6913 8842 6915
+ 8842 51
+ 1 8893
+ 8859 51
+ 5 8895
= 8896 8
= 8895 1
+ 51 8841
+ 8831 8899
+ 429 216
+ 429 1
+ 51 8902
= 8901 8903
+ 7414 8
+ 7414 1
+ 5 8906
= 8905 8907
all 8908
spec 34 8831 965
spec 8909 51 8910
spec 8904 8841 8911
+ 8841 51
+ 8831 8913
+ 8858 51
+ 429 8915
= 8916 8902
= 8915 1
+ 51 8840
+ 8831 8919
spec 8904 8840 8911
+ 8840 51
+ 8831 8922
+ 8857 51
+ 429 8924
= 8925 8902
= 8924 1
+ 51 8832
+ 8831 8928
spec 8904 8832 8911
+ 8832 51
+ 8831 8931
+ 430 51
+ 429 8933
= 8934 8902
+ 430 1
+ 1 430
= 8936 8937
spec 15 8832 965
spec 8938 51 8939
refl 8932
law 8941
subst 8935 8931 8928 8940 8942
+ 8857 1
+ 429 8936
= 8944 8945
+ 7414 5
+ 8947 1
= 8948 8905
all 8949
spec 23 8831 965
spec 8950 8832 8951
spec 8946 51 8952
subst 8927 8932 8929 8943 8953
subst 8927 8929 8919 8930 8954
refl 8923
law 8956
subst 8926 8922 8919 8955 8957
+ 8858 1
+ 429 8944
= 8959 8960
spec 8950 8840 8951
spec 8961 51 8962
subst 8918 8923 8920 8958 8963
subst 8918 8920 8899 8921 8964
refl 8914
law 8966
subst 8917 8913 8899 8965 8967
+ 8859 1
+ 429 8959
= 8969 8970
spec 8950 8841 8951
spec 8971 51 8972
subst 8898 8914 8900 8968 8973
subst 8898 8900 8890 8912 8974
refl 8894
law 8976
subst 8897 8893 8890 8975 8977
+ 8860 1
+ 5 8969
= 8979 8980
spec 22 8842 5358
spec 8981 51 8982
subst 8889 8894 8891 8978 8983
subst 8889 8891 8881 8892 8984
refl 8885
law 8986
subst 8888 8884 8881 8985 8987
+ 8861 1
+ 5 8979
= 8989 8990
spec 22 8843 5358
spec 8991 51 8992
subst 8880 8885 8882 8988 8993
subst 8880 8882 8872 8883 8994
refl 8876
law 8996
subst 8879 8875 8872 8995 8997
+ 8862 1
+ 5 8989
= 8999 9000
spec 22 8844 5358
spec 9001 51 9002
subst 8871 8876 8873 8998 9003
subst 8871 8873 8846 8874 9004
refl 8867
law 9006
subst 8870 8866 8846 9005 9007
+ 8863 1
+ 51 8999
= 9009 9010
spec 7464 8845 7465
spec 9011 51 9012
subst 8865 8867 8847 9008 9013
s 8846
= 1 8864
+ 8846 0
s 9017
+ 8863 0
s 9019
= 9020 193
add0 8846
law 9022
refl 9018
law 9024
subst 9021 9017 8846 9023 9025
addS 8846 0
law 9027
subst 8865 9018 9015 9026 9028
refl 8856
law 9030
subst 9016 8856 9015 9029 9031
= 8853 193
= 8852 1
+ 1 8831
+ 1 9035
+ 51 9036
* 216 9037
+ 5 429
+ 5 9039
+ 51 9040
* 5577 9041
= 9042 1
+ 1 8841
+ 9037 9044
+ 5 8858
+ 9041 9046
= 9047 1
+ 9036 9044
+ 51 9049
+ 9040 9046
+ 51 9051
= 9052 216
= 9051 1
+ 9035 9044
+ 1 9055
+ 9039 9046
+ 5 9057
= 9058 8
= 9057 1
+ 8831 9044
+ 1 9061
+ 429 9046
+ 5 9063
= 9064 8
+ 429 8
+ 5 8902
= 9066 9067
spec 8909 1 8910
spec 9068 8841 9069
refl 9062
law 9071
subst 9065 9061 8843 9070 9072
+ 9039 1
= 9074 9067
spec 22 8831 5358
spec 9075 9044 9076
subst 9060 9062 8844 9073 9077
refl 9056
law 9079
subst 9059 9055 8844 9078 9080
+ 9040 1
+ 5 9074
= 9082 9083
spec 22 9035 5358
spec 9084 9044 9085
subst 9054 9056 8845 9081 9086
refl 9050
law 9088
subst 9053 9049 8845 9087 9089
+ 9041 1
+ 51 9082
= 9091 9092
spec 7464 9036 7465
spec 9093 9044 9094
subst 9048 9050 8846 9090 9095
* 51 9037
* 1 9037
+ 9097 9098
* 51 9041
* 5 9041
+ 9100 9101
= 9102 1
+ 9037 9098
+ 9041 9101
= 9105 9091
= 9101 1
* 1 9036
+ 52 9108
* 5 9040
+ 5409 9110
= 9111 1
+ 1 9108
+ 5 9110
= 9114 8
= 9110 1
* 1 9035
+ 8831 9117
* 5 9039
+ 429 9119
= 9120 8902
* 5 8
+ 429 59
= 9122 9123
spec 73 1 5463
spec 9124 8831 9125
refl 9118
law 9127
subst 9121 9117 8840 9126 9128
spec 9124 9035 9125
subst 9116 9118 8841 9129 9130
refl 9113
law 9132
subst 9115 9108 8841 9131 9133
+ 1 9110
= 9111 9135
refl 9109
law 9137
subst 9136 52 1 5471 9138
subst 9112 9113 9044 9134 9139
spec 5478 9036 5479
subst 9107 9109 9044 9140 9141
refl 9104
law 9143
subst 9106 9098 9044 9142 9144
+ 1 9101
= 9102 9146
= 9100 1
* 51 9036
+ 7589 9149
* 51 9040
+ 7589 9151
= 9152 1
+ 51 9149
+ 51 9151
= 9155 216
= 9151 1
* 51 9035
+ 55 9158
* 51 9039
+ 217 9160
= 9161 1
+ 1 9158
+ 5 9160
= 9164 8
= 9160 1
* 51 8831
+ 55 9167
* 51 429
+ 217 9169
= 9170 1
+ 1 9167
+ 5 9169
= 9173 8
spec 56 8831 965
refl 9172
law 9176
subst 9174 9167 8831 9175 9177
+ 1 9169
= 9170 9179
refl 9168
law 9181
subst 9180 55 1 5981 9182
subst 9171 9172 9035 9178 9183
spec 6881 1 6882
spec 6880 8831 9185
subst 9166 9168 9035 9184 9186
refl 9163
law 9188
subst 9165 9158 9035 9187 9189
+ 1 9160
= 9161 9191
refl 9159
law 9193
subst 9192 55 1 5981 9194
subst 9162 9163 9036 9190 9195
spec 6880 9035 9185
subst 9157 9159 9036 9196 9197
refl 9154
law 9199
subst 9156 9149 9036 9198 9200
+ 1 9151
= 9152 9202
refl 9150
law 9204
subst 9203 7589 51 7604 9205
subst 9153 9154 9037 9201 9206
spec 7611 9036 7612
subst 9148 9150 9037 9207 9208
refl 9099
law 9210
subst 9147 9097 9037 9209 9211
subst 9103 9104 9045 9145 9212
spec 5581 1 5582
spec 5580 9037 9214
subst 9043 9099 9045 9213 9215
subst 9043 9045 8846 9096 9216
* 216 8848
* 5577 8851
= 9219 5578
= 8851 1
* 216 216
* 5577 5577
= 9223 1
+ 216 9035
spec 7463 9035 8057
* 1 216
+ 7609 9227
* 51 5577
* 5 5577
+ 9229 9230
= 9231 1
+ 216 9227
+ 5577 9230
= 9234 7462
= 9230 1
+ 52 8831
+ 5409 429
+ 1 429
= 9238 9239
refl 9237
law 9241
subst 9240 52 1 5471 9242
spec 5478 1 5479
subst 9236 9237 9035 9243 9244
refl 9233
law 9246
subst 9235 9227 9035 9245 9247
+ 1 9230
= 9231 9249
= 9229 1
+ 7589 217
= 9252 1
+ 51 55
+ 51 217
= 9255 216
refl 9254
law 9257
subst 9256 55 1 5981 9258
+ 1 217
= 9252 9260
refl 7610
law 9262
subst 9261 7589 51 7604 9263
subst 9253 9254 216 9259 9264
spec 7611 1 7612
subst 9251 7610 216 9265 9266
refl 9228
law 9268
subst 9250 7609 216 9267 9269
subst 9232 9233 9225 9248 9270
spec 5580 216 9214
subst 9224 9228 9225 9271 9272
subst 9224 9225 9037 9226 9273
* 216 193
* 5577 6
= 9276 5578
refl 9275
law 9278
subst 9277 193 216 8080 9279
* 1 6
= 8851 9281
refl 8848
law 9283
subst 9282 193 216 8080 9284
subst 9221 9275 9222 9280 9285
subst 9221 9222 9037 9274 9286
refl 9218
law 9288
subst 9220 8848 9037 9287 9289
* 1 8851
= 8852 9291
refl 8849
law 9293
subst 9292 193 216 8080 9294
subst 9034 9218 9038 9290 9295
subst 9034 9038 8846 9217 9296
refl 8850
law 9298
subst 9033 8849 8846 9297 9299
subst 8855 9015 8856 9032 9300
subst 8855 8856 8847 9014 9301
subst 8854 8850 8847 9302 9299
+ 51 216
+ 51 9035
* 9304 9305
+ 51 5577
+ 51 9039
* 9307 9308
= 9309 1
+ 1 9044
+ 51 9311
+ 9305 9312
+ 5 9046
+ 51 9314
+ 9308 9315
= 9316 1
+ 9035 9312
+ 51 9318
+ 9039 9315
+ 51 9320
= 9321 216
= 9320 1
+ 8831 9312
+ 1 9324
+ 429 9315
+ 5 9326
= 9327 8
= 9326 1
+ 8831 9311
+ 51 9330
+ 429 9314
+ 51 9332
= 9333 216
= 9332 1
spec 9068 9044 9069
subst 9335 9062 8844 9073 9336
refl 9331
law 9338
subst 9334 9330 8844 9337 9339
spec 8904 9311 8911
subst 9329 9331 8872 9340 9341
refl 9325
law 9343
subst 9328 9324 8872 9342 9344
spec 9075 9312 9076
subst 9323 9325 8873 9345 9346
subst 9323 8873 8846 8874 9347
refl 9319
law 9349
subst 9322 9318 8846 9348 9350
+ 9308 1
+ 51 9074
= 9352 9353
spec 7464 9035 7465
spec 9354 9312 9355
subst 9317 9319 8847 9351 9356
* 51 9305
* 216 9305
+ 9358 9359
* 51 9308
* 5577 9308
+ 9361 9362
= 9363 1
+ 9305 9359
+ 9308 9362
= 9366 9352
= 9362 1
+ 1 8840
+ 9305 9369
+ 5 8857
+ 9308 9371
= 9372 1
+ 9035 9369
+ 51 9374
+ 9039 9371
+ 51 9376
= 9377 216
= 9376 1
+ 8831 9369
+ 1 9380
+ 429 9371
+ 5 9382
= 9383 8
spec 9068 8840 9069
refl 9381
law 9386
subst 9384 9380 9044 9385 9387
spec 9075 9369 9076
subst 9379 9381 9311 9388 9389
refl 9375
law 9391
subst 9378 9374 9311 9390 9392
spec 9354 9369 9355
subst 9373 9375 9312 9393 9394
* 1 9305
+ 9358 9396
* 5 9308
+ 9361 9398
= 9399 1
+ 9305 9396
+ 9308 9398
= 9402 9352
= 9398 1
+ 52 9117
+ 5409 9119
= 9406 1
+ 1 9117
+ 5 9119
= 9409 8
refl 9408
law 9411
subst 9410 9117 8840 9126 9412
+ 1 9119
= 9406 9414
refl 9405
law 9416
subst 9415 52 1 5471 9417
subst 9407 9408 9369 9413 9418
spec 5478 9035 5479
subst 9404 9405 9369 9419 9420
refl 9401
law 9422
subst 9403 9396 9369 9421 9423
+ 1 9398
= 9399 9425
= 9361 1
+ 7589 9158
+ 7589 9160
= 9429 1
+ 51 9158
+ 51 9160
= 9432 216
refl 9431
law 9434
subst 9433 9158 9035 9187 9435
= 9429 9191
refl 9428
law 9438
subst 9437 7589 51 7604 9439
subst 9430 9431 9305 9436 9440
spec 7611 9035 7612
subst 9427 9428 9305 9441 9442
refl 9397
law 9444
subst 9426 9358 9305 9443 9445
subst 9400 9401 9370 9424 9446
spec 5580 9305 9214
subst 9368 9397 9370 9447 9448
subst 9368 9370 9312 9395 9449
refl 9365
law 9451
subst 9367 9359 9312 9450 9452
+ 1 9362
= 9363 9454
refl 9360
law 9456
subst 9455 9358 9305 9443 9457
subst 9364 9365 9313 9453 9458
* 9307 1
+ 55 5578
= 9460 9461
spec 5581 216 5582
spec 9462 9305 9463
subst 9310 9360 9313 9459 9464
subst 9310 9313 8847 9357 9465
* 193 1
s 9467
* 9304 9468
* 9307 8837
= 9470 9460
= 8837 1
+ 9035 51
+ 9039 51
= 9474 1
+ 51 8831
+ 1 9476
spec 6913 8831 6915
+ 8831 51
+ 1 9479
+ 429 51
+ 5 9481
= 9482 8
= 8902 9239
spec 15 8831 965
spec 9484 51 9485
refl 9480
law 9487
subst 9483 9479 9476 9486 9488
spec 9075 51 9076
subst 9475 9480 9477 9489 9490
subst 9475 9477 9305 9478 9491
s 9035
= 1 9474
+ 9035 0
s 9495
+ 9039 0
s 9497
= 9498 193
add0 9035
law 9500
refl 9496
law 9502
subst 9499 9495 9035 9501 9503
addS 9035 0
law 9505
subst 9475 9496 9493 9504 9506
refl 9473
law 9508
subst 9494 9473 9493 9507 9509
= 8837 193
= 8836 1
* 216 1
* 5577 5
= 9514 1
+ 55 8831
+ 217 429
= 9517 9239
refl 9516
law 9519
subst 9518 55 1 5981 9520
spec 5580 1 9214
subst 9515 9516 9035 9521 9522
= 8836 64
refl 9467
law 9525
subst 9524 193 216 8080 9526
subst 9512 9513 9035 9523 9527
refl 9468
law 9529
subst 9511 9467 9035 9528 9530
subst 9472 9493 9473 9510 9531
subst 9472 9473 9305 9492 9532
refl 9469
law 9534
subst 9471 9468 9305 9533 9535
* 1 8837
= 8838 9537
s 193
= 270 1
+ 216 51
+ 5577 51
= 9542 1
+ 51 8061
+ 51 8029
= 9545 216
refl 9544
law 9547
subst 9546 8061 216 8063 9548
spec 7463 51 8057
subst 9543 9544 9304 9549 9550
s 216
= 1 9542
+ 216 0
s 9554
+ 5577 0
s 9556
= 9557 193
add0 216
law 9559
refl 9555
law 9561
subst 9558 9554 216 9560 9562
addS 216 0
law 9564
subst 9543 9555 9552 9563 9565
refl 9541
law 9567
subst 9553 9541 9552 9566 9568
= 270 193
refl 9539
law 9571
subst 9570 193 216 8080 9572
subst 9540 9552 9541 9569 9573
subst 9540 9541 9304 9551 9574
* 9539 9468
refl 9576
law 9577
subst 9538 9539 9304 9575 9578
subst 8839 9469 9306 9536 9579
subst 8839 9306 8847 9466 9580
subst 8839 8847 8850 9303 9581
subst 8834 193 5 8835 9582
mp 8827 8828 9583
intro 9584
mp 8824 965 9585
intro 9586
gen 9587
mp 196 8817 9588
intro 9589
dne 9590
intro 9591
gen 9592
mp 437 8815 9593
intro 9594
spec 198 1 965
= 0 1
imp 9597 89
imp 334 9598
spec 189 0 965
spec 9599 1 9600
mp 334 9601 965
subst 1878 1 0 965 4287
mp 9597 9602 9603
intro 9604
mp 192 9596 9605
intro 9606
gen 9607
mp 428 9595 9608
intro 9609
imp 415 89
all 9611
= 3950 17
imp 9613 89
all 9614
imp 9615 89
imp 9616 89
imp 702 9617
imp 9618 89
imp 9619 89
all 9620
imp 9621 89
* 193 5
spec 405 9623 965
spec 9622 17 9624
imp 710 89
all 9626
imp 9627 89
spec 9626 1 965
imp 3957 710
* 471 1
+ 9631 5
= 9632 598
imp 9633 89
all 9634
imp 9635 89
imp 9636 89
imp 1179 9637
imp 9638 89
imp 9639 1188
all 9640
= 408 605
imp 9642 89
all 9643
imp 9644 89
imp 9645 89
imp 241 9646
imp 9647 89
= 605 243
imp 9649 89
all 9650
imp 9651 89
imp 9652 89
imp 241 9653
imp 9654 89
imp 9648 9655
all 9656
all 9657
spec 419 112 965
spec 9658 17 9659
spec 9641 5 9660
spec 9630 1 9661
mp 415 9662 965
mp 250 9629 9663
intro 9664
mp 9628 965 9665
intro 9666
gen 9667
mp 9612 9625 9668
intro 9669
dne 9670
gen 9671
gen 9672
gen 9673
mp 426 9610 9674
intro 9675
mp 414 965 4096
intro 9677
dne 9678
mp 241 965 9679
mp 412 965 965
intro 9681
intro 9682
mp 414 965 9683
intro 9684
dne 9685
spec 550 1 965
= 454 1
= 1 4109
subst 9689 408 127 965 4120
subst 9688 408 243 4121 9690
mp 244 9687 9691
intro 9692
mp 552 965 9693
intro 9694
gen 9695
mp 411 9686 9696
intro 9697
dne 9698
mp 247 9680 9699
intro 9700
intro 9701
gen 9702
gen 9703
gen 9704
gen 9705
mp 420 9676 9706
intro 9707
= 394 168
imp 9709 89
all 9710
imp 9711 89
imp 9712 89
imp 392 9713
imp 9714 89
imp 9715 89
all 9716
imp 9717 89
imp 404 9718
all 9719
= 7 168
imp 9721 89
all 9722
imp 9723 89
+ 8818 5
= 9725 0
imp 9726 89
all 9727
imp 9728 89
imp 9729 89
imp 9724 9730
imp 9731 89
imp 9732 89
all 9733
imp 9734 89
ind 404
+ 58 0
= 9737 0
imp 9738 89
all 9739
imp 9740 89
imp 9741 89
imp 325 9742
imp 9743 89
spec 9733 0 965
mp 325 965 7994
* 193 0
+ 9747 0
= 9748 0
spec 9739 0 965
* 6 0
+ 9751 0
= 9752 1
mul0 193
law 9754
add0 9747
law 9756
subst 9753 9747 0 9755 9757
mp 9749 9750 9758
intro 9759
mp 9741 9746 9760
intro 9761
mp 9744 9745 9762
intro 9763
mp 9735 9736 9764
+ 657 5
= 9766 388
imp 9767 89
all 9768
imp 9769 89
imp 9770 89
imp 7082 9771
imp 9772 89
imp 9773 89
all 9774
imp 9775 89
mp 398 965 965
intro 9777
intro 9778
mp 400 965 9779
intro 9780
dne 9781
+ 4161 5
= 9783 647
imp 9784 89
all 9785
imp 9786 89
imp 9787 89
imp 7173 9788
imp 9789 89
imp 9790 89
all 9791
imp 9792 89
= 6 388
imp 9794 89
= 1498 647
imp 9796 89
all 9797
imp 9798 89
+ 657 168
= 9800 388
imp 9801 89
all 9802
imp 9803 89
imp 9804 89
imp 9799 9805
imp 9806 89
spec 9791 6 965
imp 8028 89
= 900 5
imp 9810 89
all 9811
imp 9812 89
imp 9809 9813
imp 1547 9814
spec 210 6 965
spec 9815 388 9816
mp 3263 9817 965
mp 9795 9818 965
mp 9799 965 9819
+ 393 6
= 9821 168
spec 9802 1 965
+ 654 168
= 9824 1
s 394
s 4143
= 9827 193
refl 9826
law 9829
subst 9828 394 17 965 9830
addS 393 5
law 9832
subst 9825 9826 168 9831 9833
mp 9822 9823 9834
intro 9835
mp 9804 9820 9836
intro 9837
mp 9807 9808 9838
intro 9839
mp 9793 965 9840
intro 9841
+ 657 0
= 9843 388
imp 9844 89
all 9845
imp 9846 89
imp 9847 89
imp 4924 9848
imp 9849 89
spec 9791 0 965
spec 325 112 965
mp 4924 965 9852
* 388 193
+ 9854 0
= 9855 168
spec 9845 193 965
+ 4592 0
= 9858 1
+ 393 388
= 4433 1
+ 64 1
+ 64 168
= 9862 9863
= 1 647
= 1 168
refl 6
law 9867
subst 9866 6 388 965 9868
refl 388
law 9870
subst 9865 388 6 9869 9871
+ 58 6
refl 9873
law 9874
subst 9864 6 388 9872 9875
subst 9861 9821 168 9834 9876
mulS 388 1
law 9878
add0 9854
law 9880
subst 9859 9854 9860 9879 9881
subst 9859 9860 168 9877 9882
mp 9856 9857 9883
intro 9884
mp 9847 9853 9885
intro 9886
mp 9850 9851 9887
intro 9888
mp 9793 965 9889
intro 9890
mp 9795 9842 9891
intro 9892
dne 9893
mp 9793 965 9894
intro 9895
gen 9896
mp 397 9782 9897
intro 9898
dne 9899
intro 9900
mp 400 965 4322
intro 9902
dne 9903
mp 392 9901 9904
mp 9776 965 9905
intro 9906
gen 9907
mp 403 965 9908
intro 9909
dne 9910
intro 9911
gen 9912
mp 9720 9765 9913
gen 9914
mp 406 9708 9915
intro 9916
= 8 388
imp 9918 89
all 9919
imp 9920 89
imp 9921 373
imp 334 9922
all 9923
imp 9924 377
imp 9925 89
imp 9926 89
imp 334 9927
imp 9928 89
imp 9929 89
all 9930
imp 9931 89
imp 385 9932
all 9933
= 8 0
imp 9935 89
all 9936
imp 9937 89
imp 9938 373
imp 334 9939
all 9940
imp 9941 200
imp 9942 89
imp 9943 89
imp 334 9944
imp 9945 89
imp 9946 89
all 9947
imp 9948 89
ind 385
= 59 168
imp 9951 89
all 9952
imp 9953 89
imp 9938 9954
imp 334 9955
all 9956
imp 102 89
imp 9957 9958
imp 9959 89
imp 9960 89
imp 325 9961
imp 9962 89
spec 9947 193 965
= 216 0
imp 9965 89
all 9966
imp 9967 89
spec 181 0 965
imp 108 334
imp 330 9970
all 9971
spec 125 51 965
spec 9972 1 9973
spec 9971 0 9974
mp 334 9975 965
mp 9938 9976 965
mp 9968 9969 9977
intro 9978
dne 9979
intro 9980
intro 9981
gen 9982
mp 9957 965 9983
mp 102 9984 3932
intro 9985
mp 9960 9746 9986
intro 9987
mp 9963 9964 9988
intro 9989
mp 9949 9950 9990
= 8 647
imp 9992 89
all 9993
imp 9994 89
imp 9995 373
imp 334 9996
all 9997
imp 721 89
imp 9998 9999
imp 10000 89
imp 10001 89
imp 334 10002
imp 10003 89
imp 10004 89
all 10005
imp 10006 89
* 5 168
= 216 10008
imp 10009 89
all 10010
imp 10011 89
* 17 388
= 59 10013
imp 10014 89
all 10015
imp 10016 89
imp 9921 10017
imp 334 10018
all 10019
= 113 10008
imp 10021 89
all 10022
imp 10023 89
imp 10024 89
imp 10020 10025
imp 10026 89
imp 10027 89
imp 10012 10028
imp 10029 89
spec 10005 9281 965
= 216 168
imp 10032 89
all 10033
imp 10034 89
spec 341 1 965
spec 340 6 10036
mp 334 10037 965
spec 325 5 965
mp 10035 10038 10039
mp 10012 965 10040
imp 9866 89
= 70 112
imp 10043 89
all 10044
imp 10045 89
= 70 148
imp 10047 89
all 10048
imp 10049 89
imp 10046 10050
spec 354 1 965
spec 353 5 10052
spec 10051 168 10053
imp 453 260
imp 334 10055
spec 10056 1 965
mp 334 10057 965
spec 356 17 7296
spec 209 168 4698
mp 9921 10060 965
mp 10042 10061 965
mp 392 10059 10062
mp 369 10058 10063
mp 373 10054 10064
mp 10017 965 10065
intro 10066
= 64 10008
spec 10015 5 965
= 7417 10013
subst 1878 1 168 965 4287
* 1 388
= 393 10072
spec 66 168 965
spec 10073 5 10074
subst 10070 168 1 10071 10075
mp 10068 10069 10076
intro 10077
mp 10017 965 10078
intro 10079
mp 10042 10067 10080
intro 10081
dne 10082
intro 10083
intro 10084
gen 10085
mp 10020 965 10086
= 8 10008
imp 10088 89
all 10089
imp 10090 89
spec 3038 1 3039
spec 4865 9281 10092
mp 121 10093 965
spec 364 1 965
spec 363 6 10095
mp 10035 10096 10039
mp 10091 10094 10097
mp 10024 10087 10098
intro 10099
mp 10027 10041 10100
intro 10101
mp 10030 10031 10102
intro 10103
intro 10104
mp 121 965 965
intro 10106
intro 10107
mp 378 965 10108
intro 10109
dne 10110
mp 121 10105 10111
intro 10112
mp 376 965 965
intro 10114
intro 10115
mp 378 965 10116
intro 10117
dne 10118
mp 376 10113 10119
intro 10120
mp 379 965 965
intro 10122
intro 10123
mp 381 965 10124
intro 10125
dne 10126
mp 379 10121 10127
intro 10128
mp 381 965 3220
intro 10130
dne 10131
mp 334 10129 10132
intro 10133
mp 382 10134 965
mp 10007 965 10135
intro 10136
gen 10137
mp 384 965 10138
intro 10139
dne 10140
intro 10141
gen 10142
mp 9934 9991 10143
gen 10144
mp 387 9917 10145
intro 10146
+ 5412 1
= 10148 69
imp 10149 89
all 10150
imp 10151 89
= 25 5412
imp 10153 89
all 10154
imp 10155 89
= 113 6265
imp 10157 89
all 10158
imp 10159 89
+ 6265 1
= 10161 5
imp 10162 89
all 10163
imp 10164 89
imp 10165 121
imp 10160 10166
spec 4866 5409 4867
spec 10167 59 10168
= 5 5409
spec 4705 5409 4706
= 1 5412
refl 5409
law 10173
subst 10172 5409 5 5435 10174
mp 10170 10171 10175
mp 10156 10169 10176
= 10161 148
imp 10178 89
all 10179
imp 10180 89
imp 334 10181
imp 7104 10182
= 147 6276
imp 10184 89
all 10185
imp 10186 89
imp 108 10187
imp 4916 10188
all 10189
= 2754 112
imp 10191 89
all 10192
imp 10193 89
* 454 17
+ 10195 1
= 10196 148
imp 10197 89
all 10198
imp 10199 89
imp 108 10200
imp 10194 10201
all 10202
all 10203
spec 157 5 965
spec 10204 5 10205
spec 10190 51 10206
spec 10183 1 10207
mp 3255 10208 3257
mp 334 10209 965
mp 10152 10177 10210
intro 10211
gen 10212
gen 10213
mp 365 10147 10214
intro 10215
+ 8031 1
= 10217 8029
imp 10218 89
all 10219
imp 10220 89
= 6143 18
imp 10222 89
all 10223
imp 10224 89
imp 10225 4863
all 10226
spec 166 5 965
spec 10227 1 10228
spec 164 51 10229
= 169 8029
imp 10231 89
all 10232
imp 10233 89
= 10217 168
imp 10235 89
all 10236
imp 10237 89
+ 6428 1
= 10239 388
imp 10240 89
all 10241
imp 10242 89
= 10239 5
imp 10244 89
all 10245
imp 10246 89
imp 1547 10247
imp 10243 10248
+ 5590 1
= 10250 17
imp 10251 89
all 10252
imp 10253 89
= 10250 5
imp 10255 89
all 10256
imp 10257 89
imp 108 10258
imp 10254 10259
all 10260
spec 125 8029 965
spec 10261 6 10262
spec 10249 8061 10263
= 8029 6
imp 8033 10247
spec 110 8029 965
spec 10266 6 10267
subst 9866 6 5577 8050 9868
subst 8033 5577 6 10269 8030
mp 10265 10268 10270
mp 10238 10264 10271
= 7 8029
imp 10273 89
all 10274
imp 10275 89
= 751 168
imp 10277 89
all 10278
imp 10279 89
imp 186 1547
imp 10280 10281
spec 3318 193 3319
spec 10282 8061 10283
mp 173 10284 965
= 193 8061
imp 8060 186
spec 110 193 965
spec 10287 8061 10288
subst 8064 8061 216 8063 8078
subst 8060 216 8061 10290 8080
mp 10286 10289 10291
mp 10276 10285 10292
mp 10234 10272 10293
mp 10221 10230 10294
intro 10295
gen 10296
gen 10297
mp 358 10216 10298
intro 10299
= 5922 438
imp 10301 89
all 10302
imp 10303 89
* 112 64
= 10305 69
spec 10302 64 965
* 127 6075
= 10308 1
* 343 5
* 6276 17
= 10311 7417
refl 10310
law 10313
subst 10312 343 17 965 10314
= 1 10311
spec 6785 1 6786
spec 6311 5 10317
subst 10316 10310 10305 10318 10314
subst 10309 10310 69 10315 10319
mp 10306 10307 10320
intro 10321
mp 10304 965 10322
intro 10323
gen 10324
mp 346 965 10325
intro 10326
dne 10327
intro 10328
gen 10329
gen 10330
gen 10331
mp 355 10300 10332
intro 10333
+ 7589 1
= 10335 69
imp 10336 89
all 10337
imp 10338 89
= 216 7589
imp 10340 89
all 10341
imp 10342 89
= 10335 5
imp 10344 89
all 10345
imp 10346 89
imp 10347 334
imp 10343 10348
spec 9972 7589 9973
spec 10349 59 10350
= 51 7589
= 51 1
imp 10353 334
spec 110 51 965
spec 10354 7589 10355
= 1 7589
refl 7589
law 10358
subst 10357 7589 51 7604 10359
mp 10352 10356 10360
mp 10343 10351 10361
= 10335 148
imp 10363 89
all 10364
imp 10365 89
imp 334 10366
imp 579 10367
= 4935 6276
imp 10369 89
all 10370
imp 10371 89
imp 108 10372
imp 449 10373
all 10374
spec 4950 5 4951
spec 10375 51 10376
spec 10368 1 10377
mp 330 10378 965
mp 334 10379 965
mp 10339 10362 10380
intro 10381
intro 10382
gen 10383
gen 10384
mp 342 10334 10385
intro 10386
imp 97 325
spec 175 0 965
spec 10388 1 10389
mp 97 10390 7064
gen 10391
mp 326 10387 10392
intro 10393
= 0 224
imp 10395 89
all 10396
imp 10397 89
imp 10398 89
imp 222 10399
imp 10400 89
= 0 280
imp 10402 89
all 10403
imp 10404 89
imp 10405 89
imp 278 10406
imp 10407 89
imp 269 10408
= 0 294
imp 10410 89
all 10411
imp 10412 89
imp 10413 89
imp 293 10414
imp 10415 89
imp 289 10416
imp 10417 89
imp 10409 10418
imp 10419 89
imp 3291 10420
imp 235 10421
all 10422
all 10423
imp 10401 89
imp 10424 10425
imp 10426 89
imp 10427 89
imp 10401 10428
imp 10429 89
imp 10430 89
all 10431
imp 10432 89
spec 319 0 965
* 51 0
s 10435
= 216 10436
imp 10437 89
all 10438
imp 10439 89
* 1 10436
+ 10441 0
= 0 10442
imp 10443 89
all 10444
imp 10445 89
imp 10446 89
imp 10440 10447
imp 10448 89
* 168 0
s 10450
= 7 10451
imp 10452 89
all 10453
imp 10454 89
* 1 10451
+ 10456 5
= 0 10457
imp 10458 89
all 10459
imp 10460 89
imp 10461 89
imp 10455 10462
imp 10463 89
* 272 0
s 10465
= 271 10466
imp 10467 89
all 10468
imp 10469 89
* 1 10466
+ 10471 6
= 0 10472
imp 10473 89
all 10474
imp 10475 89
imp 10476 89
imp 10470 10477
imp 10478 89
imp 269 10479
= 7 10466
imp 10481 89
all 10482
imp 10483 89
+ 10471 5
= 0 10485
imp 10486 89
all 10487
imp 10488 89
imp 10489 89
imp 10484 10490
imp 10491 89
imp 289 10492
imp 10493 89
imp 10480 10494
imp 10495 89
imp 10464 10496
imp 235 10497
all 10498
all 10499
imp 10449 89
imp 10500 10501
imp 10502 89
imp 10503 89
imp 10449 10504
imp 10505 89
spec 10431 0 965
+ 51 0
= 10508 10436
spec 10438 0 965
= 10508 1
= 1 10436
= 10436 193
mul0 51
law 10514
refl 10436
law 10516
subst 10513 10435 0 10515 10517
subst 10512 10436 51 10518 10517
add0 51
law 10520
subst 10511 51 10436 10519 10521
mp 10509 10510 10522
intro 10523
mp 10440 965 10524
* 0 10436
+ 10526 0
= 0 10527
spec 10444 0 965
= 1 10527
= 10527 1
+ 0 0
add0 0
law 10533
= 10527 8066
= 10526 1
* 0 51
spec 49 51 965
= 10526 48
refl 10526
law 10540
subst 10539 10436 51 10518 10541
subst 10536 10537 0 10538 10542
refl 10527
law 10544
subst 10535 10526 0 10543 10545
subst 10531 10532 0 10534 10546
subst 10530 10527 0 10547 10545
mp 10528 10529 10548
intro 10549
mp 10446 10525 10550
intro 10551
mp 10449 965 10552
mp 10500 965 3331
mp 10449 10554 10552
intro 10555
mp 10503 10553 10556
intro 10557
mp 10506 10507 10558
intro 10559
mp 10433 10434 10560
intro 10561
mp 321 10394 10562
intro 10563
spec 3318 1 3319
spec 7058 5 10565
spec 1858 1 1859
mp 108 10567 965
mp 187 10568 965
mp 186 10566 10569
mp 204 10570 965
mp 3300 3301 10571
intro 10572
dne 10573
intro 10574
intro 10575
gen 10576
gen 10577
mp 215 10564 10578
intro 10579
mp 192 9596 965
= 648 112
imp 10582 89
all 10583
imp 10584 89
spec 10583 1 965
+ 647 5
= 10587 1
= 1 133
refl 135
law 10590
subst 10589 135 17 965 10591
subst 1048 17 135 10592 5233
= 10587 128
+ 51 3045
+ 112 193
+ 127 6
= 1 10597
= 10597 1
+ 112 216
+ 127 5577
= 10601 1
+ 51 113
+ 51 2844
= 10604 216
spec 5815 1 5816
refl 10603
law 10607
subst 10605 113 3045 10606 10608
+ 127 216
+ 51 128
= 10610 10611
spec 5827 51 5828
spec 10612 1 10613
subst 10602 10603 10595 10609 10614
= 10597 128
refl 10596
law 10617
subst 10616 193 216 8080 10618
subst 10599 10600 10595 10615 10619
subst 10598 10596 10595 10620 10618
+ 6220 1
+ 5558 5
= 10623 1
+ 5558 1
= 10625 10611
spec 7464 112 7465
spec 10626 1 10627
subst 10624 10603 10595 10609 10628
= 10587 13
refl 751
law 10631
subst 10630 388 6220 6446 10632
subst 10588 10622 10595 10629 10633
subst 10588 10595 10596 10621 10634
subst 10594 193 5 8835 10635
subst 10588 135 17 10593 10636
mp 7053 10586 10637
intro 10638
mp 10585 965 10639
intro 10640
gen 10641
mp 196 10581 10642
intro 10643
dne 10644
mp 7056 965 10645
intro 10646
= 112 1
= 112 113
= 1 6432
refl 8036
law 10651
subst 10650 8036 17 8452 10652
subst 10649 0 1 9603 10653
subst 10648 25 5 965 10654
mp 37 965 10655
intro 10656
dne 10657
mp 7056 965 10658
intro 10659
mp 192 10647 10660
intro 10661
dne 10662
mp 7056 965 10663
intro 10664
gen 10665
mp 107 965 10666
intro 10667
dne 10668
intro 10669
intro 10670
gen 10671
gen 10672
mp 211 10580 10673
intro 10674
imp 186 89
= 8 168
imp 10677 89
all 10678
imp 10679 89
imp 10676 10680
all 10681
imp 206 10682
all 10683
imp 97 89
imp 10685 9938
all 10686
ind 206
mp 97 965 7064
intro 10689
dne 10690
intro 10691
gen 10692
mp 10687 10688 10693
= 25 388
imp 10695 89
all 10696
imp 10697 89
spec 175 1 965
spec 174 17 10699
imp 9999 453
spec 10701 1 965
= 648 6
imp 10703 89
all 10704
imp 10705 89
imp 721 10706
spec 175 17 965
spec 10707 1 10708
mp 121 10709 965
subst 3315 193 5 8835 10710
mp 7056 965 10711
intro 10712
mp 377 10702 10713
mp 369 10700 10714
subst 9995 193 5 8835 10715
mp 10698 965 10716
intro 10717
gen 10718
mp 196 10581 10719
intro 10720
dne 10721
mp 10680 965 10722
intro 10723
spec 97 6 965
subst 9921 0 1 9603 10725
mp 10680 965 10726
intro 10727
mp 192 10724 10728
intro 10729
dne 10730
intro 10731
gen 10732
intro 10733
gen 10734
mp 10684 10694 10735
mp 207 10675 10736
intro 10737
= 193 0
imp 10739 89
= 6 193
imp 10741 89
all 10742
imp 10743 89
imp 10740 10744
imp 198 10745
all 10746
= 0 0
imp 10748 89
= 0 193
imp 10750 89
all 10751
imp 10752 89
imp 10749 10753
ind 198
refl 0
law 10756
mp 10748 965 10757
intro 10758
dne 10759
intro 10760
mp 10754 10755 10761
= 193 193
spec 10742 1 965
refl 193
law 10765
mp 10763 10764 10766
intro 10767
intro 10768
intro 10769
gen 10770
mp 10747 10762 10771
mp 199 10738 10772
intro 10773
mp 186 10566 965
spec 110 1 965
spec 109 5 10776
subst 263 5 1 965 1919
mp 1878 10777 10778
mp 204 10775 10779
mp 3300 3301 10780
intro 10781
intro 10782
gen 10783
gen 10784
mp 190 10774 10785
intro 10786
nz 1
law 10788
+ 5 193
= 10790 8034
+ 1 6
= 10792 8066
= 6 0
imp 10793 10794
+ 1 168
= 10796 13
= 168 5
imp 10797 10798
all 10799
spec 46 193 965
spec 10800 0 10801
spec 10795 5 10802
+ 17 6
= 10804 1
= 1 8036
refl 8034
law 10807
subst 10806 8034 5 8040 10808
subst 8012 5 8034 10809 965
+ 17 5577
= 10811 1
+ 17 216
= 10813 8022
spec 5668 51 5669
spec 10814 1 10815
subst 10812 6912 8009 8020 10816
= 10804 25
refl 10790
law 10819
subst 10818 193 216 8080 10820
subst 10805 6911 8009 10817 10821
subst 10805 8009 7 8055 10822
subst 10805 7 8034 10810 10823
mp 10791 10803 10824
mp 10739 10789 10825
mp 89 965 10826
intro 10827
gen 10828
mp 179 965 10829
intro 10830
dne 10831
intro 10832
gen 10833
mp 182 10787 10834
intro 10835
spec 10278 1 965
+ 388 5
= 10838 193
= 1 135
refl 25
law 10841
subst 10840 25 5 965 10842
subst 263 5 25 10843 1919
= 10838 1
+ 51 42
s 25
s 135
= 1 10848
= 10848 1
+ 42 51
+ 5 112
+ 10852 51
= 10853 1
+ 1 8013
spec 6913 17 6915
+ 1 8031
+ 5 6428
= 10858 8
refl 10857
law 10860
subst 10859 8031 8013 8447 10861
+ 10852 1
= 10863 5666
spec 22 17 5358
spec 10864 51 10865
subst 10854 10857 10855 10862 10866
subst 10854 10855 10846 10856 10867
s 42
= 1 10853
+ 42 0
s 10871
+ 10852 0
s 10873
= 10874 193
add0 42
law 10876
refl 10872
law 10878
subst 10875 10871 42 10877 10879
addS 42 0
law 10881
subst 10854 10872 10869 10880 10882
refl 10851
law 10884
subst 10870 10851 10869 10883 10885
= 10848 193
spec 3046 1 3047
refl 10847
law 10889
subst 10887 25 42 10888 10890
subst 10850 10869 10851 10886 10891
subst 10850 10851 10846 10868 10892
subst 10849 10847 10846 10893 10890
+ 6220 5
= 10895 1
+ 51 135
= 10897 216
refl 8022
law 10899
subst 10898 25 42 10888 10900
= 10622 10603
spec 7464 17 7465
spec 10902 1 10903
subst 10896 8022 10846 10901 10904
= 10838 13
refl 169
law 10907
subst 10906 168 8013 8462 10908
subst 10845 8021 10846 10905 10909
subst 10845 10846 10847 10894 10910
subst 10839 25 5 10844 10911
mp 170 10837 10912
intro 10913
mp 10280 965 10914
intro 10915
gen 10916
mp 107 965 10917
intro 10918
dne 10919
intro 10920
gen 10921
gen 10922
mp 176 10836 10923
intro 10924
spec 130 1 965
+ 113 5
= 10927 18
= 6143 113
= 2844 112
imp 10929 10930
= 2693 8
= 2692 5
imp 10932 10933
all 10934
spec 40 113 965
spec 10935 17 10936
spec 10931 5 10937
+ 2844 17
= 10939 1
+ 1 10852
+ 133 5
= 1 10942
= 10942 1
+ 17 127
+ 10945 5
= 10946 1
+ 5 3045
spec 32 112 5684
+ 17 2844
= 10950 25
refl 5666
law 10952
subst 10951 113 3045 10606 10953
+ 10945 1
+ 17 128
= 10955 10956
spec 5315 112 5316
spec 10957 1 10958
subst 10947 5666 10948 10954 10959
subst 10947 10948 10941 10949 10960
= 10942 13
spec 5815 5 5816
refl 159
law 10964
subst 10962 135 10852 10963 10965
subst 10944 10863 10941 10961 10966
subst 10943 159 10941 10967 10965
+ 3045 5
+ 5 127
+ 10970 17
= 10971 1
+ 1 135
+ 5 133
= 10974 8
refl 10973
law 10976
subst 10975 135 10852 10963 10977
+ 10970 1
= 10979 5836
spec 22 112 5358
spec 10980 5 10981
subst 10972 10973 10941 10978 10982
= 10939 42
refl 10927
law 10985
subst 10984 113 3045 10606 10986
subst 10940 10969 10941 10983 10987
subst 10940 10941 159 10968 10988
subst 10940 159 18 965 10989
mp 10928 10938 10990
mp 114 10926 10991
intro 10992
mp 132 965 10993
intro 10994
gen 10995
mp 162 965 10996
intro 10997
dne 10998
intro 10999
gen 11000
gen 11001
gen 11002
mp 167 10925 11003
intro 11004
* 454 112
+ 11006 1
= 11007 146
imp 11008 89
all 11009
imp 11010 89
* 598 127
+ 11012 1
= 11013 11006
imp 11014 89
all 11015
imp 11016 89
+ 6051 5922
+ 11006 11018
= 11019 146
spec 11015 11018 965
+ 6076 64
+ 11012 11022
= 11023 6569
= 1 5196
refl 561
law 11026
subst 11025 561 127 965 11027
subst 4111 127 561 11028 4113
* 5196 5
+ 6076 11030
+ 11012 11031
* 5196 1
= 11032 11033
= 1 2844
refl 113
law 11036
subst 11035 113 17 965 11037
subst 1048 17 113 11038 5233
= 11032 1
+ 6051 6191
+ 5239 11041
+ 64 11042
* 561 113
* 5196 2844
= 1 11045
= 11045 1
+ 5 454
* 11048 3045
+ 17 598
* 11050 10970
= 11051 1
+ 64 6051
+ 5239 6191
+ 11053 11054
+ 6075 6076
* 127 598
+ 5258 11057
+ 11056 11058
= 11059 1
+ 6051 11054
+ 64 11061
+ 6076 11058
+ 6075 11063
= 11064 6094
+ 6076 5285
+ 5258 7449
= 11066 11067
spec 8506 5239 8507
spec 11068 6191 11069
refl 11062
law 11071
subst 11065 11061 11042 11070 11072
+ 11056 1
+ 6075 7449
= 11074 11075
spec 6211 6051 6212
spec 11076 11054 11077
subst 11060 11062 11043 11073 11078
* 5 3045
* 454 3045
+ 11080 11081
* 17 10970
* 598 10970
+ 11083 11084
= 11085 1
+ 11053 11081
+ 11056 11084
= 11088 11074
= 11084 1
+ 5574 11006
+ 5895 11012
= 11092 1
+ 5239 11006
+ 5258 11012
= 11095 5285
spec 5902 112 5903
refl 11094
law 11098
subst 11096 11006 6191 11097 11099
+ 1 11012
= 11092 11101
refl 11091
law 11103
subst 11102 5574 5239 5904 11104
subst 11093 11094 11054 11100 11105
* 598 8
+ 5895 5901
= 11107 11108
* 605 8
* 605 5
+ 11111 8650
= 11110 11112
all 11113
spec 74 454 965
spec 11114 1 11115
spec 11109 112 11116
subst 11090 11091 11054 11106 11117
refl 11087
law 11119
subst 11089 11081 11054 11118 11120
+ 1 11084
= 11085 11122
= 11083 1
+ 59 6051
+ 69 6076
= 11126 8326
refl 11125
law 11128
subst 11127 59 64 7509 11129
spec 5426 1 5427
spec 72 112 11131
subst 11124 11125 11053 11130 11132
refl 11082
law 11134
subst 11123 11080 11053 11133 11135
subst 11086 11087 11055 11121 11136
* 11050 1
+ 70 5901
= 11138 11139
* 135 1
+ 343 59
= 11141 11142
all 11143
spec 80 5 965
spec 11144 454 11145
spec 11140 3045 11146
subst 11052 11082 11055 11137 11147
subst 11052 11055 11043 11079 11148
* 11048 113
* 11050 2844
= 11151 11138
refl 11150
law 11153
subst 11152 113 3045 10606 11154
* 1 2844
= 11045 11156
spec 5520 5 5521
refl 11044
law 11159
subst 11157 561 11048 11158 11160
subst 11047 11150 11049 11155 11161
subst 11047 11049 11043 11149 11162
subst 11046 11044 11043 11163 11160
+ 5239 6051
+ 64 11165
+ 6191 11166
+ 5258 6076
+ 6075 11168
+ 11057 11169
= 11170 1
+ 6191 11165
+ 64 11172
+ 11057 11168
+ 6075 11174
= 11175 6094
= 11174 1
+ 6191 6051
+ 5239 11178
+ 11057 6076
+ 5258 11180
= 11181 5285
+ 11057 1
+ 1 11057
= 11183 11184
spec 15 6191 965
spec 11185 6051 11186
refl 11179
law 11188
subst 11182 11178 11041 11187 11189
+ 11057 5285
+ 5258 11183
= 11191 11192
* 454 605
+ 11194 8
+ 11194 1
+ 5 11196
= 11195 11197
all 11198
spec 34 6191 965
spec 11199 5239 11200
spec 11193 6051 11201
subst 11177 11179 11042 11190 11202
refl 11173
law 11204
subst 11176 11172 11042 11203 11205
+ 11057 6094
+ 6075 11183
= 11207 11208
spec 11199 64 11200
spec 11209 11165 11210
subst 11171 11173 11043 11206 11211
* 561 1
+ 6051 11213
+ 6191 11214
+ 11057 11031
= 11216 11183
= 11031 1
+ 64 5239
+ 6051 11219
+ 6075 5258
+ 6076 11221
= 11222 1
+ 6051 5239
+ 64 11224
+ 6076 5258
+ 6075 11226
= 11227 6094
spec 8327 5239 8328
refl 11225
law 11230
subst 11228 11224 11165 11229 11231
+ 6076 6094
= 11233 11075
spec 8506 64 8507
spec 11234 5239 11235
subst 11223 11225 11166 11232 11236
= 11031 7449
= 11030 1
* 11048 1
* 11050 5
= 11241 1
+ 59 5574
+ 69 5895
= 11244 1
+ 64 5574
+ 6075 5895
= 11247 6094
refl 11246
law 11249
subst 11248 5574 5239 5904 11250
= 11244 5908
refl 11243
law 11253
subst 11252 59 64 7509 11254
subst 11245 11246 11219 11251 11255
spec 11140 1 11146
subst 11242 11243 11219 11256 11257
= 11030 64
refl 11213
law 11260
subst 11259 561 11048 11158 11261
subst 11239 11240 11219 11258 11262
refl 11214
law 11264
subst 11238 11213 11219 11263 11265
subst 11218 11220 11166 11237 11266
refl 11215
law 11268
subst 11217 11214 11166 11267 11269
+ 1 11031
= 11032 11271
+ 11006 11214
refl 11273
law 11274
subst 11272 11006 6191 11097 11275
subst 11040 11215 11167 11270 11276
subst 11040 11167 11043 11212 11277
subst 11040 11043 11044 11164 11278
subst 11034 113 17 11039 11279
subst 11024 561 127 11029 11280
mp 11020 11021 11281
intro 11282
mp 11017 965 11283
intro 11284
gen 11285
mp 116 965 11286
intro 11287
dne 11288
mp 11011 965 11289
intro 11290
gen 11291
mp 131 965 11292
intro 11293
dne 11294
intro 11295
intro 11296
gen 11297
gen 11298
gen 11299
gen 11300
mp 158 11005 11301
intro 11302
+ 454 112
+ 11304 1
= 11305 133
imp 11306 89
all 11307
imp 11308 89
+ 598 127
+ 11310 1
= 11311 11304
imp 11312 89
all 11313
imp 11314 89
+ 11304 8
= 11316 133
spec 11313 8 965
+ 11310 18
= 11319 3045
+ 5196 1
= 11319 11321
= 11319 1
+ 112 454
+ 5 11324
+ 1 11325
+ 561 113
+ 5196 2844
= 1 11328
= 11328 1
+ 11048 3045
+ 11050 10970
= 11332 1
+ 1 11324
+ 5 11334
spec 32 11324 5684
+ 454 3045
+ 5 11337
+ 598 10970
+ 17 11339
= 11340 25
= 11339 1
+ 1 11304
+ 5 11310
= 11344 8
spec 5520 112 5521
refl 11343
law 11347
subst 11345 11304 11324 11346 11348
+ 598 8
+ 5 2766
= 11350 11351
+ 605 8
+ 5 2781
= 11353 11354
all 11355
spec 34 454 965
spec 11356 1 11357
spec 11352 112 11358
subst 11342 11343 11334 11349 11359
refl 11338
law 11361
subst 11341 11337 11334 11360 11362
+ 11050 1
+ 17 2766
= 11364 11365
spec 5315 454 5316
spec 11366 3045 11367
subst 11333 11338 11335 11363 11368
subst 11333 11335 11326 11336 11369
+ 11048 113
+ 11050 2844
= 11372 11364
refl 11371
law 11374
subst 11373 113 3045 10606 11375
+ 1 2844
= 11328 11377
refl 11327
law 11379
subst 11378 561 11048 11158 11380
subst 11330 11371 11331 11376 11381
subst 11330 11331 11326 11370 11382
subst 11329 11327 11326 11383 11380
+ 11324 13
+ 127 598
+ 11386 5367
= 11387 1
+ 1 11048
+ 112 11389
+ 5 11050
+ 127 11391
= 11392 1
+ 112 11048
+ 1 11394
+ 127 11050
+ 5 11396
= 11397 8
+ 127 25
= 11399 10956
spec 5827 5 5828
spec 11400 454 11401
refl 11395
law 11403
subst 11398 11394 11325 11402 11404
spec 5837 11048 5838
subst 11393 11395 11326 11405 11406
+ 454 13
+ 112 11408
+ 598 5367
+ 127 11410
= 11411 128
= 11410 1
+ 1 561
+ 5 5196
= 11415 8
refl 11414
law 11417
subst 11416 561 11048 11158 11418
spec 11352 5 11358
subst 11413 11414 11389 11419 11420
refl 11409
law 11422
subst 11412 11408 11389 11421 11423
+ 11386 1
+ 127 2766
= 11425 11426
+ 561 1
= 11428 5824
all 11429
spec 23 112 965
spec 11430 454 11431
spec 11427 13 11432
subst 11388 11409 11390 11424 11433
subst 11388 11390 11326 11407 11434
+ 11324 8
+ 11386 18
= 11437 11425
refl 11436
law 11439
subst 11438 8 13 5626 11440
+ 1 18
= 11319 11442
refl 11316
law 11444
subst 11443 11304 11324 11346 11445
subst 11323 11436 11385 11441 11446
subst 11323 11385 11326 11435 11447
subst 11323 11326 11327 11384 11448
subst 11322 113 17 11039 11449
subst 11320 561 127 11029 11450
mp 11317 11318 11451
intro 11452
mp 11315 965 11453
intro 11454
gen 11455
mp 116 965 11456
intro 11457
dne 11458
mp 11309 965 11459
intro 11460
gen 11461
mp 131 965 11462
intro 11463
dne 11464
intro 11465
intro 11466
gen 11467
gen 11468
gen 11469
gen 11470
mp 145 11303 11471
intro 11472
= 5835 17
spec 10192 8 965
+ 454 18
= 11476 1
= 11476 13
= 1 2692
subst 11479 2844 112 965 2851
refl 112
law 11481
subst 7251 112 2844 11480 11482
+ 1 10970
+ 2692 5
= 1 11485
= 11485 1
+ 3042 5
= 11488 1
+ 5 4145
spec 32 127 5684
+ 17 561
= 11492 25
spec 5591 1 5592
refl 5836
law 11495
subst 11493 128 4145 11494 11496
+ 3042 1
+ 17 2754
= 11498 11499
spec 5315 127 5316
spec 11500 1 11501
subst 11489 5836 11490 11497 11502
subst 11489 11490 11484 11491 11503
= 11485 13
spec 5591 5 5592
refl 6143
law 11507
subst 11505 2844 10970 11506 11508
subst 11487 10979 11484 11504 11509
subst 11486 6143 11484 11510 11508
+ 127 13
+ 454 5367
= 11513 1
+ 5 2692
= 11515 8
refl 11377
law 11517
subst 11516 2844 10970 11506 11518
all 11352
spec 34 127 965
spec 11520 1 11521
spec 5826 5 11522
subst 11514 11377 11484 11519 11523
= 11476 2754
refl 5835
law 11526
subst 11525 8 13 5626 11527
subst 11477 11512 11484 11524 11528
subst 11477 11484 6143 11511 11529
subst 11478 2844 112 11483 11530
subst 11477 113 17 11039 11531
mp 11474 11475 11532
intro 11533
mp 10194 965 11534
intro 11535
gen 11536
mp 116 965 11537
intro 11538
dne 11539
mp 4863 965 11540
intro 11541
gen 11542
mp 116 965 11543
intro 11544
dne 11545
intro 11546
intro 11547
gen 11548
gen 11549
gen 11550
mp 126 11473 11551
intro 11552
= 8034 1
spec 106 0 965
= 8036 1
subst 11556 5 1 965 8040
mp 11554 11555 11557
intro 11558
intro 11559
gen 11560
gen 11561
mp 111 11553 11562
intro 11563
= 8061 193
spec 100 51 965
= 1 6
subst 11567 193 216 8080 10766
subst 8065 216 193 11568 8063
mp 11565 11566 11569
intro 11570
gen 11571
mp 103 11564 11572
intro 11573
spec 95 1 965
spec 3 1 965
mp 3 11575 11576
intro 11577
gen 11578
mp 98 11574 11579
intro 11580
= 8066 1
spec 90 0 965
mp 11582 11583 8070
intro 11584
gen 11585
mp 93 11581 11586
intro 11587
* 69 193
* 5 193
* 17 11590
= 11589 11591
imp 84 11592
all 11593
* 59 0
* 1 0
* 5 11596
= 11595 11597
ind 84
* 69 0
= 11600 1
* 5 0
* 17 0
= 11603 70
= 1 11602
mul0 1
law 11606
refl 11596
law 11608
subst 11605 11596 0 11607 11609
refl 11602
law 11611
subst 11604 0 11596 11610 11612
= 1 11603
mul0 5
law 11615
subst 11614 11602 0 11616 11612
subst 9597 11602 11597 11613 11617
mul0 59
law 11619
subst 11601 0 11597 11618 11620
mp 11598 11599 11621
* 438 6
= 11623 1
+ 82 69
* 438 5
+ 11626 438
= 11627 1
+ 83 69
+ 8757 438
= 11630 1
+ 59 5
* 17 11632
+ 69 17
* 112 11634
= 11635 343
* 17 6
= 1 11637
mulS 5 1
law 11639
refl 11590
law 11641
subst 11638 11590 11632 11640 11642
refl 11633
law 11644
subst 11636 11632 11590 11643 11645
= 1 11635
+ 69 1
* 112 11648
+ 8757 343
= 11649 11650
spec 6279 59 6280
spec 11651 5 11652
subst 11647 11633 11629 11653 11645
subst 11631 11633 11591 11646 11654
= 11627 7814
refl 11625
law 11657
subst 11656 82 83 965 11658
subst 11628 11629 11591 11655 11659
mulS 69 1
law 11661
subst 11624 11625 11591 11660 11662
intro 11663
gen 11664
mp 11594 11622 11665
gen 11666
gen 11667
mp 87 11588 11668
intro 11669
+ 112 17
* 11671 5
= 11672 1
* 1 18
* 5 11671
= 11675 1
+ 7417 64
+ 6051 6075
= 11678 1
+ 70 64
+ 148 6075
+ 148 1
= 11681 11682
spec 66 1 965
spec 65 5 11684
refl 11680
law 11686
subst 11683 64 59 11685 11687
+ 1 6075
= 11678 11689
spec 65 17 11684
refl 11677
law 11692
subst 11690 7417 70 11691 11693
subst 11679 11680 77 11688 11694
* 5 113
+ 6051 59
= 11696 11697
spec 73 17 5463
spec 11698 5 11699
subst 11676 11677 77 11695 11700
* 11671 1
* 1 11671
= 11702 11703
spec 66 18 965
spec 11704 1 11705
subst 11673 11674 77 11701 11706
gen 11707
gen 11708
gen 11709
mp 81 11670 11710
intro 11711
* 17 10790
* 17 193
+ 69 11714
= 11713 11715
imp 72 11716
all 11717
* 5 8066
+ 59 11602
= 11719 11720
ind 72
* 17 8034
= 11723 1
= 69 1
+ 59 0
+ 69 0
= 11727 11648
refl 11726
law 11729
subst 11728 0 11602 11617 11730
= 1 11727
add0 59
law 11733
subst 11732 11726 59 11734 11730
subst 11725 11726 11720 11731 11735
= 11723 70
refl 11719
law 11738
subst 11737 8066 1 8070 11739
subst 11724 59 11720 11736 11740
mp 11721 11722 11741
* 112 10804
= 11743 1
* 17 9
s 18
* 112 11746
= 11747 1
+ 68 17
* 112 18
+ 11750 112
= 11751 1
+ 71 17
+ 438 148
+ 11754 112
= 11755 1
+ 70 17
+ 69 11757
+ 148 112
+ 438 11759
+ 438 1
= 11760 11761
* 112 6
= 1 11763
mulS 17 1
law 11765
refl 11714
law 11767
subst 11764 11714 11757 11766 11768
refl 11758
law 11770
subst 11762 11757 11714 11769 11771
+ 11754 1
+ 438 11682
= 11773 11774
+ 6046 5
+ 11776 1
+ 6046 8
= 11777 11778
all 11779
spec 23 69 965
spec 11780 70 11781
spec 11775 17 11782
subst 11756 11758 11715 11772 11783
= 11751 3045
refl 11749
law 11786
subst 11785 68 71 965 11787
subst 11752 11753 11715 11784 11788
mulS 17 8
law 11790
subst 11748 11749 11715 11789 11791
= 11743 343
addS 5 1
law 11794
refl 11713
law 11796
subst 11793 10790 9 11795 11797
subst 11744 11745 11715 11792 11798
intro 11799
gen 11800
mp 11718 11742 11801
gen 11802
gen 11803
mp 75 11712 11804
intro 11805
= 11590 9623
imp 65 11807
all 11808
= 11596 48
ind 65
= 11602 1
* 0 5
= 1 11813
spec 49 1 965
refl 48
law 11816
subst 11814 48 0 11815 11817
subst 11812 0 48 11818 11607
mp 11810 11811 11819
= 11637 1
= 11634 1
+ 64 5
* 6 17
= 1 11824
spec 62 1 965
spec 61 5 11826
refl 9623
law 11828
subst 11825 9623 11823 11827 11829
= 11634 42
refl 11632
law 11832
subst 11831 59 64 965 11833
subst 11822 11823 9623 11830 11834
subst 11821 11632 9623 11835 11640
intro 11836
gen 11837
mp 11809 11820 11838
gen 11839
mp 67 11806 11840
intro 11841
* 6 193
+ 11590 193
= 11843 11844
imp 61 11845
all 11846
+ 11596 0
= 9747 11848
ind 61
= 9751 1
+ 11602 0
= 1 11852
add0 11596
law 11854
refl 11848
law 11856
subst 11853 11848 11596 11855 11857
subst 9597 11596 11848 11858 11610
subst 11851 0 11848 11859 9755
mp 11849 11850 11860
* 168 6
= 11862 1
+ 8291 168
= 11864 1
+ 60 6
+ 69 5
+ 11867 168
= 11868 1
+ 60 5
s 11870
+ 11867 17
s 11872
= 11873 1
+ 11632 1
s 11875
+ 11634 5
s 11877
= 11878 1
+ 11632 193
+ 11634 6
= 11881 10792
refl 11880
law 11883
subst 11882 11632 11590 11643 11884
= 1 11881
addS 11632 1
law 11887
subst 11886 11880 11876 11888 11884
subst 11879 11880 11844 11885 11889
= 11873 193
+ 11867 1
+ 11648 5
= 11892 11893
+ 531 1
+ 11761 5
= 11895 11896
all 11897
spec 29 59 965
spec 11898 1 11899
spec 11894 5 11900
refl 11871
law 11902
subst 11891 11870 11875 11901 11903
subst 11874 11876 11844 11890 11904
addS 60 5
law 11906
subst 11869 11871 11844 11905 11907
= 11864 10796
subst 11909 58 60 965 9875
subst 11865 11866 11844 11908 11910
mulS 6 1
law 11912
subst 11863 9873 11844 11911 11913
intro 11914
gen 11915
mp 11847 11861 11916
gen 11917
mp 63 11842 11918
intro 11919
* 51 193
= 11921 193
imp 56 11922
all 11923
= 10435 0
ind 56
mp 11925 11926 10515
* 51 6
= 11928 1
+ 55 51
+ 217 51
= 11931 1
+ 55 0
s 11933
+ 217 0
s 11935
= 11936 1
s 55
= 218 193
refl 11938
law 11940
subst 11939 55 1 965 11941
= 11936 193
add0 55
law 11944
refl 11934
law 11946
subst 11943 11933 55 11945 11947
subst 11937 11938 193 11942 11948
addS 55 0
law 11950
subst 11932 11934 193 11949 11951
mulS 51 1
law 11953
subst 11929 11930 193 11952 11954
intro 11955
gen 11956
mp 11924 11927 11957
mp 57 11920 11958
intro 11959
= 5409 1
+ 11596 1
+ 11602 5
= 11963 1
= 11963 13
refl 11962
law 11966
subst 11965 11596 0 11607 11967
subst 11964 2 1 11576 11968
mulS 1 0
law 11970
subst 11961 11962 1 11969 11971
gen 11972
mp 54 11960 11973
intro 11974
* 0 193
= 11976 0
imp 49 11977
all 11978
* 0 0
= 11980 0
ind 49
mul0 0
law 11983
mp 11981 11982 11984
* 0 6
= 11986 1
+ 48 0
+ 11813 0
= 11989 1
add0 48
law 11991
subst 11990 48 0 965 11992
mulS 0 1
law 11994
subst 11987 11988 0 11993 11995
intro 11996
gen 11997
mp 11979 11985 11998
mp 50 11975 11999
intro 12000
= 113 25
imp 12002 4142
= 128 8
= 127 5
imp 12004 12005
all 12006
spec 40 17 965
spec 12007 5 12008
spec 12003 1 12009
= 135 1
= 10852 1
spec 14 5 8062
subst 12012 13 8 12013 965
subst 12011 42 8 12014 10888
mp 36 12010 12015
intro 12016
gen 12017
gen 12018
gen 12019
mp 47 12001 12020
intro 12021
+ 17 193
= 12023 10790
imp 12024 37
imp 38 12025
all 12026
= 8034 8066
imp 12028 104
ind 38
subst 11556 8066 1 8070 965
subst 1855 8034 1 12031 10809
intro 12032
mp 12029 12030 12033
= 10847 9
inj 25 8
law 12036
+ 112 6
= 12038 1
subst 12039 10790 9 11795 965
= 1 12038
addS 17 1
law 12042
refl 12023
law 12044
subst 12041 12023 10847 12043 12045
subst 10850 12023 9 12040 12046
mp 12035 12037 12047
mp 36 965 12048
intro 12049
intro 12050
gen 12051
mp 12027 12034 12052
gen 12053
gen 12054
mp 41 12022 12055
intro 12056
+ 112 18
= 12058 1
+ 11671 5
= 12060 1
+ 5367 1
+ 17 112
+ 12063 1
= 12064 6121
spec 5315 17 5316
spec 12065 1 12066
= 12060 13
spec 3046 5 3047
refl 19
law 12070
subst 12068 18 5367 12069 12071
subst 12061 12062 31 12067 12072
= 1 12060
+ 11671 1
= 12075 6120
spec 6145 5 6146
spec 12076 1 12077
subst 12074 19 20 12078 12071
subst 12059 19 31 12073 12079
gen 12080
gen 12081
gen 12082
mp 35 12057 12083
intro 12084
+ 17 13
+ 135 17
= 1 12087
spec 6145 1 6146
spec 5314 5 12089
refl 26
law 12091
subst 12088 26 12086 12090 12092
= 12058 113
refl 20
law 12095
subst 12094 8 13 5626 12096
subst 12059 12086 26 12093 12097
subst 12061 20 26 12098 12078
gen 12099
gen 12100
gen 12101
mp 30 12085 12102
intro 12103
+ 18 193
+ 17 10790
= 12105 12106
imp 21 12107
all 12108
+ 8 0
+ 5 8066
= 12110 12111
ind 21
+ 18 0
= 12114 1
= 18 25
= 1 8034
refl 8066
law 12118
subst 12117 8066 1 8070 12119
refl 8
law 12121
subst 12116 1 8066 12120 12122
add0 8
law 12124
subst 12115 8 12111 12123 12125
mp 12112 12113 12126
+ 11671 6
= 12128 1
s 19
s 12060
= 12131 1
s 20
s 12058
= 12134 1
+ 17 9
+ 112 11746
= 12137 113
= 1 10804
subst 12139 10790 9 11795 10820
refl 12136
law 12141
subst 12138 9 10790 12140 12142
= 1 12137
addS 17 8
law 12145
subst 12144 12136 12133 12146 12142
subst 12135 12136 12106 12143 12147
= 12131 193
refl 12130
law 12150
subst 12149 19 20 965 12151
subst 12132 12133 12106 12148 12152
addS 18 1
law 12154
subst 12129 12130 12106 12153 12155
intro 12156
gen 12157
mp 12109 12127 12158
gen 12159
gen 12160
mp 24 12104 12161
intro 12162
= 10790 8004
imp 14 12164
all 12165
= 8066 2
ind 14
+ 0 5
= 1 12169
refl 2
law 12171
subst 12170 2 1 11576 12172
subst 11554 1 2 12173 8070
mp 12167 12168 12174
= 11746 1
s 13
= 1 8007
spec 11 1 965
spec 10 5 12179
subst 12178 8004 12177 12180 8082
= 11746 193
refl 9
law 12183
subst 12182 8 13 965 12184
subst 12176 12177 8004 12181 12185
subst 10805 9 8004 12186 11795
intro 12187
gen 12188
mp 12166 12175 12189
gen 12190
mp 16 12163 12191
intro 12192
+ 6 193
s 10790
= 12194 12195
imp 10 12196
all 12197
+ 193 0
= 12199 8067
ind 10
+ 6 0
= 12202 1
subst 10741 1 8066 12120 10766
add0 193
law 12205
subst 12203 193 8067 12204 12206
mp 12200 12201 12207
+ 168 6
= 12209 1
s 7
s 8010
= 12212 1
s 9
s 11746
= 12215 193
refl 12214
law 12217
subst 12216 9 10790 12140 12218
= 12212 193
refl 12211
law 12221
subst 12220 7 9 965 12222
subst 12213 12214 12195 12219 12223
addS 6 1
law 12225
subst 12210 12211 12195 12224 12226
intro 12227
gen 12228
mp 12198 12208 12229
gen 12230
mp 12 12193 12231
intro 12232
+ 0 193
= 12234 193
imp 3 12235
all 12236
= 10532 0
ind 3
mp 12238 12239 10534
+ 0 6
= 12241 1
s 2
s 12169
= 12244 193
refl 12243
law 12246
subst 12245 2 1 965 12247
addS 0 1
law 12249
subst 12242 12243 193 12248 12250
intro 12251
gen 12252
mp 12237 12240 12253
mp 4 12233 12254"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 2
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
    (link Peanis.Theory.pa target part7.rest 2 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4)))) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4)))) → False)) → False) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n4)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n4)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n4)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n4)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Peanlib.Checked.scope_prime_count_total

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace Peanlib.Checked.scope_prime_count_total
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

end Peanlib.Checked.scope_prime_count_total


namespace Peanlib.Checked.scope_prime_count_unique
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
s 0
v n0
+ 1 2
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
s 12
+ 22 2
v n7
= 23 24
imp 25 8
all 26
imp 27 8
s 4
+ 29 2
v n3
* 22 31
s 32
= 30 33
imp 34 8
all 35
imp 36 8
v n4
* 2 33
+ 39 4
= 38 40
imp 41 8
all 42
imp 43 8
imp 44 8
imp 37 45
imp 46 8
s 1
+ 48 2
= 49 12
imp 50 8
all 51
imp 52 8
* 4 2
= 54 31
imp 55 8
all 56
imp 57 8
= 2 1
imp 59 8
= 2 12
imp 60 61
imp 58 62
all 63
imp 64 8
imp 53 65
imp 66 8
s 29
+ 68 2
s 22
* 70 31
s 71
= 69 72
imp 73 8
all 74
imp 75 8
* 2 72
+ 77 29
= 38 78
imp 79 8
all 80
imp 81 8
imp 82 8
imp 76 83
imp 84 8
imp 67 85
imp 67 8
= 30 72
imp 88 8
all 89
imp 90 8
+ 77 4
= 38 92
imp 93 8
all 94
imp 95 8
imp 96 8
imp 91 97
imp 98 8
imp 87 99
imp 100 8
imp 86 101
imp 102 8
imp 47 103
imp 28 104
all 105
all 106
s 38
+ 108 2
v n5
s 110
* 111 4
s 112
= 109 113
imp 114 8
all 115
imp 116 8
* 2 113
+ 118 38
= 12 119
imp 120 8
all 121
imp 122 8
imp 123 8
imp 117 124
imp 125 8
imp 126 8
imp 107 127
imp 128 8
imp 129 8
imp 21 130
imp 131 8
imp 132 8
all 133
imp 134 8
imp 135 8
all 136
imp 137 8
s 31
+ 139 2
= 140 113
imp 141 8
all 142
imp 143 8
+ 118 31
= 12 145
imp 146 8
all 147
imp 148 8
imp 149 8
imp 144 150
imp 151 8
imp 152 8
imp 107 153
imp 154 8
imp 155 8
imp 21 156
imp 157 8
imp 158 8
all 159
imp 160 8
imp 161 8
all 162
imp 163 8
= 4 2
imp 164 165
imp 138 166
all 167
all 168
all 169"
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
s 17
+ 159 1
= 160 6
imp 161 89
all 162
imp 163 89
imp 108 164
all 165
all 166
= 7 5
imp 168 89
all 169
imp 170 89
imp 171 89
all 172
= 1 0
imp 174 89
s 1
= 5 176
imp 177 89
all 178
imp 179 89
imp 175 180
all 181
imp 108 89
= 8 17
imp 184 89
all 185
imp 186 89
imp 183 187
all 188
all 189
imp 104 89
= 160 5
imp 192 89
all 193
imp 194 89
imp 191 195
imp 108 196
all 197
all 198
imp 187 104
imp 108 200
all 201
all 202
= 7 17
imp 204 89
all 205
imp 206 89
imp 183 207
all 208
all 209
s 127
+ 211 1
v n5
s 213
= 212 214
imp 215 89
all 216
imp 217 89
* 211 5
+ 219 112
= 220 213
* 211 1
+ 222 17
= 223 213
imp 224 187
imp 221 225
imp 218 226
all 227
all 228
all 229
all 230
all 231
all 232
s 112
= 160 234
imp 235 89
all 236
imp 237 89
* 234 1
+ 239 17
= 240 127
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 7 234
imp 248 89
all 249
imp 250 89
+ 239 5
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 251 257
imp 258 89
imp 259 104
imp 247 260
all 261
all 262
all 263
all 264
* 159 112
s 266
= 7 267
imp 268 89
all 269
imp 270 89
* 1 267
+ 272 5
= 127 273
imp 274 89
all 275
imp 276 89
imp 277 89
imp 271 278
imp 279 89
* 267 1
+ 281 5
= 282 127
imp 283 89
all 284
imp 285 89
imp 286 89
imp 271 287
imp 288 89
imp 280 289
all 290
all 291
all 292
all 293
* 234 127
s 295
= 160 296
imp 297 89
all 298
imp 299 89
* 1 296
+ 301 17
= 213 302
imp 303 89
all 304
imp 305 89
imp 306 89
imp 300 307
imp 308 89
= 7 296
imp 310 89
all 311
imp 312 89
+ 301 5
= 213 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 313 319
imp 320 89
imp 321 104
imp 309 322
all 323
all 324
all 325
all 326
all 327
+ 51 1
* 51 5
s 330
= 329 331
imp 332 89
all 333
imp 334 89
* 1 331
+ 336 0
= 17 337
imp 338 89
all 339
imp 340 89
imp 341 89
imp 335 342
imp 343 89
= 160 0
imp 345 89
all 346
imp 347 89
s 51
+ 349 1
= 350 17
imp 351 89
all 352
imp 353 89
= 59 112
imp 355 89
all 356
imp 357 89
= 1 51
imp 359 89
= 1 17
imp 360 361
imp 358 362
all 363
imp 364 89
imp 354 365
imp 366 89
s 6
+ 368 1
s 159
* 370 112
s 371
= 369 372
imp 373 89
all 374
imp 375 89
* 1 372
+ 377 6
= 127 378
imp 379 89
all 380
imp 381 89
imp 382 89
imp 376 383
imp 384 89
imp 367 385
imp 367 89
= 7 372
imp 388 89
all 389
imp 390 89
+ 377 5
= 127 392
imp 393 89
all 394
imp 395 89
imp 396 89
imp 391 397
imp 398 89
imp 387 399
imp 400 89
imp 386 401
imp 402 89
imp 280 403
imp 348 404
all 405
all 406
+ 234 1
= 408 331
imp 409 89
all 410
imp 411 89
+ 336 112
= 17 413
imp 414 89
all 415
imp 416 89
imp 417 89
imp 412 418
imp 419 89
imp 420 89
imp 407 421
imp 422 89
imp 423 89
imp 344 424
imp 425 89
imp 426 89
all 427
imp 428 89
imp 429 89
all 430
imp 431 89
imp 432 174
all 433
= 329 6
imp 435 89
all 436
imp 437 89
all 438
= 252 17
imp 440 89
all 441
imp 442 89
imp 443 89
imp 251 444
imp 445 89
imp 446 89
all 447
imp 448 89
all 449
all 450
imp 289 280
all 452
all 453
all 454
all 455
imp 280 89
all 457
imp 458 89
all 459
all 460
all 461
v n6
s 463
= 160 464
imp 465 89
all 466
imp 467 89
imp 468 404
all 469
all 470
s 211
* 472 5
s 473
= 408 474
imp 475 89
all 476
imp 477 89
* 1 474
+ 479 112
= 17 480
imp 481 89
all 482
imp 483 89
imp 484 89
imp 478 485
imp 486 89
imp 487 89
imp 471 488
imp 489 89
imp 490 89
imp 344 491
imp 492 89
imp 493 89
all 494
imp 495 89
imp 496 89
all 497
imp 498 89
v n7
= 160 500
imp 501 89
all 502
imp 503 89
imp 504 404
all 505
all 506
* 214 5
s 508
= 408 509
imp 510 89
all 511
imp 512 89
* 1 509
+ 514 112
= 17 515
imp 516 89
all 517
imp 518 89
imp 519 89
imp 513 520
imp 521 89
imp 522 89
imp 507 523
imp 524 89
imp 525 89
imp 344 526
imp 527 89
imp 528 89
all 529
imp 530 89
imp 531 89
all 532
imp 533 89
= 350 112
imp 535 89
all 536
imp 537 89
= 59 127
imp 539 89
all 540
imp 541 89
= 1 112
imp 360 543
imp 542 544
all 545
imp 546 89
imp 538 547
imp 548 89
imp 549 177
imp 549 89
imp 551 104
imp 552 89
imp 550 553
imp 554 89
imp 555 89
imp 534 556
imp 557 89
imp 558 89
all 559
imp 560 89
imp 499 561
all 562
all 563
= 212 509
imp 565 89
all 566
imp 567 89
+ 514 127
= 17 569
imp 570 89
all 571
imp 572 89
imp 573 89
imp 568 574
imp 575 89
imp 576 89
imp 507 577
imp 578 89
imp 579 89
imp 344 580
imp 581 89
imp 582 89
all 583
imp 584 89
imp 585 89
all 586
imp 587 89
imp 534 104
imp 588 589
all 590
all 591
s 500
= 160 593
imp 594 89
all 595
imp 596 89
imp 597 404
all 598
all 599
s 214
* 601 5
s 602
= 212 603
imp 604 89
all 605
imp 606 89
* 1 603
+ 608 127
= 17 609
imp 610 89
all 611
imp 612 89
imp 613 89
imp 607 614
imp 615 89
imp 616 89
imp 600 617
imp 618 89
imp 619 89
imp 344 620
imp 621 89
imp 622 89
all 623
imp 624 89
imp 625 89
all 626
imp 627 89
= 408 603
imp 629 89
all 630
imp 631 89
+ 608 112
= 17 633
imp 634 89
all 635
imp 636 89
imp 637 89
imp 632 638
imp 639 89
imp 640 89
imp 600 641
imp 642 89
imp 643 89
imp 344 644
imp 645 89
imp 646 89
all 647
imp 648 89
imp 649 89
all 650
imp 651 89
imp 652 104
imp 628 653
all 654
all 655
imp 592 656
all 657
= 212 331
imp 659 89
all 660
imp 661 89
+ 336 127
= 17 663
imp 664 89
all 665
imp 666 89
imp 667 89
imp 662 668
imp 669 89
imp 670 89
imp 407 671
imp 672 89
imp 673 89
imp 344 674
imp 675 89
imp 676 89
all 677
imp 678 89
imp 679 89
all 680
imp 681 89
imp 432 104
imp 682 683
all 684
all 685
ind 592
= 17 1
= 1 5
hyp
spec 433 1 690
mp 432 691 690
refl 1
law 693
subst 689 1 0 692 694
spec 433 5 690
mp 682 696 690
subst 688 0 1 695 697
intro 698
intro 699
gen 700
gen 701
mp 686 687 702
v n8
= 160 704
imp 705 89
all 706
imp 707 89
imp 708 404
all 709
all 710
* 464 5
s 712
= 408 713
imp 714 89
all 715
imp 716 89
* 1 713
+ 718 112
= 17 719
imp 720 89
all 721
imp 722 89
imp 723 89
imp 717 724
imp 725 89
imp 726 89
imp 711 727
imp 728 89
imp 729 89
imp 344 730
imp 731 89
imp 732 89
all 733
imp 734 89
imp 735 89
all 736
imp 737 89
= 350 127
imp 739 89
all 740
imp 741 89
= 59 213
imp 743 89
all 744
imp 745 89
= 1 127
imp 360 747
imp 746 748
all 749
imp 750 89
imp 742 751
imp 752 89
= 17 176
imp 753 754
imp 753 89
imp 756 688
imp 757 89
imp 755 758
imp 759 89
imp 760 89
imp 738 761
imp 762 89
imp 763 89
all 764
s 704
= 160 766
imp 767 89
all 768
imp 769 89
imp 770 404
all 771
all 772
s 464
* 774 5
s 775
= 408 776
imp 777 89
all 778
imp 779 89
* 1 776
+ 781 112
= 17 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 780 787
imp 788 89
imp 789 89
imp 773 790
imp 791 89
imp 792 89
imp 344 793
imp 794 89
imp 795 89
all 796
imp 797 89
imp 798 89
all 799
imp 800 89
v n9
= 160 802
imp 803 89
all 804
imp 805 89
imp 806 404
all 807
all 808
* 593 5
s 810
= 408 811
imp 812 89
all 813
imp 814 89
* 1 811
+ 816 112
= 17 817
imp 818 89
all 819
imp 820 89
imp 821 89
imp 815 822
imp 823 89
imp 824 89
imp 809 825
imp 826 89
imp 827 89
imp 344 828
imp 829 89
imp 830 89
all 831
imp 832 89
imp 833 89
all 834
imp 835 89
= 350 213
imp 837 89
all 838
imp 839 89
= 59 463
imp 841 89
all 842
imp 843 89
= 1 213
imp 360 845
imp 844 846
all 847
imp 848 89
imp 840 849
imp 850 89
imp 851 177
imp 851 89
imp 853 104
imp 854 89
imp 852 855
imp 856 89
imp 857 89
imp 836 858
imp 859 89
imp 860 89
all 861
imp 862 89
imp 801 863
spec 563 17 690
spec 864 5 865
mp 628 866 690
imp 851 754
imp 853 688
imp 869 89
imp 868 870
imp 871 89
imp 872 89
imp 836 873
imp 874 89
imp 875 89
all 876
= 212 776
imp 878 89
all 879
imp 880 89
+ 781 127
= 17 882
imp 883 89
all 884
imp 885 89
imp 886 89
imp 881 887
imp 888 89
imp 889 89
imp 773 890
imp 891 89
imp 892 89
imp 344 893
imp 894 89
imp 895 89
all 896
imp 897 89
imp 898 89
all 899
imp 900 89
s 802
= 160 902
imp 903 89
all 904
imp 905 89
imp 906 404
all 907
all 908
s 593
* 910 5
s 911
= 408 912
imp 913 89
all 914
imp 915 89
* 1 912
+ 917 112
= 17 918
imp 919 89
all 920
imp 921 89
imp 922 89
imp 916 923
imp 924 89
imp 925 89
imp 909 926
imp 927 89
imp 928 89
imp 344 929
imp 930 89
imp 931 89
all 932
imp 933 89
imp 934 89
all 935
imp 936 89
v n10
= 160 938
imp 939 89
all 940
imp 941 89
imp 942 404
all 943
all 944
* 766 5
s 946
= 408 947
imp 948 89
all 949
imp 950 89
* 1 947
+ 952 112
= 17 953
imp 954 89
all 955
imp 956 89
imp 957 89
imp 951 958
imp 959 89
imp 960 89
imp 945 961
imp 962 89
imp 963 89
imp 344 964
imp 965 89
imp 966 89
all 967
imp 968 89
imp 969 89
all 970
imp 971 89
= 350 463
imp 973 89
all 974
imp 975 89
= 59 500
imp 977 89
all 978
imp 979 89
= 1 463
imp 360 981
imp 980 982
all 983
imp 984 89
imp 976 985
imp 986 89
imp 987 177
imp 987 89
imp 989 104
imp 990 89
imp 988 991
imp 992 89
imp 993 89
imp 972 994
imp 995 89
imp 996 89
all 997
imp 998 89
imp 937 999
spec 563 112 690
spec 1000 5 1001
mp 901 1002 690
= 112 17
= 127 1
mp 869 690 690
intro 1006
intro 1007
mp 871 690 1008
intro 1009
dne 1010
mp 853 1011 690
refl 17
law 1013
subst 543 17 1 1012 1014
= 212 811
imp 1016 89
all 1017
imp 1018 89
+ 816 127
= 17 1020
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
imp 1019 1025
imp 1026 89
imp 1027 89
imp 809 1028
imp 1029 89
imp 1030 89
imp 344 1031
imp 1032 89
imp 1033 89
all 1034
imp 1035 89
imp 1036 89
all 1037
imp 1038 89
+ 214 1
= 1040 947
imp 1041 89
all 1042
imp 1043 89
+ 952 213
= 17 1045
imp 1046 89
all 1047
imp 1048 89
imp 1049 89
imp 1044 1050
imp 1051 89
imp 1052 89
imp 945 1053
imp 1054 89
imp 1055 89
imp 344 1056
imp 1057 89
imp 1058 89
all 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
imp 972 688
imp 1064 1065
v n11
= 160 1067
imp 1068 89
all 1069
imp 1070 89
imp 1071 404
all 1072
all 1073
* 902 5
s 1075
= 212 1076
imp 1077 89
all 1078
imp 1079 89
* 1 1076
+ 1081 127
= 17 1082
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
imp 1080 1087
imp 1088 89
imp 1089 89
imp 1074 1090
imp 1091 89
imp 1092 89
imp 344 1093
imp 1094 89
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
= 408 1076
imp 1102 89
all 1103
imp 1104 89
+ 1081 112
= 17 1106
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
imp 1105 1111
imp 1112 89
imp 1113 89
imp 1074 1114
imp 1115 89
imp 1116 89
imp 344 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
imp 1125 104
imp 1101 1126
all 1127
spec 1128 5 690
spec 1066 1 1129
mp 1039 1130 690
mp 836 1131 690
subst 688 1 17 1015 1132
= 112 6
imp 851 1134
= 112 5
imp 853 1136
imp 1137 89
imp 1135 1138
mp 1137 690 690
intro 1140
intro 1141
mp 1139 690 1142
intro 1143
dne 1144
mp 853 1145 690
subst 1005 5 17 1133 1146
mp 1004 690 1147
intro 1148
= 159 1
mp 868 690 690
intro 1151
intro 1152
mp 871 690 1153
intro 1154
dne 1155
mp 851 1156 690
subst 543 17 176 1157 1014
= 159 176
refl 6
law 1160
subst 1159 5 1 1132 1161
subst 1150 176 17 1158 1162
mp 1135 690 690
intro 1164
intro 1165
mp 1139 690 1166
intro 1167
dne 1168
mp 851 1169 690
subst 1005 6 17 1163 1170
mp 1004 690 1171
intro 1172
mp 853 1149 1173
intro 1174
dne 1175
intro 1176
mp 872 690 690
intro 1178
intro 1179
mp 874 690 1180
intro 1181
dne 1182
mp 872 1177 1183
intro 1184
mp 836 690 690
intro 1186
intro 1187
mp 874 690 1188
intro 1189
dne 1190
mp 836 1185 1191
intro 1192
mp 875 1193 690
mp 1004 690 1194
intro 1195
gen 1196
mp 877 1003 1197
intro 1198
dne 1199
intro 1200
mp 760 690 690
intro 1202
intro 1203
mp 762 690 1204
intro 1205
dne 1206
mp 760 1201 1207
intro 1208
mp 738 690 690
intro 1210
intro 1211
mp 762 690 1212
intro 1213
dne 1214
mp 738 1209 1215
intro 1216
mp 763 1217 690
mp 37 690 1218
intro 1219
gen 1220
mp 765 867 1221
intro 1222
dne 1223
intro 1224
intro 1225
gen 1226
gen 1227
intro 1228
gen 1229
mp 658 703 1230
intro 1231
imp 765 89
= 112 176
imp 851 1234
= 112 1
imp 853 1236
imp 1237 89
imp 1235 1238
imp 1239 89
imp 1240 89
imp 836 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
* 214 17
s 1247
= 7 1248
imp 1249 89
all 1250
imp 1251 89
* 1 1248
+ 1253 5
= 112 1254
imp 1255 89
all 1256
imp 1257 89
imp 1258 89
imp 1252 1259
imp 1260 89
imp 1261 89
all 1262
= 213 273
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 271 1268
imp 1269 89
imp 1270 89
all 1271
imp 1272 89
all 1273
spec 461 5 690
spec 1274 1 1275
spec 459 112 1276
= 127 176
imp 987 1278
imp 989 1005
imp 1280 89
imp 1279 1281
imp 1282 89
imp 1283 89
imp 972 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
spec 1287 1 690
= 127 337
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
imp 335 1295
imp 1296 89
= 463 273
imp 1298 89
all 1299
imp 1300 89
imp 1301 89
imp 271 1302
imp 1303 89
= 463 378
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
imp 376 1309
imp 1310 89
imp 367 1311
= 463 392
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
imp 391 1317
imp 1318 89
imp 387 1319
imp 1320 89
imp 1312 1321
imp 1322 89
imp 1304 1323
imp 708 1324
all 1325
all 1326
= 160 713
imp 1328 89
all 1329
imp 1330 89
+ 718 17
= 127 1332
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
imp 1331 1337
imp 1338 89
imp 1339 89
imp 1327 1340
imp 1341 89
imp 1342 89
imp 1297 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
spec 834 17 690
* 51 17
s 1350
= 329 1351
imp 1352 89
all 1353
imp 1354 89
* 1 1351
+ 1356 0
= 112 1357
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
imp 1355 1362
imp 1363 89
* 159 127
s 1365
= 7 1366
imp 1367 89
all 1368
imp 1369 89
* 1 1366
+ 1371 5
= 213 1372
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
imp 1370 1377
imp 1378 89
* 370 127
s 1380
= 369 1381
imp 1382 89
all 1383
imp 1384 89
* 1 1381
+ 1386 6
= 213 1387
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
imp 1385 1392
imp 1393 89
imp 367 1394
= 7 1381
imp 1396 89
all 1397
imp 1398 89
+ 1386 5
= 213 1400
imp 1401 89
all 1402
imp 1403 89
imp 1404 89
imp 1399 1405
imp 1406 89
imp 387 1407
imp 1408 89
imp 1395 1409
imp 1410 89
imp 1379 1411
imp 504 1412
all 1413
all 1414
imp 1415 1262
imp 1416 89
imp 1417 89
imp 1364 1418
imp 1419 89
spec 1346 5 690
mp 1364 690 690
= 408 766
imp 1423 89
all 1424
imp 1425 89
* 234 213
s 1427
= 7 1428
imp 1429 89
all 1430
imp 1431 89
* 1 1428
+ 1433 5
= 463 1434
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
imp 1432 1439
imp 1440 89
s 234
* 1442 213
s 1443
= 369 1444
imp 1445 89
all 1446
imp 1447 89
* 1 1444
+ 1449 6
= 463 1450
imp 1451 89
all 1452
imp 1453 89
imp 1454 89
imp 1448 1455
imp 1456 89
imp 549 1457
= 7 1444
imp 1459 89
all 1460
imp 1461 89
+ 1449 5
= 463 1463
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
imp 1462 1468
imp 1469 89
imp 551 1470
imp 1471 89
imp 1458 1472
imp 1473 89
imp 1441 1474
imp 1426 1475
* 159 463
s 1477
= 7 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 5
= 500 1484
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
imp 1482 1489
imp 1490 89
* 370 463
s 1492
= 369 1493
imp 1494 89
all 1495
imp 1496 89
* 1 1493
+ 1498 6
= 500 1499
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
imp 1497 1504
imp 1505 89
imp 367 1506
= 7 1493
imp 1508 89
all 1509
imp 1510 89
+ 1498 5
= 500 1512
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
imp 1511 1517
imp 1518 89
imp 387 1519
imp 1520 89
imp 1507 1521
imp 1522 89
imp 1491 1523
imp 906 1524
all 1525
spec 1526 5 690
spec 1476 1 1527
+ 500 1
= 1529 593
imp 1530 89
all 1531
imp 1532 89
= 408 704
imp 1534 89
all 1535
imp 1536 89
+ 704 1
= 1538 5
imp 1539 89
all 1540
imp 1541 89
= 408 5
imp 1543 89
all 1544
imp 1545 89
imp 1542 1546
imp 1537 1547
= 212 17
imp 1549 89
all 1550
imp 1551 89
= 212 5
imp 1553 89
all 1554
imp 1555 89
imp 108 1556
imp 1552 1557
all 1558
spec 125 6 690
spec 1559 463 1560
spec 1548 464 1561
mp 504 1562 690
spec 102 463 690
mp 1533 1563 1564
mp 597 1528 1565
mp 1379 1566 690
intro 1567
intro 1568
gen 1569
gen 1570
mp 1415 690 1571
mp 1261 1572 690
intro 1573
mp 1417 1422 1574
intro 1575
mp 1420 1421 1576
intro 1577
mp 1348 1349 1578
intro 1579
mp 836 690 1580
* 601 17
s 1582
= 369 1583
imp 1584 89
all 1585
imp 1586 89
* 1 1583
+ 1588 6
= 112 1589
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
imp 1587 1594
imp 1595 89
= 212 1583
imp 1597 89
all 1598
imp 1599 89
+ 1588 127
= 112 1601
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
imp 1600 1606
imp 1607 89
* 774 112
s 1609
= 1040 1610
imp 1611 89
all 1612
imp 1613 89
* 1 1610
+ 1615 213
= 127 1616
imp 1617 89
all 1618
imp 1619 89
imp 1620 89
imp 1614 1621
imp 1622 89
= 7 1610
imp 1624 89
all 1625
imp 1626 89
+ 1615 5
= 127 1628
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
imp 1627 1633
imp 1634 89
imp 1635 1005
imp 1623 1636
* 910 127
s 1638
= 160 1639
imp 1640 89
all 1641
imp 1642 89
* 1 1639
+ 1644 17
= 213 1645
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
imp 1643 1650
imp 1651 89
= 7 1639
imp 1653 89
all 1654
imp 1655 89
+ 1644 5
= 213 1657
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
imp 1656 1662
imp 1663 89
imp 1664 104
imp 1652 1665
all 1666
= 160 1428
imp 1668 89
all 1669
imp 1670 89
+ 1433 17
= 463 1672
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
imp 1671 1677
imp 1678 89
imp 1441 104
imp 1679 1680
all 1681
all 1682
= 500 302
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
imp 300 1688
imp 1689 89
= 500 314
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
imp 313 1695
imp 1696 89
imp 1697 104
imp 1690 1698
all 1699
all 1700
all 1701
spec 327 17 690
spec 1702 5 1703
spec 1683 211 1704
spec 1667 112 1705
spec 1637 176 1706
mp 1608 1707 690
imp 851 1596
= 7 1583
imp 1710 89
all 1711
imp 1712 89
+ 1588 5
= 112 1714
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
imp 1713 1719
imp 1720 89
imp 853 1721
imp 1722 89
imp 1709 1723
= 1040 214
imp 1725 89
all 1726
imp 1727 89
+ 464 1
= 1729 464
imp 1730 89
all 1731
imp 1732 89
* 464 112
s 1734
= 7 1735
imp 1736 89
all 1737
imp 1738 89
* 1 1735
+ 1740 5
= 127 1741
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
imp 1739 1746
imp 1747 89
= 369 1610
imp 1749 89
all 1750
imp 1751 89
+ 1615 6
= 127 1753
imp 1754 89
all 1755
imp 1756 89
imp 1757 89
imp 1752 1758
imp 1759 89
imp 987 1760
imp 989 1635
imp 1762 89
imp 1761 1763
imp 1764 89
imp 1748 1765
imp 1733 1766
imp 597 1412
all 1768
spec 1769 127 690
spec 1767 1 1770
spec 92 211 690
mp 1728 1771 1772
mp 1261 1773 690
mp 1709 690 690
intro 1775
intro 1776
mp 1724 1774 1777
intro 1778
dne 1779
mp 851 1780 690
mp 1596 1708 1781
intro 1782
mp 1235 690 1783
spec 1637 1 1706
mp 1608 1785 690
mp 1722 690 690
intro 1787
intro 1788
mp 1724 1774 1789
intro 1790
dne 1791
mp 853 1792 690
mp 1721 1786 1793
intro 1794
mp 1237 1784 1795
intro 1796
mp 1240 1581 1797
intro 1798
mp 1243 1290 1799
intro 1800
mp 1289 690 1801
intro 1802
gen 1803
mp 1263 1277 1804
intro 1805
dne 1806
intro 1807
mp 487 690 690
intro 1809
intro 1810
mp 489 690 1811
intro 1812
dne 1813
mp 487 1808 1814
intro 1815
mp 471 690 690
intro 1817
intro 1818
mp 489 690 1819
intro 1820
dne 1821
mp 471 1816 1822
intro 1823
mp 490 690 690
intro 1825
intro 1826
mp 492 690 1827
intro 1828
dne 1829
mp 490 1824 1830
intro 1831
mp 344 690 690
intro 1833
intro 1834
mp 492 690 1835
intro 1836
dne 1837
mp 344 1832 1838
intro 1839
mp 493 1840 690
mp 1246 690 1841
intro 1842
gen 1843
mp 495 690 1844
intro 1845
dne 1846
mp 1233 690 1847
intro 1848
gen 1849
mp 498 690 1850
intro 1851
dne 1852
intro 1853
gen 1854
gen 1855
mp 564 1232 1856
intro 1857
imp 289 89
all 1859
* 296 1
+ 1861 5
= 1862 17
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
imp 313 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
* 176 5
spec 450 1873 690
spec 1872 17 1874
imp 321 89
all 1876
imp 1877 89
spec 1876 1 690
= 1862 213
imp 1880 89
all 1881
imp 1882 89
imp 1883 89
imp 313 1884
imp 1885 89
imp 1886 321
* 159 213
s 1888
= 7 1889
imp 1890 89
all 1891
imp 1892 89
* 1889 1
+ 1894 5
= 1895 463
imp 1896 89
all 1897
imp 1898 89
imp 1899 89
imp 1893 1900
imp 1901 89
* 1 1889
+ 1903 5
= 463 1904
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
imp 1893 1909
imp 1910 89
imp 1902 1911
all 1912
= 282 500
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
imp 271 1918
imp 1919 89
= 500 273
imp 1921 89
all 1922
imp 1923 89
imp 1924 89
imp 271 1925
imp 1926 89
imp 1920 1927
all 1928
all 1929
spec 455 112 690
spec 1930 17 1931
spec 1913 5 1932
spec 1887 1 1933
mp 289 1934 690
mp 280 1879 1935
intro 1936
mp 1878 690 1937
intro 1938
gen 1939
mp 1860 1875 1940
intro 1941
dne 1942
gen 1943
gen 1944
gen 1945
mp 462 1858 1946
intro 1947
mp 271 690 690
intro 1949
intro 1950
mp 288 690 1951
intro 1952
dne 1953
mp 271 690 1954
mp 286 690 690
intro 1956
intro 1957
mp 288 690 1958
intro 1959
dne 1960
spec 304 1 690
= 213 1
* 296 5
+ 1964 17
= 1965 42
= 1861 301
spec 66 267 690
spec 1967 1 1968
refl 282
law 1970
subst 1966 281 272 1969 1971
= 1 1965
subst 1973 282 127 690 1971
subst 1963 282 273 1972 1974
mp 274 1962 1975
intro 1976
mp 306 690 1977
intro 1978
gen 1979
mp 285 1961 1980
intro 1981
dne 1982
mp 277 1955 1983
intro 1984
intro 1985
gen 1986
gen 1987
gen 1988
gen 1989
mp 456 1948 1990
intro 1991
= 252 159
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
imp 251 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 449 2002
all 2003
= 7 159
imp 2005 89
all 2006
imp 2007 89
* 159 1
+ 2009 5
= 2010 0
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
imp 2008 2015
imp 2016 89
imp 2017 89
all 2018
imp 2019 89
ind 449
+ 58 0
= 2022 0
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
imp 438 2027
imp 2028 89
spec 2018 0 690
spec 438 1 690
mp 438 690 2031
* 176 0
+ 2033 0
= 2034 0
spec 2024 0 690
* 6 0
+ 2037 0
= 2038 1
mul0 176
law 2040
add0 2033
law 2042
subst 2039 2033 0 2041 2043
mp 2035 2036 2044
intro 2045
mp 2026 2032 2046
intro 2047
mp 2029 2030 2048
intro 2049
mp 2020 2021 2050
= 7 211
imp 2052 89
all 2053
imp 2054 89
+ 222 5
= 2056 234
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
imp 2055 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
mp 443 690 690
intro 2067
intro 2068
mp 445 690 2069
intro 2070
dne 2071
= 7 214
imp 2073 89
all 2074
imp 2075 89
* 214 1
+ 2077 5
= 2078 211
imp 2079 89
all 2080
imp 2081 89
imp 2082 89
imp 2076 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
= 6 234
imp 2089 89
+ 370 1
= 2091 211
imp 2092 89
all 2093
imp 2094 89
+ 222 159
= 2096 234
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
imp 2095 2101
imp 2102 89
spec 2086 6 690
= 160 211
imp 2105 89
all 2106
imp 2107 89
imp 1150 89
+ 1442 1
= 2110 5
imp 2111 89
all 2112
imp 2113 89
imp 2109 2114
imp 1546 2115
spec 198 6 690
spec 2116 234 2117
mp 2108 2118 690
mp 2090 2119 690
mp 2095 690 2120
+ 239 6
= 2122 159
spec 2098 1 690
+ 219 159
= 2125 1
s 252
+ 219 17
s 2128
= 2129 176
refl 2127
law 2131
subst 2130 252 17 690 2132
addS 239 5
law 2134
subst 2126 2127 159 2133 2135
mp 2123 2124 2136
intro 2137
mp 2100 2121 2138
intro 2139
mp 2103 2104 2140
intro 2141
mp 2088 690 2142
intro 2143
= 329 211
imp 2145 89
all 2146
imp 2147 89
+ 222 0
= 2149 234
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
imp 2148 2154
imp 2155 89
spec 2086 0 690
spec 438 112 690
mp 2148 690 2158
* 234 176
+ 2160 0
= 2161 159
spec 2151 176 690
* 211 6
+ 2164 0
= 2165 1
+ 239 234
+ 219 211
= 2168 1
+ 64 1
+ 64 159
= 2170 2171
= 1 211
= 1 159
subst 2174 6 234 690 1161
refl 234
law 2176
subst 2173 234 6 2175 2177
+ 58 6
refl 2179
law 2180
subst 2172 6 234 2178 2181
subst 2169 2122 159 2136 2182
mulS 234 1
law 2184
add0 2160
law 2186
subst 2166 2160 2167 2185 2187
subst 2166 2167 159 2183 2188
mp 2162 2163 2189
intro 2190
mp 2153 2159 2191
intro 2192
mp 2156 2157 2193
intro 2194
mp 2088 690 2195
intro 2196
mp 2090 2144 2197
intro 2198
dne 2199
mp 2088 690 2200
intro 2201
gen 2202
mp 442 2072 2203
intro 2204
dne 2205
intro 2206
mp 251 690 690
intro 2208
intro 2209
mp 445 690 2210
intro 2211
dne 2212
mp 251 2207 2213
mp 2066 690 2214
intro 2215
gen 2216
mp 448 690 2217
intro 2218
dne 2219
intro 2220
gen 2221
mp 2004 2051 2222
gen 2223
mp 451 1992 2224
intro 2225
imp 97 438
spec 166 0 690
spec 2227 1 2228
spec 97 1 690
mp 97 2229 2230
gen 2231
mp 439 2226 2232
intro 2233
= 5 0
= 17 0
= 212 1351
imp 2237 89
all 2238
imp 2239 89
+ 1356 127
= 112 2241
imp 2242 89
all 2243
imp 2244 89
imp 2245 89
imp 2240 2246
imp 2247 89
= 7 1351
imp 2249 89
all 2250
imp 2251 89
+ 1356 5
= 112 2253
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
imp 2252 2258
imp 2259 89
imp 2260 1236
imp 2248 2261
* 51 112
s 2263
= 160 2264
imp 2265 89
all 2266
imp 2267 89
* 1 2264
+ 2269 17
= 127 2270
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
imp 2268 2275
imp 2276 89
= 7 2264
imp 2278 89
all 2279
imp 2280 89
+ 2269 5
= 127 2282
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
imp 2281 2287
imp 2288 89
imp 2289 104
imp 2277 2290
all 2291
= 463 302
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
imp 300 2297
imp 2298 89
= 463 314
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
imp 313 2304
imp 2305 89
imp 2306 104
imp 2299 2307
all 2308
all 2309
all 2310
spec 327 5 690
spec 2311 1 2312
spec 325 0 2313
spec 2292 17 2314
spec 2262 0 2315
mp 420 2316 690
mp 344 2317 690
intro 2318
mp 420 690 690
intro 2320
intro 2321
mp 422 690 2322
intro 2323
dne 2324
mp 420 2319 2325
intro 2326
mp 407 690 690
intro 2328
intro 2329
mp 422 690 2330
intro 2331
dne 2332
mp 407 2327 2333
intro 2334
mp 423 690 690
intro 2336
intro 2337
mp 425 690 2338
intro 2339
dne 2340
mp 423 2335 2341
intro 2342
mp 425 690 1835
intro 2344
dne 2345
mp 344 2343 2346
intro 2347
mp 426 2348 690
mp 2236 690 2349
intro 2350
gen 2351
mp 428 690 2352
intro 2353
dne 2354
mp 2235 690 2355
intro 2356
gen 2357
mp 431 690 2358
intro 2359
dne 2360
intro 2361
gen 2362
mp 434 2234 2363
intro 2364
+ 1861 17
= 2366 213
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
imp 300 2371
imp 2372 89
* 211 213
s 2374
= 408 2375
imp 2376 89
all 2377
imp 2378 89
* 2375 1
+ 2380 112
= 2381 463
imp 2382 89
all 2383
imp 2384 89
imp 2385 89
imp 2379 2386
imp 2387 89
= 7 2375
imp 2389 89
all 2390
imp 2391 89
+ 2380 5
= 2393 463
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
imp 2392 2398
imp 2399 89
imp 2400 688
imp 2388 2401
* 214 463
s 2403
= 160 2404
imp 2405 89
all 2406
imp 2407 89
* 2404 1
+ 2409 17
= 2410 500
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
imp 2408 2415
imp 2416 89
= 7 2404
imp 2418 89
all 2419
imp 2420 89
+ 2409 5
= 2422 500
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
imp 2421 2427
imp 2428 89
imp 2429 104
imp 2417 2430
all 2431
= 240 704
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
imp 238 2437
imp 2438 89
= 252 704
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
imp 251 2444
imp 2445 89
imp 2446 104
imp 2439 2447
all 2448
all 2449
spec 264 127 690
spec 2450 266 2451
spec 2432 5 2452
spec 2402 1 2453
* 1 2375
+ 2455 5
= 463 2456
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
imp 2392 2461
imp 2462 89
imp 2463 2400
* 1478 1
+ 2465 5
= 2466 500
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
imp 1482 2471
imp 2472 89
imp 1491 2473
all 2474
= 704 273
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
imp 271 2480
imp 2481 89
= 282 704
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
imp 271 2487
imp 2488 89
imp 2482 2489
all 2490
all 2491
spec 293 127 690
spec 2492 112 2493
spec 2475 17 2494
spec 2464 5 2495
mp 309 2496 690
mp 2373 2454 2497
spec 2464 1 2495
mp 321 2499 690
mp 1886 2498 2500
intro 2501
intro 2502
gen 2503
gen 2504
gen 2505
gen 2506
gen 2507
mp 328 2365 2508
intro 2509
mp 279 690 1951
intro 2511
dne 2512
mp 271 690 2513
mp 277 690 690
intro 2515
intro 2516
mp 279 690 2517
intro 2518
dne 2519
spec 2368 1 690
= 1965 1
refl 127
law 2523
subst 845 127 273 690 2524
subst 2522 273 127 2525 1972
mp 283 2521 2526
intro 2527
mp 2370 690 2528
intro 2529
gen 2530
mp 276 2520 2531
intro 2532
dne 2533
mp 286 2514 2534
intro 2535
intro 2536
gen 2537
gen 2538
gen 2539
gen 2540
mp 294 2510 2541
intro 2542
imp 224 89
all 2544
= 220 2128
+ 1 127
+ 1 112
= 2547 2548
= 127 112
imp 2549 2550
+ 1 213
= 2552 13
= 213 5
imp 2553 2554
all 2555
spec 46 112 690
spec 2556 17 2557
spec 2551 219 2558
+ 1247 127
= 2560 1
= 463 1
+ 2077 112
+ 1247 112
= 2563 2564
= 8 112
imp 2566 89
all 2567
imp 2568 89
imp 2569 688
imp 121 2570
spec 202 5 690
spec 2571 1 2572
= 408 214
imp 2574 89
all 2575
imp 2576 89
= 212 464
imp 2578 89
all 2579
imp 2580 89
+ 508 112
= 2582 463
+ 2077 127
= 2584 463
imp 2585 187
imp 2583 2586
imp 2581 2587
= 1040 593
imp 2589 89
all 2590
imp 2591 89
+ 712 127
= 2593 500
* 464 1
+ 2595 213
= 2596 500
imp 2597 187
imp 2594 2598
imp 2592 2599
all 2600
= 1729 766
imp 2602 89
all 2603
imp 2604 89
+ 810 213
= 2606 704
* 593 1
+ 2608 17
= 2609 704
imp 2610 187
imp 2607 2611
imp 2605 2612
all 2613
all 2614
= 212 902
imp 2616 89
all 2617
imp 2618 89
+ 946 112
= 2620 802
* 766 1
+ 2622 17
= 2623 802
imp 2624 187
imp 2621 2625
imp 2619 2626
all 2627
all 2628
all 2629
= 220 938
= 223 938
imp 2632 187
imp 2631 2633
imp 218 2634
all 2635
all 2636
all 2637
all 2638
spec 232 213 690
spec 2639 127 2640
spec 2630 17 2641
spec 2615 112 2642
spec 2601 1 2643
spec 2588 5 2644
mp 2577 2645 690
mp 224 2646 690
mp 221 2647 690
mp 108 2573 2648
= 1040 464
imp 2650 89
all 2651
imp 2652 89
= 2560 463
= 2563 463
imp 2655 2569
imp 2654 2656
imp 2653 2657
= 1729 593
imp 2659 89
all 2660
imp 2661 89
+ 712 213
= 2663 500
+ 2595 127
= 2665 500
imp 2666 187
imp 2664 2667
imp 2662 2668
all 2669
+ 593 1
= 2671 766
imp 2672 89
all 2673
imp 2674 89
+ 810 463
= 2676 704
imp 2677 2611
imp 2675 2678
all 2679
all 2680
spec 2630 112 2641
spec 2681 17 2682
spec 2670 5 2683
spec 2658 1 2684
mp 218 2685 690
mp 221 2686 690
mp 224 2687 690
mp 187 2649 2688
refl 5
law 2690
subst 361 5 1 2689 2691
subst 689 1 5 2692 694
refl 2128
law 2694
subst 2565 5 1 2693 2695
= 1 2582
refl 223
law 2698
subst 2697 223 213 690 2699
subst 2562 223 2128 2696 2700
subst 2561 213 2128 2701 690
mp 2546 2559 2702
mp 1004 690 2703
intro 2704
gen 2705
mp 2545 690 2706
intro 2707
dne 2708
mp 37 690 2709
intro 2710
gen 2711
mp 243 690 2712
intro 2713
dne 2714
intro 2715
mp 256 690 690
intro 2717
intro 2718
mp 258 690 2719
intro 2720
dne 2721
mp 256 2716 2722
intro 2723
mp 258 690 2210
intro 2725
dne 2726
mp 251 2724 2727
intro 2728
mp 259 2729 690
intro 2730
mp 244 690 690
intro 2732
intro 2733
mp 246 690 2734
intro 2735
dne 2736
mp 244 2731 2737
intro 2738
mp 238 690 690
intro 2740
intro 2741
mp 246 690 2742
intro 2743
dne 2744
mp 238 2739 2745
intro 2746
mp 247 2747 690
intro 2748
intro 2749
gen 2750
gen 2751
gen 2752
gen 2753
mp 265 2543 2754
intro 2755
s 2560
+ 2757 1
= 2758 2560
imp 2759 89
all 2760
imp 2761 89
spec 172 220 690
+ 2582 1
= 2764 2560
imp 2765 89
all 2766
imp 2767 89
= 2758 2582
imp 2769 89
all 2770
imp 2771 89
+ 1734 213
s 2773
+ 2774 1
* 464 17
+ 2776 127
= 2775 2777
imp 2778 89
all 2779
imp 2780 89
+ 2777 1
= 2782 5
imp 2783 89
all 2784
imp 2785 89
= 2775 5
imp 2787 89
all 2788
imp 2789 89
imp 2786 2790
imp 2781 2791
* 593 127
+ 2793 463
s 2794
+ 2795 1
= 2796 17
imp 2797 89
all 2798
imp 2799 89
= 2796 5
imp 2801 89
all 2802
imp 2803 89
imp 108 2804
imp 2800 2805
all 2806
s 220
spec 125 2808 690
spec 2807 223 2809
spec 2792 220 2810
+ 1247 214
+ 2812 1
= 2813 2582
imp 2814 89
all 2815
imp 2816 89
= 2758 2812
imp 2818 89
all 2819
imp 2820 89
+ 1734 464
= 2775 2822
imp 2823 89
all 2824
imp 2825 89
+ 2822 1
= 2827 5
imp 2828 89
all 2829
imp 2830 89
imp 2831 2790
imp 2826 2832
spec 2807 2168 2809
spec 2833 223 2834
+ 1247 211
+ 2836 1
= 2837 2812
imp 2838 89
all 2839
imp 2840 89
= 2758 2836
imp 2842 89
all 2843
imp 2844 89
+ 1734 214
= 2775 2846
imp 2847 89
all 2848
imp 2849 89
+ 2846 1
= 2851 5
imp 2852 89
all 2853
imp 2854 89
imp 2855 2790
imp 2850 2856
+ 219 234
spec 2807 2858 2809
spec 2857 2168 2859
= 2808 2858
= 2757 1
imp 2862 2790
spec 110 2808 690
spec 2863 2858 2864
= 1 2836
addS 219 112
law 2867
refl 2858
law 2869
subst 2866 2858 2808 2868 2870
mp 2861 2865 2871
mp 2845 2860 2872
+ 1247 1
= 2874 1247
imp 2875 89
all 2876
imp 2877 89
+ 1734 1
= 2879 1734
imp 2880 89
all 2881
imp 2882 89
= 1040 5
imp 2884 89
all 2885
imp 2886 89
+ 1734 5
= 2851 2888
imp 2889 89
all 2890
imp 2891 89
imp 2887 2892
imp 2883 2893
+ 2793 1
= 2895 2793
imp 2896 89
all 2897
imp 2898 89
+ 2793 17
+ 2900 1
+ 2793 5
= 2901 2902
imp 2903 89
all 2904
imp 2905 89
imp 108 2906
imp 2899 2907
all 2908
* 766 213
+ 2910 1
= 2911 112
imp 2912 89
all 2913
imp 2914 89
+ 2910 17
+ 2916 1
= 2917 135
imp 2918 89
all 2919
imp 2920 89
imp 108 2921
imp 2915 2922
all 2923
all 2924
spec 144 219 690
spec 2925 219 2926
spec 2909 234 2927
spec 2894 211 2928
spec 92 219 690
mp 2878 2929 2930
mp 218 2931 690
mp 2841 2873 2932
mp 2821 2835 2933
+ 508 1
= 2935 2582
imp 2936 89
all 2937
imp 2938 89
= 2813 508
imp 2940 89
all 2941
imp 2942 89
= 2827 2776
imp 2944 89
all 2945
imp 2946 89
+ 2776 1
= 2948 5
imp 2949 89
all 2950
imp 2951 89
imp 2952 2831
imp 2947 2953
+ 2793 593
+ 2955 1
= 2956 17
imp 2957 89
all 2958
imp 2959 89
= 2956 5
imp 2961 89
all 2962
imp 2963 89
imp 108 2964
imp 2960 2965
all 2966
spec 125 2168 690
spec 2967 222 2968
spec 2954 223 2969
* 214 159
+ 2971 1
= 2972 508
imp 2973 89
all 2974
imp 2975 89
= 2813 2971
imp 2977 89
all 2978
imp 2979 89
* 464 234
= 2827 2981
imp 2982 89
all 2983
imp 2984 89
+ 2981 1
= 2986 5
imp 2987 89
all 2988
imp 2989 89
imp 2990 2831
imp 2985 2991
spec 2967 2164 2968
spec 2992 222 2993
= 2168 2164
= 2812 1
imp 2996 2831
spec 110 2168 690
spec 2997 2164 2998
= 1 2971
mulS 211 5
law 3001
refl 2164
law 3003
subst 3000 2164 2168 3002 3004
mp 2995 2999 3005
mp 2980 2994 3006
= 2986 712
imp 3008 89
all 3009
imp 3010 89
imp 1546 3011
imp 1733 3012
= 2671 593
imp 3014 89
all 3015
imp 3016 89
* 593 17
+ 3018 1
= 3019 810
imp 3020 89
all 3021
imp 3022 89
imp 108 3023
imp 3017 3024
all 3025
+ 766 1
= 3027 112
imp 3028 89
all 3029
imp 3030 89
* 766 17
+ 3032 1
= 3033 148
imp 3034 89
all 3035
imp 3036 89
imp 108 3037
imp 3031 3038
all 3039
all 3040
spec 157 211 690
spec 3041 211 3042
spec 3026 6 3043
spec 3013 1 3044
mp 1728 3045 1772
mp 195 3046 690
mp 2976 3007 3047
mp 2943 2970 3048
= 223 223
spec 2937 17 690
mp 3050 3051 2699
intro 3052
mp 2939 3049 3053
mp 2817 2934 3054
mp 2772 2811 3055
= 223 220
= 2582 1
imp 3058 2786
spec 110 223 690
spec 3059 220 3060
= 1 2560
refl 220
law 3063
subst 3062 220 213 690 3064
subst 3058 213 220 3065 690
mp 3057 3061 3066
mp 2768 3056 3067
mp 2762 2763 3068
intro 3069
imp 187 89
spec 209 1 690
spec 208 5 3072
mp 3071 3073 690
mp 195 3070 3074
intro 3075
dne 3076
intro 3077
intro 3078
intro 3079
gen 3080
gen 3081
gen 3082
gen 3083
gen 3084
gen 3085
mp 233 2756 3086
intro 3087
imp 689 89
spec 198 1 690
spec 197 5 3090
imp 121 89
imp 3092 2569
spec 189 5 690
spec 3093 1 3094
mp 183 3095 690
mp 187 3091 3096
imp 688 121
spec 110 5 690
spec 3098 1 3099
subst 689 1 5 690 694
mp 104 3100 3101
mp 108 690 3102
intro 3103
mp 3089 3097 3104
intro 3105
gen 3106
gen 3107
mp 210 3088 3108
intro 3109
= 160 17
imp 3111 89
all 3112
imp 3113 89
spec 172 5 690
= 408 17
imp 3116 89
all 3117
imp 3118 89
imp 108 1546
imp 3119 3120
spec 1559 1 1560
spec 3121 5 3122
imp 688 89
imp 3124 1546
imp 121 3125
spec 198 5 690
spec 3126 1 3127
mp 108 3128 690
mp 191 3129 690
mp 195 3123 3130
mp 187 3131 690
mp 3114 3115 3132
intro 3133
dne 3134
intro 3135
intro 3136
gen 3137
gen 3138
mp 203 3110 3139
intro 3140
spec 181 1 690
mp 175 3142 690
= 212 112
imp 3144 89
all 3145
imp 3146 89
spec 3145 1 690
+ 211 5
= 3149 1
= 1 133
refl 135
law 3152
subst 3151 135 17 690 3153
subst 543 17 135 3154 1014
= 3149 128
subst 361 5 176 690 2691
+ 51 2548
+ 112 176
+ 127 6
= 1 3160
= 3160 1
+ 112 329
+ 51 5
+ 127 3164
= 3165 1
+ 51 113
+ 127 5
+ 51 3168
= 3169 329
= 128 2547
spec 15 112 690
spec 3171 1 3172
refl 3167
law 3174
subst 3170 113 2548 3173 3175
+ 127 329
+ 51 128
= 3177 3178
+ 213 8
+ 213 1
+ 5 3181
= 3180 3182
all 3183
spec 34 112 690
spec 3184 51 3185
spec 3179 1 3186
subst 3166 3167 3158 3176 3187
= 3160 128
= 6 1
+ 1 51
spec 15 1 690
spec 14 51 3192
+ 5 51
= 1 3194
= 3194 1
+ 1 0
s 3197
+ 5 0
s 3199
= 3200 176
add0 1
law 3202
refl 3198
law 3204
subst 3201 3197 1 3203 3205
addS 1 0
law 3207
subst 3196 3198 176 3206 3208
refl 3191
law 3210
subst 3195 3191 176 3209 3211
subst 3190 3191 329 3193 3212
refl 3159
law 3214
subst 3189 176 329 3213 3215
subst 3162 3163 3158 3188 3216
subst 3161 3159 3158 3217 3215
+ 51 112
+ 3219 1
+ 51 127
+ 3221 5
= 3222 1
+ 3221 1
= 3224 3178
+ 3164 1
+ 51 8
= 3226 3227
all 3228
spec 23 51 690
spec 3229 112 3230
spec 3225 1 3231
subst 3223 3167 3158 3176 3232
= 3149 13
= 211 1
+ 112 51
spec 3171 51 3172
+ 127 51
= 1 3238
= 3238 1
+ 112 0
s 3241
+ 127 0
s 3243
= 3244 176
add0 112
law 3246
refl 3242
law 3248
subst 3245 3241 112 3247 3249
addS 112 0
law 3251
subst 3240 3242 234 3250 3252
refl 3236
law 3254
subst 3239 3236 234 3253 3255
subst 3235 3236 3219 3237 3256
refl 408
law 3258
subst 3234 234 3219 3257 3259
subst 3150 3220 3158 3233 3260
subst 3150 3158 3159 3218 3261
subst 3156 176 5 3157 3262
subst 3150 135 17 3155 3263
mp 3116 3148 3264
intro 3265
mp 3147 690 3266
intro 3267
gen 3268
mp 179 3143 3269
intro 3270
dne 3271
mp 3119 690 3272
intro 3273
= 112 113
subst 689 1 0 690 694
= 1 3241
+ 17 0
add0 17
law 3279
refl 3278
law 3281
subst 3277 3278 17 3280 3282
subst 3275 0 1 3276 3283
subst 1236 25 5 690 3284
mp 37 690 3285
intro 3286
dne 3287
mp 3119 690 3288
intro 3289
mp 175 3274 3290
intro 3291
dne 3292
mp 3119 690 3293
intro 3294
gen 3295
mp 107 690 3296
intro 3297
dne 3298
intro 3299
intro 3300
gen 3301
gen 3302
mp 199 3141 3303
intro 3304
imp 195 89
= 8 159
imp 3307 89
all 3308
imp 3309 89
imp 3306 3310
all 3311
imp 189 3312
all 3313
imp 97 89
= 8 0
imp 3316 89
all 3317
imp 3318 89
imp 3315 3319
all 3320
ind 189
mp 97 690 2230
intro 3323
dne 3324
intro 3325
gen 3326
mp 3321 3322 3327
= 25 234
imp 3329 89
all 3330
imp 3331 89
= 8 211
imp 3333 89
all 3334
imp 3335 89
spec 166 1 690
spec 165 17 3337
= 128 5
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
= 8 127
imp 3344 89
all 3345
imp 3346 89
imp 3343 3347
spec 3348 1 690
= 212 6
imp 3350 89
all 3351
imp 3352 89
imp 3342 3353
spec 166 17 690
spec 3354 1 3355
mp 121 3356 690
subst 1556 176 5 3157 3357
mp 3119 690 3358
intro 3359
mp 3092 3349 3360
mp 2569 3338 3361
subst 3336 176 5 3157 3362
mp 3332 690 3363
intro 3364
gen 3365
mp 179 3143 3366
intro 3367
dne 3368
mp 3310 690 3369
intro 3370
= 8 234
imp 3372 89
all 3373
imp 3374 89
spec 97 6 690
subst 3375 0 1 3276 3376
mp 3310 690 3377
intro 3378
mp 175 3371 3379
intro 3380
dne 3381
intro 3382
gen 3383
intro 3384
gen 3385
mp 3314 3328 3386
mp 190 3305 3387
intro 3388
= 176 0
imp 3390 89
= 6 176
imp 3392 89
all 3393
imp 3394 89
imp 3391 3395
imp 181 3396
all 3397
= 0 0
imp 3399 89
= 0 176
imp 3401 89
all 3402
imp 3403 89
imp 3400 3404
ind 181
refl 0
law 3407
mp 3399 690 3408
intro 3409
dne 3410
intro 3411
mp 3405 3406 3412
= 176 176
spec 3393 1 690
refl 176
law 3416
mp 3414 3415 3417
intro 3418
intro 3419
intro 3420
gen 3421
mp 3398 3413 3422
mp 182 3389 3423
intro 3424
nz 1
law 3426
+ 5 176
= 3428 3199
+ 1 6
= 3430 3197
= 6 0
imp 3431 3432
+ 1 159
= 3434 13
= 159 5
imp 3435 3436
all 3437
spec 46 176 690
spec 3438 0 3439
spec 3433 5 3440
+ 17 6
= 3442 1
+ 159 5
= 3444 1
= 1 3278
add0 5
law 3447
refl 3199
law 3449
subst 3446 3199 5 3448 3450
subst 3445 5 3199 3451 690
+ 51 13
= 1 3444
+ 51 17
+ 3455 5
= 3456 1
+ 51 18
= 3458 329
= 25 42
spec 15 5 690
spec 3460 1 3461
refl 3227
law 3463
subst 3459 8 13 3462 3464
+ 3455 1
+ 51 25
= 3466 3467
spec 3229 5 3230
spec 3468 1 3469
subst 3457 3227 3453 3465 3470
= 3444 13
spec 3460 51 3461
+ 17 51
= 1 3474
= 3474 1
s 3278
= 3477 176
refl 3200
law 3479
subst 3478 3199 5 3448 3480
addS 5 0
law 3482
subst 3476 3200 6 3481 3483
refl 3194
law 3485
subst 3475 3194 6 3484 3486
subst 1150 3194 3164 3473 3487
refl 7
law 3489
subst 3472 6 3164 3488 3490
subst 3445 3226 3453 3471 3491
subst 3454 7 3453 3492 3490
+ 5 329
+ 17 3164
= 3495 1
+ 17 329
= 3497 3467
+ 112 8
+ 5 113
= 3499 3500
all 3501
spec 34 5 690
spec 3502 51 3503
spec 3498 1 3504
subst 3496 3227 3453 3465 3505
= 3442 25
refl 3428
law 3508
subst 3507 176 329 3213 3509
subst 3443 3494 3453 3506 3510
subst 3443 3453 7 3493 3511
subst 3443 7 3199 3452 3512
mp 3429 3441 3513
mp 3390 3427 3514
mp 89 690 3515
intro 3516
gen 3517
mp 170 690 3518
intro 3519
dne 3520
intro 3521
gen 3522
mp 173 3425 3523
intro 3524
= 408 159
imp 3526 89
all 3527
imp 3528 89
spec 3527 1 690
+ 234 5
= 3531 176
= 1 135
refl 25
law 3534
subst 3533 25 5 690 3535
subst 361 5 25 3536 2691
= 3531 1
+ 51 42
s 25
s 135
= 1 3541
= 3541 1
+ 42 51
+ 5 112
+ 3545 51
= 3546 1
+ 1 3455
= 3494 3227
spec 34 1 690
spec 33 51 3550
spec 3549 17 3551
+ 1 3474
+ 5 3236
= 3554 8
= 113 2548
spec 15 17 690
spec 3556 51 3557
refl 3553
law 3559
subst 3555 3474 3455 3558 3560
+ 3545 1
= 3562 3500
spec 23 1 690
spec 22 17 3564
spec 3563 51 3565
subst 3547 3553 3548 3561 3566
subst 3547 3548 3539 3552 3567
s 42
= 1 3546
+ 42 0
s 3571
+ 3545 0
s 3573
= 3574 176
add0 42
law 3576
refl 3572
law 3578
subst 3575 3571 42 3577 3579
addS 42 0
law 3581
subst 3547 3572 3569 3580 3582
refl 3544
law 3584
subst 3570 3544 3569 3583 3585
= 3541 176
spec 3556 1 3557
refl 3540
law 3589
subst 3587 25 42 3588 3590
subst 3543 3569 3544 3586 3591
subst 3543 3544 3539 3568 3592
subst 3542 3540 3539 3593 3590
+ 3219 5
= 3595 1
+ 51 135
= 3597 329
refl 3467
law 3599
subst 3598 25 42 3588 3600
= 3220 3167
spec 3229 17 3230
spec 3602 1 3603
subst 3596 3467 3539 3601 3604
= 3531 13
= 234 1
= 1 3236
= 3236 1
= 3242 176
refl 3477
law 3611
subst 3610 3278 17 3280 3612
addS 17 0
law 3614
subst 3609 3477 159 3613 3615
refl 3474
law 3617
subst 3608 3474 159 3616 3618
subst 3607 3474 3455 3558 3619
refl 160
law 3621
subst 3606 159 3455 3620 3622
subst 3538 3466 3539 3605 3623
subst 3538 3539 3540 3594 3624
subst 3532 25 5 3537 3625
mp 161 3530 3626
intro 3627
mp 3529 690 3628
intro 3629
gen 3630
mp 107 690 3631
intro 3632
dne 3633
intro 3634
gen 3635
gen 3636
mp 167 3525 3637
intro 3638
* 213 112
+ 3640 1
= 3641 146
imp 3642 89
all 3643
imp 3644 89
* 463 127
+ 3646 1
= 3647 3640
imp 3648 89
all 3649
imp 3650 89
* 5 112
* 127 1
+ 3652 3653
+ 3640 3654
= 3655 146
spec 3649 3654 690
* 17 127
+ 3658 64
+ 3646 3659
* 1 112
= 3660 3661
+ 213 5
+ 463 17
= 1 3664
refl 3663
law 3666
subst 3665 3663 127 690 3667
subst 845 127 3663 3668 2524
* 3664 5
+ 3658 3670
+ 3646 3671
* 3664 1
= 3672 3673
= 1 3168
refl 113
law 3676
subst 3675 113 17 690 3677
subst 543 17 113 3678 1014
= 3672 1
* 1 213
* 112 213
+ 3652 3682
+ 3681 3683
+ 64 3684
* 3663 113
* 3664 3168
= 1 3687
= 3687 1
+ 5 213
* 3690 2548
+ 17 463
+ 5 127
* 3692 3693
= 3694 1
+ 64 3652
+ 3681 3682
+ 3696 3697
* 5 17
+ 3699 3658
* 5 463
* 127 463
+ 3701 3702
+ 3700 3703
= 3704 1
+ 3652 3697
+ 64 3706
+ 3658 3703
+ 3699 3708
+ 3699 1
= 3709 3710
+ 3701 1
+ 3658 3712
+ 3658 1
+ 3701 3714
= 3713 3715
+ 3682 8
+ 3682 1
+ 5 3718
= 3717 3719
all 3720
spec 34 3652 690
spec 3721 3681 3722
spec 3716 3682 3723
refl 3707
law 3725
subst 3711 3706 3684 3724 3726
+ 3700 1
+ 3699 3714
= 3728 3729
* 17 112
+ 3731 5
+ 3732 1
+ 3731 8
= 3733 3734
all 3735
spec 23 64 690
spec 3736 3652 3737
spec 3730 3697 3738
subst 3705 3707 3685 3727 3739
* 5 2548
* 213 2548
+ 3741 3742
* 17 3693
* 463 3693
+ 3744 3745
= 3746 1
+ 3696 3742
+ 3700 3745
= 3749 3728
= 3745 1
* 213 1
+ 3752 3640
* 463 5
+ 3754 3646
= 3755 1
+ 3681 3640
+ 3701 3646
= 3758 3712
* 463 1
* 1 463
= 3760 3761
spec 66 213 690
spec 3762 112 3763
refl 3757
law 3765
subst 3759 3640 3682 3764 3766
+ 1 3646
= 3755 3768
spec 3762 1 3763
refl 3753
law 3771
subst 3769 3752 3681 3770 3772
subst 3756 3757 3697 3767 3773
* 463 8
+ 3754 3760
= 3775 3776
* 500 8
* 500 5
* 500 1
+ 3779 3780
= 3778 3781
all 3782
spec 74 213 690
spec 3783 1 3784
spec 3777 112 3785
subst 3751 3753 3697 3774 3786
refl 3748
law 3788
subst 3750 3742 3697 3787 3789
+ 1 3745
= 3746 3791
= 3744 1
+ 59 3652
+ 69 3658
+ 1 3658
= 3795 3796
* 1 17
= 70 3798
spec 66 5 690
spec 3799 1 3800
refl 3794
law 3802
subst 3797 59 64 3801 3803
* 112 8
* 112 1
+ 148 3806
= 3805 3807
all 3808
spec 74 5 690
spec 3809 1 3810
spec 72 112 3811
subst 3793 3794 3696 3804 3812
refl 3743
law 3814
subst 3792 3741 3696 3813 3815
subst 3747 3748 3698 3790 3816
* 3692 1
+ 70 3760
= 3818 3819
* 135 1
+ 3806 59
= 3821 3822
all 3823
spec 80 5 690
spec 3824 213 3825
spec 3820 2548 3826
subst 3695 3743 3698 3817 3827
subst 3695 3698 3685 3740 3828
* 3690 113
* 3692 3168
= 3831 3818
refl 3830
law 3833
subst 3832 113 2548 3173 3834
* 1 3168
= 3687 3836
+ 463 1
+ 1 463
= 3838 3839
spec 15 213 690
spec 3840 5 3841
refl 3686
law 3843
subst 3837 3663 3690 3842 3844
subst 3689 3830 3691 3835 3845
subst 3689 3691 3685 3829 3846
subst 3688 3686 3685 3847 3844
+ 3681 3652
+ 64 3849
+ 3682 3850
+ 3701 3658
+ 3699 3852
+ 3702 3853
= 3854 1
+ 3682 3849
+ 64 3856
+ 3702 3852
+ 3699 3858
= 3859 3710
= 3858 1
+ 3682 3652
+ 3681 3862
+ 3702 3658
+ 3701 3864
= 3865 3712
+ 3702 1
+ 1 3702
= 3867 3868
spec 15 3682 690
spec 3869 3652 3870
refl 3863
law 3872
subst 3866 3862 3683 3871 3873
+ 3702 3712
+ 3701 3867
= 3875 3876
* 213 500
+ 3878 8
+ 3878 1
+ 5 3880
= 3879 3881
all 3882
spec 34 3682 690
spec 3883 3681 3884
spec 3877 3652 3885
subst 3861 3863 3684 3874 3886
refl 3857
law 3888
subst 3860 3856 3684 3887 3889
+ 3702 3710
+ 3699 3867
= 3891 3892
spec 3883 64 3884
spec 3893 3849 3894
subst 3855 3857 3685 3890 3895
* 3663 1
+ 3652 3897
+ 3682 3898
+ 3702 3671
= 3900 3867
= 3671 1
+ 64 3681
+ 3652 3903
+ 3699 3701
+ 3658 3905
= 3906 1
+ 3652 3681
+ 64 3908
+ 3658 3701
+ 3699 3910
= 3911 3710
= 3714 3796
spec 15 3652 690
spec 3913 3681 3914
refl 3909
law 3916
subst 3912 3908 3849 3915 3917
+ 3658 3710
= 3919 3729
spec 3721 64 3722
spec 3920 3681 3921
subst 3907 3909 3850 3918 3922
= 3671 3714
= 3670 1
* 3690 1
* 3692 5
= 3927 1
+ 59 3752
+ 69 3754
= 3930 1
+ 64 3752
+ 3699 3754
= 3933 3710
refl 3932
law 3935
subst 3934 3752 3681 3770 3936
+ 1 3754
= 3930 3938
refl 3929
law 3940
subst 3939 59 64 3801 3941
subst 3931 3932 3903 3937 3942
spec 3820 1 3826
subst 3928 3929 3903 3943 3944
= 3670 64
refl 3897
law 3947
subst 3946 3663 3690 3842 3948
subst 3925 3926 3903 3945 3949
refl 3898
law 3951
subst 3924 3897 3903 3950 3952
subst 3902 3904 3850 3923 3953
refl 3899
law 3955
subst 3901 3898 3850 3954 3956
+ 1 3671
= 3672 3958
+ 3640 3898
refl 3960
law 3961
subst 3959 3640 3682 3764 3962
subst 3680 3899 3851 3957 3963
subst 3680 3851 3685 3896 3964
subst 3680 3685 3686 3848 3965
subst 3674 113 17 3679 3966
subst 3662 3663 127 3669 3967
mp 3656 3657 3968
intro 3969
mp 3651 690 3970
intro 3971
gen 3972
mp 116 690 3973
intro 3974
dne 3975
mp 3645 690 3976
intro 3977
gen 3978
mp 131 690 3979
intro 3980
dne 3981
intro 3982
intro 3983
gen 3984
gen 3985
gen 3986
gen 3987
mp 158 3639 3988
intro 3989
+ 213 112
+ 3991 1
= 3992 133
imp 3993 89
all 3994
imp 3995 89
+ 463 127
+ 3997 1
= 3998 3991
imp 3999 89
all 4000
imp 4001 89
+ 3991 8
= 4003 133
spec 4000 8 690
+ 3997 18
= 4006 2548
+ 3664 1
= 4006 4008
= 4006 1
+ 112 213
+ 5 4011
+ 1 4012
+ 3663 113
+ 3664 3168
= 1 4015
= 4015 1
+ 3690 2548
+ 3692 3693
= 4019 1
+ 1 4011
+ 5 4021
spec 3502 1 3503
spec 32 4011 4023
+ 213 2548
+ 5 4025
+ 463 3693
+ 17 4027
= 4028 25
= 4027 1
+ 1 3991
+ 5 3997
= 4032 8
spec 3840 112 3841
refl 4031
law 4035
subst 4033 3991 4011 4034 4036
+ 463 8
+ 5 3838
= 4038 4039
+ 500 8
+ 5 1529
= 4041 4042
all 4043
spec 34 213 690
spec 4044 1 4045
spec 4040 112 4046
subst 4030 4031 4021 4037 4047
refl 4026
law 4049
subst 4029 4025 4021 4048 4050
+ 3692 1
+ 17 3838
= 4052 4053
+ 135 1
= 4055 3499
all 4056
spec 23 5 690
spec 4057 213 4058
spec 4054 2548 4059
subst 4020 4026 4022 4051 4060
subst 4020 4022 4013 4024 4061
+ 3690 113
+ 3692 3168
= 4064 4052
refl 4063
law 4066
subst 4065 113 2548 3173 4067
+ 1 3168
= 4015 4069
refl 4014
law 4071
subst 4070 3663 3690 3842 4072
subst 4017 4063 4018 4068 4073
subst 4017 4018 4013 4062 4074
subst 4016 4014 4013 4075 4072
+ 4011 13
+ 127 463
+ 5 17
+ 4078 4079
= 4080 1
+ 1 3690
+ 112 4082
+ 5 3692
+ 127 4084
= 4085 1
+ 112 3690
+ 1 4087
+ 127 3692
+ 5 4089
= 4090 8
+ 127 25
+ 17 128
= 4092 4093
spec 3184 5 3185
spec 4094 213 4095
refl 4088
law 4097
subst 4091 4087 4012 4096 4098
+ 127 8
+ 5 128
= 4100 4101
spec 3184 1 3185
spec 4102 3690 4103
subst 4086 4088 4013 4099 4104
+ 213 13
+ 112 4106
+ 463 4079
+ 127 4108
= 4109 128
= 4108 1
+ 1 3663
+ 5 3664
= 4113 8
refl 4112
law 4115
subst 4114 3663 3690 3842 4116
spec 4040 5 4046
subst 4111 4112 4082 4117 4118
refl 4107
law 4120
subst 4110 4106 4082 4119 4121
+ 4078 1
+ 127 3838
= 4123 4124
+ 3663 1
= 4126 3180
all 4127
spec 23 112 690
spec 4128 213 4129
spec 4125 13 4130
subst 4081 4107 4083 4122 4131
subst 4081 4083 4013 4105 4132
+ 4011 8
+ 4078 18
= 4135 4123
refl 4134
law 4137
subst 4136 8 13 3462 4138
+ 1 18
= 4006 4140
refl 4003
law 4142
subst 4141 3991 4011 4034 4143
subst 4010 4134 4077 4139 4144
subst 4010 4077 4013 4133 4145
subst 4010 4013 4014 4076 4146
subst 4009 113 17 3679 4147
subst 4007 3663 127 3669 4148
mp 4004 4005 4149
intro 4150
mp 4002 690 4151
intro 4152
gen 4153
mp 116 690 4154
intro 4155
dne 4156
mp 3996 690 4157
intro 4158
gen 4159
mp 131 690 4160
intro 4161
dne 4162
intro 4163
intro 4164
gen 4165
gen 4166
gen 4167
gen 4168
mp 145 3990 4169
intro 4170
= 128 17
imp 4172 89
all 4173
imp 4174 89
= 3181 112
imp 4176 89
all 4177
imp 4178 89
= 4100 17
spec 4177 8 690
+ 213 18
= 4182 1
= 4182 13
+ 213 17
= 1 4185
refl 3168
law 4187
subst 4186 3168 112 690 4188
refl 112
law 4190
subst 747 112 3168 4189 4191
+ 1 3693
+ 3168 1
+ 4185 5
= 1 4195
= 4195 1
+ 3693 1
+ 17 213
+ 4199 5
= 4200 1
+ 5 2547
spec 32 127 4023
+ 17 3663
= 4204 25
= 3181 2552
spec 15 127 690
spec 4206 1 4207
refl 4101
law 4209
subst 4205 128 2547 4208 4210
+ 4199 1
+ 17 3181
= 4212 4213
spec 4057 127 4058
spec 4214 1 4215
subst 4201 4101 4202 4211 4216
subst 4201 4202 4193 4203 4217
= 4195 13
spec 4206 5 4207
refl 4194
law 4221
subst 4219 3168 3693 4220 4222
subst 4197 4198 4193 4218 4223
subst 4196 4194 4193 4224 4222
+ 127 13
+ 213 4079
= 4227 1
+ 5 4185
= 4229 8
refl 4069
law 4231
subst 4230 3168 3693 4220 4232
all 4040
spec 34 127 690
spec 4234 1 4235
spec 3183 5 4236
subst 4228 4069 4193 4233 4237
= 4182 3181
refl 4100
law 4240
subst 4239 8 13 3462 4241
subst 4183 4226 4193 4238 4242
subst 4183 4193 4194 4225 4243
subst 4184 3168 112 4192 4244
subst 4183 113 17 3679 4245
mp 4180 4181 4246
intro 4247
mp 4179 690 4248
intro 4249
gen 4250
mp 116 690 4251
intro 4252
dne 4253
mp 4175 690 4254
intro 4255
gen 4256
mp 116 690 4257
intro 4258
dne 4259
intro 4260
intro 4261
gen 4262
gen 4263
gen 4264
mp 126 4171 4265
intro 4266
= 3199 1
spec 106 0 690
= 3278 1
subst 4270 5 1 690 3448
mp 4268 4269 4271
intro 4272
intro 4273
gen 4274
gen 4275
mp 111 4267 4276
intro 4277
= 3191 176
spec 100 51 690
= 1 6
subst 4281 176 329 3213 3417
subst 3196 329 176 4282 3193
mp 4279 4280 4283
intro 4284
gen 4285
mp 103 4278 4286
intro 4287
spec 95 1 690
spec 3 1 690
mp 3 4289 4290
intro 4291
gen 4292
mp 98 4288 4293
intro 4294
= 3197 1
spec 90 0 690
mp 4296 4297 3203
intro 4298
gen 4299
mp 93 4295 4300
intro 4301
* 69 176
* 5 176
* 17 4304
= 4303 4305
imp 84 4306
all 4307
* 59 0
* 1 0
* 5 4310
= 4309 4311
ind 84
* 69 0
= 4314 1
= 0 1
* 5 0
* 17 0
= 4318 70
= 1 4317
mul0 1
law 4321
refl 4310
law 4323
subst 4320 4310 0 4322 4324
refl 4317
law 4326
subst 4319 0 4310 4325 4327
= 1 4318
mul0 5
law 4330
subst 4329 4317 0 4331 4327
subst 4316 4317 4311 4328 4332
mul0 59
law 4334
subst 4315 0 4311 4333 4335
mp 4312 4313 4336
* 112 17
* 4338 6
= 4339 1
+ 82 69
* 4338 5
+ 4342 4338
= 4343 1
+ 83 69
* 112 69
+ 4346 4338
= 4347 1
+ 59 5
* 17 4349
+ 69 17
* 112 4351
= 4352 3806
* 17 6
= 1 4354
mulS 5 1
law 4356
refl 4304
law 4358
subst 4355 4304 4349 4357 4359
refl 4350
law 4361
subst 4353 4349 4304 4360 4362
= 1 4352
+ 69 1
* 112 4365
+ 4346 3806
= 4366 4367
* 127 8
* 127 5
+ 4370 3653
= 4369 4371
all 4372
spec 74 17 690
spec 4373 59 4374
spec 4368 5 4375
subst 4364 4350 4345 4376 4362
subst 4348 4350 4305 4363 4377
+ 1 4338
= 4343 4379
refl 4341
law 4381
subst 4380 82 83 690 4382
subst 4344 4345 4305 4378 4383
mulS 69 1
law 4385
subst 4340 4341 4305 4384 4386
intro 4387
gen 4388
mp 4308 4337 4389
gen 4390
gen 4391
mp 87 4302 4392
intro 4393
+ 112 17
* 4395 5
= 4396 1
* 1 18
* 5 4395
= 4399 1
+ 3798 64
+ 3652 3699
= 4402 1
+ 70 64
+ 148 3699
+ 148 1
= 4405 4406
spec 66 1 690
spec 65 5 4408
refl 4404
law 4410
subst 4407 64 59 4409 4411
+ 1 3699
= 4402 4413
spec 65 17 4408
refl 4401
law 4416
subst 4414 3798 70 4415 4417
subst 4403 4404 77 4412 4418
* 5 113
+ 3652 59
= 4420 4421
spec 74 1 690
spec 73 17 4423
spec 4422 5 4424
subst 4400 4401 77 4419 4425
* 4395 1
* 1 4395
= 4427 4428
spec 66 18 690
spec 4429 1 4430
subst 4397 4398 77 4426 4431
gen 4432
gen 4433
gen 4434
mp 81 4394 4435
intro 4436
* 17 3428
* 17 176
+ 69 4439
= 4438 4440
imp 72 4441
all 4442
* 5 3197
+ 59 4317
= 4444 4445
ind 72
* 17 3199
= 4448 1
= 69 1
+ 59 0
+ 69 0
= 4452 4365
refl 4451
law 4454
subst 4453 0 4317 4332 4455
= 1 4452
add0 59
law 4458
subst 4457 4451 59 4459 4455
subst 4450 4451 4445 4456 4460
= 4448 70
refl 4444
law 4463
subst 4462 3197 1 3203 4464
subst 4449 59 4445 4461 4465
mp 4446 4447 4466
* 112 3442
= 4468 1
* 17 9
s 18
* 112 4471
= 4472 1
+ 68 17
* 112 18
+ 4475 112
= 4476 1
+ 71 17
+ 4338 148
+ 4479 112
= 4480 1
+ 70 17
+ 69 4482
+ 148 112
+ 4338 4484
+ 4338 1
= 4485 4486
* 112 6
= 1 4488
mulS 17 1
law 4490
refl 4439
law 4492
subst 4489 4439 4482 4491 4493
refl 4483
law 4495
subst 4487 4482 4439 4494 4496
+ 4479 1
+ 4338 4406
= 4498 4499
* 127 112
+ 4501 5
+ 4502 1
+ 4501 8
= 4503 4504
all 4505
spec 23 69 690
spec 4506 70 4507
spec 4500 17 4508
subst 4481 4483 4440 4497 4509
= 4476 2548
refl 4474
law 4512
subst 4511 68 71 690 4513
subst 4477 4478 4440 4510 4514
mulS 17 8
law 4516
subst 4473 4474 4440 4515 4517
= 4468 3806
addS 5 1
law 4520
refl 4438
law 4522
subst 4519 3428 9 4521 4523
subst 4469 4470 4440 4518 4524
intro 4525
gen 4526
mp 4443 4467 4527
gen 4528
gen 4529
mp 75 4437 4530
intro 4531
= 4304 1873
imp 65 4533
all 4534
= 4310 48
ind 65
= 4317 1
* 0 5
= 1 4539
spec 49 1 690
refl 48
law 4542
subst 4540 48 0 4541 4543
subst 4538 0 48 4544 4322
mp 4536 4537 4545
= 4354 1
= 4351 1
+ 64 5
* 6 17
= 1 4550
spec 62 1 690
spec 61 5 4552
refl 1873
law 4554
subst 4551 1873 4549 4553 4555
= 4351 42
refl 4349
law 4558
subst 4557 59 64 690 4559
subst 4548 4549 1873 4556 4560
subst 4547 4349 1873 4561 4357
intro 4562
gen 4563
mp 4535 4546 4564
gen 4565
mp 67 4532 4566
intro 4567
* 6 176
+ 4304 176
= 4569 4570
imp 61 4571
all 4572
+ 4310 0
= 2033 4574
ind 61
= 2037 1
+ 4317 0
= 1 4578
add0 4310
law 4580
refl 4574
law 4582
subst 4579 4574 4310 4581 4583
subst 4316 4310 4574 4584 4325
subst 4577 0 4574 4585 2041
mp 4575 4576 4586
* 159 6
= 4588 1
* 159 5
+ 4590 159
= 4591 1
+ 60 6
+ 69 5
+ 4594 159
= 4595 1
+ 60 5
s 4597
+ 4594 17
s 4599
= 4600 1
+ 4349 1
s 4602
+ 4351 5
s 4604
= 4605 1
+ 4349 176
+ 4351 6
= 4608 3430
refl 4607
law 4610
subst 4609 4349 4304 4360 4611
= 1 4608
addS 4349 1
law 4614
subst 4613 4607 4603 4615 4611
subst 4606 4607 4570 4612 4616
= 4600 176
+ 4594 1
+ 4365 5
= 4619 4620
+ 4338 5
+ 4622 1
+ 4486 5
= 4623 4624
all 4625
spec 29 59 690
spec 4626 1 4627
spec 4621 5 4628
refl 4598
law 4630
subst 4618 4597 4602 4629 4631
subst 4601 4603 4570 4617 4632
addS 60 5
law 4634
subst 4596 4598 4570 4633 4635
= 4591 3434
subst 4637 58 60 690 2181
subst 4592 4593 4570 4636 4638
mulS 6 1
law 4640
subst 4589 2179 4570 4639 4641
intro 4642
gen 4643
mp 4573 4587 4644
gen 4645
mp 63 4568 4646
intro 4647
* 51 176
= 4649 176
imp 56 4650
all 4651
* 51 0
= 4653 0
ind 56
mul0 51
law 4656
mp 4654 4655 4657
* 51 6
= 4659 1
+ 55 51
+ 330 51
= 4662 1
+ 55 0
s 4664
+ 330 0
s 4666
= 4667 1
s 55
= 331 176
refl 4669
law 4671
subst 4670 55 1 690 4672
= 4667 176
add0 55
law 4675
refl 4665
law 4677
subst 4674 4664 55 4676 4678
subst 4668 4669 176 4673 4679
addS 55 0
law 4681
subst 4663 4665 176 4680 4682
mulS 51 1
law 4684
subst 4660 4661 176 4683 4685
intro 4686
gen 4687
mp 4652 4658 4688
mp 57 4648 4689
intro 4690
* 5 51
= 4692 1
+ 4310 1
+ 4317 5
= 4695 1
= 4695 13
refl 4694
law 4698
subst 4697 4310 0 4322 4699
subst 4696 2 1 4290 4700
mulS 1 0
law 4702
subst 4693 4694 1 4701 4703
gen 4704
mp 54 4691 4705
intro 4706
* 0 176
= 4708 0
imp 49 4709
all 4710
* 0 0
= 4712 0
ind 49
mul0 0
law 4715
mp 4713 4714 4716
* 0 6
= 4718 1
+ 48 0
+ 4539 0
= 4721 1
add0 48
law 4723
subst 4722 48 0 690 4724
mulS 0 1
law 4726
subst 4719 4720 0 4725 4727
intro 4728
gen 4729
mp 4711 4717 4730
mp 50 4707 4731
intro 4732
= 113 25
imp 4734 1004
= 128 8
= 127 5
imp 4736 4737
all 4738
spec 40 17 690
spec 4739 5 4740
spec 4735 1 4741
= 135 1
= 3545 1
spec 14 5 3192
subst 4744 13 8 4745 690
subst 4743 42 8 4746 3588
mp 36 4742 4747
intro 4748
gen 4749
gen 4750
gen 4751
mp 47 4733 4752
intro 4753
+ 17 176
= 4755 3428
imp 4756 37
imp 38 4757
all 4758
= 3199 3197
imp 4760 104
ind 38
subst 4270 3197 1 3203 690
subst 688 3199 1 4763 3451
intro 4764
mp 4761 4762 4765
= 3540 9
inj 25 8
law 4768
+ 112 6
= 4770 1
subst 4771 3428 9 4521 690
= 1 4770
addS 17 1
law 4774
refl 4755
law 4776
subst 4773 4755 3540 4775 4777
subst 3543 4755 9 4772 4778
mp 4767 4769 4779
mp 36 690 4780
intro 4781
intro 4782
gen 4783
mp 4759 4766 4784
gen 4785
gen 4786
mp 41 4754 4787
intro 4788
+ 112 18
= 4790 1
+ 4395 5
= 4792 1
+ 4079 1
+ 17 112
+ 4795 1
+ 17 113
= 4796 4797
spec 4057 17 4058
spec 4798 1 4799
= 4792 13
spec 3556 5 3557
refl 19
law 4803
subst 4801 18 4079 4802 4804
subst 4793 4794 31 4800 4805
= 1 4792
+ 4395 1
+ 112 25
= 4808 4809
= 4194 4100
all 4811
spec 23 17 690
spec 4812 5 4813
spec 4810 1 4814
subst 4807 19 20 4815 4804
subst 4791 19 31 4806 4816
gen 4817
gen 4818
gen 4819
mp 35 4789 4820
intro 4821
+ 17 13
+ 135 17
= 1 4824
spec 4812 1 4813
spec 4056 5 4826
refl 26
law 4828
subst 4825 26 4823 4827 4829
= 4790 113
refl 20
law 4832
subst 4831 8 13 3462 4833
subst 4791 4823 26 4830 4834
subst 4793 20 26 4835 4815
gen 4836
gen 4837
gen 4838
mp 30 4822 4839
intro 4840
+ 18 176
+ 17 3428
= 4842 4843
imp 21 4844
all 4845
+ 8 0
+ 5 3197
= 4847 4848
ind 21
+ 18 0
= 4851 1
= 18 25
= 1 3199
refl 3197
law 4855
subst 4854 3197 1 3203 4856
refl 8
law 4858
subst 4853 1 3197 4857 4859
add0 8
law 4861
subst 4852 8 4848 4860 4862
mp 4849 4850 4863
+ 4395 6
= 4865 1
s 19
s 4792
= 4868 1
s 20
s 4790
= 4871 1
+ 17 9
+ 112 4471
= 4874 113
= 1 3442
subst 4876 3428 9 4521 3509
refl 4873
law 4878
subst 4875 9 3428 4877 4879
= 1 4874
addS 17 8
law 4882
subst 4881 4873 4870 4883 4879
subst 4872 4873 4843 4880 4884
= 4868 176
refl 4867
law 4887
subst 4886 19 20 690 4888
subst 4869 4870 4843 4885 4889
addS 18 1
law 4891
subst 4866 4867 4843 4890 4892
intro 4893
gen 4894
mp 4846 4864 4895
gen 4896
gen 4897
mp 24 4841 4898
intro 4899
+ 176 5
= 3428 4901
imp 14 4902
all 4903
= 3197 2
ind 14
+ 0 5
= 1 4907
refl 2
law 4909
subst 4908 2 1 4290 4910
subst 4268 1 2 4911 3203
mp 4905 4906 4912
= 4471 1
s 13
+ 6 17
= 1 4916
spec 11 1 690
spec 10 5 4918
refl 4901
law 4920
subst 4917 4901 4915 4919 4921
= 4471 176
refl 9
law 4924
subst 4923 8 13 690 4925
subst 4914 4915 4901 4922 4926
subst 3443 9 4901 4927 4521
intro 4928
gen 4929
mp 4904 4913 4930
gen 4931
mp 16 4900 4932
intro 4933
+ 6 176
s 3428
= 4935 4936
imp 10 4937
all 4938
+ 176 0
= 4940 3198
ind 10
+ 6 0
= 4943 1
subst 3392 1 3197 4857 3417
add0 176
law 4946
subst 4944 176 3198 4945 4947
mp 4941 4942 4948
+ 159 6
= 4950 1
s 7
s 3444
= 4953 1
s 9
s 4471
= 4956 176
refl 4955
law 4958
subst 4957 9 3428 4877 4959
= 4953 176
refl 4952
law 4962
subst 4961 7 9 690 4963
subst 4954 4955 4936 4960 4964
addS 6 1
law 4966
subst 4951 4952 4936 4965 4967
intro 4968
gen 4969
mp 4939 4949 4970
gen 4971
mp 12 4934 4972
intro 4973
+ 0 176
= 4975 176
imp 3 4976
all 4977
+ 0 0
= 4979 0
ind 3
add0 0
law 4982
mp 4980 4981 4983
+ 0 6
= 4985 1
s 2
s 4907
= 4988 176
refl 4987
law 4990
subst 4989 2 1 690 4991
addS 0 1
law 4993
subst 4986 4987 176 4992 4994
intro 4995
gen 4996
mp 4978 4984 4997
mp 4 4974 4998"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 4
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 4 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6))) → False)) → False) → False)) → False)) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6))) → False)) → False) → False)) → False)) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = n2)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6)))))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → False) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6)))))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → False) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)))))))) → (n1 = n2)))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Peanlib.Checked.scope_prime_count_unique

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace Peanlib.Checked.scope_prime_count_unique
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

end Peanlib.Checked.scope_prime_count_unique

namespace Peanlib.Compare
abbrev PrimeCountBoundStep := ∀ n x f : Nat, nPrimeCount n x → nTrace (fun i z=>i.succ*z) n f →
    nEx fun m => nPair (nle m.succ (f+3)) (nPrimeCount m x.succ)
abbrev PrimeCountSurjLaws := nPair (nPrimeCount 0 0) (nPair (nPrimeCount 1 0) PrimeCountBoundStep)
abbrev FactorialTotal := ∀ n, nEx (nTrace (fun i z=>i.succ*z) n)

theorem primeCountBaseBelow (cert : PrimeCountSurjLaws) : nPrimeCount 0 0 :=
  fun no => cert (fun z _ => z no)

theorem primeCountBaseLE (cert : PrimeCountSurjLaws) : nPrimeCount 1 0 :=
  fun no => cert (fun _ tail => tail (fun z _ => z no))

theorem primeCountStepBound (cert : PrimeCountSurjLaws) : PrimeCountBoundStep :=
  fun n x f h g no => cert (fun _ tail => tail (fun _ step => step n x f h g no))

theorem countBelowConstructiveSurj (total : PrimeCountTotal) (facTotal : FactorialTotal)
    (cert : PrimeCountSurjLaws) : ∀ r : Nat, ∃ n : Nat, countBelow n=r := by
  intro r
  induction r with
  | zero => exact ⟨0,((nPrimeBelowIff total 0 0).mp (primeCountBaseBelow cert)).symm⟩
  | succ r ih =>
    obtain ⟨n,e⟩ := ih
    let f := facNat n
    have h : nPrimeCount n r := (nPrimeBelowIff total n r).mpr e.symm
    have g : nTrace (fun i z=>i.succ*z) n f := (nFactorialIff facTotal n f).mpr rfl
    have search := primeCountStepBound cert n r f h g
    letI : Stable (∃ m : Nat, m<f+3 ∧ r.succ=countBelow m) :=
      @boundedStable (fun m => r.succ=countBelow m) (fun m => ⟨Decidable.em (r.succ=countBelow m)⟩) (f+3)
    have found : ∃ m : Nat, m<f+3 ∧ r.succ=countBelow m :=
      (nExistsIff (fun m => nAndIff (nltIff m (f+3)) (nPrimeBelowIff total m r.succ))).mp search
    obtain ⟨m,_,hm⟩ := found
    exact ⟨m,hm.symm⟩

theorem countLEConstructiveSurj (total : PrimeCountTotal) (facTotal : FactorialTotal)
    (cert : PrimeCountSurjLaws) : ∀ r : Nat, ∃ n : Nat, countLE n=r := by
  intro r
  obtain ⟨n,e⟩ := countBelowConstructiveSurj total facTotal cert r
  cases n with
  | zero =>
    have b : countBelow 0=0 := ((nPrimeBelowIff total 0 0).mp (primeCountBaseBelow cert)).symm
    have z : countLE 0=0 := ((nPrimeLEIff total 0 0).mp (primeCountBaseLE cert)).symm
    exact ⟨0,z.trans (b.symm.trans e)⟩
  | succ n => exact ⟨n,e⟩

end Peanlib.Compare


namespace Peanlib.Structural
open Peanlib.Compare
theorem original : ∀ r : Nat, ∃ n : Nat, countBelow n=r := countBelowConstructiveSurj Peanlib.Checked.scope_prime_count_total.exportedNegative Peanlib.Checked.factorial_total.exportedNegative Replay.exportedNegative
end Peanlib.Structural
#print axioms Peanlib.Structural.original
