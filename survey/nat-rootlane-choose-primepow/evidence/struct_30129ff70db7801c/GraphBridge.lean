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

namespace Peanlib.Compare
-- Bounded existence with a nonstrict natural bound, reduced to the checked strict window.
instance boundedLEStable (P : Nat → Prop) [∀ k, Splits (P k)] (n : Nat) : Stable (∃ k, k≤n ∧ P k) :=
  ⟨fun h => (splitWindow P n.succ).elim (fun ⟨k,lt,p⟩ => ⟨k,Nat.le_of_lt_succ lt,p⟩)
    (fun no => False.elim (h (fun ⟨k,le,p⟩ => no ⟨k,Nat.lt_succ_of_le le,p⟩)))⟩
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

namespace Peanlib.Structural
open Peanlib.Compare
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
theorem equivalent : (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False))) → (((n2 = 0) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n3) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = n2) → False)) → False) → (n4 = 0)) → ((((∀ n8 : Nat, (((n2 + n8) = n3) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n2 + n8) = n3) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n3) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n3) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n3) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n2) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n2) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n4) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n0) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n0)))) → False)) → False) → ((∀ n8 : Nat, ((((((∀ n9 : Nat, (((n0 + n9) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n4 = 0) → (n5 = 0)) → (((((∀ n9 : Nat, (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n5) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n0)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n5) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n9 * n8) = n4) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n0) → False)) → False) → (((n4 = 0) → False) → (((∀ n9 : Nat, (((n0 * n9) = n8) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n0) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n0)))) → False)) → False) → False) → (n5 = 0)) → False)) → False) → ((((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n0) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n0)))) → False)) → False) → ((∀ n8 : Nat, ((((((∀ n9 : Nat, (((n0 + n9) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → (((((n2 = 0) → (n6 = 0)) → (((((∀ n9 : Nat, (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n0)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n9 * n8) = n2) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n9 : Nat, (((n0 * n9) = n8) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n0) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n0)))) → False)) → False) → False) → (n6 = 0)) → False)) → False) → ((((((∀ n8 : Nat, (((n6 + n8) = n1) → False)) → False) → ((n6 + n7) = n1)) → ((((∀ n8 : Nat, (((n1 + n8) = n6) → False)) → False) → (n7 = 0)) → False)) → False) → (n5 = n7))))))))))))))))) ↔ (∀ a0 : Nat, (∀ a1 : Nat, (∀ a2 : Nat, ((primeNat a0) → ((a2 ≤ (Nat.pow a0 a1)) → ((¬ (a2 = 0)) → ((Peanlib.ValuationView.scalarFactor (chooseNat (Nat.pow a0 a1) a2) a0) = (a1 - (Peanlib.ValuationView.scalarFactor a2 a0))))))))) :=
  (forall_congr' (fun a0 : Nat => (forall_congr' (fun a1 : Nat => (forall_congr' (fun a2 : Nat => (imp_congr (nPrimeIff a0) (imp_congr (by
    constructor
    · intro source
      exact (nleIff a2 (Nat.pow a0 a1)).mp (source (Nat.pow a0 a1) ((nPowerIff Peanlib.Checked.power_total.exportedNegative a0 a1 (Nat.pow a0 a1)).mpr rfl))
    · intro source g0 hg0
      have eg0 := (nPowerIff Peanlib.Checked.power_total.exportedNegative a0 a1 g0).mp hg0
      subst g0
      exact (nleIff a2 (Nat.pow a0 a1)).mpr source) (imp_congr (imp_congr Iff.rfl Iff.rfl) (by
    constructor
    · intro source
      exact Iff.rfl.mp (source (Nat.pow a0 a1) (chooseNat (Nat.pow a0 a1) a2) (Peanlib.ValuationView.scalarFactor (chooseNat (Nat.pow a0 a1) a2) a0) (Peanlib.ValuationView.scalarFactor a2 a0) (a1 - (Peanlib.ValuationView.scalarFactor a2 a0)) ((nPowerIff Peanlib.Checked.power_total.exportedNegative a0 a1 (Nat.pow a0 a1)).mpr rfl) ((nChooseIff Peanlib.Checked.factorial_total.exportedNegative (Nat.pow a0 a1) a2 (chooseNat (Nat.pow a0 a1) a2)).mpr rfl) ((Peanlib.ValuationView.nScalarFactorIff Peanlib.Checked.power_total.exportedNegative (chooseNat (Nat.pow a0 a1) a2) a0 (Peanlib.ValuationView.scalarFactor (chooseNat (Nat.pow a0 a1) a2) a0)).mpr rfl) ((Peanlib.ValuationView.nScalarFactorIff Peanlib.Checked.power_total.exportedNegative a2 a0 (Peanlib.ValuationView.scalarFactor a2 a0)).mpr rfl) ((nsubIff a1 (Peanlib.ValuationView.scalarFactor a2 a0) (a1 - (Peanlib.ValuationView.scalarFactor a2 a0))).mpr rfl))
    · intro source g0 g1 g2 g3 g4 hg0 hg1 hg2 hg3 hg4
      have eg0 := (nPowerIff Peanlib.Checked.power_total.exportedNegative a0 a1 g0).mp hg0
      have eg1 := (nChooseIff Peanlib.Checked.factorial_total.exportedNegative g0 a2 g1).mp hg1
      have eg2 := (Peanlib.ValuationView.nScalarFactorIff Peanlib.Checked.power_total.exportedNegative g1 a0 g2).mp hg2
      have eg3 := (Peanlib.ValuationView.nScalarFactorIff Peanlib.Checked.power_total.exportedNegative a2 a0 g3).mp hg3
      have eg4 := (nsubIff a1 g3 g4).mp hg4
      subst g0
      subst g1
      subst g2
      subst g3
      subst g4
      exact Iff.rfl.mpr source))))))))))
theorem original : (∀ a0 : Nat, (∀ a1 : Nat, (∀ a2 : Nat, ((primeNat a0) → ((a2 ≤ (Nat.pow a0 a1)) → ((¬ (a2 = 0)) → ((Peanlib.ValuationView.scalarFactor (chooseNat (Nat.pow a0 a1) a2) a0) = (a1 - (Peanlib.ValuationView.scalarFactor a2 a0))))))))) := equivalent.mp Replay.exportedNegative
end Peanlib.Structural
#print axioms Peanlib.Structural.equivalent
#print axioms Peanlib.Structural.original
