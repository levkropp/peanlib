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


namespace Peanlib.Checked.totient_total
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
* 4 2
v n7
= 48 49
imp 50 8
all 51
imp 52 8
= 48 31
imp 54 8
all 55
imp 56 8
= 2 1
imp 57 58
imp 53 59
all 60
s 29
+ 62 2
s 22
* 64 31
s 65
= 63 66
imp 67 8
all 68
imp 69 8
* 2 66
+ 71 29
= 38 72
imp 73 8
all 74
imp 75 8
imp 76 8
imp 70 77
imp 78 8
imp 61 79
imp 61 8
= 30 66
imp 82 8
all 83
imp 84 8
+ 71 4
= 38 86
imp 87 8
all 88
imp 89 8
imp 90 8
imp 85 91
imp 92 8
imp 81 93
imp 94 8
imp 80 95
imp 96 8
imp 47 97
imp 28 98
all 99
all 100
s 31
+ 102 2
s 38
* 104 4
s 105
= 103 106
imp 107 8
all 108
imp 109 8
* 2 106
+ 111 31
= 12 112
imp 113 8
all 114
imp 115 8
imp 116 8
imp 110 117
imp 118 8
imp 119 8
imp 101 120
imp 121 8
imp 122 8
imp 21 123
imp 124 8
imp 125 8
all 126
imp 127 8
imp 128 8
all 129
imp 130 8
imp 131 8
all 132
imp 133 8
all 134"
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
v n6
= 59 251
imp 252 89
all 253
imp 254 89
= 59 112
imp 256 89
all 257
imp 258 89
= 1 51
imp 259 260
imp 255 261
all 262
s 6
+ 264 1
s 168
* 266 112
s 267
= 265 268
imp 269 89
all 270
imp 271 89
* 1 268
+ 273 6
= 127 274
imp 275 89
all 276
imp 277 89
imp 278 89
imp 272 279
imp 280 89
imp 263 281
imp 263 89
= 7 268
imp 284 89
all 285
imp 286 89
+ 273 5
= 127 288
imp 289 89
all 290
imp 291 89
imp 292 89
imp 287 293
imp 294 89
imp 283 295
imp 296 89
imp 282 297
imp 298 89
imp 250 299
imp 235 300
all 301
all 302
imp 231 89
imp 303 304
imp 305 89
imp 306 89
imp 231 307
imp 308 89
imp 309 89
all 310
imp 311 89
imp 312 89
all 313
imp 314 89
all 315
= 216 6
imp 317 89
all 318
imp 319 89
all 320
= 216 17
imp 322 89
all 323
imp 324 89
= 216 5
imp 326 89
all 327
imp 328 89
= 216 69
imp 330 89
all 331
imp 332 89
imp 329 333
imp 325 334
all 335
all 336
* 112 1
= 338 17
imp 339 89
all 340
imp 341 89
= 338 69
imp 343 89
all 344
imp 345 89
imp 342 346
all 347
all 348
all 349
imp 173 108
all 351
all 352
= 25 69
imp 354 89
all 355
imp 356 89
imp 329 357
all 358
all 359
= 8 112
imp 361 89
all 362
imp 363 89
= 59 17
imp 365 89
all 366
imp 367 89
imp 364 368
imp 329 369
all 370
imp 121 89
imp 371 372
imp 373 89
imp 374 89
imp 329 375
imp 376 89
imp 377 89
all 378
imp 379 89
all 380
all 381
s 112
= 7 383
imp 384 89
all 385
imp 386 89
* 383 1
+ 388 5
= 389 17
imp 390 89
all 391
imp 392 89
imp 393 89
imp 387 394
imp 395 89
imp 396 89
all 397
imp 398 89
all 399
all 400
* 237 1
+ 402 5
= 403 127
imp 404 89
all 405
imp 406 89
imp 407 89
imp 241 408
imp 409 89
imp 410 250
all 411
all 412
all 413
all 414
imp 250 89
all 416
imp 417 89
all 418
all 419
all 420
imp 329 197
all 422
* 5 5
* 5 424
s 425
= 58 426
imp 427 89
all 428
imp 429 89
imp 329 430
all 431
* 112 17
* 433 59
* 148 70
= 434 435
all 436
all 437
all 438
all 439
= 216 127
imp 441 89
all 442
imp 443 89
= 8 127
imp 445 89
all 446
imp 447 89
v n5
= 59 449
imp 450 89
all 451
imp 452 89
imp 448 453
imp 329 454
all 455
= 25 112
imp 457 89
all 458
imp 459 89
= 7 17
imp 461 89
all 462
imp 463 89
* 168 449
s 465
* 466 5
* 383 449
s 468
* 469 1
s 470
= 467 471
imp 472 89
all 473
imp 474 89
imp 475 89
all 476
imp 477 89
imp 464 478
imp 460 479
imp 456 480
imp 444 481
all 482
all 483
all 484
all 485
s 70
* 5 487
+ 488 1
* 17 489
s 490
s 69
* 492 487
= 491 493
all 494
all 495
all 496
imp 204 259
imp 329 498
all 499
= 7 112
imp 501 89
all 502
imp 503 89
* 6 127
s 505
* 506 1
* 383 127
s 508
* 509 17
s 510
= 507 511
imp 512 89
all 513
imp 514 89
imp 504 515
all 516
imp 517 89
all 518
imp 519 89
imp 500 520
imp 325 521
all 522
all 523
s 388
+ 433 5
* 525 526
+ 17 527
* 1 526
+ 529 17
* 530 383
+ 531 5
= 528 532
all 533
all 534
all 535
all 536
= 169 509
imp 538 89
all 539
imp 540 89
* 1 509
+ 542 17
= 449 543
imp 544 89
all 545
imp 546 89
imp 547 89
imp 541 548
imp 549 89
* 509 1
= 551 5
imp 552 89
all 553
imp 554 89
+ 449 5
= 556 543
imp 557 89
all 558
imp 559 89
imp 560 89
imp 541 561
imp 562 89
imp 555 563
imp 550 564
all 565
all 566
all 567
all 568
all 569
= 216 112
imp 571 89
all 572
imp 573 89
= 59 127
imp 575 89
all 576
imp 577 89
imp 364 578
imp 329 579
all 580
= 5 543
imp 582 89
all 583
imp 584 89
imp 585 89
imp 541 586
imp 587 89
= 169 449
imp 589 89
all 590
imp 591 89
* 168 251
s 593
= 7 594
imp 595 89
all 596
imp 597 89
v n7
* 1 594
+ 600 5
= 599 601
imp 602 89
all 603
imp 604 89
imp 605 89
imp 598 606
imp 607 89
= 112 601
imp 609 89
all 610
imp 611 89
imp 612 89
imp 598 613
imp 614 89
imp 608 615
imp 592 616
all 617
all 618
imp 619 89
imp 588 620
imp 621 89
imp 622 89
all 623
imp 624 89
imp 364 625
imp 581 626
imp 574 627
all 628
all 629
all 630
all 631
imp 250 448
all 633
all 634
all 635
all 636
imp 200 464
all 638
all 639
s 127
+ 641 1
s 449
= 642 643
imp 644 89
all 645
imp 646 89
* 641 5
+ 648 112
= 649 449
* 641 1
+ 651 17
= 652 449
imp 653 204
imp 650 654
imp 647 655
all 656
all 657
all 658
all 659
all 660
all 661
= 169 383
imp 663 89
all 664
imp 665 89
+ 388 17
= 667 127
imp 668 89
all 669
imp 670 89
imp 671 89
imp 666 672
imp 673 89
= 389 127
imp 675 89
all 676
imp 677 89
imp 678 89
imp 387 679
imp 680 89
imp 681 104
imp 674 682
all 683
all 684
all 685
all 686
imp 250 410
all 688
all 689
all 690
all 691
= 7 509
imp 693 89
all 694
imp 695 89
+ 542 5
= 449 697
imp 698 89
all 699
imp 700 89
imp 701 89
imp 696 702
imp 703 89
imp 704 104
imp 550 705
all 706
all 707
all 708
all 709
all 710
= 128 5
imp 712 89
all 713
imp 714 89
* 168 127
s 716
= 7 717
imp 718 89
all 719
imp 720 89
* 1 717
+ 722 5
= 112 723
imp 724 89
all 725
imp 726 89
imp 727 89
imp 721 728
imp 729 89
imp 608 730
imp 592 731
all 732
all 733
imp 734 89
all 735
imp 736 89
imp 715 737
imp 371 738
imp 329 739
all 740
all 741
all 742
all 743
+ 383 1
s 648
= 745 746
imp 747 89
all 748
imp 749 89
* 1 746
+ 751 112
= 17 752
imp 753 89
all 754
imp 755 89
imp 756 89
imp 750 757
imp 758 89
= 169 251
imp 760 89
all 761
imp 762 89
* 168 599
s 764
= 7 765
imp 766 89
all 767
imp 768 89
v n8
* 1 765
+ 771 5
= 770 772
imp 773 89
all 774
imp 775 89
imp 776 89
imp 769 777
imp 778 89
imp 779 250
imp 763 780
all 781
all 782
imp 783 89
imp 759 784
imp 785 89
imp 786 89
all 787
imp 788 89
imp 789 89
all 790
imp 791 89
all 792
all 793
all 794
all 795
* 168 770
s 797
= 7 798
imp 799 89
all 800
imp 801 89
v n9
* 1 798
+ 804 5
= 803 805
imp 806 89
all 807
imp 808 89
imp 809 89
imp 802 810
imp 811 89
imp 812 608
imp 592 813
all 814
all 815
= 169 112
imp 817 89
all 818
imp 819 89
= 449 723
imp 821 89
all 822
imp 823 89
imp 824 89
imp 721 825
imp 826 89
imp 827 608
imp 820 828
imp 816 829
all 830
all 831
all 832
all 833
all 834
all 835
all 836
= 59 770
imp 838 89
all 839
imp 840 89
imp 841 261
all 842
imp 843 281
imp 843 89
imp 845 295
imp 846 89
imp 844 847
imp 848 89
imp 250 849
imp 763 850
all 851
all 852
imp 759 89
imp 853 854
imp 855 89
imp 856 89
imp 231 857
imp 858 89
imp 859 89
all 860
imp 861 89
imp 862 89
all 863
imp 864 89
imp 578 261
all 866
imp 867 89
s 251
= 169 869
imp 870 89
all 871
imp 872 89
imp 873 850
all 874
all 875
s 641
* 877 5
s 878
= 745 879
imp 880 89
all 881
imp 882 89
* 1 879
+ 884 112
= 17 885
imp 886 89
all 887
imp 888 89
imp 889 89
imp 883 890
imp 891 89
imp 892 89
imp 876 893
imp 894 89
imp 895 89
imp 231 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 901 89
all 902
imp 903 89
imp 868 904
imp 865 905
all 906
all 907
all 908
s 383
+ 910 1
= 911 879
imp 912 89
all 913
imp 914 89
+ 884 383
= 17 916
imp 917 89
all 918
imp 919 89
imp 920 89
imp 915 921
imp 922 89
imp 923 89
imp 876 924
imp 925 89
imp 926 89
imp 231 927
imp 928 89
imp 929 89
all 930
imp 931 89
imp 932 89
all 933
imp 934 89
imp 867 935
imp 865 936
all 937
all 938
all 939
imp 865 89
all 941
imp 942 89
all 943
all 944
hyp
spec 944 1 946
spec 943 1 947
gen 948
intro 949
imp 904 89
all 951
imp 952 89
imp 943 953
all 954
= 59 599
imp 956 89
all 957
imp 958 89
imp 959 261
all 960
imp 961 281
imp 961 89
imp 963 295
imp 964 89
imp 962 965
imp 966 89
imp 250 967
imp 235 968
all 969
all 970
= 745 218
imp 972 89
all 973
imp 974 89
+ 223 112
= 17 976
imp 977 89
all 978
imp 979 89
imp 980 89
imp 975 981
imp 982 89
imp 983 89
imp 971 984
imp 985 89
imp 986 89
imp 231 987
imp 988 89
imp 989 89
all 990
imp 991 89
imp 992 89
all 993
imp 994 89
imp 995 89
all 996
imp 997 89
ind 943
spec 996 0 946
spec 315 1 946
mp 315 1000 1001
intro 1002
mp 998 999 1003
s 599
= 169 1005
imp 1006 89
all 1007
imp 1008 89
= 59 803
imp 1010 89
all 1011
imp 1012 89
imp 1013 261
all 1014
imp 1015 281
imp 1015 89
imp 1017 295
imp 1018 89
imp 1016 1019
imp 1020 89
imp 250 1021
imp 1009 1022
all 1023
all 1024
s 643
* 1026 5
s 1027
= 745 1028
imp 1029 89
all 1030
imp 1031 89
* 1 1028
+ 1033 112
= 17 1034
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
imp 1032 1039
imp 1040 89
imp 1041 89
imp 1025 1042
imp 1043 89
imp 1044 89
imp 231 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
imp 1050 89
all 1051
imp 1052 89
imp 1053 89
all 1054
imp 1055 89
spec 1054 1 946
= 169 599
imp 1058 89
all 1059
imp 1060 89
imp 1061 1022
all 1062
all 1063
* 643 5
s 1065
= 745 1066
imp 1067 89
all 1068
imp 1069 89
* 1 1066
+ 1071 112
= 17 1072
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
imp 1070 1077
imp 1078 89
imp 1079 89
imp 1064 1080
imp 1081 89
imp 1082 89
imp 231 1083
imp 1084 89
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 578 260
imp 453 1092
all 1093
imp 1094 89
imp 1095 1053
imp 1091 1096
v n10
= 59 1098
imp 1099 89
all 1100
imp 1101 89
imp 1102 261
all 1103
imp 1104 281
imp 1104 89
imp 1106 295
imp 1107 89
imp 1105 1108
imp 1109 89
imp 250 1110
imp 763 1111
all 1112
all 1113
imp 1114 854
imp 1115 89
imp 1116 89
imp 231 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
imp 873 1111
all 1126
all 1127
imp 1128 893
imp 1129 89
imp 1130 89
imp 231 1131
imp 1132 89
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
all 1137
imp 1138 89
imp 283 1139
imp 1125 1140
all 1141
spec 908 17 946
spec 1142 5 1143
spec 1097 1 1144
mp 865 1145 946
mp 868 1146 946
mp 904 1057 1147
intro 1148
mp 1056 946 1149
intro 1150
spec 1054 193 946
= 911 1028
imp 1153 89
all 1154
imp 1155 89
+ 1033 383
= 17 1157
imp 1158 89
all 1159
imp 1160 89
imp 1161 89
imp 1156 1162
imp 1163 89
imp 1164 89
imp 1025 1165
imp 1166 89
imp 1167 89
imp 231 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
imp 1173 89
all 1174
imp 1175 89
imp 1094 1176
imp 1091 1177
imp 1128 924
imp 1179 89
imp 1180 89
imp 231 1181
imp 1182 89
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
all 1187
imp 1188 89
imp 263 1189
imp 1125 1190
all 1191
spec 939 17 946
spec 1192 5 1193
spec 1178 1 1194
mp 865 1195 946
mp 867 1196 946
mp 935 1152 1197
intro 1198
mp 1056 946 1199
intro 1200
mp 868 1151 1201
intro 1202
dne 1203
mp 1056 946 1204
intro 1205
gen 1206
mp 942 946 1207
intro 1208
dne 1209
intro 1210
gen 1211
mp 955 1004 1212
gen 1213
mp 945 950 1214
intro 1215
+ 877 1
= 1217 1028
imp 1218 89
all 1219
imp 1220 89
+ 1033 641
= 17 1222
imp 1223 89
all 1224
imp 1225 89
imp 1226 89
imp 1221 1227
imp 1228 89
imp 1229 89
imp 1025 1230
imp 1231 89
imp 1232 89
imp 231 1233
imp 1234 89
imp 1235 89
all 1236
imp 1237 89
imp 1238 89
all 1239
imp 1240 89
s 770
= 169 1242
imp 1243 89
all 1244
imp 1245 89
imp 1246 1111
all 1247
all 1248
+ 1026 1
s 869
* 1251 5
s 1252
= 1250 1253
imp 1254 89
all 1255
imp 1256 89
* 1 1253
+ 1258 643
= 17 1259
imp 1260 89
all 1261
imp 1262 89
imp 1263 89
imp 1257 1264
imp 1265 89
imp 1266 89
imp 1249 1267
imp 1268 89
imp 1269 89
imp 231 1270
imp 1271 89
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
= 7 466
imp 1279 89
all 1280
imp 1281 89
* 1 466
+ 1283 5
= 251 1284
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
imp 1282 1289
imp 1290 89
imp 1291 250
imp 1246 1292
all 1293
all 1294
imp 1295 89
imp 1266 1296
imp 1297 89
imp 1298 89
all 1299
imp 1300 89
imp 1301 89
all 1302
s 1005
* 1304 5
s 1305
= 745 1306
imp 1307 89
all 1308
imp 1309 89
* 1 1306
+ 1311 112
= 17 1312
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
imp 1310 1317
imp 1318 89
s 803
= 169 1320
imp 1321 89
all 1322
imp 1323 89
imp 608 250
imp 1324 1325
all 1326
all 1327
imp 1328 89
imp 1319 1329
imp 1330 89
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
= 803 772
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
imp 769 1342
imp 1343 89
imp 1344 250
imp 763 1345
all 1346
all 1347
imp 1348 89
imp 759 1349
imp 1350 89
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
all 1357
all 1358
spec 795 5 946
spec 1359 1 1360
spec 793 383 1361
spec 1337 168 1362
v n11
= 59 1364
imp 1365 89
all 1366
imp 1367 89
imp 1368 261
all 1369
imp 1370 281
imp 1370 89
imp 1372 295
imp 1373 89
imp 1371 1374
imp 1375 89
imp 250 1376
imp 1324 1377
all 1378
all 1379
+ 1251 1
= 1381 1306
imp 1382 89
all 1383
imp 1384 89
+ 1311 869
= 17 1386
imp 1387 89
all 1388
imp 1389 89
imp 1390 89
imp 1385 1391
imp 1392 89
imp 1393 89
imp 1380 1394
imp 1395 89
imp 1396 89
imp 231 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
s 1098
= 169 1406
imp 1407 89
all 1408
imp 1409 89
v n12
= 59 1411
imp 1412 89
all 1413
imp 1414 89
imp 1415 261
all 1416
imp 1417 281
imp 1417 89
imp 1419 295
imp 1420 89
imp 1418 1421
imp 1422 89
imp 250 1423
imp 1410 1424
all 1425
all 1426
+ 1304 1
s 1242
* 1429 5
s 1430
= 1428 1431
imp 1432 89
all 1433
imp 1434 89
* 1 1431
+ 1436 1005
= 17 1437
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
imp 1435 1442
imp 1443 89
imp 1444 89
imp 1427 1445
imp 1446 89
imp 1447 89
imp 231 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
imp 959 260
imp 841 1457
all 1458
imp 1459 1266
imp 1459 89
+ 643 1
= 1462 1253
imp 1463 89
all 1464
imp 1465 89
+ 1258 449
= 17 1467
imp 1468 89
all 1469
imp 1470 89
imp 1471 89
imp 1466 1472
imp 1473 89
imp 1461 1474
imp 1475 89
imp 1460 1476
imp 1477 89
= 112 224
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
imp 222 1483
imp 1484 89
= 449 243
imp 1486 89
all 1487
imp 1488 89
imp 1489 89
imp 241 1490
imp 1491 89
= 449 274
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
imp 272 1497
imp 1498 89
imp 1370 1499
= 449 288
imp 1501 89
all 1502
imp 1503 89
imp 1504 89
imp 287 1505
imp 1506 89
imp 1372 1507
imp 1508 89
imp 1500 1509
imp 1510 89
imp 1492 1511
imp 1324 1512
all 1513
all 1514
= 112 1386
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
imp 1385 1520
imp 1521 89
imp 1522 89
imp 1515 1523
imp 1524 89
imp 1525 89
imp 1485 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
spec 1454 5 946
spec 1529 1 946
* 51 112
s 1534
= 216 1535
imp 1536 89
all 1537
imp 1538 89
* 1 1535
+ 1540 0
= 127 1541
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
imp 1539 1546
imp 1547 89
= 216 869
imp 1549 89
all 1550
imp 1551 89
= 216 1005
imp 1553 89
all 1554
imp 1555 89
* 51 127
s 1557
= 7 1558
imp 1559 89
all 1560
imp 1561 89
* 1 1558
+ 1563 5
= 449 1564
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
imp 1562 1569
imp 1570 89
* 51 17
s 1572
= 7 1573
imp 1574 89
all 1575
imp 1576 89
* 1 1573
+ 1578 5
= 112 1579
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
imp 1577 1584
imp 1585 89
imp 1571 1586
imp 1556 1587
spec 1294 0 946
spec 1588 0 1589
spec 320 449 946
mp 1552 1590 1591
mp 1548 1592 946
mp 231 946 1593
= 5 599
imp 1595 89
= 169 770
imp 1597 89
all 1598
imp 1599 89
* 266 449
s 1601
= 265 1602
imp 1603 89
all 1604
imp 1605 89
* 1 1602
+ 1607 6
= 251 1608
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
imp 1606 1613
imp 1614 89
+ 266 1
= 1616 1242
imp 1617 89
all 1618
imp 1619 89
= 911 1320
imp 1621 89
all 1622
imp 1623 89
* 910 251
s 1625
= 7 1626
imp 1627 89
all 1628
imp 1629 89
* 1 1626
+ 1631 5
= 599 1632
imp 1633 89
all 1634
imp 1635 89
imp 1636 89
imp 1630 1637
imp 1638 89
* 910 127
s 1640
= 7 1641
imp 1642 89
all 1643
imp 1644 89
* 1 1641
+ 1646 5
= 449 1647
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
imp 1645 1652
imp 1653 89
imp 1639 1654
imp 1624 1655
imp 779 1291
imp 1410 1657
all 1658
spec 1659 6 946
spec 1656 193 1660
= 745 5
imp 1662 89
all 1663
imp 1664 89
= 911 6
imp 1666 89
all 1667
imp 1668 89
imp 1665 1669
spec 175 6 946
spec 1670 599 1671
mp 1600 1672 946
mp 1620 1661 1673
imp 1104 1615
= 7 1602
imp 1676 89
all 1677
imp 1678 89
+ 1607 5
= 251 1680
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
imp 1679 1685
imp 1686 89
imp 1106 1687
imp 1688 89
imp 1675 1689
= 745 803
imp 1691 89
all 1692
imp 1693 89
* 383 251
s 1695
= 7 1696
imp 1697 89
all 1698
imp 1699 89
* 1 1696
+ 1701 5
= 599 1702
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
imp 1700 1707
imp 1708 89
imp 1368 1092
all 1710
= 265 1626
imp 1712 89
all 1713
imp 1714 89
+ 1631 6
= 599 1716
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
imp 1715 1721
imp 1722 89
imp 1711 1723
imp 1711 89
imp 1725 1639
imp 1726 89
imp 1724 1727
imp 1728 89
imp 1709 1729
imp 1694 1730
= 169 1098
imp 1732 89
all 1733
imp 1734 89
* 266 599
s 1736
= 265 1737
imp 1738 89
all 1739
imp 1740 89
* 1 1737
+ 1742 6
= 770 1743
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
imp 1741 1748
imp 1749 89
imp 1417 1750
= 7 1737
imp 1752 89
all 1753
imp 1754 89
+ 1742 5
= 770 1756
imp 1757 89
all 1758
imp 1759 89
imp 1760 89
imp 1755 1761
imp 1762 89
imp 1419 1763
imp 1764 89
imp 1751 1765
imp 1766 89
imp 779 1767
imp 1735 1768
all 1769
spec 1770 5 946
spec 1731 1 1771
mp 1600 1772 946
all 1659
s 1364
= 169 1775
imp 1776 89
all 1777
imp 1778 89
imp 1779 813
all 1780
all 1781
= 745 1320
imp 1783 89
all 1784
imp 1785 89
imp 704 1709
imp 1786 1787
imp 1782 1788
s 1411
= 169 1790
imp 1791 89
all 1792
imp 1793 89
* 168 803
s 1795
= 7 1796
imp 1797 89
all 1798
imp 1799 89
* 1 1796
+ 1801 5
= 1098 1802
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
imp 1800 1807
imp 1808 89
imp 1809 779
imp 1794 1810
all 1811
all 1812
imp 1291 779
imp 1410 1814
imp 1813 1815
all 1816
* 168 1098
s 1818
= 7 1819
imp 1820 89
all 1821
imp 1822 89
* 1 1819
+ 1824 5
= 1364 1825
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
imp 1823 1830
imp 1831 89
imp 1832 812
imp 592 1833
all 1834
all 1835
imp 608 812
imp 820 1837
imp 1836 1838
all 1839
all 1840
* 168 1364
s 1842
= 7 1843
imp 1844 89
all 1845
imp 1846 89
* 1 1843
+ 1848 5
= 1411 1849
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
imp 1847 1854
imp 1855 89
= 1098 601
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
imp 598 1861
imp 1862 89
imp 1856 1863
imp 592 1864
all 1865
all 1866
= 770 723
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
imp 721 1872
imp 1873 89
imp 1874 1809
imp 820 1875
imp 1867 1876
all 1877
all 1878
all 1879
* 168 1411
s 1881
= 7 1882
imp 1883 89
all 1884
imp 1885 89
v n13
* 1 1882
+ 1888 5
= 1887 1889
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
imp 1886 1894
imp 1895 89
imp 1896 608
imp 592 1897
all 1898
all 1899
imp 827 1832
imp 820 1901
imp 1900 1902
all 1903
all 1904
all 1905
all 1906
v n14
= 1908 805
imp 1909 89
all 1910
imp 1911 89
imp 1912 89
imp 802 1913
imp 1914 89
imp 1915 608
imp 592 1916
all 1917
all 1918
= 1411 601
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
imp 598 1924
imp 1925 89
imp 827 1926
imp 820 1927
imp 1919 1928
all 1929
all 1930
all 1931
all 1932
all 1933
spec 836 449 946
spec 1934 127 1935
spec 1907 112 1936
spec 1880 17 1937
spec 1841 1005 1938
spec 1817 5 1939
spec 1789 1 1940
mp 1774 1941 946
mp 1246 1942 946
mp 250 1943 946
mp 1291 1773 1944
mp 1675 946 946
intro 1946
intro 1947
mp 1690 1945 1948
intro 1949
dne 1950
mp 1104 1951 946
mp 1615 1674 1952
intro 1953
mp 1105 946 1954
spec 1656 1 1660
mp 1620 1956 1673
mp 1688 946 946
intro 1958
intro 1959
mp 1690 1945 1960
intro 1961
dne 1962
mp 1106 1963 946
mp 1687 1957 1964
intro 1965
mp 1107 1955 1966
intro 1967
intro 1968
= 25 770
imp 1970 89
all 1971
imp 1972 89
= 17 1
imp 1974 89
imp 1975 1665
imp 121 1976
spec 210 5 946
spec 1977 599 1978
= 745 6
imp 1980 89
all 1981
imp 1982 89
imp 1983 121
spec 352 5 946
spec 1984 599 1985
mp 1246 1986 946
mp 1973 1979 1987
mp 1596 1988 946
mp 1600 1969 1989
mp 1110 946 1990
intro 1991
imp 368 260
imp 1368 1993
all 1994
* 264 127
s 1996
= 1616 1997
imp 1998 89
all 1999
imp 2000 89
* 1 1997
+ 2002 168
= 449 2003
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
imp 2001 2008
imp 2009 89
imp 1995 2010
imp 1995 89
= 169 1997
imp 2013 89
all 2014
imp 2015 89
+ 2002 17
= 449 2017
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
imp 2016 2022
imp 2023 89
imp 2012 2024
imp 2025 89
imp 2011 2026
imp 2027 89
= 1 17
refl 5
law 2030
subst 2029 5 599 946 2031
imp 1102 260
imp 1368 2033
all 2034
s 1320
* 2036 127
s 2037
= 265 2038
imp 2039 89
all 2040
imp 2041 89
* 1 2038
+ 2043 6
= 449 2044
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
imp 2042 2049
imp 2050 89
imp 2035 2051
imp 2035 89
= 7 2038
imp 2054 89
all 2055
imp 2056 89
+ 2043 5
= 449 2058
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
imp 2057 2063
imp 2064 89
imp 2053 2065
imp 2066 89
imp 2052 2067
imp 2068 89
* 1242 112
s 2070
= 7 2071
imp 2072 89
all 2073
imp 2074 89
* 1 2071
+ 2076 5
= 127 2077
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
imp 2075 2082
imp 2083 89
+ 1005 1
= 2085 2071
imp 2086 89
all 2087
imp 2088 89
+ 2076 599
= 127 2090
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
imp 2089 2095
imp 2096 89
+ 1242 1
* 1320 127
s 2099
= 2098 2100
imp 2101 89
all 2102
imp 2103 89
* 1 2100
+ 2105 770
= 449 2106
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
imp 2104 2111
imp 2112 89
= 7 2100
imp 2114 89
all 2115
imp 2116 89
+ 2105 5
= 449 2118
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
imp 2117 2123
imp 2124 89
= 599 1
imp 2125 2126
imp 2113 2127
* 1406 449
s 2129
= 169 2130
imp 2131 89
all 2132
imp 2133 89
* 1 2130
+ 2135 17
= 251 2136
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
imp 2134 2141
imp 2142 89
= 7 2130
imp 2144 89
all 2145
imp 2146 89
+ 2135 5
= 251 2148
imp 2149 89
all 2150
imp 2151 89
imp 2152 89
imp 2147 2153
imp 2154 89
imp 2155 104
imp 2143 2156
all 2157
= 169 1696
imp 2159 89
all 2160
imp 2161 89
+ 1701 17
= 599 2163
imp 2164 89
all 2165
imp 2166 89
imp 2167 89
imp 2162 2168
imp 2169 89
imp 1709 104
imp 2170 2171
all 2172
all 2173
= 770 543
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
imp 541 2179
imp 2180 89
= 770 697
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
imp 696 2186
imp 2187 89
imp 2188 104
imp 2181 2189
all 2190
all 2191
all 2192
spec 710 112 946
spec 2193 17 2194
spec 2174 599 2195
spec 2158 251 2196
spec 2128 1 2197
* 1242 449
s 2199
= 2085 2200
imp 2201 89
all 2202
imp 2203 89
* 1 2200
+ 2205 599
= 251 2206
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
imp 2204 2211
imp 2212 89
= 2098 1242
imp 2214 89
all 2215
imp 2216 89
+ 1320 1
= 2218 1320
imp 2219 89
all 2220
imp 2221 89
* 1320 251
s 2223
= 7 2224
imp 2225 89
all 2226
imp 2227 89
* 1 2224
+ 2229 5
= 599 2230
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
imp 2228 2235
imp 2236 89
imp 2237 2125
imp 2222 2238
spec 1659 599 946
spec 2239 251 2240
spec 92 1005 946
mp 2217 2241 2242
mp 2213 2243 946
mp 2097 2198 2244
= 169 506
imp 2246 89
all 2247
imp 2248 89
* 1 506
+ 2250 17
= 449 2251
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
imp 2249 2256
imp 2257 89
subst 2258 5 599 946 946
mp 2084 2245 2259
subst 2069 251 1 2260 946
subst 2028 599 5 2032 2261
mp 1110 946 2262
intro 2263
mp 1596 1992 2264
intro 2265
dne 2266
intro 2267
intro 2268
gen 2269
gen 2270
mp 1249 946 2271
mp 1266 2272 946
intro 2273
mp 1269 1594 2274
intro 2275
mp 1272 1533 2276
intro 2277
mp 1531 1532 2278
intro 2279
intro 2280
intro 946
mp 1460 946 2282
mp 1459 946 946
intro 2284
dne 2285
intro 2286
mp 1475 2283 2287
intro 2288
mp 1478 2281 2289
intro 2290
mp 1295 946 946
intro 2292
intro 2293
mp 1297 946 2294
intro 2295
dne 2296
mp 1295 2291 2297
intro 2298
mp 1266 946 946
intro 2300
intro 2301
mp 1297 946 2302
intro 2303
dne 2304
mp 1266 2299 2305
intro 2306
mp 1298 2307 946
mp 1456 946 2308
intro 2309
gen 2310
mp 1300 946 2311
intro 2312
dne 2313
mp 1405 946 2314
intro 2315
gen 2316
mp 1303 1363 2317
intro 2318
dne 2319
intro 2320
mp 759 946 946
intro 2322
intro 2323
mp 855 946 2324
intro 2325
dne 2326
mp 759 2321 2327
intro 2328
mp 853 946 946
intro 2330
intro 2331
mp 855 946 2332
intro 2333
dne 2334
mp 853 2329 2335
intro 2336
mp 856 946 946
intro 2338
intro 2339
mp 858 946 2340
intro 2341
dne 2342
mp 856 2337 2343
intro 2344
mp 231 946 946
intro 2346
intro 2347
mp 858 946 2348
intro 2349
dne 2350
mp 231 2345 2351
intro 2352
mp 859 2353 946
mp 1278 946 2354
intro 2355
gen 2356
mp 861 946 2357
intro 2358
dne 2359
mp 1241 946 2360
intro 2361
gen 2362
mp 864 946 2363
intro 2364
dne 2365
intro 2366
intro 2367
gen 2368
gen 2369
gen 2370
mp 940 1216 2371
intro 2372
= 642 1028
imp 2374 89
all 2375
imp 2376 89
+ 1033 127
= 17 2378
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
imp 2377 2383
imp 2384 89
imp 2385 89
imp 1025 2386
imp 2387 89
imp 2388 89
imp 231 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 1474 89
imp 1249 2398
imp 2399 89
imp 2400 89
imp 231 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 1474 1296
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
all 2415
spec 1337 17 1362
+ 869 1
= 2418 1306
imp 2419 89
all 2420
imp 2421 89
+ 1311 251
= 17 2423
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
imp 2422 2428
imp 2429 89
imp 2430 89
imp 1380 2431
imp 2432 89
imp 2433 89
imp 231 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
= 2085 1431
imp 2443 89
all 2444
imp 2445 89
+ 1436 599
= 17 2447
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
imp 2446 2452
imp 2453 89
imp 2454 89
imp 1427 2455
imp 2456 89
imp 2457 89
imp 231 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
= 112 2423
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
imp 2422 2471
imp 2472 89
imp 2473 89
imp 1515 2474
imp 2475 89
imp 2476 89
imp 1485 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
spec 2464 5 946
spec 2480 1 946
mp 1474 2272 946
intro 2485
mp 2400 1594 2486
intro 2487
mp 2403 2484 2488
intro 2489
mp 2482 2483 2490
intro 2491
intro 2492
mp 1460 946 2287
mp 1475 2494 2282
intro 2495
mp 1478 2493 2496
intro 2497
mp 2410 946 2294
intro 2499
dne 2500
mp 1295 2498 2501
intro 2502
mp 1474 946 946
intro 2504
intro 2505
mp 2410 946 2506
intro 2507
dne 2508
mp 1474 2503 2509
intro 2510
mp 2411 2511 946
mp 2466 946 2512
intro 2513
gen 2514
mp 2413 946 2515
intro 2516
dne 2517
mp 2442 946 2518
intro 2519
gen 2520
mp 2416 2417 2521
intro 2522
dne 2523
intro 2524
mp 759 2525 2327
intro 2526
mp 853 2527 2335
intro 2528
mp 856 2529 2343
intro 2530
mp 231 2531 2351
intro 2532
mp 859 2533 946
mp 2409 946 2534
intro 2535
gen 2536
mp 861 946 2537
intro 2538
dne 2539
mp 2397 946 2540
intro 2541
gen 2542
mp 864 946 2543
intro 2544
dne 2545
intro 2546
intro 2547
gen 2548
gen 2549
gen 2550
mp 909 2373 2551
intro 2552
* 383 599
s 2554
= 7 2555
imp 2556 89
all 2557
imp 2558 89
* 1 2555
+ 2560 5
= 770 2561
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
imp 2559 2566
imp 2567 89
imp 2568 89
all 2569
imp 812 89
all 2571
imp 2572 89
= 1098 243
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
imp 241 2578
imp 2579 89
imp 2580 89
all 2581
imp 2582 89
all 2583
spec 420 251 946
spec 2584 449 2585
spec 2573 5 2586
= 169 2555
imp 2588 89
all 2589
imp 2590 89
+ 2560 17
= 770 2592
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
imp 2591 2597
imp 2598 89
* 641 770
s 2600
= 7 2601
imp 2602 89
all 2603
imp 2604 89
* 1 2601
+ 2606 5
= 803 2607
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
imp 2605 2612
imp 2613 89
= 169 469
imp 2615 89
all 2616
imp 2617 89
* 1 469
+ 2619 17
= 251 2620
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
imp 2618 2625
imp 2626 89
= 7 469
imp 2628 89
all 2629
imp 2630 89
+ 2619 5
= 251 2632
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
imp 2631 2637
imp 2638 89
* 641 251
s 2640
= 169 2641
imp 2642 89
all 2643
imp 2644 89
* 1 2641
+ 2646 17
= 599 2647
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
imp 2645 2652
imp 2653 89
= 7 2641
imp 2655 89
all 2656
imp 2657 89
+ 2646 5
= 599 2659
imp 2660 89
all 2661
imp 2662 89
imp 2663 89
imp 2658 2664
imp 2665 89
imp 2666 104
imp 2654 2667
* 643 599
s 2669
= 169 2670
imp 2671 89
all 2672
imp 2673 89
* 1 2670
+ 2675 17
= 770 2676
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
imp 2674 2681
imp 2682 89
= 7 2670
imp 2684 89
all 2685
imp 2686 89
+ 2675 5
= 770 2688
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
imp 2687 2693
imp 2694 89
imp 2695 104
imp 2683 2696
all 2697
* 383 770
s 2699
= 169 2700
imp 2701 89
all 2702
imp 2703 89
* 1 2700
+ 2705 17
= 803 2706
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
imp 2704 2711
imp 2712 89
= 7 2700
imp 2714 89
all 2715
imp 2716 89
+ 2705 5
= 803 2718
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
imp 2717 2723
imp 2724 89
imp 2725 104
imp 2713 2726
all 2727
all 2728
= 1098 543
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
imp 541 2734
imp 2735 89
= 1098 697
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
imp 696 2741
imp 2742 89
imp 2743 104
imp 2736 2744
all 2745
all 2746
all 2747
spec 710 449 946
spec 2748 127 2749
spec 2729 17 2750
spec 2698 1 2751
spec 2668 5 2752
= 745 127
imp 2754 89
all 2755
imp 2756 89
= 642 449
imp 2758 89
all 2759
imp 2760 89
imp 2614 2666
imp 2761 2762
imp 763 1810
all 2764
spec 2765 17 946
spec 2763 1 2766
mp 2757 2767 946
mp 2568 2768 946
mp 2639 2753 2769
mp 2627 2770 946
subst 2614 1 5 2771 946
mp 2599 946 2772
intro 2773
gen 2774
mp 2570 2587 2775
intro 2776
dne 2777
intro 2778
intro 2779
intro 2780
gen 2781
gen 2782
gen 2783
gen 2784
gen 2785
gen 2786
gen 2787
mp 837 2553 2788
intro 2789
imp 448 368
imp 329 2791
all 2792
+ 449 17
+ 2794 1
= 2795 5
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
imp 2793 2800
imp 2801 89
imp 2802 89
imp 329 2803
imp 2804 89
imp 2805 89
all 2806
+ 251 112
+ 2808 1
= 2809 5
imp 2810 89
all 2811
imp 2812 89
imp 2813 89
imp 371 2814
imp 2815 89
imp 2816 89
imp 329 2817
imp 2818 89
imp 2819 89
all 2820
imp 2821 89
spec 381 113 946
spec 2822 5 2823
= 642 1066
imp 2825 89
all 2826
imp 2827 89
+ 1071 127
= 17 2829
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
imp 2828 2834
imp 2835 89
imp 812 250
imp 1061 2837
all 2838
all 2839
imp 2840 89
imp 2836 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 779 730
imp 763 2850
all 2851
all 2852
imp 2853 89
all 2854
+ 449 1
= 2856 5
imp 2857 89
all 2858
imp 2859 89
= 8 449
imp 2861 89
all 2862
imp 2863 89
imp 2864 368
imp 329 2865
all 2866
+ 251 1
= 2868 5
imp 2869 89
all 2870
imp 2871 89
imp 812 730
imp 1061 2873
all 2874
all 2875
imp 2876 89
all 2877
imp 2878 89
imp 2872 2879
imp 2867 2880
imp 329 2881
+ 599 1
= 2883 5
imp 2884 89
all 2885
imp 2886 89
imp 1809 730
imp 592 2888
all 2889
all 2890
imp 2891 89
all 2892
imp 2893 89
imp 2887 2894
imp 371 2895
imp 329 2896
all 2897
+ 770 1
= 2899 5
imp 2900 89
all 2901
imp 2902 89
= 1364 601
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
imp 598 2908
imp 2909 89
imp 2910 730
imp 592 2911
all 2912
all 2913
imp 2914 89
all 2915
imp 2916 89
imp 2903 2917
imp 371 2918
imp 329 2919
all 2920
all 2921
spec 743 127 946
spec 2922 112 2923
spec 2898 17 2924
spec 2882 1 2925
mp 329 2926 946
mp 2793 2927 946
= 2856 2794
imp 2929 89
all 2930
imp 2931 89
= 2868 2808
imp 2933 89
all 2934
imp 2935 89
imp 2813 2872
imp 2936 2937
= 2883 17
imp 2939 89
all 2940
imp 2941 89
imp 108 2887
imp 2942 2943
all 2944
+ 127 5
spec 125 127 946
spec 2945 2946 2947
spec 2938 1 2948
= 2946 2946
spec 2930 5 946
refl 2946
law 2952
mp 2950 2951 2953
intro 2954
mp 2932 2949 2955
mp 2799 2956 946
mp 2860 2928 2957
* 869 5
s 2959
= 1462 2960
imp 2961 89
all 2962
imp 2963 89
* 1 2960
+ 2965 449
= 17 2966
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
imp 2964 2971
imp 2972 89
imp 1809 250
imp 1600 2974
all 2975
all 2976
imp 2977 89
imp 2973 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
* 643 112
s 2987
= 642 2988
imp 2989 89
all 2990
imp 2991 89
* 1 2988
+ 2993 127
= 5 2994
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
imp 2992 2999
imp 3000 89
= 127 1284
imp 3002 89
all 3003
imp 3004 89
imp 3005 89
imp 1282 3006
imp 3007 89
= 112 1284
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
imp 1282 3013
imp 3014 89
imp 3008 3015
imp 1061 3016
all 3017
all 3018
imp 3019 89
imp 3001 3020
imp 3021 89
imp 3022 89
all 3023
imp 2864 259
imp 329 3025
all 3026
= 8 251
imp 3028 89
all 3029
imp 3030 89
imp 3031 578
imp 329 3032
all 3033
* 869 127
s 3035
= 169 3036
imp 3037 89
all 3038
imp 3039 89
* 1 3036
+ 3041 17
= 5 3042
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
imp 3040 3047
imp 3048 89
= 449 601
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
imp 598 3054
imp 3055 89
imp 3056 615
imp 1600 3057
all 3058
all 3059
imp 3060 89
imp 3049 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
imp 364 3066
imp 3034 3067
imp 574 3068
imp 364 453
imp 329 3070
all 3071
= 5 2620
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
imp 2618 3077
imp 3078 89
= 251 772
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
imp 769 3084
imp 3085 89
= 112 772
imp 3087 89
all 3088
imp 3089 89
imp 3090 89
imp 769 3091
imp 3092 89
imp 3086 3093
imp 592 3094
all 3095
all 3096
imp 3097 89
imp 3079 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 448 3103
imp 3072 3104
imp 444 3105
all 3106
spec 631 1 946
spec 630 5 3108
spec 3107 112 3109
spec 3069 17 3110
mp 325 3111 946
mp 3027 3112 946
= 2809 17
imp 3114 89
all 3115
imp 3116 89
= 113 2808
imp 3118 89
all 3119
imp 3120 89
+ 599 127
= 128 3122
imp 3123 89
all 3124
imp 3125 89
+ 3122 1
= 3127 5
imp 3128 89
all 3129
imp 3130 89
imp 3131 715
imp 3126 3132
= 2856 17
imp 3134 89
all 3135
imp 3136 89
imp 108 2860
imp 3137 3138
all 3139
spec 125 17 946
spec 3140 2794 3141
spec 3133 5 3142
+ 17 449
= 3144 2794
spec 3119 449 946
+ 1 112
= 113 3147
spec 15 17 946
spec 3148 449 3149
mp 3145 3146 3150
intro 3151
mp 3121 3143 3152
mp 3117 3153 946
mp 117 3113 3154
* 1005 5
s 3156
= 2418 3157
imp 3158 89
all 3159
imp 3160 89
* 1 3157
+ 3162 251
= 17 3163
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
imp 3161 3168
imp 3169 89
= 169 803
imp 3171 89
all 3172
imp 3173 89
imp 1832 250
imp 3174 3175
all 3176
all 3177
imp 3178 89
imp 3170 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
spec 3185 1 946
imp 812 3015
imp 1061 3189
all 3190
all 3191
imp 3192 89
imp 3001 3193
imp 3194 89
spec 2981 17 946
mp 3001 946 946
= 745 770
imp 3198 89
all 3199
imp 3200 89
= 449 1702
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
imp 1700 3206
imp 3207 89
= 127 1702
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
imp 1700 3213
imp 3214 89
imp 3208 3215
imp 3201 3216
= 449 772
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
imp 769 3222
imp 3223 89
imp 3086 3224
imp 3174 3225
all 3226
spec 3227 5 946
spec 3217 1 3228
mp 1061 3229 946
* 383 803
s 3231
= 7 3232
imp 3233 89
all 3234
imp 3235 89
* 1 3232
+ 3237 5
= 1098 3238
imp 3239 89
all 3240
imp 3241 89
imp 3242 89
imp 3236 3243
imp 3244 89
imp 3245 3208
imp 3201 3246
imp 1832 3086
imp 3174 3248
all 3249
spec 3250 5 946
spec 3247 1 3251
mp 1061 3252 946
mp 812 3253 946
mp 3008 3230 3254
intro 3255
intro 3256
gen 3257
gen 3258
mp 3192 3197 3259
intro 3260
mp 3195 3196 3261
intro 3262
mp 2983 3188 3263
intro 3264
intro 3265
mp 3019 946 946
intro 3267
intro 3268
mp 3021 946 3269
intro 3270
dne 3271
mp 3019 3266 3272
intro 3273
intro 3197
intro 3275
mp 3021 946 3276
intro 3277
dne 3278
mp 3001 3274 3279
intro 3280
mp 3022 3281 946
mp 3187 946 3282
intro 3283
gen 3284
mp 3024 3155 3285
intro 3286
dne 3287
mp 2986 946 3288
intro 3289
gen 3290
mp 2855 2958 3291
intro 3292
dne 3293
intro 3294
mp 2799 946 946
intro 3296
intro 3297
mp 2801 946 3298
intro 3299
dne 3300
mp 2799 3295 3301
intro 3302
mp 2793 946 946
intro 3304
intro 3305
mp 2801 946 3306
intro 3307
dne 3308
mp 2793 3303 3309
intro 3310
mp 2802 946 946
intro 3312
intro 3313
mp 2804 946 3314
intro 3315
dne 3316
mp 2802 3311 3317
intro 3318
mp 329 946 946
intro 3320
intro 3321
mp 2804 946 3322
intro 3323
dne 3324
mp 329 3319 3325
intro 3326
mp 2805 3327 946
mp 2849 946 3328
intro 3329
gen 3330
mp 2807 2824 3331
intro 3332
dne 3333
gen 3334
gen 3335
gen 3336
gen 3337
mp 796 2790 3338
intro 3339
= 169 127
imp 3341 89
all 3342
imp 3343 89
imp 779 3015
imp 3344 3345
all 3346
all 3347
imp 3348 89
all 3349
imp 3350 89
imp 364 3351
all 3352
= 25 17
imp 3354 89
all 3355
imp 3356 89
spec 3352 5 946
spec 92 5 946
mp 3357 3358 3359
intro 3360
= 169 641
imp 3362 89
all 3363
imp 3364 89
imp 3365 3345
all 3366
all 3367
imp 3368 89
all 3369
imp 3370 89
imp 504 3371
imp 3352 3372
all 3373
= 2 17
imp 3375 89
all 3376
imp 3377 89
imp 235 731
all 3379
all 3380
imp 3381 89
all 3382
imp 3383 89
imp 3378 3384
ind 3352
= 0 243
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
imp 241 3391
imp 3392 89
imp 1291 3393
imp 235 3394
all 3395
all 3396
spec 3382 0 946
= 169 17
imp 3399 89
all 3400
imp 3401 89
spec 181 5 946
= 745 0
imp 3404 89
all 3405
imp 3406 89
imp 97 1665
imp 3407 3408
= 642 17
imp 3410 89
all 3411
imp 3412 89
= 642 5
imp 3414 89
all 3415
imp 3416 89
imp 108 3417
imp 3413 3418
all 3419
spec 125 6 946
spec 3420 0 3421
spec 3409 5 3422
mp 235 3423 946
spec 97 5 946
mp 3378 3424 3425
mp 3402 3403 3426
intro 3427
dne 3428
intro 3429
intro 3430
gen 3431
gen 3432
mp 3397 3398 3433
intro 3434
intro 3435
mp 3385 3386 3436
mp 364 946 946
= 169 643
imp 3439 89
all 3440
imp 3441 89
imp 812 615
imp 3442 3443
all 3444
all 3445
imp 3446 89
all 3447
imp 3448 89
imp 1709 89
all 3450
imp 779 89
all 3452
imp 3453 89
= 803 243
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
imp 241 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
all 3464
spec 420 449 946
spec 3465 127 3466
spec 3454 5 3467
imp 1809 3093
imp 873 3469
all 3470
all 3471
imp 3472 89
all 3473
imp 3474 89
* 641 449
s 3476
= 169 3477
imp 3478 89
all 3479
imp 3480 89
* 1 3477
+ 3482 17
= 5 3483
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
imp 3481 3488
imp 3489 89
imp 3224 3093
imp 763 3491
all 3492
all 3493
imp 3494 89
imp 3490 3495
imp 3496 89
imp 3497 89
all 3498
= 216 449
imp 3500 89
all 3501
imp 3502 89
imp 2864 255
imp 329 3504
all 3505
* 643 251
s 3507
= 169 3508
imp 3509 89
all 3510
imp 3511 89
* 1 3508
+ 3513 17
= 5 3514
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
imp 3512 3519
imp 3520 89
= 251 805
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
imp 802 3526
imp 3527 89
= 112 805
imp 3529 89
all 3530
imp 3531 89
imp 3532 89
imp 802 3533
imp 3534 89
imp 3528 3535
imp 1061 3536
all 3537
all 3538
imp 3539 89
imp 3521 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
imp 2864 3545
imp 3506 3546
imp 3503 3547
= 216 251
imp 3549 89
all 3550
imp 3551 89
imp 364 959
imp 329 3553
all 3554
= 5 2592
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
imp 2591 3560
imp 3561 89
= 599 1802
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
imp 1800 3567
imp 3568 89
= 112 1802
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
imp 1800 3574
imp 3575 89
imp 3569 3576
imp 592 3577
all 3578
all 3579
imp 3580 89
imp 3562 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
imp 3031 3586
imp 3555 3587
imp 3552 3588
all 3589
= 770 601
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
imp 598 3595
imp 3596 89
imp 3597 615
imp 592 3598
all 3599
all 3600
imp 3601 89
imp 588 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
imp 364 3607
imp 581 3608
imp 574 3609
all 3610
all 3611
spec 631 5 946
spec 3612 112 3613
spec 3590 17 3614
spec 3548 1 3615
mp 444 3616 946
= 8 599
imp 3618 89
all 3619
imp 3620 89
imp 3621 255
imp 329 3622
spec 3623 1 946
mp 329 3624 946
= 128 251
imp 3626 89
all 3627
imp 3628 89
= 25 449
imp 3630 89
all 3631
imp 3632 89
imp 2860 108
imp 3633 3634
spec 125 1 946
spec 124 112 3636
spec 3635 449 3637
mp 448 3638 946
mp 3629 3639 946
mp 3031 3625 3640
intro 3641
intro 3642
gen 3643
mp 456 3617 3644
= 2883 127
imp 3646 89
all 3647
imp 3648 89
imp 2903 108
imp 1973 3650
spec 124 251 3636
spec 3651 112 3652
* 641 599
s 3654
= 7 3655
imp 3656 89
all 3657
imp 3658 89
* 1 3655
+ 3660 5
= 770 3661
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
imp 3659 3666
imp 3667 89
= 8 770
imp 3669 89
all 3670
imp 3671 89
imp 3668 3672
= 8 803
imp 3674 89
all 3675
imp 3676 89
imp 812 3677
all 3678
= 8 1098
imp 3680 89
all 3681
imp 3682 89
imp 2580 3683
all 3684
all 3685
spec 636 251 946
spec 3686 449 3687
spec 3679 17 3688
spec 3673 1 3689
mp 1709 3690 946
mp 3621 3653 3691
mp 3649 3692 946
mp 448 3645 3693
imp 1832 3535
imp 1009 3695
all 3696
all 3697
imp 3698 89
all 3699
imp 3700 89
spec 3699 1 946
= 5 449
imp 3703 89
= 745 599
imp 3705 89
all 3706
imp 3707 89
= 251 2718
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
imp 2717 3713
imp 3714 89
= 127 2718
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
imp 2717 3720
imp 3721 89
imp 3715 3722
imp 3708 3723
= 449 1802
imp 3725 89
all 3726
imp 3727 89
imp 3728 89
imp 1800 3729
imp 3730 89
imp 3569 3731
imp 1600 3732
all 3733
spec 3734 5 946
spec 3724 1 3735
mp 763 3736 946
* 383 1098
s 3738
= 7 3739
imp 3740 89
all 3741
imp 3742 89
* 1 3739
+ 3744 5
= 1364 3745
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
imp 3743 3750
imp 3751 89
imp 3752 3715
imp 3708 3753
imp 1856 3569
imp 1600 3755
all 3756
spec 3757 5 946
spec 3754 1 3758
mp 763 3759 946
mp 1809 3760 946
mp 3224 3737 3761
intro 3762
= 25 251
imp 3764 89
all 3765
imp 3766 89
spec 1977 449 1978
spec 1984 449 1985
mp 873 3769 946
mp 3767 3768 3770
mp 3704 3771 946
mp 763 3763 3772
mp 3093 946 3773
intro 3774
* 6 770
s 3776
= 169 3777
imp 3778 89
all 3779
imp 3780 89
* 1 3777
+ 3782 17
= 127 3783
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
imp 3781 3788
imp 3789 89
subst 2029 5 449 946 2031
* 869 803
s 3792
= 7 3793
imp 3794 89
all 3795
imp 3796 89
* 1 3793
+ 3798 5
= 1098 3799
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
imp 3797 3804
imp 3805 89
* 1005 770
s 3807
= 7 3808
imp 3809 89
all 3810
imp 3811 89
* 1 3808
+ 3813 5
= 127 3814
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
imp 3812 3819
imp 3820 89
= 642 3793
imp 3822 89
all 3823
imp 3824 89
+ 3798 127
= 1098 3826
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
imp 3825 3831
imp 3832 89
* 1005 1098
s 3834
= 1462 3835
imp 3836 89
all 3837
imp 3838 89
* 1 3835
+ 3840 449
= 1364 3841
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
imp 3839 3846
imp 3847 89
= 7 3835
imp 3849 89
all 3850
imp 3851 89
+ 3840 5
= 1364 3853
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
imp 3852 3858
imp 3859 89
= 127 1
imp 3860 3861
imp 3848 3862
* 1242 1364
s 3864
= 169 3865
imp 3866 89
all 3867
imp 3868 89
* 1 3865
+ 3870 17
= 1411 3871
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
imp 3869 3876
imp 3877 89
= 7 3865
imp 3879 89
all 3880
imp 3881 89
+ 3870 5
= 1411 3883
imp 3884 89
all 3885
imp 3886 89
imp 3887 89
imp 3882 3888
imp 3889 89
imp 3890 104
imp 3878 3891
all 3892
* 383 1411
s 3894
= 169 3895
imp 3896 89
all 3897
imp 3898 89
* 1 3895
+ 3900 17
= 1887 3901
imp 3902 89
all 3903
imp 3904 89
imp 3905 89
imp 3899 3906
imp 3907 89
= 7 3895
imp 3909 89
all 3910
imp 3911 89
+ 3900 5
= 1887 3913
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
imp 3912 3918
imp 3919 89
imp 3920 104
imp 3908 3921
all 3922
all 3923
= 1908 543
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
imp 541 3929
imp 3930 89
= 1908 697
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
imp 696 3936
imp 3937 89
imp 3938 104
imp 3931 3939
all 3940
all 3941
all 3942
spec 710 803 946
spec 3943 770 3944
spec 3924 449 3945
spec 3893 112 3946
spec 3863 1 3947
mp 3833 3948 946
mp 3806 3949 946
subst 3821 112 1 3950 946
intro 3951
* 6 1098
s 3953
= 169 3954
imp 3955 89
all 3956
imp 3957 89
* 1 3954
+ 3959 17
= 1364 3960
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
imp 3958 3965
imp 3966 89
= 1 251
refl 449
law 3969
subst 3968 449 5 3791 3970
subst 3967 5 449 3971 946
mp 3806 3952 3972
subst 3790 449 5 3791 3973
mp 3093 946 3974
intro 3975
mp 3704 3775 3976
intro 3977
dne 3978
intro 3979
intro 3980
gen 3981
gen 3982
mp 3472 3702 3983
intro 3984
intro 3985
mp 3494 946 946
intro 3987
intro 3988
mp 3496 946 3989
intro 3990
dne 3991
mp 3494 3986 3992
intro 3993
mp 3490 946 946
intro 3995
intro 3996
mp 3496 946 3997
intro 3998
dne 3999
mp 3490 3994 4000
intro 4001
mp 3497 4002 946
mp 3701 946 4003
intro 4004
gen 4005
mp 3499 3694 4006
intro 4007
dne 4008
mp 3475 946 4009
intro 4010
gen 4011
mp 3451 3468 4012
intro 4013
dne 4014
mp 3449 946 4015
intro 4016
gen 4017
mp 3350 3438 4018
intro 4019
dne 4020
intro 4021
= 25 168
imp 4023 89
all 4024
imp 4025 89
imp 186 108
imp 4026 4027
spec 124 193 3636
spec 4028 17 4029
spec 102 1 946
mp 102 4030 4031
mp 504 4032 946
mp 364 4022 4033
intro 4034
intro 4035
gen 4036
mp 3374 3437 4037
mp 3353 3361 4038
intro 4039
intro 4040
intro 4041
gen 4042
gen 4043
gen 4044
gen 4045
mp 744 3340 4046
intro 4047
+ 551 5
= 4049 449
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
imp 696 4054
imp 4055 89
+ 551 17
= 4057 449
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
imp 541 4062
imp 4063 89
= 745 3477
imp 4065 89
all 4066
imp 4067 89
* 3477 1
+ 4069 112
= 4070 251
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
imp 4068 4075
imp 4076 89
= 7 3477
imp 4078 89
all 4079
imp 4080 89
+ 4069 5
= 4082 251
imp 4083 89
all 4084
imp 4085 89
imp 4086 89
imp 4081 4087
imp 4088 89
imp 4089 1974
imp 4077 4090
* 3508 1
+ 4092 17
= 4093 599
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
imp 3512 4098
imp 4099 89
= 7 3508
imp 4101 89
all 4102
imp 4103 89
+ 4092 5
= 4105 599
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
imp 4104 4110
imp 4111 89
imp 4112 104
imp 4100 4113
all 4114
= 667 770
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
imp 666 4120
imp 4121 89
= 389 770
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
imp 387 4127
imp 4128 89
imp 4129 104
imp 4122 4130
all 4131
all 4132
spec 686 127 946
spec 4133 236 4134
spec 4115 5 4135
spec 4091 1 4136
+ 3482 5
= 251 4138
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
imp 4081 4143
imp 4144 89
imp 4145 4089
* 594 1
+ 4147 5
= 4148 599
imp 4149 89
all 4150
imp 4151 89
imp 4152 89
imp 598 4153
imp 4154 89
imp 608 4155
all 4156
= 770 243
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
imp 241 4162
imp 4163 89
= 403 770
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
imp 241 4169
imp 4170 89
imp 4164 4171
all 4172
all 4173
spec 691 127 946
spec 4174 112 4175
spec 4157 17 4176
spec 4146 5 4177
mp 550 4178 946
mp 4064 4137 4179
spec 4146 1 4177
mp 704 4181 946
mp 4056 4180 4182
intro 4183
intro 4184
gen 4185
gen 4186
gen 4187
gen 4188
gen 4189
mp 711 4048 4190
intro 4191
mp 241 946 946
intro 4193
intro 4194
mp 249 946 4195
intro 4196
dne 4197
mp 241 946 4198
mp 247 946 946
intro 4200
intro 4201
mp 249 946 4202
intro 4203
dne 4204
spec 4059 1 946
* 509 5
+ 4207 17
= 4208 1
= 1 449
refl 127
law 4211
subst 4210 127 243 946 4212
= 4208 42
= 551 542
spec 66 237 946
spec 4215 1 4216
refl 403
law 4218
subst 4214 402 242 4217 4219
subst 4209 243 127 4213 4220
mp 404 4206 4221
intro 4222
mp 4061 946 4223
intro 4224
gen 4225
mp 246 4205 4226
intro 4227
dne 4228
mp 407 4199 4229
intro 4230
intro 4231
gen 4232
gen 4233
gen 4234
gen 4235
mp 692 4192 4236
intro 4237
imp 653 89
all 4239
= 112 17
+ 648 17
= 649 4242
+ 1 127
= 4244 3147
= 127 112
imp 4245 4246
+ 1 449
= 4248 13
= 449 5
imp 4249 4250
all 4251
spec 46 112 946
spec 4252 17 4253
spec 4247 648 4254
* 643 17
+ 4256 127
= 4257 1
= 251 1
* 643 1
+ 4260 112
+ 4256 112
= 4261 4262
= 1 5
imp 364 1974
imp 121 4265
spec 214 5 946
spec 4266 1 4267
= 745 643
imp 4269 89
all 4270
imp 4271 89
= 642 869
imp 4273 89
all 4274
imp 4275 89
+ 1065 112
= 4277 251
+ 4260 127
= 4279 251
imp 4280 204
imp 4278 4281
imp 4276 4282
= 1462 1005
imp 4284 89
all 4285
imp 4286 89
+ 2959 127
= 4288 599
* 869 1
+ 4290 449
= 4291 599
imp 4292 204
imp 4289 4293
imp 4287 4294
all 4295
= 2418 1242
imp 4297 89
all 4298
imp 4299 89
+ 3156 449
= 4301 770
* 1005 1
+ 4303 17
= 4304 770
imp 4305 204
imp 4302 4306
imp 4300 4307
all 4308
all 4309
= 642 1320
imp 4311 89
all 4312
imp 4313 89
* 1242 5
+ 4315 112
= 4316 803
* 1242 1
+ 4318 17
= 4319 803
imp 4320 204
imp 4317 4321
imp 4314 4322
all 4323
all 4324
all 4325
= 649 1098
= 652 1098
imp 4328 204
imp 4327 4329
imp 647 4330
all 4331
all 4332
all 4333
all 4334
spec 661 449 946
spec 4335 127 4336
spec 4326 17 4337
spec 4310 112 4338
spec 4296 1 4339
spec 4283 5 4340
mp 4272 4341 946
mp 653 4342 946
mp 650 4343 946
mp 108 4268 4344
= 1462 869
imp 4346 89
all 4347
imp 4348 89
= 4257 251
= 4261 251
imp 4351 364
imp 4350 4352
imp 4349 4353
= 2418 1005
imp 4355 89
all 4356
imp 4357 89
+ 2959 449
= 4359 599
+ 4290 127
= 4361 599
imp 4362 204
imp 4360 4363
imp 4358 4364
all 4365
= 2085 1242
imp 4367 89
all 4368
imp 4369 89
+ 3156 251
= 4371 770
imp 4372 4306
imp 4370 4373
all 4374
all 4375
spec 4326 112 4337
spec 4376 17 4377
spec 4366 5 4378
spec 4354 1 4379
mp 647 4380 946
mp 650 4381 946
mp 653 4382 946
mp 204 4345 4383
subst 2029 5 1 4384 2031
refl 1
law 4386
subst 4264 1 5 4385 4387
refl 4242
law 4389
subst 4263 5 1 4388 4390
= 1 4277
refl 652
law 4393
subst 4392 652 449 946 4394
subst 4259 652 4242 4391 4395
subst 4258 449 4242 4396 946
mp 4243 4255 4397
mp 4241 946 4398
intro 4399
gen 4400
mp 4240 946 4401
intro 4402
dne 4403
mp 37 946 4404
intro 4405
gen 4406
mp 670 946 4407
intro 4408
dne 4409
intro 4410
mp 678 946 946
intro 4412
intro 4413
mp 680 946 4414
intro 4415
dne 4416
mp 678 4411 4417
intro 4418
mp 387 946 946
intro 4420
intro 4421
mp 680 946 4422
intro 4423
dne 4424
mp 387 4419 4425
intro 4426
mp 681 4427 946
intro 4428
mp 671 946 946
intro 4430
intro 4431
mp 673 946 4432
intro 4433
dne 4434
mp 671 4429 4435
intro 4436
mp 666 946 946
intro 4438
intro 4439
mp 673 946 4440
intro 4441
dne 4442
mp 666 4437 4443
intro 4444
mp 674 4445 946
intro 4446
intro 4447
gen 4448
gen 4449
gen 4450
gen 4451
mp 687 4238 4452
intro 4453
s 4257
+ 4455 1
= 4456 4257
imp 4457 89
all 4458
imp 4459 89
spec 181 649 946
+ 4277 1
= 4462 4257
imp 4463 89
all 4464
imp 4465 89
= 4456 4277
imp 4467 89
all 4468
imp 4469 89
* 869 112
+ 4471 449
s 4472
+ 4473 1
* 869 17
+ 4475 127
= 4474 4476
imp 4477 89
all 4478
imp 4479 89
+ 4476 1
= 4481 5
imp 4482 89
all 4483
imp 4484 89
= 4474 5
imp 4486 89
all 4487
imp 4488 89
imp 4485 4489
imp 4480 4490
* 1005 127
+ 4492 251
s 4493
+ 4494 1
= 4495 17
imp 4496 89
all 4497
imp 4498 89
= 4495 5
imp 4500 89
all 4501
imp 4502 89
imp 108 4503
imp 4499 4504
all 4505
s 649
spec 125 4507 946
spec 4506 652 4508
spec 4491 649 4509
+ 4256 643
+ 4511 1
= 4512 4277
imp 4513 89
all 4514
imp 4515 89
= 4456 4511
imp 4517 89
all 4518
imp 4519 89
+ 4471 869
= 4474 4521
imp 4522 89
all 4523
imp 4524 89
+ 4521 1
= 4526 5
imp 4527 89
all 4528
imp 4529 89
imp 4530 4489
imp 4525 4531
+ 648 641
spec 4506 4533 4508
spec 4532 652 4534
+ 4256 641
+ 4536 1
= 4537 4511
imp 4538 89
all 4539
imp 4540 89
= 4456 4536
imp 4542 89
all 4543
imp 4544 89
+ 4471 643
= 4474 4546
imp 4547 89
all 4548
imp 4549 89
+ 4546 1
= 4551 5
imp 4552 89
all 4553
imp 4554 89
imp 4555 4489
imp 4550 4556
+ 648 383
spec 4506 4558 4508
spec 4557 4533 4559
= 4507 4558
= 4455 1
imp 4562 4489
spec 110 4507 946
spec 4563 4558 4564
= 1 4536
addS 648 112
law 4567
refl 4558
law 4569
subst 4566 4558 4507 4568 4570
mp 4561 4565 4571
mp 4545 4560 4572
+ 4256 1
= 4574 4256
imp 4575 89
all 4576
imp 4577 89
+ 4471 1
= 4579 4471
imp 4580 89
all 4581
imp 4582 89
= 1462 5
imp 4584 89
all 4585
imp 4586 89
+ 4471 5
= 4551 4588
imp 4589 89
all 4590
imp 4591 89
imp 4587 4592
imp 4583 4593
+ 4492 1
= 4595 4492
imp 4596 89
all 4597
imp 4598 89
+ 4492 17
+ 4600 1
+ 4492 5
= 4601 4602
imp 4603 89
all 4604
imp 4605 89
imp 108 4606
imp 4599 4607
all 4608
+ 2199 1
= 4610 112
imp 4611 89
all 4612
imp 4613 89
+ 2199 17
+ 4615 1
= 4616 135
imp 4617 89
all 4618
imp 4619 89
imp 108 4620
imp 4614 4621
all 4622
all 4623
spec 144 648 946
spec 4624 648 4625
spec 4609 383 4626
spec 4594 641 4627
spec 92 648 946
mp 4578 4628 4629
mp 647 4630 946
mp 4541 4573 4631
mp 4520 4535 4632
+ 1065 1
= 4634 4277
imp 4635 89
all 4636
imp 4637 89
= 4512 1065
imp 4639 89
all 4640
imp 4641 89
= 4526 4475
imp 4643 89
all 4644
imp 4645 89
+ 4475 1
= 4647 5
imp 4648 89
all 4649
imp 4650 89
imp 4651 4530
imp 4646 4652
+ 4492 1005
+ 4654 1
= 4655 17
imp 4656 89
all 4657
imp 4658 89
= 4655 5
imp 4660 89
all 4661
imp 4662 89
imp 108 4663
imp 4659 4664
all 4665
spec 125 4533 946
spec 4666 651 4667
spec 4653 652 4668
* 643 168
+ 4670 1
= 4671 1065
imp 4672 89
all 4673
imp 4674 89
= 4512 4670
imp 4676 89
all 4677
imp 4678 89
* 869 383
= 4526 4680
imp 4681 89
all 4682
imp 4683 89
+ 4680 1
= 4685 5
imp 4686 89
all 4687
imp 4688 89
imp 4689 4530
imp 4684 4690
* 641 6
spec 4666 4692 4667
spec 4691 651 4693
= 4533 4692
= 4511 1
imp 4696 4530
spec 110 4533 946
spec 4697 4692 4698
= 1 4670
mulS 641 5
law 4701
refl 4692
law 4703
subst 4700 4692 4533 4702 4704
mp 4695 4699 4705
mp 4679 4694 4706
= 1462 643
imp 4708 89
all 4709
imp 4710 89
= 2418 869
imp 4712 89
all 4713
imp 4714 89
= 4685 2959
imp 4716 89
all 4717
imp 4718 89
imp 1665 4719
imp 4715 4720
= 2085 1005
imp 4722 89
all 4723
imp 4724 89
* 1005 17
+ 4726 1
= 4727 3156
imp 4728 89
all 4729
imp 4730 89
imp 108 4731
imp 4725 4732
all 4733
= 2098 112
imp 4735 89
all 4736
imp 4737 89
* 1242 17
+ 4739 1
= 4740 148
imp 4741 89
all 4742
imp 4743 89
imp 108 4744
imp 4738 4745
all 4746
all 4747
spec 157 641 946
spec 4748 641 4749
spec 4734 6 4750
spec 4721 1 4751
spec 92 641 946
mp 4711 4752 4753
mp 186 4754 946
mp 4675 4707 4755
mp 4642 4669 4756
= 652 652
spec 4636 17 946
mp 4758 4759 4394
intro 4760
mp 4638 4757 4761
mp 4516 4633 4762
mp 4470 4510 4763
= 652 649
= 4277 1
imp 4766 4485
spec 110 652 946
spec 4767 649 4768
= 1 4257
refl 649
law 4771
subst 4770 649 449 946 4772
subst 4766 449 649 4773 946
mp 4765 4769 4774
mp 4466 4764 4775
mp 4460 4461 4776
intro 4777
imp 204 89
spec 639 1 946
spec 638 5 4780
mp 4779 4781 946
mp 186 4778 4782
intro 4783
dne 4784
intro 4785
intro 4786
intro 4787
gen 4788
gen 4789
gen 4790
gen 4791
gen 4792
gen 4793
mp 662 4454 4794
intro 4795
imp 4264 89
spec 210 1 946
spec 209 5 4798
imp 372 364
spec 206 5 946
spec 4800 1 4801
mp 200 4802 946
mp 204 4799 4803
imp 1974 121
spec 110 5 946
spec 4805 1 4806
subst 4264 1 5 946 4387
mp 104 4807 4808
mp 108 946 4809
intro 4810
mp 4797 4804 4811
intro 4812
gen 4813
gen 4814
mp 640 4796 4815
intro 4816
+ 5 242
= 4818 127
spec 3631 242 946
* 5 509
+ 17 4821
= 4822 1
= 25 42
spec 15 5 946
spec 4824 242 4825
subst 4823 243 127 4213 4826
mp 4819 4820 4827
intro 4828
mp 3633 946 4829
intro 4830
gen 4831
mp 246 4205 4832
intro 4833
dne 4834
intro 4835
gen 4836
gen 4837
gen 4838
gen 4839
mp 637 4817 4840
intro 4841
= 7 127
imp 4843 89
all 4844
imp 4845 89
* 6 449
s 4847
* 4848 1
* 3477 17
s 4850
= 4849 4851
imp 4852 89
all 4853
imp 4854 89
imp 4846 4855
all 4856
imp 4857 89
all 4858
imp 204 453
imp 329 4860
all 4861
* 6 251
s 4863
* 4864 1
* 1696 17
s 4866
= 4865 4867
imp 4868 89
all 4869
imp 4870 89
imp 504 4871
all 4872
imp 4873 89
all 4874
imp 4875 89
imp 4862 4876
imp 444 4877
spec 523 17 946
spec 4878 5 4879
mp 574 4880 946
mp 581 4881 946
+ 3482 112
= 5 4883
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
imp 4068 4888
imp 4889 89
imp 779 3093
imp 763 4891
all 4892
all 4893
imp 4894 89
imp 4890 4895
imp 4896 89
imp 4897 89
all 4898
imp 4899 89
s 4207
* 508 449
+ 4902 17
* 4901 4903
+ 449 4904
= 4905 543
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
imp 541 4910
imp 4911 89
* 3508 112
s 4913
* 3507 599
+ 4915 127
* 4914 4916
+ 599 4917
= 4918 601
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
imp 598 4923
imp 4924 89
imp 608 4925
imp 592 4926
all 4927
all 4928
imp 4929 89
imp 4912 4930
imp 4931 89
s 402
* 236 127
+ 4934 5
* 4933 4935
+ 127 4936
spec 4898 4937 946
= 25 508
imp 4939 89
all 4940
imp 4941 89
imp 121 1983
spec 175 5 946
spec 4943 236 4944
= 128 508
imp 4946 89
all 4947
imp 4948 89
= 25 127
imp 4950 89
all 4951
imp 4952 89
= 113 449
imp 4954 89
all 4955
imp 4956 89
imp 2860 121
imp 4957 4958
= 128 17
imp 4960 89
all 4961
imp 4962 89
imp 108 715
imp 4963 4964
all 4965
spec 125 5 946
spec 4966 112 4967
spec 4959 236 4968
mp 4953 4969 946
+ 1557 1
= 4971 508
imp 4972 89
all 4973
imp 4974 89
= 128 1557
imp 4976 89
all 4977
imp 4978 89
* 51 449
= 2856 4980
imp 4981 89
all 4982
imp 4983 89
+ 4980 1
= 4985 5
imp 4986 89
all 4987
imp 4988 89
imp 4989 2860
imp 4984 4990
= 2868 17
imp 4992 89
all 4993
imp 4994 89
imp 108 2872
imp 4995 4996
all 4997
spec 125 112 946
spec 4998 1534 4999
spec 4991 236 5000
= 112 1534
imp 3861 2860
spec 110 112 946
spec 5003 1534 5004
= 1 1557
spec 56 112 946
refl 1534
law 5008
subst 5006 1534 112 5007 5009
mp 5002 5005 5010
mp 4979 5001 5011
= 128 127
imp 5013 89
all 5014
imp 5015 89
= 216 383
imp 5017 89
all 5018
imp 5019 89
= 216 641
imp 5021 89
all 5022
imp 5023 89
= 4985 648
imp 5025 89
all 5026
imp 5027 89
imp 2860 5028
imp 5024 5029
= 216 643
imp 5031 89
all 5032
imp 5033 89
+ 1572 1
= 5035 1065
imp 5036 89
all 5037
imp 5038 89
imp 108 5039
imp 5034 5040
all 5041
= 5035 148
imp 5043 89
all 5044
imp 5045 89
imp 108 5046
imp 574 5047
all 5048
all 5049
spec 157 51 946
spec 5050 168 5051
spec 5042 112 5052
spec 5030 112 5053
spec 320 17 946
mp 5020 5054 5055
spec 92 112 946
mp 5016 5056 5057
mp 4975 5012 5058
mp 4949 4970 5059
mp 4942 4945 5060
mp 541 946 5061
* 1 4935
+ 5063 127
* 5064 237
+ 5065 5
= 4937 5066
spec 4907 5064 946
s 551
* 5069 4903
+ 449 5070
* 1 4903
+ 5072 449
* 5073 509
+ 5074 17
= 5071 5075
s 4069
* 3476 251
+ 5078 5
* 5077 5079
+ 251 5080
* 1 5079
+ 5082 251
* 5083 3477
+ 5084 5
= 5081 5085
all 5086
s 4092
* 3507 17
+ 5089 5
* 5088 5090
+ 17 5091
* 1 5090
+ 5093 17
* 5094 3508
+ 5095 5
= 5092 5096
all 5097
all 5098
spec 536 236 946
spec 5099 127 5100
spec 5087 5 5101
spec 5076 1 5102
mp 5067 5068 5103
intro 5104
mp 4909 5062 5105
intro 5106
mp 4912 946 5107
= 4147 4917
imp 5109 89
all 5110
imp 5111 89
* 2555 1
= 5113 5
imp 5114 89
all 5115
imp 5116 89
+ 770 5
= 5118 2592
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
imp 2591 5123
imp 5124 89
imp 5117 5125
imp 2599 5126
+ 5078 112
* 4851 5128
= 169 2601
imp 5130 89
all 5131
imp 5132 89
+ 2606 17
= 803 5134
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
imp 5133 5139
imp 5140 89
* 2601 1
= 5142 5
imp 5143 89
all 5144
imp 5145 89
+ 803 5
= 5147 5134
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
imp 5133 5152
imp 5153 89
imp 5146 5154
imp 5141 5155
all 5156
= 169 3232
imp 5158 89
all 5159
imp 5160 89
+ 3237 17
= 1098 5162
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
imp 5161 5167
imp 5168 89
* 3232 1
= 5170 5
imp 5171 89
all 5172
imp 5173 89
+ 1098 5
= 5175 5162
imp 5176 89
all 5177
imp 5178 89
imp 5179 89
imp 5161 5180
imp 5181 89
imp 5174 5182
imp 5169 5183
all 5184
all 5185
= 1364 543
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
imp 541 5191
imp 5192 89
+ 1364 5
= 5194 543
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
imp 541 5199
imp 5200 89
imp 555 5201
imp 5193 5202
all 5203
all 5204
all 5205
spec 569 251 946
spec 5206 449 5207
spec 5186 5 5208
spec 5157 1 5209
spec 5127 5129 5210
mp 608 5211 946
= 4147 4914
imp 5213 89
all 5214
imp 5215 89
* 869 599
s 5217
* 5218 127
s 5219
= 5113 5220
imp 5221 89
all 5222
imp 5223 89
* 5220 5
= 5113 5225
imp 5226 89
all 5227
imp 5228 89
imp 5224 5229
= 5142 17
imp 5231 89
all 5232
imp 5233 89
= 5142 69
imp 5235 89
all 5236
imp 5237 89
imp 5234 5238
all 5239
spec 349 4848 946
spec 5240 4851 5241
spec 5230 5128 5242
= 7 251
imp 5244 89
all 5245
imp 5246 89
* 6 599
s 5248
* 5249 1
= 5250 5220
imp 5251 89
all 5252
imp 5253 89
imp 5247 5254
spec 5255 5 946
mp 592 5256 946
mp 5216 5243 5257
mp 5112 5212 5258
intro 5259
intro 5260
gen 5261
gen 5262
mp 4929 5108 5263
intro 5264
mp 4932 4938 5265
intro 5266
mp 4900 946 5267
intro 5268
gen 5269
mp 4859 4882 5270
intro 5271
dne 5272
intro 5273
intro 5274
intro 5275
gen 5276
gen 5277
gen 5278
gen 5279
mp 632 4842 5280
intro 5281
mp 541 946 946
intro 5283
intro 5284
mp 549 946 5285
intro 5286
dne 5287
mp 541 946 5288
mp 547 946 946
intro 5290
intro 5291
mp 549 946 5292
intro 5293
dne 5294
+ 251 17
= 5296 4883
imp 5297 89
all 5298
imp 5299 89
= 4069 17
imp 5301 89
all 5302
+ 599 112
+ 3513 127
= 5304 5305
imp 5306 89
all 5307
imp 5308 89
* 8 3477
+ 5310 112
= 5296 5311
spec 5307 8 946
* 18 3508
+ 5314 127
= 3147 5315
* 5 3477
+ 5317 112
= 1 599
refl 251
law 5320
subst 5319 251 5318 946 5321
* 17 3508
+ 5323 127
+ 5324 1
= 5325 5315
= 1 112
* 3508 5
= 1 5328
refl 4069
law 5330
subst 5329 4069 17 946 5331
refl 17
law 5333
subst 5327 17 4069 5332 5334
+ 5324 5328
= 5336 1
* 127 449
* 1 5338
* 1 449
* 5 5338
* 5 449
+ 5342 112
+ 5341 5343
+ 5 5344
+ 5340 5345
+ 5339 5346
+ 1 5347
= 1 5315
= 5315 1
+ 5341 5342
+ 5 5351
+ 5340 5352
+ 5339 5353
+ 1 5354
+ 5355 112
* 449 251
* 5 5357
* 5 251
* 17 5357
* 17 251
+ 5360 5361
+ 17 5362
+ 5359 5363
+ 5358 5364
+ 5 5365
+ 5366 127
= 5367 1
+ 5354 112
+ 1 5369
+ 5365 127
+ 5 5371
= 5372 8
= 5371 1
+ 5353 112
+ 5339 5375
+ 5364 127
+ 5358 5377
+ 5358 1
= 5378 5379
= 5377 1
+ 5352 112
+ 5340 5382
+ 5363 127
+ 5359 5384
+ 5359 1
= 5385 5386
= 5384 1
+ 5351 112
+ 5 5389
+ 5362 127
+ 17 5391
= 5392 25
+ 5362 1
+ 5361 1
+ 5360 5395
= 5394 5396
* 251 599
* 112 5398
+ 5399 5
+ 5400 1
+ 5399 8
= 5401 5402
all 5403
spec 23 5341 946
spec 5404 5342 5405
spec 5397 112 5406
refl 5390
law 5408
subst 5393 5389 5344 5407 5409
+ 5363 1
+ 17 5394
= 5411 5412
+ 112 8
= 159 5414
all 5415
spec 23 5 946
spec 5416 5351 5417
spec 5413 112 5418
subst 5388 5390 5345 5410 5419
refl 5383
law 5421
subst 5387 5382 5345 5420 5422
+ 5364 1
+ 5359 5411
= 5424 5425
* 17 599
+ 5427 5
+ 5428 1
+ 5427 8
= 5429 5430
all 5431
spec 23 5340 946
spec 5432 5352 5433
spec 5426 112 5434
subst 5381 5383 5346 5423 5435
refl 5376
law 5437
subst 5380 5375 5346 5436 5438
+ 5365 1
+ 5358 5424
= 5440 5441
* 17 5398
+ 5443 5
+ 5444 1
+ 5443 8
= 5445 5446
all 5447
spec 23 5339 946
spec 5448 5353 5449
spec 5442 112 5450
subst 5374 5376 5347 5439 5451
refl 5370
law 5453
subst 5373 5369 5347 5452 5454
+ 5366 1
+ 5 5440
= 5456 5457
spec 23 1 946
spec 22 5354 5459
spec 5458 112 5460
subst 5368 5370 5348 5455 5461
= 5315 4244
= 5314 1
+ 5338 449
+ 51 5465
* 13 5466
+ 5 17
+ 5357 251
+ 51 5469
* 5468 5470
= 5471 1
+ 5339 5340
+ 1 5473
+ 5474 5352
+ 5358 5359
+ 5 5476
+ 5477 5363
= 5478 1
+ 5473 5352
+ 1 5480
+ 5476 5363
+ 5 5482
= 5483 8
+ 5476 1
+ 5358 5386
= 5485 5486
spec 5448 5340 5449
spec 5487 5352 5488
refl 5481
law 5490
subst 5484 5480 5354 5489 5491
+ 5477 1
+ 5 5485
= 5493 5494
spec 22 5473 5459
spec 5495 5352 5496
subst 5479 5481 5355 5492 5497
* 1 5466
* 5 5466
+ 5499 5500
* 5 5470
* 17 5470
+ 5502 5503
= 5504 1
+ 5474 5500
+ 5477 5503
= 5507 5493
= 5503 1
* 5 51
* 5 5465
+ 5510 5511
* 17 51
* 17 5469
+ 5513 5514
= 5515 1
+ 5 5511
+ 17 5514
= 5518 25
+ 5357 1
* 17 5520
+ 5360 70
= 5521 5522
* 112 8
+ 148 338
= 5524 5525
all 5526
spec 74 5 946
spec 5527 5338 5528
spec 5523 449 5529
refl 5517
law 5531
subst 5519 5511 5351 5530 5532
+ 1 5514
= 5515 5534
spec 53 5 946
refl 5512
law 5537
subst 5535 5510 5 5536 5538
subst 5516 5517 5352 5533 5539
* 17 216
+ 5513 70
= 5541 5542
spec 5527 51 5528
spec 5543 5465 5544
subst 5509 5512 5352 5540 5545
refl 5506
law 5547
subst 5508 5500 5352 5546 5548
+ 1 5503
= 5504 5550
= 5502 1
* 1 5465
+ 52 5553
* 5 5469
+ 5510 5555
= 5556 1
+ 1 5553
+ 5 5555
= 5559 8
* 5 5520
+ 5358 59
= 5561 5562
spec 74 1 946
spec 73 5338 5564
spec 5563 449 5565
refl 5558
law 5567
subst 5560 5553 5473 5566 5568
+ 1 5555
= 5556 5570
spec 53 1 946
refl 5554
law 5573
subst 5571 52 1 5572 5574
subst 5557 5558 5474 5569 5575
* 5 216
+ 5510 59
= 5577 5578
spec 73 51 5564
spec 5579 5465 5580
subst 5552 5554 5474 5576 5581
refl 5501
law 5583
subst 5551 5499 5474 5582 5584
subst 5505 5506 5475 5549 5585
* 5468 1
+ 59 70
= 5587 5588
spec 80 1 946
spec 79 5 5590
spec 5589 5466 5591
subst 5472 5501 5475 5586 5592
subst 5472 5475 5355 5498 5593
* 13 3477
* 5468 3508
= 5596 5587
= 3508 1
+ 5465 51
+ 5469 51
= 5600 1
+ 51 449
+ 5338 5602
+ 5357 216
+ 51 5520
= 5604 5605
+ 5398 8
+ 5398 1
+ 5 5608
= 5607 5609
all 5610
spec 34 5338 946
spec 5611 51 5612
spec 5606 449 5613
+ 449 51
+ 5338 5615
+ 251 51
+ 5357 5617
= 5618 5520
+ 1 251
= 2868 5620
spec 15 449 946
spec 5621 51 5622
refl 5616
law 5624
subst 5619 5615 5602 5623 5625
+ 5469 1
+ 5357 2868
= 5627 5628
+ 5398 5
+ 5630 1
= 5631 5607
all 5632
spec 23 5338 946
spec 5633 449 5634
spec 5629 51 5635
subst 5601 5616 5603 5626 5636
subst 5601 5603 5466 5614 5637
s 5465
= 1 5600
+ 5465 0
s 5641
+ 5469 0
s 5643
= 5644 193
add0 5465
law 5646
refl 5642
law 5648
subst 5645 5641 5465 5647 5649
addS 5465 0
law 5651
subst 5601 5642 5639 5650 5652
refl 5599
law 5654
subst 5640 5599 5639 5653 5655
= 3508 193
= 3507 1
+ 51 127
* 5659 449
* 5602 251
= 5661 1
+ 449 5338
spec 5621 5338 5622
+ 4980 5338
* 51 251
+ 5666 5357
+ 1 5357
= 5667 5668
spec 56 449 946
refl 5665
law 5671
subst 5669 4980 449 5670 5672
* 5602 1
* 449 1
+ 55 5675
= 5674 5676
+ 51 5
* 5678 1
+ 55 59
= 5679 5680
all 5681
spec 80 51 946
spec 5682 127 5683
spec 5677 449 5684
subst 5662 5665 5663 5673 5685
subst 5662 5663 5465 5664 5686
* 1 251
= 3507 5688
= 643 1
+ 127 51
= 2856 4248
spec 15 127 946
spec 5692 51 5693
= 1 5615
= 5615 1
+ 127 0
s 5697
+ 449 0
s 5699
= 5700 193
add0 127
law 5702
refl 5698
law 5704
subst 5701 5697 127 5703 5705
addS 127 0
law 5707
subst 5696 5698 641 5706 5708
refl 5691
law 5710
subst 5695 5691 641 5709 5711
subst 5690 5691 5659 5694 5712
refl 3476
law 5714
subst 5689 641 5659 5713 5715
subst 5658 5660 5465 5687 5716
refl 3477
law 5718
subst 5657 3476 5465 5717 5719
subst 5598 5639 5599 5656 5720
subst 5598 5599 5466 5638 5721
refl 5595
law 5723
subst 5597 3477 5466 5722 5724
= 5314 3513
spec 4824 1 4825
refl 5310
law 5728
subst 5726 8 13 5727 5729
subst 5464 5595 5467 5725 5730
subst 5464 5467 5355 5594 5731
refl 5311
law 5733
subst 5463 5310 5355 5732 5734
subst 5350 5356 5348 5462 5735
subst 5349 5311 5348 5736 5734
+ 5345 5474
+ 5361 127
+ 5360 5739
+ 17 5740
+ 5741 5477
= 5742 1
+ 5340 5344
+ 5339 5744
+ 1 5745
+ 5 5746
+ 5359 5740
+ 5358 5748
+ 5 5749
+ 17 5750
= 5751 1
+ 5 5745
+ 1 5753
+ 17 5749
+ 5 5755
= 5756 8
= 5755 1
+ 5 5744
+ 5339 5759
+ 17 5748
+ 5358 5761
= 5762 5379
+ 17 5386
+ 5359 25
= 5764 5765
+ 5 113
= 5414 5767
all 5768
spec 34 5 946
spec 5769 5340 5770
spec 5766 5344 5771
refl 5760
law 5773
subst 5763 5759 5346 5772 5774
+ 17 5379
+ 5358 25
= 5776 5777
spec 5769 5339 5770
spec 5778 5744 5779
subst 5758 5760 5347 5775 5780
refl 5754
law 5782
subst 5757 5753 5347 5781 5783
spec 5769 1 5770
spec 32 5745 5785
subst 5752 5754 5348 5784 5786
+ 5344 5474
+ 5 5788
+ 5740 5477
+ 17 5790
= 5791 25
= 5790 1
+ 5340 5343
+ 5339 5794
+ 1 5795
+ 5341 5796
+ 5359 5739
+ 5358 5798
+ 5 5799
+ 5360 5800
= 5801 1
+ 5341 5795
+ 1 5803
+ 5360 5799
+ 5 5805
= 5806 8
= 5805 1
+ 5341 5794
+ 5339 5809
+ 5360 5798
+ 5358 5811
= 5812 5379
+ 5360 5386
+ 5360 1
+ 5359 5815
= 5814 5816
+ 5399 1
+ 5 5818
= 5402 5819
all 5820
spec 34 5341 946
spec 5821 5340 5822
spec 5817 5343 5823
refl 5810
law 5825
subst 5813 5809 5744 5824 5826
+ 5360 5379
+ 5358 5815
= 5828 5829
spec 5821 5339 5822
spec 5830 5794 5831
subst 5808 5810 5745 5827 5832
refl 5804
law 5834
subst 5807 5803 5745 5833 5835
+ 5360 8
+ 5 5815
= 5837 5838
spec 5821 1 5822
spec 5839 5795 5840
subst 5802 5804 5746 5836 5841
+ 5343 5474
+ 5341 5843
+ 5739 5477
+ 5360 5845
= 5846 5815
= 5845 1
+ 5340 112
+ 5339 5849
+ 1 5850
+ 5342 5851
+ 5359 127
+ 5358 5853
+ 5 5854
+ 5361 5855
= 5856 1
+ 5342 5850
+ 1 5858
+ 5361 5854
+ 5 5860
= 5861 8
= 5860 1
+ 5342 5849
+ 5339 5864
+ 5361 5853
+ 5358 5866
= 5867 5379
+ 5361 5386
+ 5359 5395
= 5869 5870
* 112 599
+ 5872 8
+ 5872 1
+ 5 5874
= 5873 5875
all 5876
spec 34 5342 946
spec 5877 5340 5878
spec 5871 112 5879
refl 5865
law 5881
subst 5868 5864 5794 5880 5882
+ 5361 5379
+ 5358 5395
= 5884 5885
spec 5877 5339 5878
spec 5886 5849 5887
subst 5863 5865 5795 5883 5888
refl 5859
law 5890
subst 5862 5858 5795 5889 5891
+ 5361 8
+ 5 5395
= 5893 5894
spec 5877 1 5878
spec 5895 5850 5896
subst 5857 5859 5796 5892 5897
+ 112 5474
+ 5342 5899
+ 127 5477
+ 5361 5901
= 5902 5395
= 5901 1
+ 112 5473
+ 1 5905
+ 127 5476
+ 5 5907
= 5908 8
= 5907 1
+ 112 5340
+ 5339 5911
+ 127 5359
+ 5358 5913
= 5914 5379
= 128 4244
spec 15 112 946
spec 5916 5340 5917
refl 5912
law 5919
subst 5915 5911 5849 5918 5920
+ 127 5379
+ 5358 128
= 5922 5923
+ 449 8
+ 5 2856
= 5925 5926
all 5927
spec 34 112 946
spec 5928 5339 5929
spec 5924 5340 5930
subst 5910 5912 5850 5921 5931
refl 5906
law 5933
subst 5909 5905 5850 5932 5934
+ 127 8
+ 5 128
= 5936 5937
spec 5928 1 5929
spec 5938 5473 5939
subst 5904 5906 5851 5935 5940
refl 5900
law 5942
subst 5903 5899 5851 5941 5943
+ 5739 1
+ 5361 128
= 5945 5946
+ 5872 5
+ 5948 1
= 5949 5873
all 5950
spec 23 5342 946
spec 5951 112 5952
spec 5947 5474 5953
subst 5848 5900 5852 5944 5954
subst 5848 5852 5796 5898 5955
refl 5844
law 5957
subst 5847 5843 5796 5956 5958
+ 5740 1
+ 5360 5945
= 5960 5961
spec 5404 5343 5405
spec 5962 5474 5963
subst 5793 5844 5797 5959 5964
subst 5793 5797 5746 5842 5965
refl 5789
law 5967
subst 5792 5788 5746 5966 5968
+ 5741 1
+ 17 5960
= 5970 5971
spec 5416 5344 5417
spec 5972 5474 5973
subst 5743 5789 5747 5969 5974
subst 5743 5747 5348 5787 5975
+ 5345 4069
+ 5741 5328
= 5978 5970
= 5328 1
* 5466 1
* 5470 5
= 5982 1
* 5465 1
+ 55 5984
* 5469 5
+ 217 5986
= 5987 1
+ 1 5984
+ 5 5986
= 5990 8
= 5986 1
* 5338 1
+ 5993 5675
* 5357 5
* 251 5
+ 5995 5996
= 5997 1
+ 5339 5675
+ 5358 5996
= 6000 5379
* 251 1
= 6002 5688
spec 66 449 946
spec 6003 1 6004
refl 5999
law 6006
subst 6001 5675 5340 6005 6007
+ 1 5996
= 5997 6009
= 5995 1
* 127 5340
* 449 5359
= 6013 1
* 1 127
* 6015 449
* 5342 1
* 5 5675
= 6017 6018
spec 86 1 946
spec 85 127 6020
spec 6019 449 6021
* 127 1
* 6023 449
* 449 5
* 6025 251
= 6026 5688
= 5675 5340
spec 66 127 946
spec 6028 1 6029
refl 6024
law 6031
subst 6027 6023 6015 6030 6032
= 1 6026
* 6025 1
* 449 59
= 6035 6036
* 5996 1
* 251 59
= 6038 6039
all 6040
spec 86 127 946
spec 6041 1 6042
spec 6037 449 6043
subst 6034 6024 6012 6044 6032
subst 6014 6024 6016 6033 6045
subst 6014 6016 5339 6022 6046
* 127 5675
* 449 5996
= 6049 5675
refl 6048
law 6051
subst 6050 5675 5340 6005 6052
* 5357 1
* 449 6002
= 6054 6055
spec 6041 449 6042
spec 6056 1 6057
subst 6011 6048 6012 6053 6058
subst 6011 6012 5339 6047 6059
refl 5994
law 6061
subst 6010 5993 5339 6060 6062
subst 5998 5999 5473 6008 6063
* 5469 1
+ 6054 6002
= 6065 6066
* 5630 1
* 5398 1
+ 6069 59
= 6068 6070
all 6071
spec 80 5338 946
spec 6072 449 6073
spec 6067 1 6074
subst 5992 5994 5473 6064 6075
refl 5989
law 6077
subst 5991 5984 5473 6076 6078
+ 1 5986
= 5987 6080
spec 56 1 946
refl 5985
law 6083
subst 6081 55 1 6082 6084
subst 5988 5989 5474 6079 6085
* 5470 1
+ 55 6065
= 6087 6088
spec 5682 5465 5683
spec 6089 1 6090
subst 5983 5985 5474 6086 6091
= 5328 64
subst 6093 3477 5466 5722 5331
subst 5980 5981 5474 6092 6094
refl 5977
law 6096
subst 5979 4069 5474 6095 6097
+ 1 5328
= 5336 6099
= 5324 1
= 5324 4244
= 5323 1
= 5323 70
refl 5317
law 6105
subst 6104 3477 5466 5722 6106
subst 6103 5500 5352 5546 6107
refl 5318
law 6109
subst 6102 5317 5352 6108 6110
subst 6101 5382 5345 5420 6111
+ 5318 4069
refl 6113
law 6114
subst 6100 5318 5345 6112 6115
subst 5337 5977 5738 6098 6116
subst 5337 5738 5348 5976 6117
subst 5337 5348 5311 5737 6118
subst 5326 4069 17 5335 6119
subst 5316 5318 251 5322 6120
mp 5312 5313 6121
intro 6122
mp 5309 946 6123
intro 6124
gen 6125
mp 5303 946 6126
intro 6127
dne 6128
mp 5300 946 6129
intro 6130
gen 6131
mp 546 5295 6132
intro 6133
dne 6134
mp 560 5289 6135
intro 6136
intro 6137
intro 6138
gen 6139
gen 6140
gen 6141
gen 6142
gen 6143
mp 570 5282 6144
intro 6145
* 127 112
+ 6147 17
* 746 6148
+ 112 6149
= 6150 1
* 5 112
* 1 6152
* 17 112
* 1 6154
* 112 112
* 17 6156
* 1 6157
+ 17 6154
+ 5 6159
+ 6158 6160
+ 6155 6161
+ 6153 6162
+ 64 6163
* 5 6148
+ 6165 112
* 6166 641
+ 6167 17
= 1 6168
= 6168 1
+ 6158 6159
+ 6155 6171
+ 6153 6172
+ 64 6173
+ 6174 5
* 5 17
* 17 127
* 5 6177
* 112 127
* 5 6179
* 127 127
* 112 6181
* 5 6182
+ 112 6179
+ 6183 6184
+ 6180 6185
+ 6178 6186
+ 6176 6187
+ 6188 17
= 6189 1
+ 6173 5
+ 64 6191
+ 6187 17
+ 6176 6193
+ 6176 1
= 6194 6195
= 6193 1
+ 6172 5
+ 6153 6198
+ 6186 17
+ 6178 6200
+ 6178 1
= 6201 6202
= 6200 1
+ 6171 5
+ 6155 6205
+ 6185 17
+ 6180 6207
+ 6180 1
= 6208 6209
= 6207 1
+ 6159 5
+ 6158 6212
+ 6184 17
+ 6183 6214
+ 6183 1
= 6215 6216
= 6214 1
+ 5 6154
+ 17 6219
+ 112 25
+ 17 113
= 6221 6222
all 5938
spec 34 17 946
spec 6224 5 6225
spec 6223 6154 6226
+ 6154 5
+ 17 6228
+ 6179 17
+ 112 6230
= 6231 113
+ 6179 1
+ 1 6179
= 6233 6234
spec 15 6154 946
spec 6235 5 6236
refl 6229
law 6238
subst 6232 6228 6219 6237 6239
+ 6184 1
+ 112 6233
= 6241 6242
+ 2946 1
= 6244 5936
all 6245
spec 23 17 946
spec 6246 6154 6247
spec 6243 5 6248
subst 6218 6229 6220 6240 6249
subst 6218 6220 6160 6227 6250
refl 6213
law 6252
subst 6217 6212 6160 6251 6253
+ 6185 1
+ 6183 6241
= 6255 6256
* 449 449
* 127 6258
* 17 6259
+ 6260 5
+ 6261 1
+ 6260 8
= 6262 6263
all 6264
spec 23 6158 946
spec 6265 6159 6266
spec 6257 5 6267
subst 6211 6213 6161 6254 6268
refl 6206
law 6270
subst 6210 6205 6161 6269 6271
+ 6186 1
+ 6180 6255
= 6273 6274
* 17 5338
+ 6276 5
+ 6277 1
+ 6276 8
= 6278 6279
all 6280
spec 23 6155 946
spec 6281 6171 6282
spec 6275 5 6283
subst 6204 6206 6162 6272 6284
refl 6199
law 6286
subst 6203 6198 6162 6285 6287
+ 6187 1
+ 6178 6273
= 6289 6290
* 112 449
* 17 6292
+ 6293 5
+ 6294 1
+ 6293 8
= 6295 6296
all 6297
spec 23 6153 946
spec 6298 6172 6299
spec 6291 5 6300
subst 6197 6199 6163 6288 6301
refl 6192
law 6303
subst 6196 6191 6163 6302 6304
+ 6188 1
+ 6176 6289
= 6306 6307
+ 6228 1
+ 6154 8
= 6309 6310
all 6311
spec 23 64 946
spec 6312 6173 6313
spec 6308 5 6314
subst 6190 6192 6164 6305 6315
= 6168 42
= 6167 1
+ 6155 17
+ 64 6319
+ 51 112
* 6320 6321
+ 6180 112
+ 6176 6323
* 6324 5659
= 6325 1
+ 64 6153
+ 6327 6172
+ 6176 6178
+ 6329 1
+ 6176 6202
= 6330 6331
spec 6312 6153 6313
spec 6332 6172 6333
* 64 6321
* 6319 6321
+ 6335 6336
* 6176 5659
* 6323 5659
+ 6338 6339
= 6340 1
+ 6327 6336
+ 6329 6339
= 6343 6330
= 6339 1
+ 6155 6158
+ 6346 6159
+ 6180 6183
+ 6348 1
+ 6180 6216
= 6349 6350
spec 6281 6158 6282
spec 6351 6159 6352
* 6155 6321
* 17 6321
+ 6354 6355
* 6180 5659
* 112 5659
+ 6357 6358
= 6359 1
+ 6346 6355
+ 6348 6358
= 6362 6349
= 6358 1
+ 5513 6154
* 112 51
+ 6366 6179
= 6367 6234
spec 53 17 946
refl 6365
law 6370
subst 6368 5513 17 6369 6371
* 112 216
+ 6366 338
= 6373 6374
* 127 8
* 127 5
+ 6377 6023
= 6376 6378
all 6379
spec 74 17 946
spec 6380 51 6381
spec 6375 112 6382
subst 6364 6365 6159 6372 6383
refl 6361
law 6385
subst 6363 6355 6159 6384 6386
+ 1 6358
= 6359 6388
= 6357 1
* 6155 51
* 6155 112
+ 6391 6392
* 6180 51
* 6180 127
+ 6394 6395
= 6396 1
+ 6155 6392
+ 6180 6395
= 6399 6209
= 6395 1
* 6154 112
* 1 6402
* 6179 127
* 5 6404
= 6405 59
* 6179 1
* 112 6023
= 6407 6408
* 6377 1
* 127 59
= 6410 6411
all 6412
spec 86 17 946
spec 6413 112 6414
spec 6409 112 6415
refl 6403
law 6417
subst 6406 6402 6157 6416 6418
* 6180 1
* 5 6407
= 6420 6421
spec 85 6154 6020
spec 6422 112 6423
subst 6401 6403 6158 6419 6424
refl 6398
law 6426
subst 6400 6392 6158 6425 6427
+ 1 6395
= 6396 6429
spec 53 6155 946
refl 6393
law 6432
subst 6430 6391 6155 6431 6433
subst 6397 6398 6346 6428 6434
* 6180 216
+ 6394 6420
= 6436 6437
* 6276 8
* 6276 5
* 6276 1
+ 6440 6441
= 6439 6442
all 6443
spec 74 6155 946
spec 6444 51 6445
spec 6438 112 6446
subst 6390 6393 6346 6435 6447
refl 6356
law 6449
subst 6389 6354 6346 6448 6450
subst 6360 6361 6347 6387 6451
* 6323 1
+ 6420 338
= 6453 6454
* 6277 1
+ 6441 59
= 6456 6457
all 6458
spec 80 6155 946
spec 6459 17 6460
spec 6455 6321 6461
subst 6345 6356 6347 6452 6462
subst 6345 6347 6172 6353 6463
refl 6342
law 6465
subst 6344 6336 6172 6464 6466
+ 1 6339
= 6340 6468
= 6338 1
* 64 51
* 64 112
+ 6471 6472
* 6176 51
* 6176 127
+ 6474 6475
= 6476 1
+ 64 6472
+ 6176 6475
= 6479 6195
* 6176 1
* 5 70
= 6481 6482
spec 85 5 6020
spec 6483 112 6484
refl 6478
law 6486
subst 6480 6472 6153 6485 6487
+ 1 6475
= 6476 6489
spec 53 64 946
refl 6473
law 6492
subst 6490 6471 64 6491 6493
subst 6477 6478 6327 6488 6494
* 6176 216
+ 6474 6481
= 6496 6497
* 6154 8
* 6154 5
* 6154 1
+ 6500 6501
= 6499 6502
all 6503
spec 74 64 946
spec 6504 51 6505
spec 6498 112 6506
subst 6470 6473 6327 6495 6507
refl 6337
law 6509
subst 6469 6335 6327 6508 6510
subst 6341 6342 6328 6467 6511
* 6324 1
+ 6481 6453
= 6513 6514
* 6228 1
+ 6501 59
= 6516 6517
all 6518
spec 80 64 946
spec 6519 6319 6520
spec 6515 6321 6521
subst 6326 6337 6328 6512 6522
subst 6326 6328 6174 6334 6523
* 6320 383
* 6324 641
= 6526 6513
= 641 1
+ 112 51
spec 5916 51 5917
= 1 5691
= 5691 1
+ 112 0
s 6533
= 5698 193
add0 112
law 6536
refl 6534
law 6538
subst 6535 6533 112 6537 6539
addS 112 0
law 6541
subst 6532 6534 383 6540 6542
refl 6529
law 6544
subst 6531 6529 383 6543 6545
subst 6528 6529 6321 6530 6546
refl 6525
law 6548
subst 6527 383 6321 6547 6549
* 1 641
= 6167 6551
= 6166 1
+ 64 6155
+ 6554 17
+ 6176 6180
+ 6556 1
+ 6176 6209
= 6557 6558
spec 6312 6155 6313
spec 6559 17 6560
= 6166 3147
= 6165 1
* 1 6219
* 5 25
+ 6176 59
= 6565 6566
spec 73 5 5564
spec 6567 6154 6568
= 6165 59
= 6148 1
= 6148 42
= 6023 6015
spec 66 112 946
spec 6573 17 6574
refl 526
law 6576
subst 6572 433 6154 6575 6577
subst 6571 6228 6219 6237 6578
refl 529
law 6580
subst 6570 526 6219 6579 6581
subst 6563 6564 6554 6569 6582
refl 530
law 6584
subst 6562 529 6554 6583 6585
subst 6553 6555 6320 6561 6586
refl 531
law 6588
subst 6552 530 6320 6587 6589
subst 6318 6525 6322 6550 6590
subst 6318 6322 6174 6524 6591
refl 532
law 6593
subst 6317 531 6174 6592 6594
subst 6170 6175 6164 6316 6595
subst 6169 532 6164 6596 6594
+ 6158 6219
+ 6155 6598
+ 6153 6599
+ 64 6600
+ 17 6601
+ 17 6179
+ 6183 6603
+ 6180 6604
+ 6178 6605
+ 6176 6606
+ 112 6607
= 6608 1
+ 17 6600
+ 64 6610
+ 112 6606
+ 6176 6612
= 6613 6195
= 6612 1
+ 17 6599
+ 6153 6616
+ 112 6605
+ 6178 6618
= 6619 6202
= 6618 1
+ 17 6598
+ 6155 6622
+ 112 6604
+ 6180 6624
= 6625 6209
= 6624 1
+ 6158 6220
+ 112 6603
+ 6183 6629
= 6630 6216
refl 6628
law 6632
subst 6631 6220 6160 6227 6633
+ 112 6216
+ 6183 113
= 6635 6636
spec 6224 6158 6225
spec 6637 6219 6638
subst 6627 6628 6161 6634 6639
refl 6623
law 6641
subst 6626 6622 6161 6640 6642
+ 112 6209
+ 6180 113
= 6644 6645
spec 6224 6155 6225
spec 6646 6598 6647
subst 6621 6623 6162 6643 6648
refl 6617
law 6650
subst 6620 6616 6162 6649 6651
+ 112 6202
+ 6178 113
= 6653 6654
spec 6224 6153 6225
spec 6655 6599 6656
subst 6615 6617 6163 6652 6657
refl 6611
law 6659
subst 6614 6610 6163 6658 6660
+ 112 6195
+ 6176 113
= 6662 6663
spec 6224 64 6225
spec 6664 6600 6665
subst 6609 6611 6164 6661 6666
= 6150 113
= 6149 1
* 1 112
+ 1 6670
+ 51 6671
* 6672 6219
* 5 127
+ 5 6674
+ 51 6675
* 6676 6603
= 6677 1
+ 6153 6346
+ 64 6679
+ 6219 6680
+ 6178 6348
+ 6176 6682
+ 6603 6683
= 6684 1
+ 6158 6154
+ 6155 6686
+ 6153 6687
+ 64 6688
+ 5 6689
+ 6183 6179
+ 6180 6691
+ 6178 6692
+ 6176 6693
+ 17 6694
= 6695 1
+ 5 6688
+ 64 6697
+ 17 6693
+ 6176 6699
= 6700 6195
= 6699 1
+ 5 6687
+ 6153 6703
+ 17 6692
+ 6178 6705
= 6706 6202
= 6705 1
+ 5 6686
+ 6155 6709
+ 17 6691
+ 6180 6711
= 6712 6209
+ 17 6216
+ 6183 25
= 6714 6715
spec 5769 6158 5770
spec 6716 6154 6717
refl 6710
law 6719
subst 6713 6709 6598 6718 6720
+ 17 6209
+ 6180 25
= 6722 6723
spec 5769 6155 5770
spec 6724 6686 6725
subst 6708 6710 6599 6721 6726
refl 6704
law 6728
subst 6707 6703 6599 6727 6729
+ 17 6202
+ 6178 25
= 6731 6732
spec 5769 6153 5770
spec 6733 6687 6734
subst 6702 6704 6600 6730 6735
refl 6698
law 6737
subst 6701 6697 6600 6736 6738
+ 17 6195
+ 6176 25
= 6740 6741
spec 5769 64 5770
spec 6742 6688 6743
subst 6696 6698 6601 6739 6744
+ 6154 6680
+ 5 6746
+ 6179 6683
+ 17 6748
= 6749 25
= 6748 1
+ 6154 6679
+ 64 6752
+ 6179 6682
+ 6176 6754
= 6755 6195
= 6754 1
+ 6154 6346
+ 6153 6758
+ 6179 6348
+ 6178 6760
= 6761 6202
= 6760 1
+ 6154 6158
+ 6155 6764
+ 6179 6183
+ 6180 6766
= 6767 6209
spec 6235 6158 6236
refl 6765
law 6770
subst 6768 6764 6686 6769 6771
+ 6179 6209
+ 6180 6233
= 6773 6774
+ 5338 8
+ 5338 1
+ 5 6777
= 6776 6778
all 6779
spec 34 6154 946
spec 6780 6155 6781
spec 6775 6158 6782
subst 6763 6765 6687 6772 6783
refl 6759
law 6785
subst 6762 6758 6687 6784 6786
+ 6179 6202
+ 6178 6233
= 6788 6789
spec 6780 6153 6781
spec 6790 6346 6791
subst 6757 6759 6688 6787 6792
refl 6753
law 6794
subst 6756 6752 6688 6793 6795
+ 6179 6195
+ 6176 6233
= 6797 6798
spec 6780 64 6781
spec 6799 6679 6800
subst 6751 6753 6689 6796 6801
refl 6747
law 6803
subst 6750 6746 6689 6802 6804
+ 6603 1
+ 17 6233
= 6806 6807
spec 5416 6154 5417
spec 6808 6680 6809
subst 6685 6747 6690 6805 6810
subst 6685 6690 6601 6745 6811
* 51 6219
* 6671 6219
+ 6813 6814
* 51 6603
* 6675 6603
+ 6816 6817
= 6818 1
+ 6219 6814
+ 6603 6817
= 6821 6806
= 6817 1
+ 6153 6158
+ 6554 6824
+ 6178 6183
+ 6556 6826
= 6827 1
+ 6155 6824
+ 64 6829
+ 6180 6826
+ 6176 6831
= 6832 6195
+ 6180 6202
+ 6178 6209
= 6834 6835
+ 6276 1
+ 5 6837
= 6279 6838
all 6839
spec 34 6155 946
spec 6840 6153 6841
spec 6836 6158 6842
refl 6830
law 6844
subst 6833 6829 6679 6843 6845
spec 6559 6824 6560
subst 6828 6830 6680 6846 6847
* 6670 6219
+ 6564 6849
* 5 6603
* 6674 6603
+ 6851 6852
= 6853 1
+ 6554 6849
+ 6556 6852
= 6856 6557
= 6852 1
* 6670 5
* 6670 6154
+ 6859 6860
* 6674 17
* 6674 6179
+ 6862 6863
= 6864 1
+ 6153 6860
+ 6178 6863
= 6867 6202
= 6863 1
* 112 6154
* 1 6870
* 127 6179
* 5 6872
= 6873 59
= 6872 1
* 433 112
* 6147 127
= 6877 6015
refl 6876
law 6879
subst 6878 433 6154 6575 6880
= 1 6877
* 6147 1
* 127 338
= 6883 6884
all 6037
spec 86 112 946
spec 6886 17 6887
spec 6885 112 6888
subst 6882 6876 6870 6889 6880
subst 6875 6876 6402 6881 6890
subst 6875 6402 6157 6416 6891
refl 6871
law 6893
subst 6874 6870 6157 6892 6894
* 6674 1
* 5 6023
= 6896 6897
spec 85 112 6020
spec 6898 6154 6899
subst 6869 6871 6158 6895 6900
refl 6866
law 6902
subst 6868 6860 6158 6901 6903
+ 1 6863
= 6864 6905
= 6862 1
* 1 148
* 5 146
= 6909 59
spec 6573 5 6574
refl 6908
law 6912
subst 6910 148 6152 6911 6913
spec 6898 5 6899
subst 6907 6908 6153 6914 6915
refl 6861
law 6917
subst 6906 6859 6153 6916 6918
subst 6865 6866 6824 6904 6919
* 6674 25
+ 6862 6896
= 6921 6922
* 17 449
* 6924 8
* 6924 5
* 6924 1
+ 6926 6927
= 6925 6928
all 6929
spec 74 6670 946
spec 6930 5 6931
spec 6923 6154 6932
subst 6858 6861 6824 6920 6933
refl 6855
law 6935
subst 6857 6849 6824 6934 6936
+ 1 6852
= 6853 6938
refl 6850
law 6940
subst 6939 6564 6554 6569 6941
subst 6854 6855 6825 6937 6942
* 6675 1
+ 59 6896
= 6944 6945
spec 79 6670 5590
spec 6946 6219 6947
subst 6823 6850 6825 6943 6948
subst 6823 6825 6680 6848 6949
refl 6820
law 6951
subst 6822 6814 6680 6950 6952
+ 1 6817
= 6818 6954
= 6816 1
* 51 6154
+ 217 6957
* 51 6179
+ 1572 6959
= 6960 1
+ 5 6957
+ 17 6959
= 6963 25
spec 56 6154 946
refl 6962
law 6966
subst 6964 6957 6154 6965 6967
+ 1 6959
= 6960 6969
spec 56 5 946
refl 6958
law 6972
subst 6970 217 5 6971 6973
subst 6961 6962 6219 6968 6974
* 51 25
+ 1572 55
= 6976 6977
* 51 8
+ 217 55
= 6979 6980
all 6981
spec 74 51 946
spec 6982 5 6983
spec 6978 6154 6984
subst 6956 6958 6219 6975 6985
refl 6815
law 6987
subst 6955 6813 6219 6986 6988
subst 6819 6820 6681 6953 6989
* 6676 1
+ 55 6944
= 6991 6992
spec 5682 6671 5683
spec 6993 6219 6994
subst 6678 6815 6681 6990 6995
subst 6678 6681 6601 6812 6996
* 6672 526
* 6676 6148
= 6999 6991
refl 6998
law 7001
subst 7000 526 6219 6579 7002
* 1 6148
= 6149 7004
= 746 1
+ 6671 51
+ 6675 51
= 7008 1
+ 51 6670
+ 1 7010
+ 5 216
+ 51 8
= 7012 7013
spec 34 1 946
spec 33 51 7015
spec 7014 6670 7016
+ 6670 51
+ 1 7018
+ 6674 51
+ 5 7020
= 7021 8
+ 6674 1
+ 1 6674
= 7023 7024
spec 15 6670 946
spec 7025 51 7026
refl 7019
law 7028
subst 7022 7018 7010 7027 7029
+ 6675 1
+ 5 7023
= 7031 7032
spec 22 6670 5459
spec 7033 51 7034
subst 7009 7019 7011 7030 7035
subst 7009 7011 6672 7017 7036
s 6671
= 1 7008
+ 6671 0
s 7040
+ 6675 0
s 7042
= 7043 193
add0 6671
law 7045
refl 7041
law 7047
subst 7044 7040 6671 7046 7048
addS 6671 0
law 7050
subst 7009 7041 7038 7049 7051
refl 7007
law 7053
subst 7039 7007 7038 7052 7054
= 746 193
= 648 1
* 6321 1
* 5659 5
= 7059 1
+ 55 338
+ 217 6377
= 7062 1
+ 1 338
+ 5 6377
= 7065 8
spec 6573 1 6574
refl 7064
law 7068
subst 7066 338 6670 7067 7069
+ 1 6377
= 7062 7071
refl 7061
law 7073
subst 7072 55 1 6082 7074
subst 7063 7064 6671 7070 7075
* 5659 1
+ 55 6023
= 7077 7078
spec 5682 112 5683
spec 7079 1 7080
subst 7060 7061 6671 7076 7081
= 648 64
refl 388
law 7084
subst 7083 383 6321 6547 7085
subst 7057 7058 6671 7082 7086
refl 525
law 7088
subst 7056 388 6671 7087 7089
subst 7006 7038 7007 7055 7090
subst 7006 7007 6672 7037 7091
refl 527
law 7093
subst 7005 525 6672 7092 7094
subst 6669 6998 6673 7003 7095
subst 6669 6673 6601 6997 7096
refl 528
law 7098
subst 6668 527 6601 7097 7099
subst 6151 6602 6164 6667 7100
subst 6151 6164 532 6597 7101
gen 7102
gen 7103
gen 7104
gen 7105
mp 537 6146 7106
intro 7107
imp 504 4855
all 7109
imp 7110 89
all 7111
imp 7112 89
imp 204 7113
all 7114
spec 7114 1 946
spec 92 1 946
mp 92 7116 7117
intro 7118
imp 387 4855
all 7120
imp 7121 89
all 7122
imp 7123 89
imp 464 7124
imp 7114 7125
all 7126
= 7 0
imp 7128 89
all 7129
imp 7130 89
imp 7131 515
all 7132
imp 7133 89
all 7134
imp 7135 89
imp 97 7136
ind 7114
* 6 112
s 7139
* 7140 1
* 237 0
s 7142
= 7141 7143
imp 7144 89
all 7145
imp 7146 89
imp 7131 7147
all 7148
spec 7134 0 946
spec 181 1 946
imp 97 186
imp 235 7152
= 745 17
imp 7154 89
all 7155
imp 7156 89
imp 108 1665
imp 7157 7158
all 7159
spec 125 193 946
spec 7160 0 7161
spec 7153 1 7162
mp 7131 7163 946
spec 97 1 946
mp 97 7164 7165
mp 180 7151 7166
intro 7167
dne 7168
intro 7169
gen 7170
mp 7149 7150 7171
intro 7172
intro 7173
mp 7137 7138 7174
spec 4028 5 4029
mp 102 7176 4031
mp 464 7177 946
mp 204 946 7178
= 7 641
imp 7180 89
all 7181
imp 7182 89
* 3508 17
s 7184
= 4865 7185
imp 7186 89
all 7187
imp 7188 89
imp 7183 7189
all 7190
imp 7191 89
all 7192
imp 7193 89
* 469 5
= 7195 5077
imp 7196 89
all 7197
imp 7198 89
imp 7199 89
all 7200
= 113 112
imp 7202 89
all 7203
imp 7204 89
* 594 5
= 7206 5088
imp 7207 89
all 7208
imp 7209 89
imp 7210 89
all 7211
imp 7212 89
imp 4846 7213
imp 5016 7214
imp 3506 7215
imp 3503 7216
imp 3031 959
imp 329 7218
all 7219
* 765 5
s 5113
= 7221 7222
imp 7223 89
all 7224
imp 7225 89
imp 7226 89
all 7227
imp 7228 89
imp 464 7229
imp 3633 7230
imp 7220 7231
imp 3552 7232
all 7233
= 216 599
imp 7235 89
all 7236
imp 7237 89
imp 448 841
imp 329 7239
all 7240
* 798 5
* 2700 1
s 7243
= 7242 7244
imp 7245 89
all 7246
imp 7247 89
imp 7248 89
all 7249
imp 7250 89
imp 464 7251
imp 460 7252
imp 7241 7253
imp 7238 7254
all 7255
all 7256
spec 485 112 946
spec 7257 17 7258
spec 7234 17 7259
spec 7217 5 7260
mp 444 7261 946
mp 456 7262 946
spec 92 17 946
mp 7205 7263 7264
mp 820 7265 946
= 7 643
imp 7267 89
all 7268
imp 7269 89
* 5218 17
s 7271
= 5250 7272
imp 7273 89
all 7274
imp 7275 89
imp 7270 7276
all 7277
imp 7278 89
all 7279
imp 7280 89
= 7 869
imp 7282 89
all 7283
imp 7284 89
* 3777 1
* 3808 17
s 7287
= 7286 7288
imp 7289 89
all 7290
imp 7291 89
imp 7285 7292
all 7293
imp 7294 89
all 7295
imp 7296 89
* 127 7272
+ 7298 17
* 5218 7299
s 7300
= 5250 7301
imp 7302 89
all 7303
imp 7304 89
imp 7270 7305
all 7306
* 17 5077
+ 7308 1
spec 7295 7309 946
* 798 1
= 7311 5
imp 7312 89
all 7313
imp 7314 89
s 5328
* 4914 7316
* 112 7316
+ 7318 5
* 3508 7319
s 7320
= 1 7301
* 5218 1
s 7323
* 127 7324
+ 7325 1
* 5218 7326
s 7327
* 5220 7324
= 7328 7329
* 3808 1
s 7331
* 5 7332
+ 7333 1
* 3808 7334
s 7335
* 3808 5
s 7337
* 7338 7332
= 7336 7339
all 7340
spec 496 3508 946
spec 7341 112 7342
spec 7330 5 7343
refl 7321
law 7345
subst 7322 7321 7317 7344 7346
= 1 127
imp 7348 89
* 5220 7272
= 5250 7350
imp 7351 89
all 7352
imp 7353 89
* 3808 449
s 7355
= 7311 7356
imp 7357 89
all 7358
imp 7359 89
* 7356 5
= 7311 7361
imp 7362 89
all 7363
imp 7364 89
imp 7360 7365
= 5170 17
imp 7367 89
all 7368
imp 7369 89
= 5170 69
imp 7371 89
all 7372
imp 7373 89
imp 7370 7374
all 7375
* 193 251
s 7377
spec 349 7378 946
spec 7376 4914 7379
spec 7366 7316 7380
= 7 449
imp 7382 89
all 7383
imp 7384 89
= 7286 7356
imp 7386 89
all 7387
imp 7388 89
imp 5247 7389
spec 7390 1 946
spec 209 127 4798
spec 352 1 946
spec 351 127 7393
mp 7270 7394 946
mp 2864 7392 7395
mp 7349 7396 946
mp 7385 7391 7397
mp 5254 7381 7398
mp 7354 946 7399
intro 7400
* 3808 112
s 7402
* 7356 7403
= 7286 7404
imp 7405 89
all 7406
imp 7407 89
subst 4264 1 127 946 4387
* 869 770
s 7410
* 7411 1
= 7412 5
imp 7413 89
all 7414
imp 7415 89
* 7316 4914
= 1 7350
* 5220 1
* 1 5220
= 7419 7420
spec 66 4914 946
spec 7421 7316 7422
refl 7317
law 7424
subst 7418 7317 7417 7423 7425
* 2670 1
= 7427 7272
imp 7428 89
all 7429
imp 7430 89
= 7412 7403
imp 7432 89
all 7433
imp 7434 89
* 7403 5
= 7412 7436
imp 7437 89
all 7438
imp 7439 89
imp 7435 7440
* 1005 803
s 7442
* 7443 1
= 7444 17
imp 7445 89
all 7446
imp 7447 89
= 7444 69
imp 7449 89
all 7450
imp 7451 89
imp 7448 7452
all 7453
spec 349 2641 946
spec 7454 7316 7455
spec 7441 4914 7456
* 2641 17
= 7458 7316
spec 7429 17 946
mp 7459 7460 946
intro 7461
mp 7431 7457 7462
subst 7416 7417 7317 7426 7463
subst 7408 127 1 7409 7464
mp 7354 946 7465
intro 7466
mp 7349 7401 7467
intro 7468
dne 7469
subst 7315 7317 7321 7347 7470
intro 7471
gen 7472
mp 7307 7310 7473
intro 7474
mp 7297 946 7475
intro 7476
gen 7477
mp 7198 946 7478
intro 7479
dne 7480
mp 7281 946 7481
intro 7482
gen 7483
mp 7201 7266 7484
intro 7485
dne 7486
mp 7194 946 7487
intro 7488
gen 7489
mp 7112 7179 7490
intro 7491
dne 7492
intro 7493
intro 7494
gen 7495
mp 7127 7175 7496
mp 7115 7119 7497
intro 7498
intro 7499
gen 7500
gen 7501
mp 524 7108 7502
intro 7503
s 148
* 17 7505
+ 7506 5
* 112 7507
s 7508
= 7509 1
* 17 17
* 5 7511
* 1 7512
* 1 17
+ 7514 6176
+ 7513 7515
+ 51 7516
s 433
* 7518 7505
= 1 7519
= 7519 1
+ 51 6176
+ 51 7514
* 7522 7523
+ 51 6154
+ 51 6152
* 7525 7526
= 7527 1
+ 7513 6176
+ 7523 7529
* 5 6157
+ 7531 6154
+ 7526 7532
= 7533 1
+ 7514 7529
+ 51 7535
+ 6152 7532
+ 51 7537
= 7538 216
+ 7531 1
+ 6152 7540
+ 6152 1
+ 7531 7542
= 7541 7543
+ 6177 8
+ 6177 1
+ 5 7546
= 7545 7547
all 7548
spec 34 7514 946
spec 7549 7513 7550
spec 7544 6176 7551
refl 7536
law 7553
subst 7539 7535 7516 7552 7554
+ 7526 1
+ 51 7542
= 7556 7557
+ 5678 1
= 7559 7013
all 7560
spec 23 51 946
spec 7561 7514 7562
spec 7558 7529 7563
subst 7534 7536 7517 7555 7564
* 51 7523
* 6176 7523
+ 7566 7567
* 51 7526
* 6154 7526
+ 7569 7570
= 7571 1
+ 7523 7567
+ 7526 7570
= 7574 7556
= 7570 1
+ 6176 7513
+ 6154 1
+ 1 6154
= 7578 7579
spec 15 6176 946
spec 7580 7513 7581
* 6176 7514
+ 6474 7583
* 6154 51
* 6154 6152
+ 7585 7586
= 7587 1
+ 6176 7583
+ 6154 7586
= 7590 7578
= 7586 1
* 1 7511
* 5 7593
* 5 6156
* 17 7595
= 7596 1
* 64 7511
spec 6483 7511 6484
* 59 7511
* 69 6156
* 1 6156
= 7601 7602
= 70 7514
spec 66 5 946
spec 7604 1 7605
refl 7600
law 7607
subst 7603 59 64 7606 7608
= 1 7601
* 148 1
* 112 59
= 7611 7612
all 7613
spec 86 5 946
spec 7614 1 7615
spec 84 7511 7616
subst 7610 7600 7594 7617 7608
subst 7597 7600 7598 7609 7618
subst 7597 7598 7513 7599 7619
* 17 7514
* 5 7621
* 112 6152
* 17 7623
= 7624 70
= 7623 1
* 7514 17
* 6152 1
* 5 338
= 7628 7629
spec 85 17 6020
spec 7630 17 7631
* 70 17
* 148 112
= 7634 6670
= 338 6670
spec 66 17 946
spec 7636 1 7637
refl 7633
law 7639
subst 7635 70 7514 7638 7640
= 1 7634
spec 6413 1 6414
spec 7613 17 7643
subst 7642 7633 7621 7644 7640
subst 7626 7633 7627 7641 7645
subst 7626 7627 7593 7632 7646
refl 7622
law 7648
subst 7625 7621 7593 7647 7649
* 17 338
= 6501 7651
spec 7614 17 7615
spec 7652 7514 7653
subst 7592 7622 7594 7650 7654
subst 7592 7594 7513 7620 7655
refl 7589
law 7657
subst 7591 7583 7513 7656 7658
+ 1 7586
= 7587 7660
spec 53 6176 946
refl 7584
law 7663
subst 7661 6474 6176 7662 7664
subst 7588 7589 7577 7659 7665
* 6154 216
+ 7585 6501
= 7667 7668
* 6179 8
* 6179 5
+ 7671 6407
= 7670 7672
all 7673
spec 74 6176 946
spec 7674 51 7675
spec 7669 7514 7676
subst 7576 7584 7577 7666 7677
subst 7576 7577 7529 7582 7678
refl 7573
law 7680
subst 7575 7567 7529 7679 7681
+ 1 7570
= 7571 7683
= 7569 1
* 51 51
* 51 7514
+ 7686 7687
* 51 6152
+ 7686 7689
= 7690 1
+ 51 7687
+ 51 7689
= 7693 216
spec 56 7514 946
refl 7692
law 7696
subst 7694 7687 7514 7695 7697
+ 1 7689
= 7690 7699
spec 56 51 946
refl 7688
law 7702
subst 7700 7686 51 7701 7703
subst 7691 7692 7523 7698 7704
* 51 216
+ 7686 55
= 7706 7707
spec 6982 51 6983
spec 7708 7514 7709
subst 7685 7688 7523 7705 7710
refl 7568
law 7712
subst 7684 7566 7523 7711 7713
subst 7572 7573 7530 7682 7714
* 7525 1
+ 55 6501
= 7716 7717
spec 5682 6176 5683
spec 7718 7523 7719
subst 7528 7568 7530 7715 7720
subst 7528 7530 7517 7565 7721
* 7522 487
* 7525 7505
= 7724 7716
= 7505 1
+ 7514 51
+ 1 6152
= 7542 7728
spec 15 7514 946
spec 7729 51 7730
s 7514
+ 6152 51
= 1 7733
= 7733 1
+ 7514 0
s 7736
+ 6152 0
s 7738
= 7739 193
add0 7514
law 7741
refl 7737
law 7743
subst 7740 7736 7514 7742 7744
addS 7514 0
law 7746
subst 7735 7737 7732 7745 7747
refl 7727
law 7749
subst 7734 7727 7732 7748 7750
= 7505 193
refl 487
law 7753
subst 7752 70 7514 7638 7754
subst 7726 7732 7727 7751 7755
subst 7726 7727 7523 7731 7756
refl 7723
law 7758
subst 7725 487 7523 7757 7759
* 1 7505
= 7519 7761
= 7518 1
+ 6176 51
spec 7580 51 7581
s 6176
+ 6154 51
= 1 7767
= 7767 1
+ 6176 0
s 7770
+ 6154 0
s 7772
= 7773 193
add0 6176
law 7775
refl 7771
law 7777
subst 7774 7770 6176 7776 7778
addS 6176 0
law 7780
subst 7769 7771 7766 7779 7781
refl 7764
law 7783
subst 7768 7764 7766 7782 7784
= 7518 193
spec 7636 5 7637
refl 492
law 7788
subst 7786 69 6176 7787 7789
subst 7763 7766 7764 7785 7790
subst 7763 7764 7522 7765 7791
refl 493
law 7793
subst 7762 492 7522 7792 7794
subst 7521 7723 7524 7760 7795
subst 7521 7524 7517 7722 7796
subst 7520 493 7517 7797 7794
+ 7516 51
+ 6152 6154
+ 7531 7800
+ 7801 51
= 7802 1
+ 51 7515
+ 7513 7804
+ 7531 216
+ 51 7540
= 7806 7807
* 17 6182
+ 7809 8
+ 7809 1
+ 5 7811
= 7810 7812
all 7813
spec 34 7513 946
spec 7814 51 7815
spec 7808 7515 7816
+ 7515 51
+ 7513 7818
+ 7800 51
+ 7531 7820
= 7821 7540
= 7820 1
+ 7514 7522
+ 6152 216
= 7825 7557
spec 7549 51 7550
spec 7826 6176 7827
+ 7514 7764
+ 6152 7767
= 7830 7542
refl 7829
law 7832
subst 7831 7764 7522 7765 7833
+ 7800 1
+ 6152 7578
= 7835 7836
+ 6177 5
+ 7838 1
= 7839 7545
all 7840
spec 23 7514 946
spec 7841 6176 7842
spec 7837 51 7843
subst 7823 7829 7824 7834 7844
subst 7823 7824 7804 7828 7845
refl 7819
law 7847
subst 7822 7818 7804 7846 7848
+ 7801 1
+ 7531 7835
= 7850 7851
+ 7809 5
+ 7853 1
= 7854 7810
all 7855
spec 23 7513 946
spec 7856 7515 7857
spec 7852 51 7858
subst 7803 7819 7805 7849 7859
subst 7803 7805 7517 7817 7860
s 7516
= 1 7802
+ 7516 0
s 7864
+ 7801 0
s 7866
= 7867 193
add0 7516
law 7869
refl 7865
law 7871
subst 7868 7864 7516 7870 7872
addS 7516 0
law 7874
subst 7803 7865 7862 7873 7875
refl 7799
law 7877
subst 7863 7799 7862 7876 7878
= 7509 193
= 7508 1
* 1 6176
+ 7882 5
+ 1 7883
* 17 7884
* 5 6154
+ 7886 17
+ 5 7887
* 112 7888
= 7889 1
* 17 7883
+ 70 7891
* 112 7887
+ 148 7893
= 7894 1
+ 7514 7891
+ 6152 7893
= 7897 7542
= 7893 1
* 17 7882
+ 7900 69
* 112 7886
+ 7902 433
= 7903 1
+ 7513 69
+ 7531 433
= 7906 7540
refl 7905
law 7908
subst 7907 69 6176 7787 7909
+ 1 433
= 7903 7911
= 7902 1
* 17 6176
* 1 7914
* 5 6870
= 7916 59
= 6870 1
* 6176 17
spec 7652 17 7653
* 69 17
= 6876 6670
refl 7921
law 7923
subst 7922 69 6176 7787 7924
= 1 6876
* 433 1
* 112 70
= 7927 7928
spec 6413 5 6414
spec 7929 17 7930
subst 7926 7921 7914 7931 7924
subst 7918 7921 7919 7925 7932
subst 7918 7919 7512 7920 7933
refl 7915
law 7935
subst 7917 7914 7512 7934 7936
* 7514 6176
spec 7630 6176 7631
* 70 6176
* 148 6154
= 7941 6155
refl 7940
law 7943
subst 7942 70 7514 7638 7944
= 1 7941
spec 7613 6176 7643
subst 7946 7940 7900 7947 7944
subst 7913 7940 7938 7945 7948
subst 7913 7938 7915 7939 7949
subst 7913 7915 7513 7937 7950
refl 7901
law 7952
subst 7912 7900 7513 7951 7953
subst 7904 7905 7529 7910 7954
+ 7886 1
* 112 7956
+ 7902 338
= 7957 7958
spec 6380 7882 6381
spec 7959 5 7960
subst 7899 7901 7529 7955 7961
refl 7896
law 7963
subst 7898 7891 7529 7962 7964
+ 1 7893
= 7894 7966
refl 7892
law 7968
subst 7967 70 7514 7638 7969
subst 7895 7896 7535 7965 7970
spec 6380 1 6381
spec 5526 7883 7972
subst 7890 7892 7535 7971 7973
subst 7890 7535 7516 7552 7974
= 7508 338
= 7507 1
+ 7883 1
+ 7887 5
= 7979 1
+ 7882 13
+ 7886 8
+ 5 7956
= 7982 7983
* 17 6179
+ 7985 8
+ 7985 1
+ 5 7987
= 7986 7988
all 7989
spec 34 7882 946
spec 7990 1 7991
spec 7984 5 7992
+ 7882 8
+ 7886 18
= 7995 7956
refl 7994
law 7997
subst 7996 8 13 5727 7998
+ 7887 1
+ 7886 25
= 8000 8001
+ 7985 5
+ 8003 1
= 8004 7986
all 8005
spec 23 7882 946
spec 8006 5 8007
spec 8002 1 8008
subst 7980 7994 7981 7999 8009
subst 7980 7981 7884 7993 8010
= 7507 13
= 7506 1
* 5 7523
* 17 7526
= 8015 1
+ 5 7882
spec 4824 7882 4825
* 5 7514
+ 5510 8019
* 17 6152
+ 5513 8021
= 8022 1
+ 5 8019
+ 17 8021
= 8025 25
= 8021 1
* 64 17
spec 6483 17 6484
* 59 17
* 69 112
= 8031 6670
refl 8030
law 8033
subst 8032 59 64 7606 8034
= 1 8031
spec 84 17 7616
subst 8036 8030 8019 8037 8034
subst 8027 8030 8028 8035 8038
subst 8027 8028 7882 8029 8039
refl 8024
law 8041
subst 8026 8019 7882 8040 8042
+ 1 8021
= 8022 8044
refl 8020
law 8046
subst 8045 5510 5 5536 8047
subst 8023 8024 8017 8043 8048
spec 5543 7514 5544
subst 8016 8020 8017 8049 8050
subst 8016 8017 7883 8018 8051
= 7506 70
refl 488
law 8054
subst 8053 487 7523 7757 8055
subst 8013 8014 7883 8052 8056
refl 489
law 8058
subst 8012 488 7883 8057 8059
subst 7977 7978 7884 8011 8060
refl 490
law 8062
subst 7976 489 7884 8061 8063
subst 7881 7885 7516 7975 8064
refl 491
law 8066
subst 7880 490 7516 8065 8067
subst 7510 7862 7799 7879 8068
subst 7510 7799 7517 7861 8069
subst 7510 7517 493 7798 8070
gen 8071
gen 8072
gen 8073
mp 497 7504 8074
intro 8075
* 1696 5
* 2641 1
s 8078
= 8077 8079
imp 8080 89
all 8081
imp 8082 89
imp 8083 89
all 8084
imp 8085 89
= 58 449
imp 8087 89
all 8088
spec 3505 193 946
spec 320 1 946
mp 320 8090 8091
= 113 127
imp 8093 89
all 8094
imp 8095 89
imp 715 186
imp 3344 8097
spec 7160 17 7161
spec 8098 112 8099
+ 193 5
= 8101 17
spec 502 5 946
+ 6 17
= 8104 1
+ 51 13
+ 168 5
= 1 8107
= 8107 1
+ 51 17
+ 8110 5
= 8111 1
+ 51 18
= 8113 216
refl 7013
law 8115
subst 8114 8 13 5727 8116
+ 8110 1
+ 51 25
= 8118 8119
spec 7561 5 7562
spec 8120 1 8121
subst 8112 7013 8106 8117 8122
= 8107 13
= 168 1
+ 5 51
spec 4824 51 4825
+ 17 51
= 1 8128
= 8128 1
+ 5 0
s 8131
+ 17 0
s 8133
= 8134 193
add0 5
law 8136
refl 8132
law 8138
subst 8135 8131 5 8137 8139
addS 5 0
law 8141
subst 8130 8132 6 8140 8142
refl 8126
law 8144
subst 8129 8126 6 8143 8145
subst 8125 8126 5678 8127 8146
refl 7
law 8148
subst 8124 6 5678 8147 8149
subst 8109 7559 8106 8123 8150
subst 8108 7 8106 8151 8149
+ 216 5
spec 7561 1 7562
spec 7560 5 8154
= 8104 42
= 6 1
+ 1 51
spec 15 1 946
spec 14 51 8159
= 1 8126
= 8126 1
+ 1 0
s 8163
= 8132 193
add0 1
law 8166
refl 8164
law 8168
subst 8165 8163 1 8167 8169
addS 1 0
law 8171
subst 8162 8164 193 8170 8172
refl 8158
law 8174
subst 8161 8158 193 8173 8175
subst 8157 8158 216 8160 8176
refl 8101
law 8178
subst 8156 193 216 8177 8179
subst 8105 8153 8106 8155 8180
subst 8105 8106 7 8152 8181
subst 8105 7 17 946 8182
mp 8102 8103 8183
intro 8184
mp 504 8100 8185
mp 8096 8186 946
mp 4846 8092 8187
* 3655 5
s 7427
= 8189 8190
imp 8191 89
all 8192
imp 8193 89
imp 8194 89
all 8195
imp 8196 89
* 1696 1
* 1695 1695
* 1695 8199
s 8200
= 8198 8201
imp 8202 89
all 8203
= 216 1695
imp 8205 89
all 8206
imp 8207 89
spec 431 465 946
= 216 648
imp 8210 89
all 8211
imp 8212 89
imp 329 8213
imp 5024 8214
spec 336 168 946
spec 8215 449 8216
mp 5020 8217 5055
mp 3552 8218 946
mp 8208 8209 8219
* 643 770
s 8221
* 8222 5
s 7412
= 8223 8224
imp 8225 89
all 8226
imp 8227 89
imp 8228 89
all 8229
imp 8230 89
* 641 17
* 641 3654
* 8232 8233
+ 8234 5
* 3655 8235
= 8236 8190
imp 8237 89
all 8238
imp 8239 89
* 383 5
* 383 1695
* 8241 8242
+ 8243 1
spec 8229 8244 946
* 1696 8244
* 2641 8243
s 8247
= 8246 8248
spec 8238 8243 946
= 8236 1
* 1696 8243
+ 8252 8198
* 3655 8234
+ 8254 8189
= 8255 1
+ 8252 8201
* 3654 3654
* 3654 8258
s 8259
+ 8254 8260
= 8261 1
* 593 8243
s 8263
+ 8252 8264
* 2554 8234
s 8266
+ 8254 8267
= 8268 1
+ 1696 593
* 8270 8243
s 8271
+ 3655 2554
* 8273 8234
s 8274
* 1 8234
s 8276
= 8275 8277
= 1 2670
= 2670 1
+ 383 168
* 8281 251
s 8282
+ 641 383
* 8284 599
s 8285
= 8286 1
+ 1695 593
s 8288
= 1 8273
+ 3655 1
+ 3654 1
s 8292
= 8291 8293
spec 11 1695 946
spec 8294 593 8295
refl 8270
law 8297
subst 8290 8270 8289 8296 8298
= 8286 193
* 8284 1
+ 651 388
= 8301 8302
+ 643 5
* 8304 1
+ 4260 59
= 8305 8306
all 8307
spec 80 383 946
spec 8308 168 8309
spec 8303 251 8310
refl 8283
law 8312
subst 8300 8282 8288 8311 8313
subst 8287 8289 8270 8299 8314
* 1 599
s 8316
= 2670 8317
+ 383 17
s 8319
= 1 8284
addS 383 17
law 8322
refl 8281
law 8324
subst 8321 8281 8320 8323 8325
= 643 193
+ 641 112
= 1 8328
refl 8319
law 8330
subst 8329 8319 127 946 8331
refl 641
law 8333
subst 8327 127 8319 8332 8334
subst 5690 8320 8281 8326 8335
refl 2641
law 8337
subst 8318 641 8281 8336 8338
subst 8280 8283 8270 8315 8339
subst 8279 2641 8270 8340 8338
refl 8272
law 8342
subst 8278 8270 2641 8341 8343
+ 8252 8263
s 8345
+ 8254 8266
s 8347
= 8348 193
= 1 8274
* 8273 1
* 3655 1
* 2554 1
+ 8352 8353
= 8351 8354
+ 8222 5
* 8356 1
* 8222 1
+ 8358 59
= 8357 8359
all 8360
spec 80 1696 946
spec 8361 593 8362
spec 8355 8243 8363
refl 8271
law 8365
subst 8350 8271 8345 8364 8366
refl 8346
law 8368
subst 8349 8345 8271 8367 8369
addS 8252 8263
law 8371
subst 8269 8346 8272 8370 8372
subst 8269 8272 8248 8344 8373
+ 8254 193
= 8261 8375
= 1 8266
= 8266 1
* 168 8241
* 251 8242
* 8379 8380
* 599 8233
* 1 8382
= 8383 8259
* 383 8232
= 1 8385
= 8385 1
* 168 5
* 383 8388
* 383 17
* 641 8390
= 8391 651
refl 8389
law 8393
subst 8392 8388 251 946 8394
+ 7886 6152
+ 6176 8396
+ 5 8397
= 1 8391
= 8391 1
+ 5 6176
* 6321 8401
* 5659 6159
= 8403 1
+ 8401 8396
+ 6159 1
+ 17 7578
= 8406 8407
spec 5416 6176 5417
spec 8408 8396 8409
* 51 8401
* 112 8401
+ 8411 8412
* 51 6159
* 127 6159
+ 8414 8415
= 8416 1
+ 8401 8412
+ 6159 8415
= 8419 8406
= 8415 1
+ 6152 7886
+ 1 6177
= 7546 8423
spec 15 6152 946
spec 8424 7886 8425
* 112 6176
+ 148 8427
* 127 6154
+ 146 8429
= 8430 1
+ 6152 8427
+ 6177 8429
= 8433 7546
= 8429 1
* 5 433
* 17 6147
= 8437 70
refl 8436
law 8439
subst 8438 433 6154 6575 8440
* 6152 17
* 6177 1
* 17 6023
= 8443 8444
spec 7614 112 7615
spec 8445 17 8446
* 148 17
* 146 112
= 8449 6670
refl 8448
law 8451
subst 8450 148 6152 6911 8452
= 1 8449
* 146 1
* 127 70
= 8455 8456
spec 6886 5 6887
spec 8457 17 8458
subst 8454 8448 8427 8459 8452
subst 8435 8448 8442 8453 8460
subst 8435 8442 8436 8447 8461
subst 8435 8436 7886 8441 8462
refl 8432
law 8464
subst 8434 8427 7886 8463 8465
+ 1 8429
= 8430 8467
refl 8428
law 8469
subst 8468 148 6152 6911 8470
subst 8431 8432 8422 8466 8471
* 127 25
+ 146 6023
= 8473 8474
* 449 8
+ 6025 5675
= 8476 8477
all 8478
spec 74 112 946
spec 8479 5 8480
spec 8475 6176 8481
subst 8421 8428 8422 8472 8482
subst 8421 8422 8396 8426 8483
refl 8418
law 8485
subst 8420 8412 8396 8484 8486
+ 1 8415
= 8416 8488
= 8414 1
* 51 6176
+ 217 8491
+ 1572 6957
= 8493 1
+ 5 8491
+ 17 6957
= 8496 25
spec 56 6176 946
refl 8495
law 8499
subst 8497 8491 6176 8498 8500
+ 1 6957
= 8493 8502
refl 8492
law 8504
subst 8503 217 5 6971 8505
subst 8494 8495 8401 8501 8506
spec 6978 6176 6984
subst 8490 8492 8401 8507 8508
refl 8413
law 8510
subst 8489 8411 8401 8509 8511
subst 8417 8418 8405 8487 8512
spec 7079 8401 7080
subst 8404 8413 8405 8513 8514
subst 8404 8405 8398 8410 8515
* 6321 8388
* 5659 8390
= 8518 7077
= 8390 1
* 8110 5
* 6321 17
= 8522 1
+ 217 69
+ 1572 433
= 8525 1
+ 5 69
+ 17 433
= 8528 25
refl 8527
law 8530
subst 8529 69 6176 7787 8531
= 8525 7911
refl 8524
law 8534
subst 8533 217 5 6971 8535
subst 8526 8527 8401 8532 8536
= 7058 7061
spec 5682 17 5683
spec 8538 5 8539
subst 8523 8524 8401 8537 8540
= 8390 7514
= 383 1
spec 3148 51 3149
= 1 6529
= 6529 1
= 6534 193
add0 17
law 8548
refl 8134
law 8550
subst 8547 8133 17 8549 8551
addS 17 0
law 8553
subst 8546 8134 168 8552 8554
refl 8128
law 8556
subst 8545 8128 168 8555 8557
subst 8543 8128 8110 8544 8558
refl 8388
law 8560
subst 8542 168 8110 8559 8561
subst 8520 8521 8401 8541 8562
refl 8517
law 8564
subst 8519 8388 8401 8563 8565
* 1 8390
= 8391 8567
subst 8568 383 6321 6547 8394
subst 8400 8517 8402 8566 8569
subst 8400 8402 8398 8516 8570
subst 8399 8389 8398 8571 8394
+ 5 6152
* 8110 8573
+ 17 6177
* 6321 8575
= 8576 1
+ 6176 7886
+ 8573 8578
+ 6154 7985
+ 8575 8580
= 8581 1
+ 6152 8578
+ 5 8583
+ 6177 8580
+ 17 8585
= 8586 25
= 8585 1
+ 6176 8422
+ 6177 7985
+ 6154 8590
= 8591 7578
refl 8589
law 8593
subst 8592 8422 8396 8426 8594
+ 6177 7578
+ 6154 7546
= 8596 8597
+ 6292 8
+ 6292 1
+ 5 8600
= 8599 8601
all 8602
spec 34 6152 946
spec 8603 6176 8604
spec 8598 7886 8605
subst 8588 8589 8397 8595 8606
refl 8584
law 8608
subst 8587 8583 8397 8607 8609
+ 8575 1
+ 17 7546
= 8611 8612
spec 5416 6152 5417
spec 8613 8578 8614
subst 8582 8584 8398 8610 8615
* 51 8573
* 17 8573
+ 8617 8618
* 51 8575
* 112 8575
+ 8620 8621
= 8622 1
+ 8573 8618
+ 8575 8621
= 8625 8611
= 8621 1
+ 69 8021
* 112 6177
+ 433 8629
= 8630 1
+ 6176 8021
+ 6154 8629
= 8633 7578
= 8629 1
* 6176 112
spec 7652 112 7653
* 433 127
= 8638 6015
refl 8031
law 8640
subst 8639 69 6176 7787 8641
= 1 8638
spec 7929 112 7930
subst 8643 8031 8021 8644 8641
subst 8635 8031 8636 8642 8645
subst 8635 8636 7886 8637 8646
refl 8632
law 8648
subst 8634 8021 7886 8647 8649
+ 1 8629
= 8630 8651
refl 8628
law 8653
subst 8652 69 6176 7787 8654
subst 8631 8632 8578 8650 8655
* 112 25
+ 433 338
= 8657 8658
spec 6380 5 6381
spec 8659 6152 8660
subst 8627 8628 8578 8656 8661
refl 8624
law 8663
subst 8626 8618 8578 8662 8664
+ 1 8621
= 8622 8666
= 8620 1
+ 217 7689
* 51 6177
+ 1572 8670
= 8671 1
+ 5 7689
+ 17 8670
= 8674 25
spec 56 6152 946
refl 8673
law 8677
subst 8675 7689 6152 8676 8678
+ 1 8670
= 8671 8680
refl 8669
law 8682
subst 8681 217 5 6971 8683
subst 8672 8673 8573 8679 8684
spec 6978 6152 6984
subst 8668 8669 8573 8685 8686
refl 8619
law 8688
subst 8667 8617 8573 8687 8689
subst 8623 8624 8579 8665 8690
spec 8538 8573 8539
subst 8577 8619 8579 8691 8692
subst 8577 8579 8398 8616 8693
* 8110 8241
* 6321 8232
= 8696 7058
= 8232 1
* 6321 5
* 5659 17
= 8700 1
+ 217 148
+ 1572 146
= 8703 1
+ 5 148
+ 17 146
= 8706 25
refl 8705
law 8708
subst 8707 148 6152 6911 8709
+ 1 146
= 8703 8711
refl 8702
law 8713
subst 8712 217 5 6971 8714
subst 8704 8705 8573 8710 8715
spec 7079 5 7080
subst 8701 8702 8573 8716 8717
= 8232 7514
refl 8241
law 8720
subst 8719 383 6321 6547 8721
subst 8698 8699 8573 8718 8722
refl 8695
law 8724
subst 8697 8241 8573 8723 8725
* 1 8232
= 8385 8727
refl 8379
law 8729
subst 8728 168 8110 8559 8730
subst 8387 8695 8574 8726 8731
subst 8387 8574 8398 8694 8732
subst 8387 8398 8389 8572 8733
subst 8387 8389 1695 8395 8734
subst 8386 8379 1695 8735 8730
* 3654 1
= 8737 8259
= 1 8382
= 8382 1
* 251 383
* 8741 1695
* 599 641
* 8743 3654
* 1 3654
= 8744 8745
* 599 1
= 8747 8316
spec 66 251 946
spec 8748 383 8749
refl 8742
law 8751
subst 8746 8741 1695 8750 8752
= 1 8744
* 8743 1
* 599 651
= 8755 8756
* 770 5
* 8758 1
* 770 59
= 8759 8760
all 8761
spec 86 251 946
spec 8762 383 8763
spec 8757 1695 8764
subst 8754 8742 8380 8765 8752
subst 8740 8742 8199 8753 8766
refl 8380
law 8768
subst 8739 8380 8199 8767 8769
refl 8200
law 8771
subst 8738 8199 8380 8770 8772
subst 8384 1695 8379 8736 8773
* 8232 1
* 2554 8775
* 8385 8747
= 8776 8777
* 2600 59
* 770 1
* 648 8780
= 8779 8781
all 8782
* 4256 59
* 1065 70
= 8784 8785
all 8786
all 8787
spec 439 168 946
spec 8788 251 8789
spec 8783 8241 8790
spec 8778 8242 8791
subst 8378 8381 8200 8774 8792
refl 8263
law 8794
subst 8377 8263 8200 8793 8795
refl 8257
law 8797
subst 8376 8200 8263 8796 8798
subst 8262 8265 8248 8374 8799
+ 8254 1
= 8255 8801
refl 8253
law 8803
subst 8802 8198 8201 946 8804
subst 8256 8257 8248 8800 8805
+ 8234 1
* 3655 8807
+ 8254 8352
= 8808 8809
* 8222 8
+ 8223 8358
= 8811 8812
all 8813
spec 74 1696 946
spec 8814 8243 8815
spec 8810 1 8816
subst 8251 8253 8248 8806 8817
mp 8249 8250 8818
intro 8819
mp 8240 8245 8820
intro 8821
mp 8231 946 8822
intro 8823
gen 8824
mp 8204 8220 8825
intro 8826
dne 8827
mp 8197 946 8828
intro 8829
gen 8830
mp 8089 8188 8831
intro 8832
dne 8833
mp 8086 946 8834
intro 8835
gen 8836
mp 463 946 8837
intro 8838
dne 8839
intro 8840
intro 8841
intro 8842
intro 8843
gen 8844
gen 8845
gen 8846
gen 8847
mp 486 8076 8848
intro 8849
* 6147 69
= 8851 1
* 112 83
* 112 69
* 127 8854
= 8855 1
* 112 6482
* 146 148
= 1 8858
spec 8457 70 8458
refl 435
law 8861
subst 8859 435 8857 8860 8862
= 8855 6023
= 8854 1
* 17 148
= 1 8866
= 8866 1
= 8866 70
refl 6482
law 8870
subst 8869 70 7514 7638 8871
subst 8868 8019 7882 8040 8872
subst 8867 6482 7882 8873 8871
* 17 64
= 8427 1
* 1 69
= 8436 59
refl 8877
law 8879
subst 8878 69 6176 7787 8880
* 7514 5
spec 7630 5 7631
* 70 5
= 8448 7514
refl 8884
law 8886
subst 8885 70 7514 7638 8887
= 1 8448
spec 7613 5 7643
subst 8889 8884 8875 8890 8887
subst 8876 8884 8882 8888 8891
subst 8876 8882 8877 8883 8892
subst 8876 8877 7882 8881 8893
= 8854 338
refl 83
law 8896
subst 8895 59 64 7606 8897
subst 8865 8875 7882 8894 8898
subst 8865 7882 6482 8874 8899
refl 8853
law 8901
subst 8864 83 6482 8900 8902
subst 8856 8857 435 8863 8903
spec 6885 59 6888
subst 8852 8853 435 8904 8905
gen 8906
gen 8907
gen 8908
gen 8909
mp 440 8850 8910
intro 8911
spec 422 1 946
mp 329 8913 946
* 168 1
* 17 7511
s 8916
= 8915 8917
imp 8918 89
all 8919
imp 8920 89
s 59
* 6 8922
= 8923 426
spec 8919 8922 946
s 64
* 193 8926
* 1 1
* 1 8928
s 8929
= 8927 8930
subst 2029 5 193 946 2031
* 6 5
s 8933
* 264 8934
= 8935 1
+ 8928 8929
+ 8928 8937
+ 8928 8938
+ 1 8939
+ 1 8940
+ 1 8941
+ 51 8942
+ 51 8943
* 193 193
* 193 8945
s 8946
* 6 6
* 6 8948
s 8949
= 1 8950
= 8950 1
+ 8943 51
+ 424 425
+ 424 8954
+ 424 8955
+ 5 8956
+ 5 8957
+ 5 8958
+ 51 8959
+ 8960 51
= 8961 1
+ 8942 51
+ 51 8963
+ 8959 51
+ 51 8965
= 8966 216
= 8965 1
+ 51 8941
+ 1 8969
spec 7014 8941 7016
+ 8941 51
+ 1 8972
+ 8958 51
+ 5 8974
= 8975 8
= 8974 1
+ 51 8940
+ 1 8978
spec 7014 8940 7016
+ 8940 51
+ 1 8981
+ 8957 51
+ 5 8983
= 8984 8
= 8983 1
+ 51 8939
+ 1 8987
spec 7014 8939 7016
+ 8939 51
+ 1 8990
+ 8956 51
+ 5 8992
= 8993 8
= 8992 1
+ 51 8938
+ 8928 8996
+ 424 216
+ 424 1
+ 51 8999
= 8998 9000
+ 7511 8
+ 7511 1
+ 5 9003
= 9002 9004
all 9005
spec 34 8928 946
spec 9006 51 9007
spec 9001 8938 9008
+ 8938 51
+ 8928 9010
+ 8955 51
+ 424 9012
= 9013 8999
= 9012 1
+ 51 8937
+ 8928 9016
spec 9001 8937 9008
+ 8937 51
+ 8928 9019
+ 8954 51
+ 424 9021
= 9022 8999
= 9021 1
+ 51 8929
+ 8928 9025
spec 9001 8929 9008
+ 8929 51
+ 8928 9028
+ 425 51
+ 424 9030
= 9031 8999
+ 425 1
+ 1 425
= 9033 9034
spec 15 8929 946
spec 9035 51 9036
refl 9029
law 9038
subst 9032 9028 9025 9037 9039
+ 8954 1
+ 424 9033
= 9041 9042
+ 7511 5
+ 9044 1
= 9045 9002
all 9046
spec 23 8928 946
spec 9047 8929 9048
spec 9043 51 9049
subst 9024 9029 9026 9040 9050
subst 9024 9026 9016 9027 9051
refl 9020
law 9053
subst 9023 9019 9016 9052 9054
+ 8955 1
+ 424 9041
= 9056 9057
spec 9047 8937 9048
spec 9058 51 9059
subst 9015 9020 9017 9055 9060
subst 9015 9017 8996 9018 9061
refl 9011
law 9063
subst 9014 9010 8996 9062 9064
+ 8956 1
+ 424 9056
= 9066 9067
spec 9047 8938 9048
spec 9068 51 9069
subst 8995 9011 8997 9065 9070
subst 8995 8997 8987 9009 9071
refl 8991
law 9073
subst 8994 8990 8987 9072 9074
+ 8957 1
+ 5 9066
= 9076 9077
spec 22 8939 5459
spec 9078 51 9079
subst 8986 8991 8988 9075 9080
subst 8986 8988 8978 8989 9081
refl 8982
law 9083
subst 8985 8981 8978 9082 9084
+ 8958 1
+ 5 9076
= 9086 9087
spec 22 8940 5459
spec 9088 51 9089
subst 8977 8982 8979 9085 9090
subst 8977 8979 8969 8980 9091
refl 8973
law 9093
subst 8976 8972 8969 9092 9094
+ 8959 1
+ 5 9086
= 9096 9097
spec 22 8941 5459
spec 9098 51 9099
subst 8968 8973 8970 9095 9100
subst 8968 8970 8943 8971 9101
refl 8964
law 9103
subst 8967 8963 8943 9102 9104
+ 8960 1
+ 51 9096
= 9106 9107
spec 7561 8942 7562
spec 9108 51 9109
subst 8962 8964 8944 9105 9110
s 8943
= 1 8961
+ 8943 0
s 9114
+ 8960 0
s 9116
= 9117 193
add0 8943
law 9119
refl 9115
law 9121
subst 9118 9114 8943 9120 9122
addS 8943 0
law 9124
subst 8962 9115 9112 9123 9125
refl 8953
law 9127
subst 9113 8953 9112 9126 9128
= 8950 193
= 8949 1
+ 1 8928
+ 1 9132
+ 51 9133
* 216 9134
+ 5 424
+ 5 9136
+ 51 9137
* 5678 9138
= 9139 1
+ 1 8938
+ 9134 9141
+ 5 8955
+ 9138 9143
= 9144 1
+ 9133 9141
+ 51 9146
+ 9137 9143
+ 51 9148
= 9149 216
= 9148 1
+ 9132 9141
+ 1 9152
+ 9136 9143
+ 5 9154
= 9155 8
= 9154 1
+ 8928 9141
+ 1 9158
+ 424 9143
+ 5 9160
= 9161 8
+ 424 8
+ 5 8999
= 9163 9164
spec 9006 1 9007
spec 9165 8938 9166
refl 9159
law 9168
subst 9162 9158 8940 9167 9169
+ 9136 1
= 9171 9164
spec 22 8928 5459
spec 9172 9141 9173
subst 9157 9159 8941 9170 9174
refl 9153
law 9176
subst 9156 9152 8941 9175 9177
+ 9137 1
+ 5 9171
= 9179 9180
spec 22 9132 5459
spec 9181 9141 9182
subst 9151 9153 8942 9178 9183
refl 9147
law 9185
subst 9150 9146 8942 9184 9186
+ 9138 1
+ 51 9179
= 9188 9189
spec 7561 9133 7562
spec 9190 9141 9191
subst 9145 9147 8943 9187 9192
* 51 9134
* 1 9134
+ 9194 9195
* 51 9138
* 5 9138
+ 9197 9198
= 9199 1
+ 9134 9195
+ 9138 9198
= 9202 9188
= 9198 1
* 1 9133
+ 52 9205
* 5 9137
+ 5510 9207
= 9208 1
+ 1 9205
+ 5 9207
= 9211 8
= 9207 1
* 1 9132
+ 8928 9214
* 5 9136
+ 424 9216
= 9217 8999
* 5 8
+ 424 59
= 9219 9220
spec 73 1 5564
spec 9221 8928 9222
refl 9215
law 9224
subst 9218 9214 8937 9223 9225
spec 9221 9132 9222
subst 9213 9215 8938 9226 9227
refl 9210
law 9229
subst 9212 9205 8938 9228 9230
+ 1 9207
= 9208 9232
refl 9206
law 9234
subst 9233 52 1 5572 9235
subst 9209 9210 9141 9231 9236
spec 5579 9133 5580
subst 9204 9206 9141 9237 9238
refl 9201
law 9240
subst 9203 9195 9141 9239 9241
+ 1 9198
= 9199 9243
= 9197 1
* 51 9133
+ 7686 9246
* 51 9137
+ 7686 9248
= 9249 1
+ 51 9246
+ 51 9248
= 9252 216
= 9248 1
* 51 9132
+ 55 9255
* 51 9136
+ 217 9257
= 9258 1
+ 1 9255
+ 5 9257
= 9261 8
= 9257 1
* 51 8928
+ 55 9264
* 51 424
+ 217 9266
= 9267 1
+ 1 9264
+ 5 9266
= 9270 8
spec 56 8928 946
refl 9269
law 9273
subst 9271 9264 8928 9272 9274
+ 1 9266
= 9267 9276
refl 9265
law 9278
subst 9277 55 1 6082 9279
subst 9268 9269 9132 9275 9280
spec 6982 1 6983
spec 6981 8928 9282
subst 9263 9265 9132 9281 9283
refl 9260
law 9285
subst 9262 9255 9132 9284 9286
+ 1 9257
= 9258 9288
refl 9256
law 9290
subst 9289 55 1 6082 9291
subst 9259 9260 9133 9287 9292
spec 6981 9132 9282
subst 9254 9256 9133 9293 9294
refl 9251
law 9296
subst 9253 9246 9133 9295 9297
+ 1 9248
= 9249 9299
refl 9247
law 9301
subst 9300 7686 51 7701 9302
subst 9250 9251 9134 9298 9303
spec 7708 9133 7709
subst 9245 9247 9134 9304 9305
refl 9196
law 9307
subst 9244 9194 9134 9306 9308
subst 9200 9201 9142 9242 9309
spec 5682 1 5683
spec 5681 9134 9311
subst 9140 9196 9142 9310 9312
subst 9140 9142 8943 9193 9313
* 216 8945
* 5678 8948
= 9316 5679
= 8948 1
* 216 216
* 5678 5678
= 9320 1
+ 216 9132
spec 7560 9132 8154
* 1 216
+ 7706 9324
* 51 5678
* 5 5678
+ 9326 9327
= 9328 1
+ 216 9324
+ 5678 9327
= 9331 7559
= 9327 1
+ 52 8928
+ 5510 424
+ 1 424
= 9335 9336
refl 9334
law 9338
subst 9337 52 1 5572 9339
spec 5579 1 5580
subst 9333 9334 9132 9340 9341
refl 9330
law 9343
subst 9332 9324 9132 9342 9344
+ 1 9327
= 9328 9346
= 9326 1
+ 7686 217
= 9349 1
+ 51 55
+ 51 217
= 9352 216
refl 9351
law 9354
subst 9353 55 1 6082 9355
+ 1 217
= 9349 9357
refl 7707
law 9359
subst 9358 7686 51 7701 9360
subst 9350 9351 216 9356 9361
spec 7708 1 7709
subst 9348 7707 216 9362 9363
refl 9325
law 9365
subst 9347 7706 216 9364 9366
subst 9329 9330 9322 9345 9367
spec 5681 216 9311
subst 9321 9325 9322 9368 9369
subst 9321 9322 9134 9323 9370
* 216 193
* 5678 6
= 9373 5679
refl 9372
law 9375
subst 9374 193 216 8177 9376
* 1 6
= 8948 9378
refl 8945
law 9380
subst 9379 193 216 8177 9381
subst 9318 9372 9319 9377 9382
subst 9318 9319 9134 9371 9383
refl 9315
law 9385
subst 9317 8945 9134 9384 9386
* 1 8948
= 8949 9388
refl 8946
law 9390
subst 9389 193 216 8177 9391
subst 9131 9315 9135 9387 9392
subst 9131 9135 8943 9314 9393
refl 8947
law 9395
subst 9130 8946 8943 9394 9396
subst 8952 9112 8953 9129 9397
subst 8952 8953 8944 9111 9398
subst 8951 8947 8944 9399 9396
+ 51 216
+ 51 9132
* 9401 9402
+ 51 5678
+ 51 9136
* 9404 9405
= 9406 1
+ 1 9141
+ 51 9408
+ 9402 9409
+ 5 9143
+ 51 9411
+ 9405 9412
= 9413 1
+ 9132 9409
+ 51 9415
+ 9136 9412
+ 51 9417
= 9418 216
= 9417 1
+ 8928 9409
+ 1 9421
+ 424 9412
+ 5 9423
= 9424 8
= 9423 1
+ 8928 9408
+ 51 9427
+ 424 9411
+ 51 9429
= 9430 216
= 9429 1
spec 9165 9141 9166
subst 9432 9159 8941 9170 9433
refl 9428
law 9435
subst 9431 9427 8941 9434 9436
spec 9001 9408 9008
subst 9426 9428 8969 9437 9438
refl 9422
law 9440
subst 9425 9421 8969 9439 9441
spec 9172 9409 9173
subst 9420 9422 8970 9442 9443
subst 9420 8970 8943 8971 9444
refl 9416
law 9446
subst 9419 9415 8943 9445 9447
+ 9405 1
+ 51 9171
= 9449 9450
spec 7561 9132 7562
spec 9451 9409 9452
subst 9414 9416 8944 9448 9453
* 51 9402
* 216 9402
+ 9455 9456
* 51 9405
* 5678 9405
+ 9458 9459
= 9460 1
+ 9402 9456
+ 9405 9459
= 9463 9449
= 9459 1
+ 1 8937
+ 9402 9466
+ 5 8954
+ 9405 9468
= 9469 1
+ 9132 9466
+ 51 9471
+ 9136 9468
+ 51 9473
= 9474 216
= 9473 1
+ 8928 9466
+ 1 9477
+ 424 9468
+ 5 9479
= 9480 8
spec 9165 8937 9166
refl 9478
law 9483
subst 9481 9477 9141 9482 9484
spec 9172 9466 9173
subst 9476 9478 9408 9485 9486
refl 9472
law 9488
subst 9475 9471 9408 9487 9489
spec 9451 9466 9452
subst 9470 9472 9409 9490 9491
* 1 9402
+ 9455 9493
* 5 9405
+ 9458 9495
= 9496 1
+ 9402 9493
+ 9405 9495
= 9499 9449
= 9495 1
+ 52 9214
+ 5510 9216
= 9503 1
+ 1 9214
+ 5 9216
= 9506 8
refl 9505
law 9508
subst 9507 9214 8937 9223 9509
+ 1 9216
= 9503 9511
refl 9502
law 9513
subst 9512 52 1 5572 9514
subst 9504 9505 9466 9510 9515
spec 5579 9132 5580
subst 9501 9502 9466 9516 9517
refl 9498
law 9519
subst 9500 9493 9466 9518 9520
+ 1 9495
= 9496 9522
= 9458 1
+ 7686 9255
+ 7686 9257
= 9526 1
+ 51 9255
+ 51 9257
= 9529 216
refl 9528
law 9531
subst 9530 9255 9132 9284 9532
= 9526 9288
refl 9525
law 9535
subst 9534 7686 51 7701 9536
subst 9527 9528 9402 9533 9537
spec 7708 9132 7709
subst 9524 9525 9402 9538 9539
refl 9494
law 9541
subst 9523 9455 9402 9540 9542
subst 9497 9498 9467 9521 9543
spec 5681 9402 9311
subst 9465 9494 9467 9544 9545
subst 9465 9467 9409 9492 9546
refl 9462
law 9548
subst 9464 9456 9409 9547 9549
+ 1 9459
= 9460 9551
refl 9457
law 9553
subst 9552 9455 9402 9540 9554
subst 9461 9462 9410 9550 9555
* 9404 1
+ 55 5679
= 9557 9558
spec 5682 216 5683
spec 9559 9402 9560
subst 9407 9457 9410 9556 9561
subst 9407 9410 8944 9454 9562
* 193 1
s 9564
* 9401 9565
* 9404 8934
= 9567 9557
= 8934 1
+ 9132 51
+ 9136 51
= 9571 1
+ 51 8928
+ 1 9573
spec 7014 8928 7016
+ 8928 51
+ 1 9576
+ 424 51
+ 5 9578
= 9579 8
= 8999 9336
spec 15 8928 946
spec 9581 51 9582
refl 9577
law 9584
subst 9580 9576 9573 9583 9585
spec 9172 51 9173
subst 9572 9577 9574 9586 9587
subst 9572 9574 9402 9575 9588
s 9132
= 1 9571
+ 9132 0
s 9592
+ 9136 0
s 9594
= 9595 193
add0 9132
law 9597
refl 9593
law 9599
subst 9596 9592 9132 9598 9600
addS 9132 0
law 9602
subst 9572 9593 9590 9601 9603
refl 9570
law 9605
subst 9591 9570 9590 9604 9606
= 8934 193
= 8933 1
* 216 1
* 5678 5
= 9611 1
+ 55 8928
+ 217 424
= 9614 9336
refl 9613
law 9616
subst 9615 55 1 6082 9617
spec 5681 1 9311
subst 9612 9613 9132 9618 9619
= 8933 64
refl 9564
law 9622
subst 9621 193 216 8177 9623
subst 9609 9610 9132 9620 9624
refl 9565
law 9626
subst 9608 9564 9132 9625 9627
subst 9569 9590 9570 9607 9628
subst 9569 9570 9402 9589 9629
refl 9566
law 9631
subst 9568 9565 9402 9630 9632
* 1 8934
= 8935 9634
s 193
= 264 1
+ 216 51
+ 5678 51
= 9639 1
+ 51 8158
+ 51 8126
= 9642 216
refl 9641
law 9644
subst 9643 8158 216 8160 9645
spec 7560 51 8154
subst 9640 9641 9401 9646 9647
s 216
= 1 9639
+ 216 0
s 9651
+ 5678 0
s 9653
= 9654 193
add0 216
law 9656
refl 9652
law 9658
subst 9655 9651 216 9657 9659
addS 216 0
law 9661
subst 9640 9652 9649 9660 9662
refl 9638
law 9664
subst 9650 9638 9649 9663 9665
= 264 193
refl 9636
law 9668
subst 9667 193 216 8177 9669
subst 9637 9649 9638 9666 9670
subst 9637 9638 9401 9648 9671
* 9636 9565
refl 9673
law 9674
subst 9635 9636 9401 9672 9675
subst 8936 9566 9403 9633 9676
subst 8936 9403 8944 9563 9677
subst 8936 8944 8947 9400 9678
subst 8931 193 5 8932 9679
mp 8924 8925 9680
intro 9681
mp 8921 946 9682
intro 9683
gen 9684
mp 196 8914 9685
intro 9686
dne 9687
intro 9688
gen 9689
mp 432 8912 9690
intro 9691
spec 198 1 946
= 0 1
imp 9694 89
imp 329 9695
spec 189 0 946
spec 9696 1 9697
mp 329 9698 946
subst 4264 1 0 946 4387
mp 9694 9699 9700
intro 9701
mp 192 9693 9702
intro 9703
gen 9704
mp 423 9692 9705
intro 9706
imp 410 89
all 9708
= 4049 17
imp 9710 89
all 9711
imp 9712 89
imp 9713 89
imp 696 9714
imp 9715 89
imp 9716 89
all 9717
imp 9718 89
* 193 5
spec 400 9720 946
spec 9719 17 9721
imp 704 89
all 9723
imp 9724 89
spec 9723 1 946
imp 4056 704
* 466 1
+ 9728 5
= 9729 251
imp 9730 89
all 9731
imp 9732 89
imp 9733 89
imp 1282 9734
imp 9735 89
imp 9736 1291
all 9737
= 403 599
imp 9739 89
all 9740
imp 9741 89
imp 9742 89
imp 241 9743
imp 9744 89
= 599 243
imp 9746 89
all 9747
imp 9748 89
imp 9749 89
imp 241 9750
imp 9751 89
imp 9745 9752
all 9753
all 9754
spec 414 112 946
spec 9755 17 9756
spec 9738 5 9757
spec 9727 1 9758
mp 410 9759 946
mp 250 9726 9760
intro 9761
mp 9725 946 9762
intro 9763
gen 9764
mp 9709 9722 9765
intro 9766
dne 9767
gen 9768
gen 9769
gen 9770
mp 421 9707 9771
intro 9772
mp 409 946 4195
intro 9774
dne 9775
mp 241 946 9776
mp 407 946 946
intro 9778
intro 9779
mp 409 946 9780
intro 9781
dne 9782
spec 545 1 946
= 449 1
= 1 4208
subst 9786 403 127 946 4219
subst 9785 403 243 4220 9787
mp 244 9784 9788
intro 9789
mp 547 946 9790
intro 9791
gen 9792
mp 406 9783 9793
intro 9794
dne 9795
mp 247 9777 9796
intro 9797
intro 9798
gen 9799
gen 9800
gen 9801
gen 9802
mp 415 9773 9803
intro 9804
= 389 168
imp 9806 89
all 9807
imp 9808 89
imp 9809 89
imp 387 9810
imp 9811 89
imp 9812 89
all 9813
imp 9814 89
imp 399 9815
all 9816
= 7 168
imp 9818 89
all 9819
imp 9820 89
+ 8915 5
= 9822 0
imp 9823 89
all 9824
imp 9825 89
imp 9826 89
imp 9821 9827
imp 9828 89
imp 9829 89
all 9830
imp 9831 89
ind 399
+ 58 0
= 9834 0
imp 9835 89
all 9836
imp 9837 89
imp 9838 89
imp 320 9839
imp 9840 89
spec 9830 0 946
mp 320 946 8091
* 193 0
+ 9844 0
= 9845 0
spec 9836 0 946
* 6 0
+ 9848 0
= 9849 1
mul0 193
law 9851
add0 9844
law 9853
subst 9850 9844 0 9852 9854
mp 9846 9847 9855
intro 9856
mp 9838 9843 9857
intro 9858
mp 9841 9842 9859
intro 9860
mp 9832 9833 9861
+ 651 5
= 9863 383
imp 9864 89
all 9865
imp 9866 89
imp 9867 89
imp 7183 9868
imp 9869 89
imp 9870 89
all 9871
imp 9872 89
mp 393 946 946
intro 9874
intro 9875
mp 395 946 9876
intro 9877
dne 9878
+ 4260 5
= 9880 641
imp 9881 89
all 9882
imp 9883 89
imp 9884 89
imp 7270 9885
imp 9886 89
imp 9887 89
all 9888
imp 9889 89
= 6 383
imp 9891 89
= 1616 641
imp 9893 89
all 9894
imp 9895 89
+ 651 168
= 9897 383
imp 9898 89
all 9899
imp 9900 89
imp 9901 89
imp 9896 9902
imp 9903 89
spec 9888 6 946
imp 8125 89
= 911 5
imp 9907 89
all 9908
imp 9909 89
imp 9906 9910
imp 1665 9911
spec 210 6 946
spec 9912 383 9913
mp 3365 9914 946
mp 9892 9915 946
mp 9896 946 9916
+ 388 6
= 9918 168
spec 9899 1 946
+ 648 168
= 9921 1
s 389
s 4242
= 9924 193
refl 9923
law 9926
subst 9925 389 17 946 9927
addS 388 5
law 9929
subst 9922 9923 168 9928 9930
mp 9919 9920 9931
intro 9932
mp 9901 9917 9933
intro 9934
mp 9904 9905 9935
intro 9936
mp 9890 946 9937
intro 9938
+ 651 0
= 9940 383
imp 9941 89
all 9942
imp 9943 89
imp 9944 89
imp 5024 9945
imp 9946 89
spec 9888 0 946
spec 320 112 946
mp 5024 946 9949
* 383 193
+ 9951 0
= 9952 168
spec 9942 193 946
+ 4692 0
= 9955 1
+ 388 383
= 4533 1
+ 64 1
+ 64 168
= 9959 9960
= 1 641
= 1 168
refl 6
law 9964
subst 9963 6 383 946 9965
refl 383
law 9967
subst 9962 383 6 9966 9968
+ 58 6
refl 9970
law 9971
subst 9961 6 383 9969 9972
subst 9958 9918 168 9931 9973
mulS 383 1
law 9975
add0 9951
law 9977
subst 9956 9951 9957 9976 9978
subst 9956 9957 168 9974 9979
mp 9953 9954 9980
intro 9981
mp 9944 9950 9982
intro 9983
mp 9947 9948 9984
intro 9985
mp 9890 946 9986
intro 9987
mp 9892 9939 9988
intro 9989
dne 9990
mp 9890 946 9991
intro 9992
gen 9993
mp 392 9879 9994
intro 9995
dne 9996
intro 9997
mp 395 946 4422
intro 9999
dne 10000
mp 387 9998 10001
mp 9873 946 10002
intro 10003
gen 10004
mp 398 946 10005
intro 10006
dne 10007
intro 10008
gen 10009
mp 9817 9862 10010
gen 10011
mp 401 9805 10012
intro 10013
= 8 383
imp 10015 89
all 10016
imp 10017 89
imp 10018 368
imp 329 10019
all 10020
imp 10021 372
imp 10022 89
imp 10023 89
imp 329 10024
imp 10025 89
imp 10026 89
all 10027
imp 10028 89
imp 380 10029
all 10030
= 8 0
imp 10032 89
all 10033
imp 10034 89
imp 10035 368
imp 329 10036
all 10037
imp 10038 200
imp 10039 89
imp 10040 89
imp 329 10041
imp 10042 89
imp 10043 89
all 10044
imp 10045 89
ind 380
= 59 168
imp 10048 89
all 10049
imp 10050 89
imp 10035 10051
imp 329 10052
all 10053
imp 102 89
imp 10054 10055
imp 10056 89
imp 10057 89
imp 320 10058
imp 10059 89
spec 10044 193 946
= 216 0
imp 10062 89
all 10063
imp 10064 89
spec 181 0 946
imp 108 329
imp 325 10067
all 10068
spec 125 51 946
spec 10069 1 10070
spec 10068 0 10071
mp 329 10072 946
mp 10035 10073 946
mp 10065 10066 10074
intro 10075
dne 10076
intro 10077
intro 10078
gen 10079
mp 10054 946 10080
mp 102 10081 4031
intro 10082
mp 10057 9843 10083
intro 10084
mp 10060 10061 10085
intro 10086
mp 10046 10047 10087
= 8 641
imp 10089 89
all 10090
imp 10091 89
imp 10092 368
imp 329 10093
all 10094
imp 715 89
imp 10095 10096
imp 10097 89
imp 10098 89
imp 329 10099
imp 10100 89
imp 10101 89
all 10102
imp 10103 89
* 5 168
= 216 10105
imp 10106 89
all 10107
imp 10108 89
* 17 383
= 59 10110
imp 10111 89
all 10112
imp 10113 89
imp 10018 10114
imp 329 10115
all 10116
= 113 10105
imp 10118 89
all 10119
imp 10120 89
imp 10121 89
imp 10117 10122
imp 10123 89
imp 10124 89
imp 10109 10125
imp 10126 89
spec 10102 9378 946
= 216 168
imp 10129 89
all 10130
imp 10131 89
spec 336 1 946
spec 335 6 10133
mp 329 10134 946
spec 320 5 946
mp 10132 10135 10136
mp 10109 946 10137
imp 9963 89
= 70 112
imp 10140 89
all 10141
imp 10142 89
= 70 148
imp 10144 89
all 10145
imp 10146 89
imp 10143 10147
spec 349 1 946
spec 348 5 10149
spec 10148 168 10150
imp 448 259
imp 329 10152
spec 10153 1 946
mp 329 10154 946
spec 351 17 7393
spec 209 168 4798
mp 10018 10157 946
mp 10139 10158 946
mp 387 10156 10159
mp 364 10155 10160
mp 368 10151 10161
mp 10114 946 10162
intro 10163
= 64 10105
spec 10112 5 946
= 7514 10110
subst 4264 1 168 946 4387
* 1 383
= 388 10169
spec 66 168 946
spec 10170 5 10171
subst 10167 168 1 10168 10172
mp 10165 10166 10173
intro 10174
mp 10114 946 10175
intro 10176
mp 10139 10164 10177
intro 10178
dne 10179
intro 10180
intro 10181
gen 10182
mp 10117 946 10183
= 8 10105
imp 10185 89
all 10186
imp 10187 89
spec 3140 1 3141
spec 4965 9378 10189
mp 121 10190 946
spec 359 1 946
spec 358 6 10192
mp 10132 10193 10136
mp 10188 10191 10194
mp 10121 10184 10195
intro 10196
mp 10124 10138 10197
intro 10198
mp 10127 10128 10199
intro 10200
intro 10201
mp 121 946 946
intro 10203
intro 10204
mp 373 946 10205
intro 10206
dne 10207
mp 121 10202 10208
intro 10209
mp 371 946 946
intro 10211
intro 10212
mp 373 946 10213
intro 10214
dne 10215
mp 371 10210 10216
intro 10217
mp 374 946 946
intro 10219
intro 10220
mp 376 946 10221
intro 10222
dne 10223
mp 374 10218 10224
intro 10225
mp 376 946 3322
intro 10227
dne 10228
mp 329 10226 10229
intro 10230
mp 377 10231 946
mp 10104 946 10232
intro 10233
gen 10234
mp 379 946 10235
intro 10236
dne 10237
intro 10238
gen 10239
mp 10031 10088 10240
gen 10241
mp 382 10014 10242
intro 10243
+ 5513 1
= 10245 69
imp 10246 89
all 10247
imp 10248 89
= 25 5513
imp 10250 89
all 10251
imp 10252 89
= 113 6366
imp 10254 89
all 10255
imp 10256 89
+ 6366 1
= 10258 5
imp 10259 89
all 10260
imp 10261 89
imp 10262 121
imp 10257 10263
spec 4966 5510 4967
spec 10264 59 10265
= 5 5510
spec 4805 5510 4806
= 1 5513
refl 5510
law 10270
subst 10269 5510 5 5536 10271
mp 10267 10268 10272
mp 10253 10266 10273
= 10258 148
imp 10275 89
all 10276
imp 10277 89
imp 329 10278
imp 7205 10279
= 147 6377
imp 10281 89
all 10282
imp 10283 89
imp 108 10284
imp 5016 10285
all 10286
= 2856 112
imp 10288 89
all 10289
imp 10290 89
* 449 17
+ 10292 1
= 10293 148
imp 10294 89
all 10295
imp 10296 89
imp 108 10297
imp 10291 10298
all 10299
all 10300
spec 157 5 946
spec 10301 5 10302
spec 10287 51 10303
spec 10280 1 10304
mp 3357 10305 3359
mp 329 10306 946
mp 10249 10274 10307
intro 10308
gen 10309
gen 10310
mp 360 10244 10311
intro 10312
+ 8128 1
= 10314 8126
imp 10315 89
all 10316
imp 10317 89
= 6244 18
imp 10319 89
all 10320
imp 10321 89
imp 10322 4963
all 10323
spec 166 5 946
spec 10324 1 10325
spec 164 51 10326
= 169 8126
imp 10328 89
all 10329
imp 10330 89
= 10314 168
imp 10332 89
all 10333
imp 10334 89
+ 6529 1
= 10336 383
imp 10337 89
all 10338
imp 10339 89
= 10336 5
imp 10341 89
all 10342
imp 10343 89
imp 1665 10344
imp 10340 10345
+ 5691 1
= 10347 17
imp 10348 89
all 10349
imp 10350 89
= 10347 5
imp 10352 89
all 10353
imp 10354 89
imp 108 10355
imp 10351 10356
all 10357
spec 125 8126 946
spec 10358 6 10359
spec 10346 8158 10360
= 8126 6
imp 8130 10344
spec 110 8126 946
spec 10363 6 10364
subst 9963 6 5678 8147 9965
subst 8130 5678 6 10366 8127
mp 10362 10365 10367
mp 10335 10361 10368
= 7 8126
imp 10370 89
all 10371
imp 10372 89
= 745 168
imp 10374 89
all 10375
imp 10376 89
imp 186 1665
imp 10377 10378
spec 3420 193 3421
spec 10379 8158 10380
mp 173 10381 946
= 193 8158
imp 8157 186
spec 110 193 946
spec 10384 8158 10385
subst 8161 8158 216 8160 8175
subst 8157 216 8158 10387 8177
mp 10383 10386 10388
mp 10373 10382 10389
mp 10331 10369 10390
mp 10318 10327 10391
intro 10392
gen 10393
gen 10394
mp 353 10313 10395
intro 10396
= 6023 433
imp 10398 89
all 10399
imp 10400 89
* 112 64
= 10402 69
spec 10399 64 946
* 127 6176
= 10405 1
* 338 5
* 6377 17
= 10408 7514
refl 10407
law 10410
subst 10409 338 17 946 10411
= 1 10408
spec 6886 1 6887
spec 6412 5 10414
subst 10413 10407 10402 10415 10411
subst 10406 10407 69 10412 10416
mp 10403 10404 10417
intro 10418
mp 10401 946 10419
intro 10420
gen 10421
mp 341 946 10422
intro 10423
dne 10424
intro 10425
gen 10426
gen 10427
gen 10428
mp 350 10397 10429
intro 10430
+ 7686 1
= 10432 69
imp 10433 89
all 10434
imp 10435 89
= 216 7686
imp 10437 89
all 10438
imp 10439 89
= 10432 5
imp 10441 89
all 10442
imp 10443 89
imp 10444 329
imp 10440 10445
spec 10069 7686 10070
spec 10446 59 10447
= 51 7686
= 51 1
imp 10450 329
spec 110 51 946
spec 10451 7686 10452
= 1 7686
refl 7686
law 10455
subst 10454 7686 51 7701 10456
mp 10449 10453 10457
mp 10440 10448 10458
= 10432 148
imp 10460 89
all 10461
imp 10462 89
imp 329 10463
imp 574 10464
= 5035 6377
imp 10466 89
all 10467
imp 10468 89
imp 108 10469
imp 444 10470
all 10471
spec 5050 5 5051
spec 10472 51 10473
spec 10465 1 10474
mp 325 10475 946
mp 329 10476 946
mp 10436 10459 10477
intro 10478
intro 10479
gen 10480
gen 10481
mp 337 10431 10482
intro 10483
imp 97 320
spec 175 0 946
spec 10485 1 10486
mp 97 10487 7165
gen 10488
mp 321 10484 10489
intro 10490
= 0 224
imp 10492 89
all 10493
imp 10494 89
imp 10495 89
imp 222 10496
imp 10497 89
imp 453 261
all 10499
= 0 274
imp 10501 89
all 10502
imp 10503 89
imp 10504 89
imp 272 10505
imp 10506 89
imp 10500 10507
imp 10500 89
= 0 288
imp 10510 89
all 10511
imp 10512 89
imp 10513 89
imp 287 10514
imp 10515 89
imp 10509 10516
imp 10517 89
imp 10508 10518
imp 10519 89
imp 3393 10520
imp 235 10521
all 10522
all 10523
imp 10498 89
imp 10524 10525
imp 10526 89
imp 10527 89
imp 10498 10528
imp 10529 89
imp 10530 89
all 10531
imp 10532 89
spec 313 0 946
* 51 0
s 10535
= 216 10536
imp 10537 89
all 10538
imp 10539 89
* 1 10536
+ 10541 0
= 0 10542
imp 10543 89
all 10544
imp 10545 89
imp 10546 89
imp 10540 10547
imp 10548 89
* 168 0
s 10550
= 7 10551
imp 10552 89
all 10553
imp 10554 89
* 1 10551
+ 10556 5
= 0 10557
imp 10558 89
all 10559
imp 10560 89
imp 10561 89
imp 10555 10562
imp 10563 89
* 266 0
s 10565
= 265 10566
imp 10567 89
all 10568
imp 10569 89
* 1 10566
+ 10571 6
= 0 10572
imp 10573 89
all 10574
imp 10575 89
imp 10576 89
imp 10570 10577
imp 10578 89
imp 867 10579
= 7 10566
imp 10581 89
all 10582
imp 10583 89
+ 10571 5
= 0 10585
imp 10586 89
all 10587
imp 10588 89
imp 10589 89
imp 10584 10590
imp 10591 89
imp 868 10592
imp 10593 89
imp 10580 10594
imp 10595 89
imp 10564 10596
imp 235 10597
all 10598
all 10599
imp 10549 89
imp 10600 10601
imp 10602 89
imp 10603 89
imp 10549 10604
imp 10605 89
spec 10531 0 946
+ 51 0
= 10608 10536
spec 10538 0 946
= 10608 1
= 1 10536
= 10536 193
mul0 51
law 10614
refl 10536
law 10616
subst 10613 10535 0 10615 10617
subst 10612 10536 51 10618 10617
add0 51
law 10620
subst 10611 51 10536 10619 10621
mp 10609 10610 10622
intro 10623
mp 10540 946 10624
* 0 10536
+ 10626 0
= 0 10627
spec 10544 0 946
= 1 10627
= 10627 1
+ 0 0
add0 0
law 10633
= 10627 8163
= 10626 1
* 0 51
spec 49 51 946
= 10626 48
refl 10626
law 10640
subst 10639 10536 51 10618 10641
subst 10636 10637 0 10638 10642
refl 10627
law 10644
subst 10635 10626 0 10643 10645
subst 10631 10632 0 10634 10646
subst 10630 10627 0 10647 10645
mp 10628 10629 10648
intro 10649
mp 10546 10625 10650
intro 10651
mp 10549 946 10652
mp 10600 946 3433
mp 10549 10654 10652
intro 10655
mp 10603 10653 10656
intro 10657
mp 10606 10607 10658
intro 10659
mp 10533 10534 10660
intro 10661
gen 10662
mp 316 10491 10663
intro 10664
spec 3420 1 3421
spec 7159 5 10666
spec 1977 1 1978
mp 108 10668 946
mp 187 10669 946
mp 186 10667 10670
mp 204 10671 946
mp 3402 3403 10672
intro 10673
dne 10674
intro 10675
intro 10676
gen 10677
gen 10678
mp 215 10665 10679
intro 10680
mp 192 9693 946
= 642 112
imp 10683 89
all 10684
imp 10685 89
spec 10684 1 946
+ 641 5
= 10688 1
= 1 133
refl 135
law 10691
subst 10690 135 17 946 10692
subst 5327 17 135 10693 5334
= 10688 128
+ 51 3147
+ 112 193
+ 127 6
= 1 10698
= 10698 1
+ 112 216
+ 127 5678
= 10702 1
+ 51 113
+ 51 2946
= 10705 216
spec 5916 1 5917
refl 10704
law 10708
subst 10706 113 3147 10707 10709
+ 127 216
+ 51 128
= 10711 10712
spec 5928 51 5929
spec 10713 1 10714
subst 10703 10704 10696 10710 10715
= 10698 128
refl 10697
law 10718
subst 10717 193 216 8177 10719
subst 10700 10701 10696 10716 10720
subst 10699 10697 10696 10721 10719
+ 6321 1
+ 5659 5
= 10724 1
+ 5659 1
= 10726 10712
spec 7561 112 7562
spec 10727 1 10728
subst 10725 10704 10696 10710 10729
= 10688 13
refl 745
law 10732
subst 10731 383 6321 6547 10733
subst 10689 10723 10696 10730 10734
subst 10689 10696 10697 10722 10735
subst 10695 193 5 8932 10736
subst 10689 135 17 10694 10737
mp 7154 10687 10738
intro 10739
mp 10686 946 10740
intro 10741
gen 10742
mp 196 10682 10743
intro 10744
dne 10745
mp 7157 946 10746
intro 10747
= 112 1
= 112 113
= 1 6533
refl 8133
law 10752
subst 10751 8133 17 8549 10753
subst 10750 0 1 9700 10754
subst 10749 25 5 946 10755
mp 37 946 10756
intro 10757
dne 10758
mp 7157 946 10759
intro 10760
mp 192 10748 10761
intro 10762
dne 10763
mp 7157 946 10764
intro 10765
gen 10766
mp 107 946 10767
intro 10768
dne 10769
intro 10770
intro 10771
gen 10772
gen 10773
mp 211 10681 10774
intro 10775
imp 186 89
= 8 168
imp 10778 89
all 10779
imp 10780 89
imp 10777 10781
all 10782
imp 206 10783
all 10784
imp 97 89
imp 10786 10035
all 10787
ind 206
mp 97 946 7165
intro 10790
dne 10791
intro 10792
gen 10793
mp 10788 10789 10794
= 25 383
imp 10796 89
all 10797
imp 10798 89
spec 175 1 946
spec 174 17 10800
imp 10096 448
spec 10802 1 946
= 642 6
imp 10804 89
all 10805
imp 10806 89
imp 715 10807
spec 175 17 946
spec 10808 1 10809
mp 121 10810 946
subst 3417 193 5 8932 10811
mp 7157 946 10812
intro 10813
mp 372 10803 10814
mp 364 10801 10815
subst 10092 193 5 8932 10816
mp 10799 946 10817
intro 10818
gen 10819
mp 196 10682 10820
intro 10821
dne 10822
mp 10781 946 10823
intro 10824
spec 97 6 946
subst 10018 0 1 9700 10826
mp 10781 946 10827
intro 10828
mp 192 10825 10829
intro 10830
dne 10831
intro 10832
gen 10833
intro 10834
gen 10835
mp 10785 10795 10836
mp 207 10776 10837
intro 10838
= 193 0
imp 10840 89
= 6 193
imp 10842 89
all 10843
imp 10844 89
imp 10841 10845
imp 198 10846
all 10847
= 0 0
imp 10849 89
= 0 193
imp 10851 89
all 10852
imp 10853 89
imp 10850 10854
ind 198
refl 0
law 10857
mp 10849 946 10858
intro 10859
dne 10860
intro 10861
mp 10855 10856 10862
= 193 193
spec 10843 1 946
refl 193
law 10866
mp 10864 10865 10867
intro 10868
intro 10869
intro 10870
gen 10871
mp 10848 10863 10872
mp 199 10839 10873
intro 10874
mp 186 10667 946
spec 110 1 946
spec 109 5 10877
subst 2029 5 1 946 2031
mp 4264 10878 10879
mp 204 10876 10880
mp 3402 3403 10881
intro 10882
intro 10883
gen 10884
gen 10885
mp 190 10875 10886
intro 10887
nz 1
law 10889
+ 5 193
= 10891 8131
+ 1 6
= 10893 8163
= 6 0
imp 10894 10895
+ 1 168
= 10897 13
= 168 5
imp 10898 10899
all 10900
spec 46 193 946
spec 10901 0 10902
spec 10896 5 10903
+ 17 6
= 10905 1
= 1 8133
refl 8131
law 10908
subst 10907 8131 5 8137 10909
subst 8109 5 8131 10910 946
+ 17 5678
= 10912 1
+ 17 216
= 10914 8119
spec 5769 51 5770
spec 10915 1 10916
subst 10913 7013 8106 8117 10917
= 10905 25
refl 10891
law 10920
subst 10919 193 216 8177 10921
subst 10906 7012 8106 10918 10922
subst 10906 8106 7 8152 10923
subst 10906 7 8131 10911 10924
mp 10892 10904 10925
mp 10840 10890 10926
mp 89 946 10927
intro 10928
gen 10929
mp 179 946 10930
intro 10931
dne 10932
intro 10933
gen 10934
mp 182 10888 10935
intro 10936
spec 10375 1 946
+ 383 5
= 10939 193
= 1 135
refl 25
law 10942
subst 10941 25 5 946 10943
subst 2029 5 25 10944 2031
= 10939 1
+ 51 42
s 25
s 135
= 1 10949
= 10949 1
+ 42 51
+ 5 112
+ 10953 51
= 10954 1
+ 1 8110
spec 7014 17 7016
+ 1 8128
+ 5 6529
= 10959 8
refl 10958
law 10961
subst 10960 8128 8110 8544 10962
+ 10953 1
= 10964 5767
spec 22 17 5459
spec 10965 51 10966
subst 10955 10958 10956 10963 10967
subst 10955 10956 10947 10957 10968
s 42
= 1 10954
+ 42 0
s 10972
+ 10953 0
s 10974
= 10975 193
add0 42
law 10977
refl 10973
law 10979
subst 10976 10972 42 10978 10980
addS 42 0
law 10982
subst 10955 10973 10970 10981 10983
refl 10952
law 10985
subst 10971 10952 10970 10984 10986
= 10949 193
spec 3148 1 3149
refl 10948
law 10990
subst 10988 25 42 10989 10991
subst 10951 10970 10952 10987 10992
subst 10951 10952 10947 10969 10993
subst 10950 10948 10947 10994 10991
+ 6321 5
= 10996 1
+ 51 135
= 10998 216
refl 8119
law 11000
subst 10999 25 42 10989 11001
= 10723 10704
spec 7561 17 7562
spec 11003 1 11004
subst 10997 8119 10947 11002 11005
= 10939 13
refl 169
law 11008
subst 11007 168 8110 8559 11009
subst 10946 8118 10947 11006 11010
subst 10946 10947 10948 10995 11011
subst 10940 25 5 10945 11012
mp 170 10938 11013
intro 11014
mp 10377 946 11015
intro 11016
gen 11017
mp 107 946 11018
intro 11019
dne 11020
intro 11021
gen 11022
gen 11023
mp 176 10937 11024
intro 11025
spec 130 1 946
+ 113 5
= 11028 18
= 6244 113
= 2946 112
imp 11030 11031
= 2795 8
= 2794 5
imp 11033 11034
all 11035
spec 40 113 946
spec 11036 17 11037
spec 11032 5 11038
+ 2946 17
= 11040 1
+ 1 10953
+ 133 5
= 1 11043
= 11043 1
+ 17 127
+ 11046 5
= 11047 1
+ 5 3147
spec 32 112 5785
+ 17 2946
= 11051 25
refl 5767
law 11053
subst 11052 113 3147 10707 11054
+ 11046 1
+ 17 128
= 11056 11057
spec 5416 112 5417
spec 11058 1 11059
subst 11048 5767 11049 11055 11060
subst 11048 11049 11042 11050 11061
= 11043 13
spec 5916 5 5917
refl 159
law 11065
subst 11063 135 10953 11064 11066
subst 11045 10964 11042 11062 11067
subst 11044 159 11042 11068 11066
+ 3147 5
+ 5 127
+ 11071 17
= 11072 1
+ 1 135
+ 5 133
= 11075 8
refl 11074
law 11077
subst 11076 135 10953 11064 11078
+ 11071 1
= 11080 5937
spec 22 112 5459
spec 11081 5 11082
subst 11073 11074 11042 11079 11083
= 11040 42
refl 11028
law 11086
subst 11085 113 3147 10707 11087
subst 11041 11070 11042 11084 11088
subst 11041 11042 159 11069 11089
subst 11041 159 18 946 11090
mp 11029 11039 11091
mp 114 11027 11092
intro 11093
mp 132 946 11094
intro 11095
gen 11096
mp 162 946 11097
intro 11098
dne 11099
intro 11100
gen 11101
gen 11102
gen 11103
mp 167 11026 11104
intro 11105
* 449 112
+ 11107 1
= 11108 146
imp 11109 89
all 11110
imp 11111 89
* 251 127
+ 11113 1
= 11114 11107
imp 11115 89
all 11116
imp 11117 89
+ 6152 6023
+ 11107 11119
= 11120 146
spec 11116 11119 946
+ 6177 64
+ 11113 11123
= 11124 6670
= 1 5296
refl 556
law 11127
subst 11126 556 127 946 11128
subst 4210 127 556 11129 4212
* 5296 5
+ 6177 11131
+ 11113 11132
* 5296 1
= 11133 11134
= 1 2946
refl 113
law 11137
subst 11136 113 17 946 11138
subst 5327 17 113 11139 5334
= 11133 1
+ 6152 6292
+ 5340 11142
+ 64 11143
* 556 113
* 5296 2946
= 1 11146
= 11146 1
+ 5 449
* 11149 3147
+ 17 251
* 11151 11071
= 11152 1
+ 64 6152
+ 5340 6292
+ 11154 11155
+ 6176 6177
* 127 251
+ 5359 11158
+ 11157 11159
= 11160 1
+ 6152 11155
+ 64 11162
+ 6177 11159
+ 6176 11164
= 11165 6195
+ 6177 5386
+ 5359 7546
= 11167 11168
spec 8603 5340 8604
spec 11169 6292 11170
refl 11163
law 11172
subst 11166 11162 11143 11171 11173
+ 11157 1
+ 6176 7546
= 11175 11176
spec 6312 6152 6313
spec 11177 11155 11178
subst 11161 11163 11144 11174 11179
* 5 3147
* 449 3147
+ 11181 11182
* 17 11071
* 251 11071
+ 11184 11185
= 11186 1
+ 11154 11182
+ 11157 11185
= 11189 11175
= 11185 1
+ 5675 11107
+ 5996 11113
= 11193 1
+ 5340 11107
+ 5359 11113
= 11196 5386
spec 6003 112 6004
refl 11195
law 11199
subst 11197 11107 6292 11198 11200
+ 1 11113
= 11193 11202
refl 11192
law 11204
subst 11203 5675 5340 6005 11205
subst 11194 11195 11155 11201 11206
* 251 8
+ 5996 6002
= 11208 11209
* 599 8
* 599 5
+ 11212 8747
= 11211 11213
all 11214
spec 74 449 946
spec 11215 1 11216
spec 11210 112 11217
subst 11191 11192 11155 11207 11218
refl 11188
law 11220
subst 11190 11182 11155 11219 11221
+ 1 11185
= 11186 11223
= 11184 1
+ 59 6152
+ 69 6177
= 11227 8423
refl 11226
law 11229
subst 11228 59 64 7606 11230
spec 5527 1 5528
spec 72 112 11232
subst 11225 11226 11154 11231 11233
refl 11183
law 11235
subst 11224 11181 11154 11234 11236
subst 11187 11188 11156 11222 11237
* 11151 1
+ 70 6002
= 11239 11240
* 135 1
+ 338 59
= 11242 11243
all 11244
spec 80 5 946
spec 11245 449 11246
spec 11241 3147 11247
subst 11153 11183 11156 11238 11248
subst 11153 11156 11144 11180 11249
* 11149 113
* 11151 2946
= 11252 11239
refl 11251
law 11254
subst 11253 113 3147 10707 11255
* 1 2946
= 11146 11257
spec 5621 5 5622
refl 11145
law 11260
subst 11258 556 11149 11259 11261
subst 11148 11251 11150 11256 11262
subst 11148 11150 11144 11250 11263
subst 11147 11145 11144 11264 11261
+ 5340 6152
+ 64 11266
+ 6292 11267
+ 5359 6177
+ 6176 11269
+ 11158 11270
= 11271 1
+ 6292 11266
+ 64 11273
+ 11158 11269
+ 6176 11275
= 11276 6195
= 11275 1
+ 6292 6152
+ 5340 11279
+ 11158 6177
+ 5359 11281
= 11282 5386
+ 11158 1
+ 1 11158
= 11284 11285
spec 15 6292 946
spec 11286 6152 11287
refl 11280
law 11289
subst 11283 11279 11142 11288 11290
+ 11158 5386
+ 5359 11284
= 11292 11293
* 449 599
+ 11295 8
+ 11295 1
+ 5 11297
= 11296 11298
all 11299
spec 34 6292 946
spec 11300 5340 11301
spec 11294 6152 11302
subst 11278 11280 11143 11291 11303
refl 11274
law 11305
subst 11277 11273 11143 11304 11306
+ 11158 6195
+ 6176 11284
= 11308 11309
spec 11300 64 11301
spec 11310 11266 11311
subst 11272 11274 11144 11307 11312
* 556 1
+ 6152 11314
+ 6292 11315
+ 11158 11132
= 11317 11284
= 11132 1
+ 64 5340
+ 6152 11320
+ 6176 5359
+ 6177 11322
= 11323 1
+ 6152 5340
+ 64 11325
+ 6177 5359
+ 6176 11327
= 11328 6195
spec 8424 5340 8425
refl 11326
law 11331
subst 11329 11325 11266 11330 11332
+ 6177 6195
= 11334 11176
spec 8603 64 8604
spec 11335 5340 11336
subst 11324 11326 11267 11333 11337
= 11132 7546
= 11131 1
* 11149 1
* 11151 5
= 11342 1
+ 59 5675
+ 69 5996
= 11345 1
+ 64 5675
+ 6176 5996
= 11348 6195
refl 11347
law 11350
subst 11349 5675 5340 6005 11351
= 11345 6009
refl 11344
law 11354
subst 11353 59 64 7606 11355
subst 11346 11347 11320 11352 11356
spec 11241 1 11247
subst 11343 11344 11320 11357 11358
= 11131 64
refl 11314
law 11361
subst 11360 556 11149 11259 11362
subst 11340 11341 11320 11359 11363
refl 11315
law 11365
subst 11339 11314 11320 11364 11366
subst 11319 11321 11267 11338 11367
refl 11316
law 11369
subst 11318 11315 11267 11368 11370
+ 1 11132
= 11133 11372
+ 11107 11315
refl 11374
law 11375
subst 11373 11107 6292 11198 11376
subst 11141 11316 11268 11371 11377
subst 11141 11268 11144 11313 11378
subst 11141 11144 11145 11265 11379
subst 11135 113 17 11140 11380
subst 11125 556 127 11130 11381
mp 11121 11122 11382
intro 11383
mp 11118 946 11384
intro 11385
gen 11386
mp 116 946 11387
intro 11388
dne 11389
mp 11112 946 11390
intro 11391
gen 11392
mp 131 946 11393
intro 11394
dne 11395
intro 11396
intro 11397
gen 11398
gen 11399
gen 11400
gen 11401
mp 158 11106 11402
intro 11403
+ 449 112
+ 11405 1
= 11406 133
imp 11407 89
all 11408
imp 11409 89
+ 251 127
+ 11411 1
= 11412 11405
imp 11413 89
all 11414
imp 11415 89
+ 11405 8
= 11417 133
spec 11414 8 946
+ 11411 18
= 11420 3147
+ 5296 1
= 11420 11422
= 11420 1
+ 112 449
+ 5 11425
+ 1 11426
+ 556 113
+ 5296 2946
= 1 11429
= 11429 1
+ 11149 3147
+ 11151 11071
= 11433 1
+ 1 11425
+ 5 11435
spec 32 11425 5785
+ 449 3147
+ 5 11438
+ 251 11071
+ 17 11440
= 11441 25
= 11440 1
+ 1 11405
+ 5 11411
= 11445 8
spec 5621 112 5622
refl 11444
law 11448
subst 11446 11405 11425 11447 11449
+ 251 8
+ 5 2868
= 11451 11452
+ 599 8
+ 5 2883
= 11454 11455
all 11456
spec 34 449 946
spec 11457 1 11458
spec 11453 112 11459
subst 11443 11444 11435 11450 11460
refl 11439
law 11462
subst 11442 11438 11435 11461 11463
+ 11151 1
+ 17 2868
= 11465 11466
spec 5416 449 5417
spec 11467 3147 11468
subst 11434 11439 11436 11464 11469
subst 11434 11436 11427 11437 11470
+ 11149 113
+ 11151 2946
= 11473 11465
refl 11472
law 11475
subst 11474 113 3147 10707 11476
+ 1 2946
= 11429 11478
refl 11428
law 11480
subst 11479 556 11149 11259 11481
subst 11431 11472 11432 11477 11482
subst 11431 11432 11427 11471 11483
subst 11430 11428 11427 11484 11481
+ 11425 13
+ 127 251
+ 11487 5468
= 11488 1
+ 1 11149
+ 112 11490
+ 5 11151
+ 127 11492
= 11493 1
+ 112 11149
+ 1 11495
+ 127 11151
+ 5 11497
= 11498 8
+ 127 25
= 11500 11057
spec 5928 5 5929
spec 11501 449 11502
refl 11496
law 11504
subst 11499 11495 11426 11503 11505
spec 5938 11149 5939
subst 11494 11496 11427 11506 11507
+ 449 13
+ 112 11509
+ 251 5468
+ 127 11511
= 11512 128
= 11511 1
+ 1 556
+ 5 5296
= 11516 8
refl 11515
law 11518
subst 11517 556 11149 11259 11519
spec 11453 5 11459
subst 11514 11515 11490 11520 11521
refl 11510
law 11523
subst 11513 11509 11490 11522 11524
+ 11487 1
+ 127 2868
= 11526 11527
+ 556 1
= 11529 5925
all 11530
spec 23 112 946
spec 11531 449 11532
spec 11528 13 11533
subst 11489 11510 11491 11525 11534
subst 11489 11491 11427 11508 11535
+ 11425 8
+ 11487 18
= 11538 11526
refl 11537
law 11540
subst 11539 8 13 5727 11541
+ 1 18
= 11420 11543
refl 11417
law 11545
subst 11544 11405 11425 11447 11546
subst 11424 11537 11486 11542 11547
subst 11424 11486 11427 11536 11548
subst 11424 11427 11428 11485 11549
subst 11423 113 17 11140 11550
subst 11421 556 127 11130 11551
mp 11418 11419 11552
intro 11553
mp 11416 946 11554
intro 11555
gen 11556
mp 116 946 11557
intro 11558
dne 11559
mp 11410 946 11560
intro 11561
gen 11562
mp 131 946 11563
intro 11564
dne 11565
intro 11566
intro 11567
gen 11568
gen 11569
gen 11570
gen 11571
mp 145 11404 11572
intro 11573
= 5936 17
spec 10289 8 946
+ 449 18
= 11577 1
= 11577 13
= 1 2794
subst 11580 2946 112 946 2953
refl 112
law 11582
subst 7348 112 2946 11581 11583
+ 1 11071
+ 2794 5
= 1 11586
= 11586 1
+ 3144 5
= 11589 1
+ 5 4244
spec 32 127 5785
+ 17 556
= 11593 25
spec 5692 1 5693
refl 5937
law 11596
subst 11594 128 4244 11595 11597
+ 3144 1
+ 17 2856
= 11599 11600
spec 5416 127 5417
spec 11601 1 11602
subst 11590 5937 11591 11598 11603
subst 11590 11591 11585 11592 11604
= 11586 13
spec 5692 5 5693
refl 6244
law 11608
subst 11606 2946 11071 11607 11609
subst 11588 11080 11585 11605 11610
subst 11587 6244 11585 11611 11609
+ 127 13
+ 449 5468
= 11614 1
+ 5 2794
= 11616 8
refl 11478
law 11618
subst 11617 2946 11071 11607 11619
all 11453
spec 34 127 946
spec 11621 1 11622
spec 5927 5 11623
subst 11615 11478 11585 11620 11624
= 11577 2856
refl 5936
law 11627
subst 11626 8 13 5727 11628
subst 11578 11613 11585 11625 11629
subst 11578 11585 6244 11612 11630
subst 11579 2946 112 11584 11631
subst 11578 113 17 11140 11632
mp 11575 11576 11633
intro 11634
mp 10291 946 11635
intro 11636
gen 11637
mp 116 946 11638
intro 11639
dne 11640
mp 4963 946 11641
intro 11642
gen 11643
mp 116 946 11644
intro 11645
dne 11646
intro 11647
intro 11648
gen 11649
gen 11650
gen 11651
mp 126 11574 11652
intro 11653
= 8131 1
spec 106 0 946
= 8133 1
subst 11657 5 1 946 8137
mp 11655 11656 11658
intro 11659
intro 11660
gen 11661
gen 11662
mp 111 11654 11663
intro 11664
= 8158 193
spec 100 51 946
= 1 6
subst 11668 193 216 8177 10867
subst 8162 216 193 11669 8160
mp 11666 11667 11670
intro 11671
gen 11672
mp 103 11665 11673
intro 11674
spec 95 1 946
spec 3 1 946
mp 3 11676 11677
intro 11678
gen 11679
mp 98 11675 11680
intro 11681
= 8163 1
spec 90 0 946
mp 11683 11684 8167
intro 11685
gen 11686
mp 93 11682 11687
intro 11688
* 69 193
* 5 193
* 17 11691
= 11690 11692
imp 84 11693
all 11694
* 59 0
* 1 0
* 5 11697
= 11696 11698
ind 84
* 69 0
= 11701 1
* 5 0
* 17 0
= 11704 70
= 1 11703
mul0 1
law 11707
refl 11697
law 11709
subst 11706 11697 0 11708 11710
refl 11703
law 11712
subst 11705 0 11697 11711 11713
= 1 11704
mul0 5
law 11716
subst 11715 11703 0 11717 11713
subst 9694 11703 11698 11714 11718
mul0 59
law 11720
subst 11702 0 11698 11719 11721
mp 11699 11700 11722
* 433 6
= 11724 1
+ 82 69
* 433 5
+ 11727 433
= 11728 1
+ 83 69
+ 8854 433
= 11731 1
+ 59 5
* 17 11733
+ 69 17
* 112 11735
= 11736 338
* 17 6
= 1 11738
mulS 5 1
law 11740
refl 11691
law 11742
subst 11739 11691 11733 11741 11743
refl 11734
law 11745
subst 11737 11733 11691 11744 11746
= 1 11736
+ 69 1
* 112 11749
+ 8854 338
= 11750 11751
spec 6380 59 6381
spec 11752 5 11753
subst 11748 11734 11730 11754 11746
subst 11732 11734 11692 11747 11755
= 11728 7911
refl 11726
law 11758
subst 11757 82 83 946 11759
subst 11729 11730 11692 11756 11760
mulS 69 1
law 11762
subst 11725 11726 11692 11761 11763
intro 11764
gen 11765
mp 11695 11723 11766
gen 11767
gen 11768
mp 87 11689 11769
intro 11770
+ 112 17
* 11772 5
= 11773 1
* 1 18
* 5 11772
= 11776 1
+ 7514 64
+ 6152 6176
= 11779 1
+ 70 64
+ 148 6176
+ 148 1
= 11782 11783
spec 66 1 946
spec 65 5 11785
refl 11781
law 11787
subst 11784 64 59 11786 11788
+ 1 6176
= 11779 11790
spec 65 17 11785
refl 11778
law 11793
subst 11791 7514 70 11792 11794
subst 11780 11781 77 11789 11795
* 5 113
+ 6152 59
= 11797 11798
spec 73 17 5564
spec 11799 5 11800
subst 11777 11778 77 11796 11801
* 11772 1
* 1 11772
= 11803 11804
spec 66 18 946
spec 11805 1 11806
subst 11774 11775 77 11802 11807
gen 11808
gen 11809
gen 11810
mp 81 11771 11811
intro 11812
* 17 10891
* 17 193
+ 69 11815
= 11814 11816
imp 72 11817
all 11818
* 5 8163
+ 59 11703
= 11820 11821
ind 72
* 17 8131
= 11824 1
= 69 1
+ 59 0
+ 69 0
= 11828 11749
refl 11827
law 11830
subst 11829 0 11703 11718 11831
= 1 11828
add0 59
law 11834
subst 11833 11827 59 11835 11831
subst 11826 11827 11821 11832 11836
= 11824 70
refl 11820
law 11839
subst 11838 8163 1 8167 11840
subst 11825 59 11821 11837 11841
mp 11822 11823 11842
* 112 10905
= 11844 1
* 17 9
s 18
* 112 11847
= 11848 1
+ 68 17
* 112 18
+ 11851 112
= 11852 1
+ 71 17
+ 433 148
+ 11855 112
= 11856 1
+ 70 17
+ 69 11858
+ 148 112
+ 433 11860
+ 433 1
= 11861 11862
* 112 6
= 1 11864
mulS 17 1
law 11866
refl 11815
law 11868
subst 11865 11815 11858 11867 11869
refl 11859
law 11871
subst 11863 11858 11815 11870 11872
+ 11855 1
+ 433 11783
= 11874 11875
+ 6147 5
+ 11877 1
+ 6147 8
= 11878 11879
all 11880
spec 23 69 946
spec 11881 70 11882
spec 11876 17 11883
subst 11857 11859 11816 11873 11884
= 11852 3147
refl 11850
law 11887
subst 11886 68 71 946 11888
subst 11853 11854 11816 11885 11889
mulS 17 8
law 11891
subst 11849 11850 11816 11890 11892
= 11844 338
addS 5 1
law 11895
refl 11814
law 11897
subst 11894 10891 9 11896 11898
subst 11845 11846 11816 11893 11899
intro 11900
gen 11901
mp 11819 11843 11902
gen 11903
gen 11904
mp 75 11813 11905
intro 11906
= 11691 9720
imp 65 11908
all 11909
= 11697 48
ind 65
= 11703 1
* 0 5
= 1 11914
spec 49 1 946
refl 48
law 11917
subst 11915 48 0 11916 11918
subst 11913 0 48 11919 11708
mp 11911 11912 11920
= 11738 1
= 11735 1
+ 64 5
* 6 17
= 1 11925
spec 62 1 946
spec 61 5 11927
refl 9720
law 11929
subst 11926 9720 11924 11928 11930
= 11735 42
refl 11733
law 11933
subst 11932 59 64 946 11934
subst 11923 11924 9720 11931 11935
subst 11922 11733 9720 11936 11741
intro 11937
gen 11938
mp 11910 11921 11939
gen 11940
mp 67 11907 11941
intro 11942
* 6 193
+ 11691 193
= 11944 11945
imp 61 11946
all 11947
+ 11697 0
= 9844 11949
ind 61
= 9848 1
+ 11703 0
= 1 11953
add0 11697
law 11955
refl 11949
law 11957
subst 11954 11949 11697 11956 11958
subst 9694 11697 11949 11959 11711
subst 11952 0 11949 11960 9852
mp 11950 11951 11961
* 168 6
= 11963 1
+ 8388 168
= 11965 1
+ 60 6
+ 69 5
+ 11968 168
= 11969 1
+ 60 5
s 11971
+ 11968 17
s 11973
= 11974 1
+ 11733 1
s 11976
+ 11735 5
s 11978
= 11979 1
+ 11733 193
+ 11735 6
= 11982 10893
refl 11981
law 11984
subst 11983 11733 11691 11744 11985
= 1 11982
addS 11733 1
law 11988
subst 11987 11981 11977 11989 11985
subst 11980 11981 11945 11986 11990
= 11974 193
+ 11968 1
+ 11749 5
= 11993 11994
+ 526 1
+ 11862 5
= 11996 11997
all 11998
spec 29 59 946
spec 11999 1 12000
spec 11995 5 12001
refl 11972
law 12003
subst 11992 11971 11976 12002 12004
subst 11975 11977 11945 11991 12005
addS 60 5
law 12007
subst 11970 11972 11945 12006 12008
= 11965 10897
subst 12010 58 60 946 9972
subst 11966 11967 11945 12009 12011
mulS 6 1
law 12013
subst 11964 9970 11945 12012 12014
intro 12015
gen 12016
mp 11948 11962 12017
gen 12018
mp 63 11943 12019
intro 12020
* 51 193
= 12022 193
imp 56 12023
all 12024
= 10535 0
ind 56
mp 12026 12027 10615
* 51 6
= 12029 1
+ 55 51
+ 217 51
= 12032 1
+ 55 0
s 12034
+ 217 0
s 12036
= 12037 1
s 55
= 218 193
refl 12039
law 12041
subst 12040 55 1 946 12042
= 12037 193
add0 55
law 12045
refl 12035
law 12047
subst 12044 12034 55 12046 12048
subst 12038 12039 193 12043 12049
addS 55 0
law 12051
subst 12033 12035 193 12050 12052
mulS 51 1
law 12054
subst 12030 12031 193 12053 12055
intro 12056
gen 12057
mp 12025 12028 12058
mp 57 12021 12059
intro 12060
= 5510 1
+ 11697 1
+ 11703 5
= 12064 1
= 12064 13
refl 12063
law 12067
subst 12066 11697 0 11708 12068
subst 12065 2 1 11677 12069
mulS 1 0
law 12071
subst 12062 12063 1 12070 12072
gen 12073
mp 54 12061 12074
intro 12075
* 0 193
= 12077 0
imp 49 12078
all 12079
* 0 0
= 12081 0
ind 49
mul0 0
law 12084
mp 12082 12083 12085
* 0 6
= 12087 1
+ 48 0
+ 11914 0
= 12090 1
add0 48
law 12092
subst 12091 48 0 946 12093
mulS 0 1
law 12095
subst 12088 12089 0 12094 12096
intro 12097
gen 12098
mp 12080 12086 12099
mp 50 12076 12100
intro 12101
= 113 25
imp 12103 4241
= 128 8
= 127 5
imp 12105 12106
all 12107
spec 40 17 946
spec 12108 5 12109
spec 12104 1 12110
= 135 1
= 10953 1
spec 14 5 8159
subst 12113 13 8 12114 946
subst 12112 42 8 12115 10989
mp 36 12111 12116
intro 12117
gen 12118
gen 12119
gen 12120
mp 47 12102 12121
intro 12122
+ 17 193
= 12124 10891
imp 12125 37
imp 38 12126
all 12127
= 8131 8163
imp 12129 104
ind 38
subst 11657 8163 1 8167 946
subst 1974 8131 1 12132 10910
intro 12133
mp 12130 12131 12134
= 10948 9
inj 25 8
law 12137
+ 112 6
= 12139 1
subst 12140 10891 9 11896 946
= 1 12139
addS 17 1
law 12143
refl 12124
law 12145
subst 12142 12124 10948 12144 12146
subst 10951 12124 9 12141 12147
mp 12136 12138 12148
mp 36 946 12149
intro 12150
intro 12151
gen 12152
mp 12128 12135 12153
gen 12154
gen 12155
mp 41 12123 12156
intro 12157
+ 112 18
= 12159 1
+ 11772 5
= 12161 1
+ 5468 1
+ 17 112
+ 12164 1
= 12165 6222
spec 5416 17 5417
spec 12166 1 12167
= 12161 13
spec 3148 5 3149
refl 19
law 12171
subst 12169 18 5468 12170 12172
subst 12162 12163 31 12168 12173
= 1 12161
+ 11772 1
= 12176 6221
spec 6246 5 6247
spec 12177 1 12178
subst 12175 19 20 12179 12172
subst 12160 19 31 12174 12180
gen 12181
gen 12182
gen 12183
mp 35 12158 12184
intro 12185
+ 17 13
+ 135 17
= 1 12188
spec 6246 1 6247
spec 5415 5 12190
refl 26
law 12192
subst 12189 26 12187 12191 12193
= 12159 113
refl 20
law 12196
subst 12195 8 13 5727 12197
subst 12160 12187 26 12194 12198
subst 12162 20 26 12199 12179
gen 12200
gen 12201
gen 12202
mp 30 12186 12203
intro 12204
+ 18 193
+ 17 10891
= 12206 12207
imp 21 12208
all 12209
+ 8 0
+ 5 8163
= 12211 12212
ind 21
+ 18 0
= 12215 1
= 18 25
= 1 8131
refl 8163
law 12219
subst 12218 8163 1 8167 12220
refl 8
law 12222
subst 12217 1 8163 12221 12223
add0 8
law 12225
subst 12216 8 12212 12224 12226
mp 12213 12214 12227
+ 11772 6
= 12229 1
s 19
s 12161
= 12232 1
s 20
s 12159
= 12235 1
+ 17 9
+ 112 11847
= 12238 113
= 1 10905
subst 12240 10891 9 11896 10921
refl 12237
law 12242
subst 12239 9 10891 12241 12243
= 1 12238
addS 17 8
law 12246
subst 12245 12237 12234 12247 12243
subst 12236 12237 12207 12244 12248
= 12232 193
refl 12231
law 12251
subst 12250 19 20 946 12252
subst 12233 12234 12207 12249 12253
addS 18 1
law 12255
subst 12230 12231 12207 12254 12256
intro 12257
gen 12258
mp 12210 12228 12259
gen 12260
gen 12261
mp 24 12205 12262
intro 12263
= 10891 8101
imp 14 12265
all 12266
= 8163 2
ind 14
+ 0 5
= 1 12270
refl 2
law 12272
subst 12271 2 1 11677 12273
subst 11655 1 2 12274 8167
mp 12268 12269 12275
= 11847 1
s 13
= 1 8104
spec 11 1 946
spec 10 5 12280
subst 12279 8101 12278 12281 8179
= 11847 193
refl 9
law 12284
subst 12283 8 13 946 12285
subst 12277 12278 8101 12282 12286
subst 10906 9 8101 12287 11896
intro 12288
gen 12289
mp 12267 12276 12290
gen 12291
mp 16 12264 12292
intro 12293
+ 6 193
s 10891
= 12295 12296
imp 10 12297
all 12298
+ 193 0
= 12300 8164
ind 10
+ 6 0
= 12303 1
subst 10842 1 8163 12221 10867
add0 193
law 12306
subst 12304 193 8164 12305 12307
mp 12301 12302 12308
+ 168 6
= 12310 1
s 7
s 8107
= 12313 1
s 9
s 11847
= 12316 193
refl 12315
law 12318
subst 12317 9 10891 12241 12319
= 12313 193
refl 12312
law 12322
subst 12321 7 9 946 12323
subst 12314 12315 12296 12320 12324
addS 6 1
law 12326
subst 12311 12312 12296 12325 12327
intro 12328
gen 12329
mp 12299 12309 12330
gen 12331
mp 12 12294 12332
intro 12333
+ 0 193
= 12335 193
imp 3 12336
all 12337
= 10632 0
ind 3
mp 12339 12340 10634
+ 0 6
= 12342 1
s 2
s 12270
= 12345 193
refl 12344
law 12347
subst 12346 2 1 946 12348
addS 0 1
law 12350
subst 12343 12344 193 12349 12351
intro 12352
gen 12353
mp 12338 12341 12354
mp 4 12334 12355"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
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
    (link Peanis.Theory.pa target part7.rest 3 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Peanlib.Checked.totient_total

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace Peanlib.Checked.totient_total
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

end Peanlib.Checked.totient_total

namespace Peanlib.Structural
open Peanlib.Compare
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
theorem equivalent : (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = 0) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (n1 + n2)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = n9) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((n11 * n12) = n9) → False)) → False) → (((n11 = (Nat.succ 0)) → False) → (n11 = n9)))) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (Nat.succ n10))) → False)) → False) → False)) → False)) → (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = n9) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((n11 * n12) = n9) → False)) → False) → (((n11 = (Nat.succ 0)) → False) → (n11 = n9)))) → False)) → False) → False) → ((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n10)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ (n1 + n2)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (n1 + n2)) * n8))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = n9) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((n11 * n12) = n9) → False)) → False) → (((n11 = (Nat.succ 0)) → False) → (n11 = n9)))) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (Nat.succ n10))) → False)) → False) → False)) → False)) → (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = n9) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((n11 * n12) = n9) → False)) → False) → (((n11 = (Nat.succ 0)) → False) → (n11 = n9)))) → False)) → False) → False) → ((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n10)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (((∀ n12 : Nat, (((n11 * n12) = n0) → False)) → False) → (((∀ n12 : Nat, (((n11 * n12) = n9) → False)) → False) → (n11 = (Nat.succ 0))))) → ((((∀ n11 : Nat, ((((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (Nat.succ n10))) → False)) → False) → False)) → False)) → ((((∀ n11 : Nat, (((∀ n12 : Nat, (((n11 * n12) = n0) → False)) → False) → (((∀ n12 : Nat, (((n11 * n12) = n9) → False)) → False) → (n11 = (Nat.succ 0))))) → False) → ((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n10)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n0 = 0) → (n6 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n0) → False)) → False) → ((((n0 * n6) + n7) = n2) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n7 : Nat, (((n3 + n7) = (n4 + (n5 * (n6 + (Nat.succ 0))))) → False)) → False)))))))))))))) ↔ (∀ a0 : Nat, (∀ a1 : Nat, (∀ a2 : Nat, ((¬ (a0 = 0)) → ((a0 < a1) → ((countBelow (a1 + a2)) ≤ ((countBelow a1) + ((phiNat a0) * ((a2 / a0) + 1))))))))) :=
  (forall_congr' (fun a0 : Nat => (forall_congr' (fun a1 : Nat => (forall_congr' (fun a2 : Nat => (imp_congr (imp_congr Iff.rfl Iff.rfl) (imp_congr (nltIff a0 a1) (by
    constructor
    · intro source
      exact (nleIff (countBelow (a1 + a2)) ((countBelow a1) + ((phiNat a0) * ((a2 / a0) + 1)))).mp (source (countBelow (a1 + a2)) (countBelow a1) (phiNat a0) (a2 / a0) ((nPrimeBelowIff Peanlib.Checked.scope_prime_count_total.exportedNegative (a1 + a2) (countBelow (a1 + a2))).mpr rfl) ((nPrimeBelowIff Peanlib.Checked.scope_prime_count_total.exportedNegative a1 (countBelow a1)).mpr rfl) ((nTotientIff Peanlib.Checked.totient_total.exportedNegative a0 (phiNat a0)).mpr rfl) ((ndivIff a2 a0 (a2 / a0)).mpr rfl))
    · intro source g0 g1 g2 g3 hg0 hg1 hg2 hg3
      have eg0 := (nPrimeBelowIff Peanlib.Checked.scope_prime_count_total.exportedNegative (a1 + a2) g0).mp hg0
      have eg1 := (nPrimeBelowIff Peanlib.Checked.scope_prime_count_total.exportedNegative a1 g1).mp hg1
      have eg2 := (nTotientIff Peanlib.Checked.totient_total.exportedNegative a0 g2).mp hg2
      have eg3 := (ndivIff a2 a0 g3).mp hg3
      subst g0
      subst g1
      subst g2
      subst g3
      exact (nleIff (countBelow (a1 + a2)) ((countBelow a1) + ((phiNat a0) * ((a2 / a0) + 1)))).mpr source)))))))))
theorem original : (∀ a0 : Nat, (∀ a1 : Nat, (∀ a2 : Nat, ((¬ (a0 = 0)) → ((a0 < a1) → ((countBelow (a1 + a2)) ≤ ((countBelow a1) + ((phiNat a0) * ((a2 / a0) + 1))))))))) := equivalent.mp Replay.exportedNegative
end Peanlib.Structural
#print axioms Peanlib.Structural.equivalent
#print axioms Peanlib.Structural.original
