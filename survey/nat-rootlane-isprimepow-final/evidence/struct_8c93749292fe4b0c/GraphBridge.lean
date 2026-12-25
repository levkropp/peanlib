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

namespace Peanlib.Compare
abbrev PPPrimeNeg (n : Nat) := nPair (nle 2 n) (∀ d : Nat, nDvd d n → (d = 1 → False) → d = n)
-- The second component is a universal proposition, not a function term.
abbrev PrimePowNeg (n : Nat) := nEx fun p => nPair (nle p n)
  (nEx fun k => nPair (nle k n) (nPair (PPPrimeNeg p) (nPair (nle 1 k) (nTrace (fun _ x => x*p) k n))))
abbrev BoundedPrimePow (n : Nat) := ∃ p, p ≤ n ∧ ∃ k, k ≤ n ∧ primeNat p ∧ 0 < k ∧ n = Nat.pow p k

instance ppSplitAnd {P Q : Prop} [Splits P] [Splits Q] : Splits (P ∧ Q) :=
  ⟨Splits.split.elim (fun p => Splits.split.elim (fun q => Or.inl ⟨p,q⟩) (fun nq => Or.inr fun h => nq h.2)) (fun np => Or.inr fun h => np h.1)⟩

instance ppSplitBounded (P : Nat → Prop) [∀ k, Splits (P k)] (n : Nat) : Splits (∃ k, k≤n ∧ P k) :=
  ⟨(splitWindow P n.succ).elim
    (fun ⟨k,h,p⟩ => Or.inl ⟨k,Nat.le_of_lt_succ h,p⟩)
    (fun no => Or.inr fun ⟨k,h,p⟩ => no ⟨k,Nat.lt_succ_of_le h,p⟩)⟩

theorem nPrimePowIff (total : ∀ a n, nEx (nTrace (fun _ x => x*a) n)) (n : Nat) :
    PrimePowNeg n ↔ BoundedPrimePow n := by
  unfold PrimePowNeg BoundedPrimePow PPPrimeNeg
  exact nExistsIff fun p => nAndIff (nleIff p n)
    (nExistsIff fun k => nAndIff (nleIff k n)
      (nAndIff (nPrimeIff p) (nAndIff (nltIff 0 k) (nPowerIff total p k n))))

end Peanlib.Compare



namespace Peanlib.Checked.nat_mul_le_pow
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n0
z
s 1
= 0 2
bot
imp 3 4
s 2
+ 6 0
v n1
* 2 8
s 9
= 7 10
imp 11 4
all 12
imp 13 4
v n2
* 0 10
+ 16 2
= 15 17
imp 18 4
all 19
imp 20 4
imp 21 4
imp 14 22
imp 23 4
s 15
+ 25 0
v n6
= 26 27
imp 28 4
all 29
imp 30 4
s 8
+ 32 0
v n3
* 25 34
s 35
= 33 36
imp 37 4
all 38
imp 39 4
v n4
* 0 36
+ 42 8
= 41 43
imp 44 4
all 45
imp 46 4
imp 47 4
imp 40 48
imp 49 4
v n7
* 8 51
s 52
+ 53 0
s 25
* 55 34
s 56
= 54 57
imp 58 4
all 59
imp 60 4
* 0 57
+ 62 52
= 41 63
imp 64 4
all 65
imp 66 4
imp 67 4
imp 61 68
imp 69 4
imp 50 70
imp 31 71
all 72
all 73
s 34
+ 75 0
s 41
* 77 8
s 78
= 76 79
imp 80 4
all 81
imp 82 4
* 0 79
+ 84 34
= 15 85
imp 86 4
all 87
imp 88 4
imp 89 4
imp 83 90
imp 91 4
imp 92 4
imp 74 93
imp 94 4
imp 95 4
imp 24 96
imp 97 4
imp 98 4
all 99
imp 100 4
imp 101 4
all 102
imp 103 4
* 34 15
+ 105 0
= 106 8
imp 107 4
all 108
imp 109 4
imp 104 110
all 111
all 112
imp 5 113
all 114"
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
= 216 6
imp 217 89
all 218
imp 219 89
all 220
s 112
= 7 222
imp 223 89
all 224
imp 225 89
* 222 1
+ 227 5
= 228 17
imp 229 89
all 230
imp 231 89
imp 232 89
imp 226 233
imp 234 89
imp 235 89
all 236
imp 237 89
all 238
all 239
* 168 112
s 241
= 7 242
imp 243 89
all 244
imp 245 89
* 242 1
+ 247 5
= 248 127
imp 249 89
all 250
imp 251 89
imp 252 89
imp 246 253
imp 254 89
* 1 242
+ 256 5
= 127 257
imp 258 89
all 259
imp 260 89
imp 261 89
imp 246 262
imp 263 89
imp 255 264
all 265
all 266
all 267
all 268
imp 264 89
all 270
imp 271 89
all 272
all 273
all 274
= 7 17
imp 276 89
all 277
imp 278 89
imp 200 279
all 280
all 281
s 127
+ 283 1
v n5
s 285
= 284 286
imp 287 89
all 288
imp 289 89
* 283 5
+ 291 112
= 292 285
* 283 1
+ 294 17
= 295 285
imp 296 204
imp 293 297
imp 290 298
all 299
all 300
all 301
all 302
all 303
all 304
= 169 222
imp 306 89
all 307
imp 308 89
+ 227 17
= 310 127
imp 311 89
all 312
imp 313 89
imp 314 89
imp 309 315
imp 316 89
= 228 127
imp 318 89
all 319
imp 320 89
imp 321 89
imp 226 322
imp 323 89
imp 324 104
imp 317 325
all 326
all 327
all 328
all 329
imp 264 255
all 331
all 332
all 333
all 334
* 222 127
s 336
= 169 337
imp 338 89
all 339
imp 340 89
* 1 337
+ 342 17
= 285 343
imp 344 89
all 345
imp 346 89
imp 347 89
imp 341 348
imp 349 89
= 7 337
imp 351 89
all 352
imp 353 89
+ 342 5
= 285 355
imp 356 89
all 357
imp 358 89
imp 359 89
imp 354 360
imp 361 89
imp 362 104
imp 350 363
all 364
all 365
all 366
all 367
all 368
s 51
+ 370 1
* 51 5
s 372
= 371 373
imp 374 89
all 375
imp 376 89
* 1 373
+ 378 51
= 17 379
imp 380 89
all 381
imp 382 89
imp 383 89
imp 377 384
imp 385 89
v n6
s 387
= 169 388
imp 389 89
all 390
imp 391 89
v n7
* 5 393
s 394
+ 395 1
s 168
* 397 112
s 398
= 396 399
imp 400 89
all 401
imp 402 89
* 1 399
+ 404 394
= 127 405
imp 406 89
all 407
imp 408 89
imp 409 89
imp 403 410
imp 411 89
imp 264 412
imp 392 413
all 414
all 415
+ 222 1
s 283
* 418 5
s 419
= 417 420
imp 421 89
all 422
imp 423 89
* 1 420
+ 425 112
= 17 426
imp 427 89
all 428
imp 429 89
imp 430 89
imp 424 431
imp 432 89
imp 433 89
imp 416 434
imp 435 89
imp 436 89
imp 386 437
imp 438 89
imp 439 89
all 440
imp 441 89
imp 442 89
all 443
imp 444 89
= 169 393
imp 446 89
all 447
imp 448 89
v n8
* 5 450
s 451
+ 452 1
= 453 399
imp 454 89
all 455
imp 456 89
+ 404 451
= 127 458
imp 459 89
all 460
imp 461 89
imp 462 89
imp 457 463
imp 464 89
imp 264 465
imp 449 466
all 467
all 468
* 286 5
s 470
= 417 471
imp 472 89
all 473
imp 474 89
* 1 471
+ 476 112
= 17 477
imp 478 89
all 479
imp 480 89
imp 481 89
imp 475 482
imp 483 89
imp 484 89
imp 469 485
imp 486 89
imp 487 89
imp 386 488
imp 489 89
imp 490 89
all 491
imp 492 89
imp 493 89
all 494
imp 495 89
* 1 112
= 5 497
imp 498 89
imp 496 499
imp 500 89
imp 501 89
all 502
imp 503 89
imp 445 504
all 505
all 506
all 507
= 169 0
imp 509 89
all 510
imp 511 89
* 5 387
s 513
+ 514 1
= 515 399
imp 516 89
all 517
imp 518 89
+ 404 513
= 127 520
imp 521 89
all 522
imp 523 89
imp 524 89
imp 519 525
imp 526 89
imp 264 527
imp 512 528
all 529
all 530
= 417 373
imp 532 89
all 533
imp 534 89
+ 378 112
= 17 536
imp 537 89
all 538
imp 539 89
imp 540 89
imp 535 541
imp 542 89
imp 543 89
imp 531 544
imp 545 89
imp 546 89
imp 386 547
imp 548 89
imp 549 89
all 550
imp 551 89
imp 552 89
all 553
imp 554 89
= 1 51
imp 555 556
all 557
all 558
= 284 471
imp 560 89
all 561
imp 562 89
+ 476 127
= 17 564
imp 565 89
all 566
imp 567 89
imp 568 89
imp 563 569
imp 570 89
imp 571 89
imp 469 572
imp 573 89
imp 574 89
imp 386 575
imp 576 89
imp 577 89
all 578
imp 579 89
imp 580 89
all 581
imp 582 89
imp 496 104
imp 583 584
all 585
all 586
all 587
all 588
= 216 17
imp 590 89
all 591
imp 592 89
= 216 5
imp 594 89
all 595
imp 596 89
= 216 69
imp 598 89
all 599
imp 600 89
imp 597 601
imp 593 602
all 603
all 604
* 112 1
= 606 17
imp 607 89
all 608
imp 609 89
= 606 69
imp 611 89
all 612
imp 613 89
imp 610 614
all 615
all 616
all 617
imp 173 108
all 619
all 620
= 25 69
imp 622 89
all 623
imp 624 89
imp 597 625
all 626
all 627
= 8 112
imp 629 89
all 630
imp 631 89
= 59 17
imp 633 89
all 634
imp 635 89
imp 632 636
imp 597 637
all 638
imp 121 89
imp 639 640
imp 641 89
imp 642 89
imp 597 643
imp 644 89
imp 645 89
all 646
imp 647 89
all 648
all 649
imp 597 197
all 651
* 5 5
* 5 653
s 654
= 58 655
imp 656 89
all 657
imp 658 89
imp 597 659
all 660
* 112 17
* 662 59
* 148 70
= 663 664
all 665
all 666
all 667
all 668
= 216 127
imp 670 89
all 671
imp 672 89
= 8 127
imp 674 89
all 675
imp 676 89
= 59 285
imp 678 89
all 679
imp 680 89
imp 677 681
imp 597 682
all 683
= 25 112
imp 685 89
all 686
imp 687 89
* 168 285
s 689
* 690 5
* 222 285
s 692
* 693 1
s 694
= 691 695
imp 696 89
all 697
imp 698 89
imp 699 89
all 700
imp 701 89
imp 279 702
imp 688 703
imp 684 704
imp 673 705
all 706
all 707
all 708
all 709
s 70
* 5 711
+ 712 1
* 17 713
s 714
s 69
* 716 711
= 715 717
all 718
all 719
all 720
= 59 112
imp 722 89
all 723
imp 724 89
imp 204 725
imp 597 726
all 727
= 7 112
imp 729 89
all 730
imp 731 89
* 6 127
s 733
* 734 1
* 337 17
s 736
= 735 737
imp 738 89
all 739
imp 740 89
imp 732 741
all 742
imp 743 89
all 744
imp 745 89
imp 728 746
imp 593 747
all 748
all 749
s 227
+ 662 5
* 751 752
+ 17 753
* 1 752
+ 755 17
* 756 222
+ 757 5
= 754 758
all 759
all 760
all 761
all 762
* 337 1
= 764 5
imp 765 89
all 766
imp 767 89
+ 285 5
= 769 343
imp 770 89
all 771
imp 772 89
imp 773 89
imp 341 774
imp 775 89
imp 768 776
imp 350 777
all 778
all 779
all 780
all 781
all 782
= 216 112
imp 784 89
all 785
imp 786 89
= 59 127
imp 788 89
all 789
imp 790 89
imp 632 791
imp 597 792
all 793
= 5 343
imp 795 89
all 796
imp 797 89
imp 798 89
imp 341 799
imp 800 89
= 169 285
imp 802 89
all 803
imp 804 89
* 168 387
s 806
= 7 807
imp 808 89
all 809
imp 810 89
* 1 807
+ 812 5
= 393 813
imp 814 89
all 815
imp 816 89
imp 817 89
imp 811 818
imp 819 89
= 112 813
imp 821 89
all 822
imp 823 89
imp 824 89
imp 811 825
imp 826 89
imp 820 827
imp 805 828
all 829
all 830
imp 831 89
imp 801 832
imp 833 89
imp 834 89
all 835
imp 836 89
imp 632 837
imp 794 838
imp 787 839
all 840
all 841
all 842
all 843
imp 264 677
all 845
all 846
all 847
all 848
= 128 5
imp 850 89
all 851
imp 852 89
* 168 127
s 854
= 7 855
imp 856 89
all 857
imp 858 89
* 1 855
+ 860 5
= 112 861
imp 862 89
all 863
imp 864 89
imp 865 89
imp 859 866
imp 867 89
imp 820 868
imp 805 869
all 870
all 871
imp 872 89
all 873
imp 874 89
imp 853 875
imp 639 876
imp 597 877
all 878
all 879
all 880
all 881
s 291
= 417 883
imp 884 89
all 885
imp 886 89
* 1 883
+ 888 112
= 17 889
imp 890 89
all 891
imp 892 89
imp 893 89
imp 887 894
imp 895 89
= 169 387
imp 897 89
all 898
imp 899 89
* 168 393
s 901
= 7 902
imp 903 89
all 904
imp 905 89
* 1 902
+ 907 5
= 450 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 906 913
imp 914 89
imp 915 264
imp 900 916
all 917
all 918
imp 919 89
imp 896 920
imp 921 89
imp 922 89
all 923
imp 924 89
imp 925 89
all 926
imp 927 89
all 928
all 929
all 930
all 931
* 168 450
s 933
= 7 934
imp 935 89
all 936
imp 937 89
v n9
* 1 934
+ 940 5
= 939 941
imp 942 89
all 943
imp 944 89
imp 945 89
imp 938 946
imp 947 89
imp 948 820
imp 805 949
all 950
all 951
= 169 112
imp 953 89
all 954
imp 955 89
= 285 861
imp 957 89
all 958
imp 959 89
imp 960 89
imp 859 961
imp 962 89
imp 963 820
imp 956 964
imp 952 965
all 966
all 967
all 968
all 969
all 970
all 971
all 972
imp 900 413
all 974
all 975
imp 896 89
imp 976 977
imp 978 89
imp 979 89
imp 386 980
imp 981 89
imp 982 89
all 983
imp 984 89
imp 985 89
all 986
imp 987 89
* 112 285
s 989
+ 990 1
= 991 420
imp 992 89
all 993
imp 994 89
+ 425 989
= 17 996
imp 997 89
all 998
imp 999 89
imp 1000 89
imp 995 1001
imp 1002 89
imp 1003 89
imp 416 1004
imp 1005 89
imp 1006 89
imp 386 1007
imp 1008 89
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 988 1015
all 1016
all 1017
all 1018
* 5 285
s 1020
+ 1021 1
= 1022 399
imp 1023 89
all 1024
imp 1025 89
+ 404 1020
= 127 1027
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
imp 1026 1032
imp 1033 89
imp 264 1034
imp 512 1035
all 1036
all 1037
imp 386 89
imp 1038 1039
imp 1040 89
imp 1041 89
imp 386 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
all 1050
= 169 51
imp 1052 89
all 1053
imp 1054 89
imp 1055 1035
all 1056
all 1057
* 370 5
s 1059
= 417 1060
imp 1061 89
all 1062
imp 1063 89
* 1 1060
+ 1065 112
= 17 1066
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
imp 1064 1071
imp 1072 89
imp 1073 89
imp 1058 1074
imp 1075 89
imp 1076 89
imp 386 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
all 1085
+ 662 1
= 1087 5
imp 1088 89
all 1089
imp 1090 89
imp 988 1091
all 1092
* 112 168
+ 1094 1
= 1095 5
imp 1096 89
all 1097
imp 1098 89
imp 445 1099
all 1100
imp 1093 1101
all 1102
* 17 0
+ 1104 1
= 1105 5
imp 1106 89
all 1107
imp 1108 89
imp 555 1109
all 1110
ind 1093
= 1105 0
imp 1113 89
all 1114
imp 1115 89
* 112 0
+ 1117 1
= 1118 0
imp 1119 89
all 1120
imp 1121 89
= 1118 5
imp 1123 89
all 1124
imp 1125 89
imp 97 1126
imp 1122 1127
* 127 0
+ 1129 1
= 1130 17
imp 1131 89
all 1132
imp 1133 89
= 1130 5
imp 1135 89
all 1136
imp 1137 89
imp 108 1138
imp 1134 1139
all 1140
* 5 0
hyp
spec 125 1142 1143
spec 1141 0 1144
spec 1128 1 1145
= 1142 0
= 1104 1
imp 1148 1126
spec 110 1142 1143
spec 1149 0 1150
mul0 5
law 1152
mp 1147 1151 1153
mp 1116 1146 1154
= 2 17
imp 1156 89
all 1157
imp 1158 89
imp 108 97
imp 1159 1160
all 1161
spec 125 0 1143
spec 1162 1 1163
spec 1161 1 1164
spec 97 1 1143
mp 97 1165 1166
= 1 1
spec 110 1 1143
spec 109 1 1169
refl 1
law 1171
mp 1168 1170 1172
mp 92 1167 1173
mp 97 1155 1174
intro 1175
gen 1176
mp 1111 1112 1177
= 17 0
imp 1179 89
= 5 0
imp 1181 89
s 393
= 169 1183
imp 1184 89
all 1185
imp 1186 89
imp 1187 466
all 1188
all 1189
s 286
* 1191 5
s 1192
= 417 1193
imp 1194 89
all 1195
imp 1196 89
* 1 1193
+ 1198 112
= 17 1199
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
imp 1197 1204
imp 1205 89
imp 1206 89
imp 1190 1207
imp 1208 89
imp 1209 89
imp 386 1210
imp 1211 89
imp 1212 89
all 1213
imp 1214 89
imp 1215 89
all 1216
imp 1217 89
= 169 450
imp 1219 89
all 1220
imp 1221 89
* 5 939
s 1223
+ 1224 1
= 1225 399
imp 1226 89
all 1227
imp 1228 89
+ 404 1223
= 127 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1229 1235
imp 1236 89
imp 264 1237
imp 1222 1238
all 1239
all 1240
* 388 5
s 1242
= 417 1243
imp 1244 89
all 1245
imp 1246 89
* 1 1243
+ 1248 112
= 17 1249
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
imp 1247 1254
imp 1255 89
imp 1256 89
imp 1241 1257
imp 1258 89
imp 1259 89
imp 386 1260
imp 1261 89
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
all 1266
imp 1267 89
* 1 127
= 5 1269
imp 1270 89
imp 1268 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
imp 1218 1276
imp 392 1238
all 1278
all 1279
imp 1280 434
imp 1281 89
imp 1282 89
imp 386 1283
imp 1284 89
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
v n10
* 5 1292
s 1293
+ 1294 1
= 1295 399
imp 1296 89
all 1297
imp 1298 89
+ 404 1293
= 127 1300
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
imp 1299 1305
imp 1306 89
imp 264 1307
imp 449 1308
all 1309
all 1310
imp 1311 485
imp 1312 89
imp 1313 89
imp 386 1314
imp 1315 89
imp 1316 89
all 1317
imp 1318 89
imp 1319 89
all 1320
imp 1321 89
* 1 285
= 5 1323
imp 1324 89
imp 1322 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
imp 1291 1330
all 1331
spec 507 17 1143
spec 1332 5 1333
spec 1277 1 1334
mp 445 1335 1143
* 127 222
+ 1337 1
= 1338 17
imp 1339 89
all 1340
imp 1341 89
* 127 112
+ 1343 127
+ 1344 1
= 1345 17
imp 1346 89
all 1347
imp 1348 89
= 1338 1344
imp 1350 89
all 1351
imp 1352 89
* 285 283
+ 1354 1
* 285 127
+ 1356 285
= 1355 1357
imp 1358 89
all 1359
imp 1360 89
+ 1357 1
= 1362 5
imp 1363 89
all 1364
imp 1365 89
= 1355 5
imp 1367 89
all 1368
imp 1369 89
imp 1366 1370
imp 1361 1371
* 387 286
+ 1373 1
= 1374 17
imp 1375 89
all 1376
imp 1377 89
= 1374 5
imp 1379 89
all 1380
imp 1381 89
imp 108 1382
imp 1378 1383
all 1384
+ 662 112
spec 125 1094 1143
spec 1385 1386 1387
spec 1372 5 1388
= 1094 1386
= 1337 1
imp 1391 1370
spec 110 1094 1143
spec 1392 1386 1393
* 17 112
+ 1395 112
= 1 1344
+ 1 127
= 1344 1398
* 127 1
= 1400 1269
spec 66 112 1143
spec 1401 17 1402
refl 1386
law 1404
subst 1399 662 1395 1403 1405
subst 1397 1386 1396 1406 1405
+ 51 17
* 112 1408
+ 51 112
* 127 1410
= 1411 1
+ 112 1395
= 128 1398
spec 15 112 1143
spec 1414 1395 1415
* 112 51
+ 1417 662
* 127 51
+ 1419 1343
= 1420 1
+ 112 662
+ 127 1343
= 1423 128
refl 1422
law 1425
subst 1424 662 1395 1403 1426
+ 1 1343
= 1420 1428
spec 53 112 1143
refl 1418
law 1431
subst 1429 1417 112 1430 1432
subst 1421 1422 1413 1427 1433
* 127 216
+ 1419 1400
= 1435 1436
* 285 8
* 285 5
* 285 1
+ 1439 1440
= 1438 1441
all 1442
spec 74 112 1143
spec 1443 51 1444
spec 1437 17 1445
subst 1412 1418 1413 1434 1446
subst 1412 1413 1396 1416 1447
= 1337 1400
= 222 1
+ 17 51
+ 1 112
= 113 1452
spec 15 17 1143
spec 1453 51 1454
+ 112 51
= 1 1456
= 1456 1
+ 17 0
s 1459
+ 112 0
s 1461
= 1462 193
add0 17
law 1464
refl 1460
law 1466
subst 1463 1459 17 1465 1467
addS 17 0
law 1469
subst 1458 1460 168 1468 1470
refl 1451
law 1472
subst 1457 1451 168 1471 1473
subst 1450 1451 1408 1455 1474
refl 1094
law 1476
subst 1449 168 1408 1475 1477
subst 1391 1409 1396 1448 1478
subst 1391 1396 1386 1407 1479
mp 1390 1394 1480
mp 1353 1389 1481
* 5 127
+ 1483 1
= 1484 17
imp 1485 89
all 1486
imp 1487 89
= 1345 1483
imp 1489 89
all 1490
imp 1491 89
* 17 285
= 1362 1493
imp 1494 89
all 1495
imp 1496 89
+ 1493 1
= 1498 5
imp 1499 89
all 1500
imp 1501 89
imp 1502 1366
imp 1497 1503
* 387 285
+ 1505 387
+ 1506 1
= 1507 17
imp 1508 89
all 1509
imp 1510 89
= 1507 5
imp 1512 89
all 1513
imp 1514 89
imp 108 1515
imp 1511 1516
all 1517
spec 125 1386 1143
spec 1518 497 1519
spec 1504 5 1520
+ 5 5
+ 1522 1
= 1523 1483
imp 1524 89
all 1525
imp 1526 89
= 1345 1522
imp 1528 89
all 1529
imp 1530 89
+ 17 17
= 1362 1532
imp 1533 89
all 1534
imp 1535 89
+ 1532 1
= 1537 5
imp 1538 89
all 1539
imp 1540 89
imp 1541 1366
imp 1536 1542
+ 1 1
spec 1518 1544 1519
spec 1543 497 1545
+ 1343 1
= 1547 5
imp 1548 89
all 1549
imp 1550 89
+ 1356 1
= 1552 17
imp 1553 89
all 1554
imp 1555 89
+ 285 1
= 1557 5
imp 1558 89
all 1559
imp 1560 89
= 1362 18
imp 1562 89
all 1563
imp 1564 89
imp 1561 1565
imp 1556 1566
+ 1505 1
= 1568 112
imp 1569 89
all 1570
imp 1571 89
+ 1505 17
+ 1573 1
= 1574 135
imp 1575 89
all 1576
imp 1577 89
imp 108 1578
imp 1572 1579
all 1580
* 393 387
+ 1582 1
= 1583 112
imp 1584 89
all 1585
imp 1586 89
+ 1582 17
+ 1588 1
= 1589 135
imp 1590 89
all 1591
imp 1592 89
imp 108 1593
imp 1587 1594
all 1595
all 1596
spec 144 662 1143
spec 1597 1 1598
spec 1581 112 1599
spec 1567 1 1600
= 1552 5
imp 1602 89
all 1603
imp 1604 89
imp 1268 1605
spec 1606 1 1143
mp 496 1607 1143
mp 1551 1601 1608
= 128 1343
imp 1610 89
all 1611
imp 1612 89
= 1557 1356
imp 1614 89
all 1615
imp 1616 89
imp 1605 1561
imp 1617 1618
+ 387 1
= 1620 17
imp 1621 89
all 1622
imp 1623 89
= 1620 5
imp 1625 89
all 1626
imp 1627 89
imp 108 1628
imp 1624 1629
all 1630
spec 125 112 1143
spec 1631 662 1632
spec 1619 1 1633
+ 1419 1
= 1635 1343
imp 1636 89
all 1637
imp 1638 89
= 128 1419
imp 1640 89
all 1641
imp 1642 89
* 285 51
= 1557 1644
imp 1645 89
all 1646
imp 1647 89
+ 1644 1
= 1649 5
imp 1650 89
all 1651
imp 1652 89
imp 1653 1561
imp 1648 1654
spec 1631 1417 1632
spec 1655 662 1656
= 112 1417
= 127 1
imp 1659 1561
spec 110 112 1143
spec 1660 1417 1661
= 1 1419
refl 1417
law 1664
subst 1663 1417 112 1430 1665
mp 1658 1662 1666
mp 1643 1657 1667
= 1547 1343
imp 1669 89
all 1670
imp 1671 89
= 1649 1356
imp 1673 89
all 1674
imp 1675 89
imp 1605 1653
imp 1676 1677
* 387 51
+ 1679 1
= 1680 17
imp 1681 89
all 1682
imp 1683 89
= 1680 5
imp 1685 89
all 1686
imp 1687 89
imp 108 1688
imp 1684 1689
all 1690
spec 125 1417 1143
spec 1691 662 1692
spec 1678 662 1693
= 128 127
imp 1695 89
all 1696
imp 1697 89
= 1557 285
imp 1699 89
all 1700
imp 1701 89
= 1649 1439
imp 1703 89
all 1704
imp 1705 89
imp 597 1706
imp 1702 1707
= 1620 387
imp 1709 89
all 1710
imp 1711 89
* 387 17
+ 1713 1
* 387 5
= 1714 1715
imp 1716 89
all 1717
imp 1718 89
imp 108 1719
imp 1712 1720
all 1721
+ 393 1
= 1723 112
imp 1724 89
all 1725
imp 1726 89
* 393 17
+ 1728 1
= 1729 148
imp 1730 89
all 1731
imp 1732 89
imp 108 1733
imp 1727 1734
all 1735
all 1736
spec 157 112 1143
spec 1737 112 1738
spec 1722 51 1739
spec 1708 17 1740
spec 92 112 1143
mp 1698 1741 1742
= 0 17
imp 1744 89
= 2 112
imp 1746 89
all 1747
imp 1748 89
= 0 1
imp 1750 89
imp 1751 597
imp 97 1752
spec 210 0 1143
spec 1753 17 1754
spec 97 17 1143
mp 1749 1755 1756
refl 0
law 1758
subst 191 0 17 1143 1759
mp 1179 1143 1760
intro 1761
mp 1745 1757 1762
mp 787 1743 1763
mp 1639 1694 1764
= 662 662
= 1343 1
imp 1767 1605
spec 110 662 1143
spec 1768 662 1769
refl 662
law 1771
mp 1766 1770 1772
mp 1672 1765 1773
mp 1639 1668 1774
mp 1613 1634 1775
mp 1551 1776 1608
mp 853 1609 1777
mp 1531 1546 1778
* 5 370
+ 1780 1
= 1781 1483
imp 1782 89
all 1783
imp 1784 89
= 1523 1780
imp 1786 89
all 1787
imp 1788 89
* 17 370
= 1537 1790
imp 1791 89
all 1792
imp 1793 89
+ 1790 1
= 1795 5
imp 1796 89
all 1797
imp 1798 89
imp 1799 1541
imp 1794 1800
+ 112 112
+ 1802 1
= 1803 17
imp 1804 89
all 1805
imp 1806 89
= 1803 5
imp 1808 89
all 1809
imp 1810 89
imp 108 1811
imp 1807 1812
all 1813
* 1 370
spec 125 1544 1143
spec 1814 1815 1816
spec 1801 497 1817
= 1544 1815
= 1522 1
imp 1820 1541
spec 110 1544 1143
spec 1821 1815 1822
= 1 1780
= 1780 1
+ 51 51
* 1 1826
* 5 1826
= 1828 1
+ 52 52
* 5 51
+ 1831 1831
= 1832 1
+ 1 52
+ 5 1831
= 1835 8
spec 53 1 1143
refl 1834
law 1838
subst 1836 52 1 1837 1839
+ 1 1831
= 1832 1841
refl 1830
law 1843
subst 1842 52 1 1837 1844
subst 1833 1834 1544 1840 1845
* 5 216
+ 1831 59
= 1847 1848
spec 74 1 1143
spec 73 51 1850
spec 1849 51 1851
subst 1829 1830 1544 1846 1852
= 1780 59
= 1 1826
= 1826 1
+ 51 0
s 1857
= 1858 193
add0 51
law 1860
refl 1858
law 1862
subst 1859 1857 51 1861 1863
addS 51 0
law 1865
subst 1856 1858 370 1864 1866
refl 1826
law 1868
subst 1855 1826 370 1867 1869
refl 1815
law 1871
subst 1854 370 1826 1870 1872
subst 1825 1827 1544 1853 1873
subst 1824 1815 1544 1874 1872
mp 1819 1823 1875
mp 1789 1818 1876
= 1484 1483
imp 1878 89
all 1879
imp 1880 89
= 1795 1493
imp 1882 89
all 1883
imp 1884 89
imp 1502 1799
imp 1885 1886
* 112 370
+ 1888 1
= 1889 17
imp 1890 89
all 1891
imp 1892 89
= 1889 5
imp 1894 89
all 1895
imp 1896 89
imp 108 1897
imp 1893 1898
all 1899
spec 125 1815 1143
spec 1900 497 1901
spec 1887 497 1902
= 371 127
imp 1904 89
all 1905
imp 1906 89
= 25 17
imp 1908 89
all 1909
imp 1910 89
= 371 5
imp 1912 89
all 1913
imp 1914 89
= 1795 69
imp 1916 89
all 1917
imp 1918 89
imp 1915 1919
imp 1911 1920
= 113 112
imp 1922 89
all 1923
imp 1924 89
= 1087 148
imp 1926 89
all 1927
imp 1928 89
imp 108 1929
imp 1925 1930
all 1931
spec 157 1 1143
spec 156 1 1933
spec 1932 370 1934
spec 1921 112 1935
spec 92 1 1143
mp 92 1936 1937
= 51 112
imp 1939 89
= 51 1
imp 1941 89
imp 1942 1915
imp 597 1943
spec 210 51 1143
spec 1944 112 1945
= 0 112
imp 1947 89
= 2 127
imp 1949 89
all 1950
imp 1951 89
spec 1753 112 1754
spec 97 112 1143
mp 1952 1953 1954
= 112 0
subst 191 0 112 1143 1759
mp 1956 1143 1957
intro 1958
mp 1948 1955 1959
mp 673 1946 1960
= 112 51
refl 51
law 1963
subst 556 51 112 1143 1964
mp 1962 1143 1965
intro 1966
mp 1940 1961 1967
mp 1907 1938 1968
mp 1785 1903 1969
= 497 497
= 1483 1
imp 1972 1502
spec 110 497 1143
spec 1973 497 1974
refl 497
law 1976
mp 1971 1975 1977
mp 1881 1970 1978
mp 1785 1877 1979
mp 1527 1779 1980
mp 1492 1521 1981
= 497 5
spec 1973 5 1974
= 1 17
refl 5
law 1986
subst 1985 5 497 1143 1987
mp 1983 1984 1988
mp 1488 1982 1989
mp 1349 1482 1990
intro 1991
mp 498 1143 1143
intro 1993
intro 1994
mp 500 1143 1995
intro 1996
dne 1997
mp 498 1992 1998
intro 1999
mp 496 1143 1143
intro 2001
intro 2002
mp 500 1143 2003
intro 2004
dne 2005
mp 496 2000 2006
intro 2007
mp 501 2008 1143
mp 1342 1143 2009
intro 2010
gen 2011
mp 503 1336 2012
intro 2013
dne 2014
mp 1099 1143 2015
intro 2016
* 127 6
+ 2018 1
= 2019 17
imp 2020 89
all 2021
imp 2022 89
subst 1985 5 0 1143 1987
* 17 51
= 2025 1
= 1417 1
= 1635 5
imp 2028 89
all 2029
imp 2030 89
imp 2027 2031
spec 110 2025 1143
spec 2032 1 2033
= 1 5
imp 1055 413
all 2036
all 2037
+ 286 1
= 2039 1060
imp 2040 89
all 2041
imp 2042 89
+ 1065 285
= 17 2044
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
imp 2043 2049
imp 2050 89
imp 2051 89
imp 2038 2052
imp 2053 89
imp 2054 89
imp 386 2055
imp 2056 89
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 2038 1074
imp 2064 89
imp 2065 89
imp 386 2066
imp 2067 89
imp 2068 89
all 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 1055 466
all 2075
all 2076
= 284 1060
imp 2078 89
all 2079
imp 2080 89
+ 1065 127
= 17 2082
imp 2083 89
all 2084
imp 2085 89
imp 2086 89
imp 2081 2087
imp 2088 89
imp 2089 89
imp 2077 2090
imp 2091 89
imp 2092 89
imp 386 2093
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
imp 2077 1074
imp 2102 89
imp 2103 89
imp 386 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
imp 2112 104
imp 2101 2113
imp 1055 1238
all 2115
all 2116
imp 2117 2090
imp 2118 89
imp 2119 89
imp 386 2120
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
imp 2125 89
all 2126
imp 2127 89
imp 2117 1074
imp 2129 89
imp 2130 89
imp 386 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
all 2137
imp 2138 89
imp 2139 104
imp 2128 2140
all 2141
imp 1311 572
imp 2143 89
imp 2144 89
imp 386 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
imp 1322 104
imp 2153 2154
all 2155
all 2156
spec 588 17 1143
spec 2157 51 2158
spec 2142 1 2159
spec 2114 17 2160
imp 805 466
all 2162
all 2163
* 222 5
s 2165
= 284 2166
imp 2167 89
all 2168
imp 2169 89
* 1 2166
+ 2171 127
= 17 2172
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
imp 2170 2177
imp 2178 89
imp 2179 89
imp 2164 2180
imp 2181 89
imp 2182 89
imp 386 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
= 193 51
subst 2192 0 5 2024 1964
subst 2191 6 51 2193 1143
mp 2074 2161 2194
spec 1085 17 1143
mp 2063 2195 2196
subst 2035 1 17 2197 1172
spec 53 17 1143
subst 2027 17 1 2198 2199
mp 2026 2034 2200
subst 2023 0 5 2024 2201
mp 1099 1143 2202
intro 2203
mp 1182 2017 2204
intro 2205
dne 2206
mp 1099 1143 2207
intro 2208
* 5 222
+ 2210 1
= 2211 17
imp 2212 89
all 2213
imp 2214 89
= 1 112
refl 17
law 2217
subst 2216 17 0 1143 2218
* 0 168
+ 2220 1
= 2221 0
imp 2222 89
all 2223
imp 2224 89
* 0 222
+ 2226 1
= 2227 0
imp 2228 89
all 2229
imp 2230 89
= 2227 5
imp 2232 89
all 2233
imp 2234 89
imp 97 2235
imp 2231 2236
* 0 283
+ 2238 1
= 2239 17
imp 2240 89
all 2241
imp 2242 89
= 2239 5
imp 2244 89
all 2245
imp 2246 89
imp 108 2247
imp 2243 2248
all 2249
* 0 6
spec 125 2251 1143
spec 2250 0 2252
spec 2237 1 2253
= 2251 0
= 2220 1
imp 2256 2235
spec 110 2251 1143
spec 2257 0 2258
+ 51 5
* 0 2260
spec 49 2260 1143
= 2220 48
= 168 1
+ 5 51
= 25 42
spec 15 5 1143
spec 2266 51 2267
= 1 1451
= 1451 1
+ 5 0
s 2271
= 1460 193
add0 5
law 2274
refl 2272
law 2276
subst 2273 2271 5 2275 2277
addS 5 0
law 2279
subst 2270 2272 6 2278 2280
refl 2265
law 2282
subst 2269 2265 6 2281 2283
subst 2264 2265 2260 2268 2284
refl 2251
law 2286
subst 2263 6 2260 2285 2287
subst 2256 2261 0 2262 2288
mp 2255 2259 2289
mp 2225 2254 2290
mp 97 2291 1174
subst 2215 0 17 2219 2292
mp 1099 1143 2293
intro 2294
mp 1180 2209 2295
intro 2296
dne 2297
intro 2298
gen 2299
intro 2300
gen 2301
mp 1103 1178 2302
intro 2303
gen 2304
intro 2305
imp 1055 528
all 2307
all 2308
imp 2309 1074
imp 2310 89
imp 2311 89
imp 386 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
spec 56 1 1143
* 112 127
s 2322
+ 2323 1
= 2324 1060
imp 2325 89
all 2326
imp 2327 89
+ 1065 2322
= 17 2329
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
imp 2328 2334
imp 2335 89
imp 2336 89
imp 2309 2337
imp 2338 89
imp 2339 89
imp 386 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
imp 555 2348
spec 1018 1 1143
spec 1017 0 2350
spec 2349 51 2351
spec 1050 1 1143
mp 1050 2352 2353
subst 2320 55 1 2321 2354
gen 2355
mp 1086 2306 2356
intro 2357
= 51 379
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
imp 377 2363
imp 2364 89
= 51 257
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
imp 246 2370
imp 2371 89
s 1483
+ 2373 1
= 2374 399
imp 2375 89
all 2376
imp 2377 89
+ 404 1483
= 51 2379
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
imp 2378 2384
imp 2385 89
imp 2372 2386
imp 512 2387
all 2388
all 2389
imp 2365 89
imp 2390 2391
imp 2392 89
imp 2393 89
imp 2365 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
spec 1048 51 1143
* 51 51
s 2401
= 371 2402
imp 2403 89
all 2404
imp 2405 89
* 1 2402
+ 2407 51
= 51 2408
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
imp 2406 2413
imp 2414 89
* 168 51
s 2416
= 7 2417
imp 2418 89
all 2419
imp 2420 89
* 1 2417
+ 2422 5
= 51 2423
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
imp 2421 2428
imp 2429 89
* 5 112
s 2431
+ 2432 1
* 397 51
s 2434
= 2433 2435
imp 2436 89
all 2437
imp 2438 89
* 1 2435
+ 2440 2431
= 51 2441
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
imp 2439 2446
imp 2447 89
imp 2430 2448
imp 512 2449
all 2450
all 2451
imp 2415 89
imp 2452 2453
imp 2454 89
imp 2455 89
imp 2415 2456
imp 2457 89
spec 2397 51 1143
+ 370 0
= 2460 2402
spec 2404 0 1143
= 2460 1
= 1 2402
= 2402 1
= 2402 193
spec 56 51 1143
refl 2402
law 2468
subst 2466 2401 51 2467 2469
subst 2465 370 1826 1870 2470
subst 2464 2402 1826 2471 2469
+ 1826 0
add0 1826
law 2474
+ 1 0
= 2460 2476
refl 2460
law 2478
subst 2477 370 1826 1870 2479
subst 2463 2473 1826 2475 2480
subst 2463 1826 2402 2472 2481
mp 2461 2462 2482
intro 2483
mp 2406 1143 2484
* 0 2402
+ 2486 51
= 51 2487
spec 2410 0 1143
= 1 2487
= 2487 1
+ 0 51
spec 3 51 1143
+ 1 51
= 2487 2494
= 2486 1
* 0 1826
spec 49 1826 1143
= 2486 48
refl 2486
law 2500
subst 2499 2402 1826 2471 2501
subst 2496 2497 0 2498 2502
refl 2487
law 2504
subst 2495 2486 0 2503 2505
subst 2491 2492 51 2493 2506
subst 2490 2487 51 2507 2505
mp 2488 2489 2508
intro 2509
mp 2412 2485 2510
intro 2511
mp 2415 1143 2512
= 169 17
imp 2514 89
all 2515
imp 2516 89
spec 181 5 1143
= 417 0
imp 2519 89
all 2520
imp 2521 89
= 417 5
imp 2523 89
all 2524
imp 2525 89
imp 97 2526
imp 2522 2527
= 284 17
imp 2529 89
all 2530
imp 2531 89
= 284 5
imp 2533 89
all 2534
imp 2535 89
imp 108 2536
imp 2532 2537
all 2538
spec 125 6 1143
spec 2539 0 2540
spec 2528 5 2541
mp 512 2542 1143
spec 97 5 1143
mp 1159 2543 2544
mp 2517 2518 2545
intro 2546
dne 2547
intro 2548
intro 2549
gen 2550
gen 2551
mp 2452 1143 2552
mp 2415 2553 2512
intro 2554
mp 2455 2513 2555
intro 2556
mp 2458 2459 2557
intro 2558
mp 2399 2400 2559
intro 2560
gen 2561
mp 1051 2358 2562
intro 2563
* 127 387
s 2565
+ 2566 1
= 2567 1193
imp 2568 89
all 2569
imp 2570 89
+ 1198 2565
= 17 2572
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
imp 2571 2577
imp 2578 89
imp 2579 89
imp 1190 2580
imp 2581 89
imp 2582 89
imp 386 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
s 450
= 169 2592
imp 2593 89
all 2594
imp 2595 89
imp 2596 1238
all 2597
all 2598
* 285 393
s 2600
+ 2601 1
s 388
* 2603 5
s 2604
= 2602 2605
imp 2606 89
all 2607
imp 2608 89
* 1 2605
+ 2610 2600
= 17 2611
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
imp 2609 2616
imp 2617 89
imp 2618 89
imp 2599 2619
imp 2620 89
imp 2621 89
imp 386 2622
imp 2623 89
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
= 7 690
imp 2631 89
all 2632
imp 2633 89
* 1 690
+ 2635 5
= 387 2636
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
imp 2634 2641
imp 2642 89
imp 2643 264
imp 2596 2644
all 2645
all 2646
imp 2647 89
imp 2618 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
all 2654
s 1183
* 2656 5
s 2657
= 417 2658
imp 2659 89
all 2660
imp 2661 89
* 1 2658
+ 2663 112
= 17 2664
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
imp 2662 2669
imp 2670 89
s 939
= 169 2672
imp 2673 89
all 2674
imp 2675 89
imp 820 264
imp 2676 2677
all 2678
all 2679
imp 2680 89
imp 2671 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
* 17 127
= 939 908
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
imp 906 2695
imp 2696 89
imp 2697 264
imp 900 2698
all 2699
all 2700
imp 2701 89
imp 896 2702
imp 2703 89
imp 2704 89
all 2705
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
all 2710
all 2711
spec 931 5 1143
spec 2712 1 2713
spec 929 222 2714
spec 2689 2690 2715
imp 2676 1308
all 2717
all 2718
* 387 450
s 2720
+ 2721 1
= 2722 2658
imp 2723 89
all 2724
imp 2725 89
+ 2663 2720
= 17 2727
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
imp 2726 2732
imp 2733 89
imp 2734 89
imp 2719 2735
imp 2736 89
imp 2737 89
imp 386 2738
imp 2739 89
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
s 1292
= 169 2747
imp 2748 89
all 2749
imp 2750 89
v n11
* 5 2752
s 2753
+ 2754 1
= 2755 399
imp 2756 89
all 2757
imp 2758 89
+ 404 2753
= 127 2760
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
imp 2759 2765
imp 2766 89
imp 264 2767
imp 2751 2768
all 2769
all 2770
* 393 939
s 2772
+ 2773 1
s 2592
* 2775 5
s 2776
= 2774 2777
imp 2778 89
all 2779
imp 2780 89
* 1 2777
+ 2782 2772
= 17 2783
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
imp 2781 2788
imp 2789 89
imp 2790 89
imp 2771 2791
imp 2792 89
imp 2793 89
imp 386 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
= 112 379
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
imp 377 2807
imp 2808 89
= 285 257
imp 2810 89
all 2811
imp 2812 89
imp 2813 89
imp 246 2814
imp 2815 89
= 285 1300
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
imp 1299 2821
imp 2822 89
imp 2816 2823
imp 2676 2824
all 2825
all 2826
= 112 2727
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
imp 2726 2832
imp 2833 89
imp 2834 89
imp 2827 2835
imp 2836 89
imp 2837 89
imp 2809 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
spec 2800 5 1143
spec 2841 1 1143
* 51 112
s 2846
= 371 2847
imp 2848 89
all 2849
imp 2850 89
* 1 2847
+ 2852 51
= 127 2853
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
imp 2851 2858
imp 2859 89
= 216 388
imp 2861 89
all 2862
imp 2863 89
= 216 1183
imp 2865 89
all 2866
imp 2867 89
* 51 127
s 2869
= 7 2870
imp 2871 89
all 2872
imp 2873 89
* 1 2870
+ 2875 5
= 285 2876
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
imp 2874 2881
imp 2882 89
* 51 17
s 2884
= 7 2885
imp 2886 89
all 2887
imp 2888 89
* 1 2885
+ 2890 5
= 112 2891
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
imp 2889 2896
imp 2897 89
imp 2883 2898
imp 2868 2899
spec 2646 0 1143
spec 2900 51 2901
spec 220 285 1143
mp 2864 2902 2903
mp 2860 2904 1143
mp 386 1143 2905
= 5 393
imp 2907 89
* 397 285
s 2909
= 1225 2910
imp 2911 89
all 2912
imp 2913 89
* 1 2910
+ 2915 1223
= 387 2916
imp 2917 89
all 2918
imp 2919 89
imp 2920 89
imp 2914 2921
imp 2922 89
+ 397 1
= 2924 2592
imp 2925 89
all 2926
imp 2927 89
s 222
+ 2929 1
= 2930 2672
imp 2931 89
all 2932
imp 2933 89
* 2929 387
s 2935
= 7 2936
imp 2937 89
all 2938
imp 2939 89
* 1 2936
+ 2941 5
= 393 2942
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
imp 2940 2947
imp 2948 89
* 2929 127
s 2950
= 7 2951
imp 2952 89
all 2953
imp 2954 89
* 1 2951
+ 2956 5
= 285 2957
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
imp 2955 2962
imp 2963 89
imp 2949 2964
imp 2934 2965
* 1 450
imp 915 2643
imp 2751 2968
all 2969
spec 2970 6 1143
spec 2966 2967 2971
= 2930 6
imp 2973 89
all 2974
imp 2975 89
imp 2526 2976
spec 175 6 1143
spec 2977 393 2978
mp 1222 2979 1143
mp 2928 2972 2980
= 417 939
imp 2982 89
all 2983
imp 2984 89
* 222 387
s 2986
= 7 2987
imp 2988 89
all 2989
imp 2990 89
* 1 2987
+ 2992 5
= 393 2993
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
imp 2991 2998
imp 2999 89
= 1295 2936
imp 3001 89
all 3002
imp 3003 89
+ 2941 1293
= 393 3005
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
imp 3004 3010
imp 3011 89
imp 3000 3012
imp 2985 3013
= 169 1292
imp 3015 89
all 3016
imp 3017 89
* 397 393
s 3019
= 2755 3020
imp 3021 89
all 3022
imp 3023 89
* 1 3020
+ 3025 2753
= 450 3026
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
imp 3024 3031
imp 3032 89
imp 915 3033
imp 3018 3034
all 3035
spec 3036 5 1143
spec 3014 1 3037
mp 1222 3038 1143
all 2970
s 2752
= 169 3041
imp 3042 89
all 3043
imp 3044 89
imp 3045 949
all 3046
all 3047
= 417 2672
imp 3049 89
all 3050
imp 3051 89
imp 362 3000
imp 3052 3053
imp 3048 3054
v n12
s 3056
= 169 3057
imp 3058 89
all 3059
imp 3060 89
* 168 939
s 3062
= 7 3063
imp 3064 89
all 3065
imp 3066 89
* 1 3063
+ 3068 5
= 1292 3069
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
imp 3067 3074
imp 3075 89
imp 3076 915
imp 3061 3077
all 3078
all 3079
imp 2643 915
imp 2751 3081
imp 3080 3082
all 3083
* 168 1292
s 3085
= 7 3086
imp 3087 89
all 3088
imp 3089 89
* 1 3086
+ 3091 5
= 2752 3092
imp 3093 89
all 3094
imp 3095 89
imp 3096 89
imp 3090 3097
imp 3098 89
imp 3099 948
imp 805 3100
all 3101
all 3102
imp 820 948
imp 956 3104
imp 3103 3105
all 3106
all 3107
* 168 2752
s 3109
= 7 3110
imp 3111 89
all 3112
imp 3113 89
* 1 3110
+ 3115 5
= 3056 3116
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
imp 3114 3121
imp 3122 89
= 1292 813
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
imp 811 3128
imp 3129 89
imp 3123 3130
imp 805 3131
all 3132
all 3133
= 450 861
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
imp 859 3139
imp 3140 89
imp 3141 3076
imp 956 3142
imp 3134 3143
all 3144
all 3145
all 3146
* 168 3056
s 3148
= 7 3149
imp 3150 89
all 3151
imp 3152 89
v n13
* 1 3149
+ 3155 5
= 3154 3156
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
imp 3153 3161
imp 3162 89
imp 3163 820
imp 805 3164
all 3165
all 3166
imp 963 3099
imp 956 3168
imp 3167 3169
all 3170
all 3171
all 3172
all 3173
v n14
= 3175 941
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
imp 938 3180
imp 3181 89
imp 3182 820
imp 805 3183
all 3184
all 3185
= 3056 813
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
imp 811 3191
imp 3192 89
imp 963 3193
imp 956 3194
imp 3186 3195
all 3196
all 3197
all 3198
all 3199
all 3200
spec 972 285 1143
spec 3201 127 3202
spec 3174 112 3203
spec 3147 17 3204
spec 3108 1183 3205
spec 3084 5 3206
spec 3055 1 3207
mp 3040 3208 1143
mp 2596 3209 1143
mp 264 3210 1143
mp 2643 3039 3211
mp 2923 2981 3212
intro 3213
= 25 450
imp 3215 89
all 3216
imp 3217 89
= 17 1
imp 3219 89
imp 3220 2526
imp 121 3221
spec 210 5 1143
spec 3222 393 3223
= 417 6
imp 3225 89
all 3226
imp 3227 89
imp 3228 121
spec 620 5 1143
spec 3229 393 3230
mp 2596 3231 1143
mp 3218 3224 3232
mp 2908 3233 1143
mp 1222 3214 3234
mp 1237 1143 3235
intro 3236
* 17 1292
s 3238
+ 3239 1
s 6
* 3241 127
s 3242
= 3240 3243
imp 3244 89
all 3245
imp 3246 89
* 1 3243
+ 3248 3238
= 285 3249
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
imp 3247 3254
imp 3255 89
subst 1985 5 393 1143 1987
s 2672
* 3258 127
s 3259
= 1295 3260
imp 3261 89
all 3262
imp 3263 89
* 1 3260
+ 3265 1293
= 285 3266
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
imp 3264 3271
imp 3272 89
* 2592 112
s 3274
= 7 3275
imp 3276 89
all 3277
imp 3278 89
* 1 3275
+ 3280 5
= 127 3281
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
imp 3279 3286
imp 3287 89
+ 1183 1
= 3289 3275
imp 3290 89
all 3291
imp 3292 89
+ 3280 393
= 127 3294
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
imp 3293 3299
imp 3300 89
+ 2592 1
* 2672 127
s 3303
= 3302 3304
imp 3305 89
all 3306
imp 3307 89
* 1 3304
+ 3309 450
= 285 3310
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
imp 3308 3315
imp 3316 89
= 7 3304
imp 3318 89
all 3319
imp 3320 89
+ 3309 5
= 285 3322
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
imp 3321 3327
imp 3328 89
= 393 1
imp 3329 3330
imp 3317 3331
* 2747 285
s 3333
= 169 3334
imp 3335 89
all 3336
imp 3337 89
* 1 3334
+ 3339 17
= 387 3340
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
imp 3338 3345
imp 3346 89
= 7 3334
imp 3348 89
all 3349
imp 3350 89
+ 3339 5
= 387 3352
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
imp 3351 3357
imp 3358 89
imp 3359 104
imp 3347 3360
all 3361
= 169 2987
imp 3363 89
all 3364
imp 3365 89
+ 2992 17
= 393 3367
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
imp 3366 3372
imp 3373 89
imp 3000 104
imp 3374 3375
all 3376
all 3377
= 450 343
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
imp 341 3383
imp 3384 89
= 450 355
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
imp 354 3390
imp 3391 89
imp 3392 104
imp 3385 3393
all 3394
all 3395
all 3396
spec 368 112 1143
spec 3397 17 3398
spec 3378 393 3399
spec 3362 387 3400
spec 3332 1 3401
* 2592 285
s 3403
= 3289 3404
imp 3405 89
all 3406
imp 3407 89
* 1 3404
+ 3409 393
= 387 3410
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
imp 3408 3415
imp 3416 89
= 3302 2592
imp 3418 89
all 3419
imp 3420 89
+ 2672 1
= 3422 2672
imp 3423 89
all 3424
imp 3425 89
* 2672 387
s 3427
= 7 3428
imp 3429 89
all 3430
imp 3431 89
* 1 3428
+ 3433 5
= 393 3434
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
imp 3432 3439
imp 3440 89
imp 3441 3329
imp 3426 3442
spec 2970 393 1143
spec 3443 387 3444
spec 92 1183 1143
mp 3421 3445 3446
mp 3417 3447 1143
mp 3301 3402 3448
= 169 734
imp 3450 89
all 3451
imp 3452 89
* 1 734
+ 3454 17
= 285 3455
imp 3456 89
all 3457
imp 3458 89
imp 3459 89
imp 3453 3460
imp 3461 89
subst 3462 5 393 1143 1143
mp 3288 3449 3463
subst 3273 387 1 3464 1143
subst 3256 393 5 3257 3465
mp 1237 1143 3466
intro 3467
mp 2908 3237 3468
intro 3469
dne 3470
intro 3471
intro 3472
gen 3473
gen 3474
mp 2599 1143 3475
mp 2618 3476 1143
intro 3477
mp 2621 2906 3478
intro 3479
mp 2624 2845 3480
intro 3481
mp 2843 2844 3482
intro 3483
intro 3484
mp 2647 1143 1143
intro 3486
intro 3487
mp 2649 1143 3488
intro 3489
dne 3490
mp 2647 3485 3491
intro 3492
mp 2618 1143 1143
intro 3494
intro 3495
mp 2649 1143 3496
intro 3497
dne 3498
mp 2618 3493 3499
intro 3500
mp 2650 3501 1143
mp 2802 1143 3502
intro 3503
gen 3504
mp 2652 1143 3505
intro 3506
dne 3507
mp 2746 1143 3508
intro 3509
gen 3510
mp 2655 2716 3511
intro 3512
dne 3513
intro 3514
mp 896 1143 1143
intro 3516
intro 3517
mp 978 1143 3518
intro 3519
dne 3520
mp 896 3515 3521
intro 3522
mp 976 1143 1143
intro 3524
intro 3525
mp 978 1143 3526
intro 3527
dne 3528
mp 976 3523 3529
intro 3530
mp 979 1143 1143
intro 3532
intro 3533
mp 981 1143 3534
intro 3535
dne 3536
mp 979 3531 3537
intro 3538
mp 386 1143 1143
intro 3540
intro 3541
mp 981 1143 3542
intro 3543
dne 3544
mp 386 3539 3545
intro 3546
mp 982 3547 1143
mp 2630 1143 3548
intro 3549
gen 3550
mp 984 1143 3551
intro 3552
dne 3553
mp 2591 1143 3554
intro 3555
gen 3556
mp 987 1143 3557
intro 3558
dne 3559
intro 3560
gen 3561
gen 3562
gen 3563
mp 1019 2564 3564
intro 3565
* 222 393
s 3567
= 7 3568
imp 3569 89
all 3570
imp 3571 89
* 1 3568
+ 3573 5
= 450 3574
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
imp 3572 3579
imp 3580 89
imp 3581 89
all 3582
imp 948 89
all 3584
imp 3585 89
= 1292 257
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
imp 246 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
all 3596
spec 274 387 1143
spec 3597 285 3598
spec 3586 5 3599
= 169 3568
imp 3601 89
all 3602
imp 3603 89
+ 3573 17
= 450 3605
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
imp 3604 3610
imp 3611 89
* 283 450
s 3613
= 7 3614
imp 3615 89
all 3616
imp 3617 89
* 1 3614
+ 3619 5
= 939 3620
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
imp 3618 3625
imp 3626 89
= 169 693
imp 3628 89
all 3629
imp 3630 89
* 1 693
+ 3632 17
= 387 3633
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
imp 3631 3638
imp 3639 89
= 7 693
imp 3641 89
all 3642
imp 3643 89
+ 3632 5
= 387 3645
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
imp 3644 3650
imp 3651 89
* 283 387
s 3653
= 169 3654
imp 3655 89
all 3656
imp 3657 89
* 1 3654
+ 3659 17
= 393 3660
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
imp 3658 3665
imp 3666 89
= 7 3654
imp 3668 89
all 3669
imp 3670 89
+ 3659 5
= 393 3672
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
imp 3671 3677
imp 3678 89
imp 3679 104
imp 3667 3680
* 286 393
s 3682
= 169 3683
imp 3684 89
all 3685
imp 3686 89
* 1 3683
+ 3688 17
= 450 3689
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
imp 3687 3694
imp 3695 89
= 7 3683
imp 3697 89
all 3698
imp 3699 89
+ 3688 5
= 450 3701
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
imp 3700 3706
imp 3707 89
imp 3708 104
imp 3696 3709
all 3710
* 222 450
s 3712
= 169 3713
imp 3714 89
all 3715
imp 3716 89
* 1 3713
+ 3718 17
= 939 3719
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
imp 3717 3724
imp 3725 89
= 7 3713
imp 3727 89
all 3728
imp 3729 89
+ 3718 5
= 939 3731
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
imp 3730 3736
imp 3737 89
imp 3738 104
imp 3726 3739
all 3740
all 3741
= 1292 343
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
imp 341 3747
imp 3748 89
= 1292 355
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
imp 354 3754
imp 3755 89
imp 3756 104
imp 3749 3757
all 3758
all 3759
all 3760
spec 368 285 1143
spec 3761 127 3762
spec 3742 17 3763
spec 3711 1 3764
spec 3681 5 3765
= 417 127
imp 3767 89
all 3768
imp 3769 89
= 284 285
imp 3771 89
all 3772
imp 3773 89
imp 3627 3679
imp 3774 3775
imp 900 3077
all 3777
spec 3778 17 1143
spec 3776 1 3779
mp 3770 3780 1143
mp 3581 3781 1143
mp 3652 3766 3782
mp 3640 3783 1143
subst 3627 1 5 3784 1143
mp 3612 1143 3785
intro 3786
gen 3787
mp 3583 3600 3788
intro 3789
dne 3790
intro 3791
intro 3792
intro 3793
gen 3794
gen 3795
gen 3796
gen 3797
gen 3798
gen 3799
gen 3800
mp 973 3566 3801
intro 3802
imp 677 636
imp 597 3804
all 3805
+ 285 17
+ 3807 1
= 3808 5
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
imp 3806 3813
imp 3814 89
imp 3815 89
imp 597 3816
imp 3817 89
imp 3818 89
all 3819
+ 387 112
+ 3821 1
= 3822 5
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
imp 639 3827
imp 3828 89
imp 3829 89
imp 597 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
spec 649 113 1143
spec 3835 5 3836
imp 948 264
imp 449 3838
all 3839
all 3840
imp 3841 89
imp 571 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
imp 915 868
imp 900 3851
all 3852
all 3853
imp 3854 89
all 3855
= 8 285
imp 3857 89
all 3858
imp 3859 89
imp 3860 636
imp 597 3861
all 3862
imp 948 868
imp 449 3864
all 3865
all 3866
imp 3867 89
all 3868
imp 3869 89
imp 1628 3870
imp 3863 3871
imp 597 3872
= 1723 5
imp 3874 89
all 3875
imp 3876 89
imp 3076 868
imp 805 3878
all 3879
all 3880
imp 3881 89
all 3882
imp 3883 89
imp 3877 3884
imp 639 3885
imp 597 3886
all 3887
+ 450 1
= 3889 5
imp 3890 89
all 3891
imp 3892 89
= 2752 813
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
imp 811 3898
imp 3899 89
imp 3900 868
imp 805 3901
all 3902
all 3903
imp 3904 89
all 3905
imp 3906 89
imp 3893 3907
imp 639 3908
imp 597 3909
all 3910
all 3911
spec 881 127 1143
spec 3912 112 3913
spec 3888 17 3914
spec 3873 1 3915
mp 597 3916 1143
mp 3806 3917 1143
= 1557 3807
imp 3919 89
all 3920
imp 3921 89
= 1620 3821
imp 3923 89
all 3924
imp 3925 89
imp 3826 1628
imp 3926 3927
= 1723 17
imp 3929 89
all 3930
imp 3931 89
imp 108 3877
imp 3932 3933
all 3934
+ 127 5
spec 125 127 1143
spec 3935 3936 3937
spec 3928 1 3938
= 3936 3936
spec 3920 5 1143
refl 3936
law 3942
mp 3940 3941 3943
intro 3944
mp 3922 3939 3945
mp 3812 3946 1143
mp 1561 3918 3947
= 2039 1243
imp 3949 89
all 3950
imp 3951 89
+ 1248 285
= 17 3953
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
imp 3952 3958
imp 3959 89
imp 3076 264
imp 1222 3961
all 3962
all 3963
imp 3964 89
imp 3960 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
* 286 112
s 3974
= 284 3975
imp 3976 89
all 3977
imp 3978 89
* 1 3975
+ 3980 127
= 5 3981
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
imp 3979 3986
imp 3987 89
= 127 2636
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
imp 2634 3993
imp 3994 89
= 112 2636
imp 3996 89
all 3997
imp 3998 89
imp 3999 89
imp 2634 4000
imp 4001 89
imp 3995 4002
imp 449 4003
all 4004
all 4005
imp 4006 89
imp 3988 4007
imp 4008 89
imp 4009 89
all 4010
imp 3860 725
imp 597 4012
all 4013
= 8 387
imp 4015 89
all 4016
imp 4017 89
imp 4018 791
imp 597 4019
all 4020
* 388 127
s 4022
= 169 4023
imp 4024 89
all 4025
imp 4026 89
* 1 4023
+ 4028 17
= 5 4029
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
imp 4027 4034
imp 4035 89
= 285 813
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
imp 811 4041
imp 4042 89
imp 4043 827
imp 1222 4044
all 4045
all 4046
imp 4047 89
imp 4036 4048
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
imp 632 4053
imp 4021 4054
imp 787 4055
imp 632 681
imp 597 4057
all 4058
= 5 3633
imp 4060 89
all 4061
imp 4062 89
imp 4063 89
imp 3631 4064
imp 4065 89
= 387 908
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
imp 906 4071
imp 4072 89
= 112 908
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
imp 906 4078
imp 4079 89
imp 4073 4080
imp 805 4081
all 4082
all 4083
imp 4084 89
imp 4066 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 677 4090
imp 4059 4091
imp 673 4092
all 4093
spec 843 1 1143
spec 842 5 4095
spec 4094 112 4096
spec 4056 17 4097
mp 593 4098 1143
mp 4014 4099 1143
= 3822 17
imp 4101 89
all 4102
imp 4103 89
= 113 3821
imp 4105 89
all 4106
imp 4107 89
+ 393 127
= 128 4109
imp 4110 89
all 4111
imp 4112 89
+ 4109 1
= 4114 5
imp 4115 89
all 4116
imp 4117 89
imp 4118 853
imp 4113 4119
= 1557 17
imp 4121 89
all 4122
imp 4123 89
imp 108 1561
imp 4124 4125
all 4126
spec 125 17 1143
spec 4127 3807 4128
spec 4120 5 4129
+ 17 285
= 4131 3807
spec 4106 285 1143
spec 1453 285 1454
mp 4132 4133 4134
intro 4135
mp 4108 4130 4136
mp 4104 4137 1143
mp 117 4100 4138
+ 388 1
* 1183 5
s 4141
= 4140 4142
imp 4143 89
all 4144
imp 4145 89
* 1 4142
+ 4147 387
= 17 4148
imp 4149 89
all 4150
imp 4151 89
imp 4152 89
imp 4146 4153
imp 4154 89
= 169 939
imp 4156 89
all 4157
imp 4158 89
imp 3099 264
imp 4159 4160
all 4161
all 4162
imp 4163 89
imp 4155 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
spec 4170 1 1143
imp 948 4002
imp 449 4174
all 4175
all 4176
imp 4177 89
imp 3988 4178
imp 4179 89
spec 3968 17 1143
mp 3988 1143 1143
= 417 450
imp 4183 89
all 4184
imp 4185 89
= 285 2993
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
imp 2991 4191
imp 4192 89
= 127 2993
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
imp 2991 4198
imp 4199 89
imp 4193 4200
imp 4186 4201
= 285 908
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
imp 906 4207
imp 4208 89
imp 4073 4209
imp 4159 4210
all 4211
spec 4212 5 1143
spec 4202 1 4213
mp 449 4214 1143
* 222 939
s 4216
= 7 4217
imp 4218 89
all 4219
imp 4220 89
* 1 4217
+ 4222 5
= 1292 4223
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
imp 4221 4228
imp 4229 89
imp 4230 4193
imp 4186 4231
imp 3099 4073
imp 4159 4233
all 4234
spec 4235 5 1143
spec 4232 1 4236
mp 449 4237 1143
mp 948 4238 1143
mp 3995 4215 4239
intro 4240
intro 4241
gen 4242
gen 4243
mp 4177 4182 4244
intro 4245
mp 4180 4181 4246
intro 4247
mp 3970 4173 4248
intro 4249
intro 4250
mp 4006 1143 1143
intro 4252
intro 4253
mp 4008 1143 4254
intro 4255
dne 4256
mp 4006 4251 4257
intro 4258
intro 4182
intro 4260
mp 4008 1143 4261
intro 4262
dne 4263
mp 3988 4259 4264
intro 4265
mp 4009 4266 1143
mp 4172 1143 4267
intro 4268
gen 4269
mp 4011 4139 4270
intro 4271
dne 4272
mp 3973 1143 4273
intro 4274
gen 4275
mp 3856 3948 4276
intro 4277
dne 4278
intro 4279
mp 3812 1143 1143
intro 4281
intro 4282
mp 3814 1143 4283
intro 4284
dne 4285
mp 3812 4280 4286
intro 4287
mp 3806 1143 1143
intro 4289
intro 4290
mp 3814 1143 4291
intro 4292
dne 4293
mp 3806 4288 4294
intro 4295
mp 3815 1143 1143
intro 4297
intro 4298
mp 3817 1143 4299
intro 4300
dne 4301
mp 3815 4296 4302
intro 4303
mp 597 1143 1143
intro 4305
intro 4306
mp 3817 1143 4307
intro 4308
dne 4309
mp 597 4304 4310
intro 4311
mp 3818 4312 1143
mp 3850 1143 4313
intro 4314
gen 4315
mp 3820 3837 4316
intro 4317
dne 4318
gen 4319
gen 4320
gen 4321
gen 4322
mp 932 3803 4323
intro 4324
= 169 127
imp 4326 89
all 4327
imp 4328 89
imp 915 4002
imp 4329 4330
all 4331
all 4332
imp 4333 89
all 4334
imp 4335 89
imp 632 4336
all 4337
spec 4337 5 1143
spec 92 5 1143
mp 1911 4339 4340
intro 4341
= 169 283
imp 4343 89
all 4344
imp 4345 89
imp 4346 4330
all 4347
all 4348
imp 4349 89
all 4350
imp 4351 89
imp 732 4352
imp 4337 4353
all 4354
imp 512 869
all 4356
all 4357
imp 4358 89
all 4359
imp 4360 89
imp 1159 4361
ind 4337
= 0 257
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
imp 246 4368
imp 4369 89
imp 2643 4370
imp 512 4371
all 4372
all 4373
spec 4359 0 1143
mp 4374 4375 2552
intro 4376
intro 4377
mp 4362 4363 4378
mp 632 1143 1143
= 169 286
imp 4381 89
all 4382
imp 4383 89
imp 948 827
imp 4384 4385
all 4386
all 4387
imp 4388 89
all 4389
imp 4390 89
imp 3000 89
all 4392
imp 915 89
all 4394
imp 4395 89
= 939 257
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
imp 246 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
all 4406
spec 274 285 1143
spec 4407 127 4408
spec 4396 5 4409
imp 3076 4080
imp 392 4411
all 4412
all 4413
imp 4414 89
all 4415
imp 4416 89
* 283 285
s 4418
= 169 4419
imp 4420 89
all 4421
imp 4422 89
* 1 4419
+ 4424 17
= 5 4425
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
imp 4423 4430
imp 4431 89
imp 4209 4080
imp 900 4433
all 4434
all 4435
imp 4436 89
imp 4432 4437
imp 4438 89
imp 4439 89
all 4440
= 216 285
imp 4442 89
all 4443
imp 4444 89
= 59 387
imp 4446 89
all 4447
imp 4448 89
imp 3860 4449
imp 597 4450
all 4451
* 286 387
s 4453
= 169 4454
imp 4455 89
all 4456
imp 4457 89
* 1 4454
+ 4459 17
= 5 4460
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
imp 4458 4465
imp 4466 89
= 387 941
imp 4468 89
all 4469
imp 4470 89
imp 4471 89
imp 938 4472
imp 4473 89
= 112 941
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
imp 938 4479
imp 4480 89
imp 4474 4481
imp 449 4482
all 4483
all 4484
imp 4485 89
imp 4467 4486
imp 4487 89
imp 4488 89
all 4489
imp 4490 89
imp 3860 4491
imp 4452 4492
imp 4445 4493
= 216 387
imp 4495 89
all 4496
imp 4497 89
= 59 393
imp 4499 89
all 4500
imp 4501 89
imp 632 4502
imp 597 4503
all 4504
= 5 3605
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
imp 3604 4510
imp 4511 89
= 393 3069
imp 4513 89
all 4514
imp 4515 89
imp 4516 89
imp 3067 4517
imp 4518 89
= 112 3069
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
imp 3067 4524
imp 4525 89
imp 4519 4526
imp 805 4527
all 4528
all 4529
imp 4530 89
imp 4512 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 4018 4536
imp 4505 4537
imp 4498 4538
all 4539
= 450 813
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
imp 811 4545
imp 4546 89
imp 4547 827
imp 805 4548
all 4549
all 4550
imp 4551 89
imp 801 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 632 4557
imp 794 4558
imp 787 4559
all 4560
all 4561
spec 843 5 1143
spec 4562 112 4563
spec 4540 17 4564
spec 4494 1 4565
mp 673 4566 1143
= 8 393
imp 4568 89
all 4569
imp 4570 89
imp 4571 4449
imp 597 4572
spec 4573 1 1143
mp 597 4574 1143
= 128 387
imp 4576 89
all 4577
imp 4578 89
= 25 285
imp 4580 89
all 4581
imp 4582 89
imp 1561 108
imp 4583 4584
spec 125 1 1143
spec 124 112 4586
spec 4585 285 4587
mp 677 4588 1143
mp 4579 4589 1143
mp 4018 4575 4590
intro 4591
intro 4592
gen 4593
mp 684 4567 4594
= 1723 127
imp 4596 89
all 4597
imp 4598 89
imp 3893 108
imp 3218 4600
spec 124 387 4586
spec 4601 112 4602
* 283 393
s 4604
= 7 4605
imp 4606 89
all 4607
imp 4608 89
* 1 4605
+ 4610 5
= 450 4611
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
imp 4609 4616
imp 4617 89
= 8 450
imp 4619 89
all 4620
imp 4621 89
imp 4618 4622
= 8 939
imp 4624 89
all 4625
imp 4626 89
imp 948 4627
all 4628
= 8 1292
imp 4630 89
all 4631
imp 4632 89
imp 3593 4633
all 4634
all 4635
spec 848 387 1143
spec 4636 285 4637
spec 4629 17 4638
spec 4623 1 4639
mp 3000 4640 1143
mp 4571 4603 4641
mp 4599 4642 1143
mp 677 4595 4643
imp 3099 4481
imp 1187 4645
all 4646
all 4647
imp 4648 89
all 4649
imp 4650 89
spec 4649 1 1143
= 5 285
imp 4653 89
= 417 393
imp 4655 89
all 4656
imp 4657 89
= 387 3731
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
imp 3730 4663
imp 4664 89
= 127 3731
imp 4666 89
all 4667
imp 4668 89
imp 4669 89
imp 3730 4670
imp 4671 89
imp 4665 4672
imp 4658 4673
= 285 3069
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
imp 3067 4679
imp 4680 89
imp 4519 4681
imp 1222 4682
all 4683
spec 4684 5 1143
spec 4674 1 4685
mp 900 4686 1143
* 222 1292
s 4688
= 7 4689
imp 4690 89
all 4691
imp 4692 89
* 1 4689
+ 4694 5
= 2752 4695
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
imp 4693 4700
imp 4701 89
imp 4702 4665
imp 4658 4703
imp 3123 4519
imp 1222 4705
all 4706
spec 4707 5 1143
spec 4704 1 4708
mp 900 4709 1143
mp 3076 4710 1143
mp 4209 4687 4711
intro 4712
= 25 387
imp 4714 89
all 4715
imp 4716 89
spec 3222 285 3223
spec 3229 285 3230
mp 392 4719 1143
mp 4717 4718 4720
mp 4654 4721 1143
mp 900 4713 4722
mp 4080 1143 4723
intro 4724
* 6 450
s 4726
= 169 4727
imp 4728 89
all 4729
imp 4730 89
* 1 4727
+ 4732 17
= 127 4733
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
imp 4731 4738
imp 4739 89
subst 1985 5 285 1143 1987
* 388 939
s 4742
= 7 4743
imp 4744 89
all 4745
imp 4746 89
* 1 4743
+ 4748 5
= 1292 4749
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
imp 4747 4754
imp 4755 89
* 1183 450
s 4757
= 7 4758
imp 4759 89
all 4760
imp 4761 89
* 1 4758
+ 4763 5
= 127 4764
imp 4765 89
all 4766
imp 4767 89
imp 4768 89
imp 4762 4769
imp 4770 89
= 284 4743
imp 4772 89
all 4773
imp 4774 89
+ 4748 127
= 1292 4776
imp 4777 89
all 4778
imp 4779 89
imp 4780 89
imp 4775 4781
imp 4782 89
* 1183 1292
s 4784
= 2039 4785
imp 4786 89
all 4787
imp 4788 89
* 1 4785
+ 4790 285
= 2752 4791
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
imp 4789 4796
imp 4797 89
= 7 4785
imp 4799 89
all 4800
imp 4801 89
+ 4790 5
= 2752 4803
imp 4804 89
all 4805
imp 4806 89
imp 4807 89
imp 4802 4808
imp 4809 89
imp 4810 1659
imp 4798 4811
* 2592 2752
s 4813
= 169 4814
imp 4815 89
all 4816
imp 4817 89
* 1 4814
+ 4819 17
= 3056 4820
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
imp 4818 4825
imp 4826 89
= 7 4814
imp 4828 89
all 4829
imp 4830 89
+ 4819 5
= 3056 4832
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
imp 4831 4837
imp 4838 89
imp 4839 104
imp 4827 4840
all 4841
* 222 3056
s 4843
= 169 4844
imp 4845 89
all 4846
imp 4847 89
* 1 4844
+ 4849 17
= 3154 4850
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
imp 4848 4855
imp 4856 89
= 7 4844
imp 4858 89
all 4859
imp 4860 89
+ 4849 5
= 3154 4862
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
imp 4861 4867
imp 4868 89
imp 4869 104
imp 4857 4870
all 4871
all 4872
= 3175 343
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
imp 341 4878
imp 4879 89
= 3175 355
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
imp 354 4885
imp 4886 89
imp 4887 104
imp 4880 4888
all 4889
all 4890
all 4891
spec 368 939 1143
spec 4892 450 4893
spec 4873 285 4894
spec 4842 112 4895
spec 4812 1 4896
mp 4783 4897 1143
mp 4756 4898 1143
subst 4771 112 1 4899 1143
intro 4900
* 6 1292
s 4902
= 169 4903
imp 4904 89
all 4905
imp 4906 89
* 1 4903
+ 4908 17
= 2752 4909
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
imp 4907 4914
imp 4915 89
= 1 387
refl 285
law 4918
subst 4917 285 5 4741 4919
subst 4916 5 285 4920 1143
mp 4756 4901 4921
subst 4740 285 5 4741 4922
mp 4080 1143 4923
intro 4924
mp 4654 4725 4925
intro 4926
dne 4927
intro 4928
intro 4929
gen 4930
gen 4931
mp 4414 4652 4932
intro 4933
intro 4934
mp 4436 1143 1143
intro 4936
intro 4937
mp 4438 1143 4938
intro 4939
dne 4940
mp 4436 4935 4941
intro 4942
mp 4432 1143 1143
intro 4944
intro 4945
mp 4438 1143 4946
intro 4947
dne 4948
mp 4432 4943 4949
intro 4950
mp 4439 4951 1143
mp 4651 1143 4952
intro 4953
gen 4954
mp 4441 4644 4955
intro 4956
dne 4957
mp 4417 1143 4958
intro 4959
gen 4960
mp 4393 4410 4961
intro 4962
dne 4963
mp 4391 1143 4964
intro 4965
gen 4966
mp 4335 4380 4967
intro 4968
dne 4969
intro 4970
= 25 168
imp 4972 89
all 4973
imp 4974 89
imp 186 108
imp 4975 4976
spec 124 193 4586
spec 4977 17 4978
spec 102 1 1143
mp 102 4979 4980
mp 732 4981 1143
mp 632 4971 4982
intro 4983
intro 4984
gen 4985
mp 4355 4379 4986
mp 4338 4342 4987
intro 4988
intro 4989
intro 4990
gen 4991
gen 4992
gen 4993
gen 4994
mp 882 4325 4995
intro 4996
mp 261 1143 1143
intro 4998
intro 4999
mp 263 1143 5000
intro 5001
dne 5002
+ 5 256
= 5004 127
spec 4581 256 1143
* 5 337
+ 17 5007
= 5008 1
= 1 285
refl 127
law 5011
subst 5010 127 257 1143 5012
spec 2266 256 2267
subst 5009 257 127 5013 5014
mp 5005 5006 5015
intro 5016
mp 4583 1143 5017
intro 5018
gen 5019
mp 260 5003 5020
intro 5021
dne 5022
intro 5023
gen 5024
gen 5025
gen 5026
gen 5027
mp 849 4997 5028
intro 5029
= 7 127
imp 5031 89
all 5032
imp 5033 89
* 6 285
s 5035
* 5036 1
* 4419 17
s 5038
= 5037 5039
imp 5040 89
all 5041
imp 5042 89
imp 5034 5043
all 5044
imp 5045 89
all 5046
imp 204 681
imp 597 5048
all 5049
* 6 387
s 5051
* 5052 1
* 2987 17
s 5054
= 5053 5055
imp 5056 89
all 5057
imp 5058 89
imp 732 5059
all 5060
imp 5061 89
all 5062
imp 5063 89
imp 5050 5064
imp 673 5065
spec 749 17 1143
spec 5066 5 5067
mp 787 5068 1143
mp 794 5069 1143
= 417 4419
imp 5071 89
all 5072
imp 5073 89
+ 4424 112
= 5 5075
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
imp 5074 5080
imp 5081 89
imp 915 4080
imp 900 5083
all 5084
all 5085
imp 5086 89
imp 5082 5087
imp 5088 89
imp 5089 89
all 5090
imp 5091 89
* 337 5
s 5093
* 336 285
+ 5095 17
* 5094 5096
+ 285 5097
= 5098 343
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
imp 341 5103
imp 5104 89
* 4454 112
s 5106
* 4453 393
+ 5108 127
* 5107 5109
+ 393 5110
= 5111 813
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
imp 811 5116
imp 5117 89
imp 820 5118
imp 805 5119
all 5120
all 5121
imp 5122 89
imp 5105 5123
imp 5124 89
s 247
* 241 127
+ 5127 5
* 5126 5128
+ 127 5129
spec 5090 5130 1143
= 25 336
imp 5132 89
all 5133
imp 5134 89
imp 121 3228
spec 175 5 1143
spec 5136 241 5137
= 128 336
imp 5139 89
all 5140
imp 5141 89
= 25 127
imp 5143 89
all 5144
imp 5145 89
= 113 285
imp 5147 89
all 5148
imp 5149 89
imp 1561 121
imp 5150 5151
= 128 17
imp 5153 89
all 5154
imp 5155 89
imp 108 853
imp 5156 5157
all 5158
spec 125 5 1143
spec 5159 112 5160
spec 5152 241 5161
mp 5146 5162 1143
+ 2869 1
= 5164 336
imp 5165 89
all 5166
imp 5167 89
= 128 2869
imp 5169 89
all 5170
imp 5171 89
* 51 285
= 1557 5173
imp 5174 89
all 5175
imp 5176 89
+ 5173 1
= 5178 5
imp 5179 89
all 5180
imp 5181 89
imp 5182 1561
imp 5177 5183
spec 1631 2846 1632
spec 5184 241 5185
= 112 2846
spec 1660 2846 1661
= 1 2869
spec 56 112 1143
refl 2846
law 5191
subst 5189 2846 112 5190 5192
mp 5187 5188 5193
mp 5172 5186 5194
= 216 222
imp 5196 89
all 5197
imp 5198 89
= 216 283
imp 5200 89
all 5201
imp 5202 89
= 5178 291
imp 5204 89
all 5205
imp 5206 89
imp 1561 5207
imp 5203 5208
= 216 286
imp 5210 89
all 5211
imp 5212 89
+ 2884 1
= 5214 470
imp 5215 89
all 5216
imp 5217 89
imp 108 5218
imp 5213 5219
all 5220
= 5214 148
imp 5222 89
all 5223
imp 5224 89
imp 108 5225
imp 787 5226
all 5227
all 5228
spec 157 51 1143
spec 5229 168 5230
spec 5221 112 5231
spec 5209 112 5232
spec 220 17 1143
mp 5199 5233 5234
mp 1698 5235 1742
mp 5168 5195 5236
mp 5142 5163 5237
mp 5135 5138 5238
mp 341 1143 5239
* 1 5128
+ 5241 127
* 5242 242
+ 5243 5
= 5130 5244
spec 5100 5242 1143
s 764
* 5247 5096
+ 285 5248
* 1 5096
+ 5250 285
* 5251 337
+ 5252 17
= 5249 5253
* 4419 1
s 5255
* 4418 387
+ 5257 5
* 5256 5258
+ 387 5259
* 1 5258
+ 5261 387
* 5262 4419
+ 5263 5
= 5260 5264
all 5265
* 4454 1
s 5267
* 4453 17
+ 5269 5
* 5268 5270
+ 17 5271
* 1 5270
+ 5273 17
* 5274 4454
+ 5275 5
= 5272 5276
all 5277
all 5278
spec 762 241 1143
spec 5279 127 5280
spec 5266 5 5281
spec 5254 1 5282
mp 5245 5246 5283
intro 5284
mp 5102 5240 5285
intro 5286
mp 5105 1143 5287
* 807 1
= 5289 5110
imp 5290 89
all 5291
imp 5292 89
* 3568 1
= 5294 5
imp 5295 89
all 5296
imp 5297 89
+ 450 5
= 5299 3605
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
imp 3604 5304
imp 5305 89
imp 5298 5306
imp 3612 5307
+ 5257 112
* 5039 5309
= 169 3614
imp 5311 89
all 5312
imp 5313 89
+ 3619 17
= 939 5315
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
imp 5314 5320
imp 5321 89
* 3614 1
= 5323 5
imp 5324 89
all 5325
imp 5326 89
+ 939 5
= 5328 5315
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
imp 5314 5333
imp 5334 89
imp 5327 5335
imp 5322 5336
all 5337
= 169 4217
imp 5339 89
all 5340
imp 5341 89
+ 4222 17
= 1292 5343
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
imp 5342 5348
imp 5349 89
* 4217 1
= 5351 5
imp 5352 89
all 5353
imp 5354 89
+ 1292 5
= 5356 5343
imp 5357 89
all 5358
imp 5359 89
imp 5360 89
imp 5342 5361
imp 5362 89
imp 5355 5363
imp 5350 5364
all 5365
all 5366
= 2752 343
imp 5368 89
all 5369
imp 5370 89
imp 5371 89
imp 341 5372
imp 5373 89
+ 2752 5
= 5375 343
imp 5376 89
all 5377
imp 5378 89
imp 5379 89
imp 341 5380
imp 5381 89
imp 768 5382
imp 5374 5383
all 5384
all 5385
all 5386
spec 782 387 1143
spec 5387 285 5388
spec 5367 5 5389
spec 5338 1 5390
spec 5308 5310 5391
mp 820 5392 1143
= 5289 5107
imp 5394 89
all 5395
imp 5396 89
* 388 393
s 5398
* 5399 127
s 5400
= 5294 5401
imp 5402 89
all 5403
imp 5404 89
* 5401 5
= 5294 5406
imp 5407 89
all 5408
imp 5409 89
imp 5405 5410
= 5323 17
imp 5412 89
all 5413
imp 5414 89
= 5323 69
imp 5416 89
all 5417
imp 5418 89
imp 5415 5419
all 5420
spec 617 5036 1143
spec 5421 5039 5422
spec 5411 5309 5423
= 7 387
imp 5425 89
all 5426
imp 5427 89
* 6 393
s 5429
* 5430 1
= 5431 5401
imp 5432 89
all 5433
imp 5434 89
imp 5428 5435
spec 5436 5 1143
mp 805 5437 1143
mp 5397 5424 5438
mp 5293 5393 5439
intro 5440
intro 5441
gen 5442
gen 5443
mp 5122 5288 5444
intro 5445
mp 5125 5131 5446
intro 5447
mp 5092 1143 5448
intro 5449
gen 5450
mp 5047 5070 5451
intro 5452
dne 5453
intro 5454
intro 5455
intro 5456
gen 5457
gen 5458
gen 5459
gen 5460
mp 844 5030 5461
intro 5462
mp 341 1143 1143
intro 5464
intro 5465
mp 349 1143 5466
intro 5467
dne 5468
mp 341 1143 5469
mp 347 1143 1143
intro 5471
intro 5472
mp 349 1143 5473
intro 5474
dne 5475
+ 387 17
= 5477 5075
imp 5478 89
all 5479
imp 5480 89
= 5255 17
imp 5482 89
all 5483
+ 393 112
+ 4459 127
= 5485 5486
imp 5487 89
all 5488
imp 5489 89
* 8 4419
+ 5491 112
= 5477 5492
spec 5488 8 1143
* 18 4454
+ 5495 127
= 1452 5496
* 5 4419
+ 5498 112
= 1 393
refl 387
law 5501
subst 5500 387 5499 1143 5502
* 17 4454
+ 5504 127
+ 5505 1
= 5506 5496
* 4454 5
= 1 5508
refl 5255
law 5510
subst 5509 5255 17 1143 5511
subst 2216 17 5255 5512 2218
+ 5505 5508
= 5514 1
* 127 285
* 1 5516
* 5 5516
+ 1020 112
+ 5518 5519
+ 5 5520
+ 1323 5521
+ 5517 5522
+ 1 5523
= 1 5496
= 5496 1
+ 5518 1020
+ 5 5527
+ 1323 5528
+ 5517 5529
+ 1 5530
+ 5531 112
* 285 387
* 5 5533
* 17 5533
* 17 387
+ 5535 5536
+ 17 5537
+ 513 5538
+ 5534 5539
+ 5 5540
+ 5541 127
= 5542 1
+ 5530 112
+ 1 5544
+ 5540 127
+ 5 5546
= 5547 8
= 5546 1
+ 5529 112
+ 5517 5550
+ 5539 127
+ 5534 5552
+ 5534 1
= 5553 5554
= 5552 1
+ 5528 112
+ 1323 5557
+ 5538 127
+ 513 5559
+ 513 1
= 5560 5561
= 5559 1
+ 5527 112
+ 5 5564
+ 5537 127
+ 17 5566
= 5567 25
+ 5537 1
+ 5536 1
+ 5535 5570
= 5569 5571
* 387 393
* 112 5573
+ 5574 5
+ 5575 1
+ 5574 8
= 5576 5577
all 5578
spec 23 5518 1143
spec 5579 1020 5580
spec 5572 112 5581
refl 5565
law 5583
subst 5568 5564 5520 5582 5584
+ 5538 1
+ 17 5569
= 5586 5587
+ 112 8
= 159 5589
all 5590
spec 23 5 1143
spec 5591 5527 5592
spec 5588 112 5593
subst 5563 5565 5521 5585 5594
refl 5558
law 5596
subst 5562 5557 5521 5595 5597
+ 5539 1
+ 513 5586
= 5599 5600
* 17 393
+ 5602 5
+ 5603 1
+ 5602 8
= 5604 5605
all 5606
spec 23 1323 1143
spec 5607 5528 5608
spec 5601 112 5609
subst 5556 5558 5522 5598 5610
refl 5551
law 5612
subst 5555 5550 5522 5611 5613
+ 5540 1
+ 5534 5599
= 5615 5616
* 17 5573
+ 5618 5
+ 5619 1
+ 5618 8
= 5620 5621
all 5622
spec 23 5517 1143
spec 5623 5529 5624
spec 5617 112 5625
subst 5549 5551 5523 5614 5626
refl 5545
law 5628
subst 5548 5544 5523 5627 5629
+ 5541 1
+ 5 5615
= 5631 5632
spec 23 1 1143
spec 22 5530 5634
spec 5633 112 5635
subst 5543 5545 5524 5630 5636
= 5496 1398
= 5495 1
+ 5516 285
+ 51 5640
* 13 5641
+ 5 17
+ 5533 387
+ 51 5644
* 5643 5645
= 5646 1
+ 5517 1323
+ 1 5648
+ 5649 5528
+ 5534 513
+ 5 5651
+ 5652 5538
= 5653 1
+ 5648 5528
+ 1 5655
+ 5651 5538
+ 5 5657
= 5658 8
+ 5651 1
+ 5534 5561
= 5660 5661
spec 5623 1323 5624
spec 5662 5528 5663
refl 5656
law 5665
subst 5659 5655 5530 5664 5666
+ 5652 1
+ 5 5660
= 5668 5669
spec 22 5648 5634
spec 5670 5528 5671
subst 5654 5656 5531 5667 5672
* 1 5641
* 5 5641
+ 5674 5675
* 5 5645
* 17 5645
+ 5677 5678
= 5679 1
+ 5649 5675
+ 5652 5678
= 5682 5668
= 5678 1
* 5 5640
+ 1831 5685
* 17 5644
+ 2025 5687
= 5688 1
+ 5 5685
+ 17 5687
= 5691 25
+ 5533 1
* 17 5693
+ 5535 70
= 5694 5695
* 112 8
+ 148 606
= 5697 5698
all 5699
spec 74 5 1143
spec 5700 5516 5701
spec 5696 285 5702
refl 5690
law 5704
subst 5692 5685 5527 5703 5705
+ 1 5687
= 5688 5707
spec 53 5 1143
refl 5686
law 5710
subst 5708 1831 5 5709 5711
subst 5689 5690 5528 5706 5712
* 17 216
+ 2025 70
= 5714 5715
spec 5700 51 5701
spec 5716 5640 5717
subst 5684 5686 5528 5713 5718
refl 5681
law 5720
subst 5683 5675 5528 5719 5721
+ 1 5678
= 5679 5723
= 5677 1
* 1 5640
+ 52 5726
* 5 5644
+ 1831 5728
= 5729 1
+ 1 5726
+ 5 5728
= 5732 8
* 5 5693
+ 5534 59
= 5734 5735
spec 73 5516 1850
spec 5736 285 5737
refl 5731
law 5739
subst 5733 5726 5648 5738 5740
+ 1 5728
= 5729 5742
refl 5727
law 5744
subst 5743 52 1 1837 5745
subst 5730 5731 5649 5741 5746
spec 1849 5640 1851
subst 5725 5727 5649 5747 5748
refl 5676
law 5750
subst 5724 5674 5649 5749 5751
subst 5680 5681 5650 5722 5752
* 5643 1
+ 59 70
= 5754 5755
spec 80 1 1143
spec 79 5 5757
spec 5756 5641 5758
subst 5647 5676 5650 5753 5759
subst 5647 5650 5531 5673 5760
* 13 4419
* 5643 4454
= 5763 5754
= 4454 1
+ 5640 51
+ 5644 51
= 5767 1
+ 51 285
+ 5516 5769
+ 5533 216
+ 51 5693
= 5771 5772
+ 5573 8
+ 5573 1
+ 5 5775
= 5774 5776
all 5777
spec 34 5516 1143
spec 5778 51 5779
spec 5773 285 5780
+ 285 51
+ 5516 5782
+ 387 51
+ 5533 5784
= 5785 5693
+ 1 387
= 1620 5787
spec 15 285 1143
spec 5788 51 5789
refl 5783
law 5791
subst 5786 5782 5769 5790 5792
+ 5644 1
+ 5533 1620
= 5794 5795
+ 5573 5
+ 5797 1
= 5798 5774
all 5799
spec 23 5516 1143
spec 5800 285 5801
spec 5796 51 5802
subst 5768 5783 5770 5793 5803
subst 5768 5770 5641 5781 5804
s 5640
= 1 5767
+ 5640 0
s 5808
+ 5644 0
s 5810
= 5811 193
add0 5640
law 5813
refl 5809
law 5815
subst 5812 5808 5640 5814 5816
addS 5640 0
law 5818
subst 5768 5809 5806 5817 5819
refl 5766
law 5821
subst 5807 5766 5806 5820 5822
= 4454 193
= 4453 1
+ 51 127
* 5826 285
* 5769 387
= 5828 1
+ 285 5516
spec 5788 5516 5789
+ 5173 5516
* 51 387
+ 5833 5533
+ 1 5533
= 5834 5835
spec 56 285 1143
refl 5832
law 5838
subst 5836 5173 285 5837 5839
* 5769 1
+ 55 1440
= 5841 5842
* 2260 1
+ 55 59
= 5844 5845
all 5846
spec 80 51 1143
spec 5847 127 5848
spec 5843 285 5849
subst 5829 5832 5830 5840 5850
subst 5829 5830 5640 5831 5851
* 1 387
= 4453 5853
= 286 1
+ 127 51
+ 1 285
= 1557 5857
spec 15 127 1143
spec 5858 51 5859
= 1 5782
= 5782 1
+ 127 0
s 5863
+ 285 0
s 5865
= 5866 193
add0 127
law 5868
refl 5864
law 5870
subst 5867 5863 127 5869 5871
addS 127 0
law 5873
subst 5862 5864 283 5872 5874
refl 5856
law 5876
subst 5861 5856 283 5875 5877
subst 5855 5856 5826 5860 5878
refl 4418
law 5880
subst 5854 283 5826 5879 5881
subst 5825 5827 5640 5852 5882
refl 4419
law 5884
subst 5824 4418 5640 5883 5885
subst 5765 5806 5766 5823 5886
subst 5765 5766 5641 5805 5887
refl 5762
law 5889
subst 5764 4419 5641 5888 5890
= 5495 4459
spec 2266 1 2267
refl 5491
law 5894
subst 5892 8 13 5893 5895
subst 5639 5762 5642 5891 5896
subst 5639 5642 5531 5761 5897
refl 5492
law 5899
subst 5638 5491 5531 5898 5900
subst 5526 5532 5524 5637 5901
subst 5525 5492 5524 5902 5900
+ 5521 5649
+ 5536 127
+ 5535 5905
+ 17 5906
+ 5907 5652
= 5908 1
+ 1323 5520
+ 5517 5910
+ 1 5911
+ 5 5912
+ 513 5906
+ 5534 5914
+ 5 5915
+ 17 5916
= 5917 1
+ 5 5911
+ 1 5919
+ 17 5915
+ 5 5921
= 5922 8
= 5921 1
+ 5 5910
+ 5517 5925
+ 17 5914
+ 5534 5927
= 5928 5554
+ 17 5561
+ 513 25
= 5930 5931
+ 5 113
= 5589 5933
all 5934
spec 34 5 1143
spec 5935 1323 5936
spec 5932 5520 5937
refl 5926
law 5939
subst 5929 5925 5522 5938 5940
+ 17 5554
+ 5534 25
= 5942 5943
spec 5935 5517 5936
spec 5944 5910 5945
subst 5924 5926 5523 5941 5946
refl 5920
law 5948
subst 5923 5919 5523 5947 5949
spec 5935 1 5936
spec 32 5911 5951
subst 5918 5920 5524 5950 5952
+ 5520 5649
+ 5 5954
+ 5906 5652
+ 17 5956
= 5957 25
= 5956 1
+ 1323 5519
+ 5517 5960
+ 1 5961
+ 5518 5962
+ 513 5905
+ 5534 5964
+ 5 5965
+ 5535 5966
= 5967 1
+ 5518 5961
+ 1 5969
+ 5535 5965
+ 5 5971
= 5972 8
= 5971 1
+ 5518 5960
+ 5517 5975
+ 5535 5964
+ 5534 5977
= 5978 5554
+ 5535 5561
+ 5535 1
+ 513 5981
= 5980 5982
+ 5574 1
+ 5 5984
= 5577 5985
all 5986
spec 34 5518 1143
spec 5987 1323 5988
spec 5983 5519 5989
refl 5976
law 5991
subst 5979 5975 5910 5990 5992
+ 5535 5554
+ 5534 5981
= 5994 5995
spec 5987 5517 5988
spec 5996 5960 5997
subst 5974 5976 5911 5993 5998
refl 5970
law 6000
subst 5973 5969 5911 5999 6001
+ 5535 8
+ 5 5981
= 6003 6004
spec 5987 1 5988
spec 6005 5961 6006
subst 5968 5970 5912 6002 6007
+ 5519 5649
+ 5518 6009
+ 5905 5652
+ 5535 6011
= 6012 5981
= 6011 1
+ 1323 112
+ 5517 6015
+ 1 6016
+ 1020 6017
+ 513 127
+ 5534 6019
+ 5 6020
+ 5536 6021
= 6022 1
+ 1020 6016
+ 1 6024
+ 5536 6020
+ 5 6026
= 6027 8
= 6026 1
+ 1020 6015
+ 5517 6030
+ 5536 6019
+ 5534 6032
= 6033 5554
+ 5536 5561
+ 513 5570
= 6035 6036
* 112 393
+ 6038 8
+ 6038 1
+ 5 6040
= 6039 6041
all 6042
spec 34 1020 1143
spec 6043 1323 6044
spec 6037 112 6045
refl 6031
law 6047
subst 6034 6030 5960 6046 6048
+ 5536 5554
+ 5534 5570
= 6050 6051
spec 6043 5517 6044
spec 6052 6015 6053
subst 6029 6031 5961 6049 6054
refl 6025
law 6056
subst 6028 6024 5961 6055 6057
+ 5536 8
+ 5 5570
= 6059 6060
spec 6043 1 6044
spec 6061 6016 6062
subst 6023 6025 5962 6058 6063
+ 112 5649
+ 1020 6065
+ 127 5652
+ 5536 6067
= 6068 5570
= 6067 1
+ 112 5648
+ 1 6071
+ 127 5651
+ 5 6073
= 6074 8
= 6073 1
+ 112 1323
+ 5517 6077
+ 127 513
+ 5534 6079
= 6080 5554
spec 1414 1323 1415
refl 6078
law 6083
subst 6081 6077 6015 6082 6084
+ 127 5554
+ 5534 128
= 6086 6087
+ 285 8
+ 5 1557
= 6089 6090
all 6091
spec 34 112 1143
spec 6092 5517 6093
spec 6088 1323 6094
subst 6076 6078 6016 6085 6095
refl 6072
law 6097
subst 6075 6071 6016 6096 6098
+ 127 8
+ 5 128
= 6100 6101
spec 6092 1 6093
spec 6102 5648 6103
subst 6070 6072 6017 6099 6104
refl 6066
law 6106
subst 6069 6065 6017 6105 6107
+ 5905 1
+ 5536 128
= 6109 6110
+ 6038 5
+ 6112 1
= 6113 6039
all 6114
spec 23 1020 1143
spec 6115 112 6116
spec 6111 5649 6117
subst 6014 6066 6018 6108 6118
subst 6014 6018 5962 6064 6119
refl 6010
law 6121
subst 6013 6009 5962 6120 6122
+ 5906 1
+ 5535 6109
= 6124 6125
spec 5579 5519 5580
spec 6126 5649 6127
subst 5959 6010 5963 6123 6128
subst 5959 5963 5912 6008 6129
refl 5955
law 6131
subst 5958 5954 5912 6130 6132
+ 5907 1
+ 17 6124
= 6134 6135
spec 5591 5520 5592
spec 6136 5649 6137
subst 5909 5955 5913 6133 6138
subst 5909 5913 5524 5953 6139
+ 5521 5255
+ 5907 5508
= 6142 6134
= 5508 1
* 5641 1
* 5645 5
= 6146 1
* 5640 1
+ 55 6148
* 5644 5
+ 372 6150
= 6151 1
+ 1 6148
+ 5 6150
= 6154 8
= 6150 1
* 5516 1
+ 6157 1440
* 5533 5
+ 6159 1715
= 6160 1
+ 5517 1440
+ 5534 1715
= 6163 5554
* 387 1
= 6165 5853
spec 66 285 1143
spec 6166 1 6167
refl 6162
law 6169
subst 6164 1440 1323 6168 6170
+ 1 1715
= 6160 6172
= 6159 1
* 127 1323
* 285 513
= 6176 1
* 1269 285
* 1020 1
* 5 1440
= 6179 6180
spec 86 1 1143
spec 85 127 6182
spec 6181 285 6183
* 1400 285
* 1439 387
= 6186 5853
= 1440 1323
spec 66 127 1143
spec 6188 1 6189
refl 6185
law 6191
subst 6187 1400 1269 6190 6192
= 1 6186
* 1439 1
* 285 59
= 6195 6196
* 1715 1
* 387 59
= 6198 6199
all 6200
spec 86 127 1143
spec 6201 1 6202
spec 6197 285 6203
subst 6194 6185 6175 6204 6192
subst 6177 6185 6178 6193 6205
subst 6177 6178 5517 6184 6206
* 127 1440
* 285 1715
= 6209 1440
refl 6208
law 6211
subst 6210 1440 1323 6168 6212
* 5533 1
* 285 6165
= 6214 6215
spec 6201 285 6202
spec 6216 1 6217
subst 6174 6208 6175 6213 6218
subst 6174 6175 5517 6207 6219
refl 6158
law 6221
subst 6173 6157 5517 6220 6222
subst 6161 6162 5648 6171 6223
* 5644 1
+ 6214 6165
= 6225 6226
* 5797 1
* 5573 1
+ 6229 59
= 6228 6230
all 6231
spec 80 5516 1143
spec 6232 285 6233
spec 6227 1 6234
subst 6156 6158 5648 6224 6235
refl 6153
law 6237
subst 6155 6148 5648 6236 6238
+ 1 6150
= 6151 6240
refl 6149
law 6242
subst 6241 55 1 2321 6243
subst 6152 6153 5649 6239 6244
* 5645 1
+ 55 6225
= 6246 6247
spec 5847 5640 5848
spec 6248 1 6249
subst 6147 6149 5649 6245 6250
= 5508 64
subst 6252 4419 5641 5888 5511
subst 6144 6145 5649 6251 6253
refl 6141
law 6255
subst 6143 5255 5649 6254 6256
+ 1 5508
= 5514 6258
= 5505 1
= 5505 1398
= 5504 1
= 5504 70
refl 5498
law 6264
subst 6263 4419 5641 5888 6265
subst 6262 5675 5528 5719 6266
refl 5499
law 6268
subst 6261 5498 5528 6267 6269
subst 6260 5557 5521 5595 6270
+ 5499 5255
refl 6272
law 6273
subst 6259 5499 5521 6271 6274
subst 5515 6141 5904 6257 6275
subst 5515 5904 5524 6140 6276
subst 5515 5524 5492 5903 6277
subst 5507 5255 17 5513 6278
subst 5497 5499 387 5503 6279
mp 5493 5494 6280
intro 6281
mp 5490 1143 6282
intro 6283
gen 6284
mp 5484 1143 6285
intro 6286
dne 6287
mp 5481 1143 6288
intro 6289
gen 6290
mp 346 5476 6291
intro 6292
dne 6293
mp 773 5470 6294
intro 6295
intro 6296
intro 6297
gen 6298
gen 6299
gen 6300
gen 6301
gen 6302
mp 783 5463 6303
intro 6304
+ 1343 17
* 883 6306
+ 112 6307
= 6308 1
* 1 2431
* 1 1395
* 112 112
* 17 6312
* 1 6313
+ 17 1395
+ 5 6315
+ 6314 6316
+ 6311 6317
+ 6310 6318
+ 64 6319
* 5 6306
+ 6321 112
* 6322 283
+ 6323 17
= 1 6324
= 6324 1
+ 6314 6315
+ 6311 6327
+ 6310 6328
+ 64 6329
+ 6330 5
* 5 17
* 5 2690
* 5 2322
* 127 127
* 112 6335
* 5 6336
+ 112 2322
+ 6337 6338
+ 6334 6339
+ 6333 6340
+ 6332 6341
+ 6342 17
= 6343 1
+ 6329 5
+ 64 6345
+ 6341 17
+ 6332 6347
+ 6332 1
= 6348 6349
= 6347 1
+ 6328 5
+ 6310 6352
+ 6340 17
+ 6333 6354
+ 6333 1
= 6355 6356
= 6354 1
+ 6327 5
+ 6311 6359
+ 6339 17
+ 6334 6361
+ 6334 1
= 6362 6363
= 6361 1
+ 6315 5
+ 6314 6366
+ 6338 17
+ 6337 6368
+ 6337 1
= 6369 6370
= 6368 1
+ 5 1395
+ 17 6373
+ 112 25
+ 17 113
= 6375 6376
all 6102
spec 34 17 1143
spec 6378 5 6379
spec 6377 1395 6380
+ 1395 5
+ 17 6382
+ 2322 17
+ 112 6384
= 6385 113
+ 2322 1
+ 1 2322
= 6387 6388
spec 15 1395 1143
spec 6389 5 6390
refl 6383
law 6392
subst 6386 6382 6373 6391 6393
+ 6338 1
+ 112 6387
= 6395 6396
+ 3936 1
= 6398 6100
all 6399
spec 23 17 1143
spec 6400 1395 6401
spec 6397 5 6402
subst 6372 6383 6374 6394 6403
subst 6372 6374 6316 6381 6404
refl 6367
law 6406
subst 6371 6366 6316 6405 6407
+ 6339 1
+ 6337 6395
= 6409 6410
* 285 285
* 127 6412
* 17 6413
+ 6414 5
+ 6415 1
+ 6414 8
= 6416 6417
all 6418
spec 23 6314 1143
spec 6419 6315 6420
spec 6411 5 6421
subst 6365 6367 6317 6408 6422
refl 6360
law 6424
subst 6364 6359 6317 6423 6425
+ 6340 1
+ 6334 6409
= 6427 6428
* 17 5516
+ 6430 5
+ 6431 1
+ 6430 8
= 6432 6433
all 6434
spec 23 6311 1143
spec 6435 6327 6436
spec 6429 5 6437
subst 6358 6360 6318 6426 6438
refl 6353
law 6440
subst 6357 6352 6318 6439 6441
+ 6341 1
+ 6333 6427
= 6443 6444
* 17 989
+ 6446 5
+ 6447 1
+ 6446 8
= 6448 6449
all 6450
spec 23 6310 1143
spec 6451 6328 6452
spec 6445 5 6453
subst 6351 6353 6319 6442 6454
refl 6346
law 6456
subst 6350 6345 6319 6455 6457
+ 6342 1
+ 6332 6443
= 6459 6460
+ 6382 1
+ 1395 8
= 6462 6463
all 6464
spec 23 64 1143
spec 6465 6329 6466
spec 6461 5 6467
subst 6344 6346 6320 6458 6468
= 6324 42
= 6323 1
+ 6311 17
+ 64 6472
* 6473 1410
+ 6334 112
+ 6332 6475
* 6476 5826
= 6477 1
+ 64 6310
+ 6479 6328
+ 6332 6333
+ 6481 1
+ 6332 6356
= 6482 6483
spec 6465 6310 6466
spec 6484 6328 6485
* 64 1410
* 6472 1410
+ 6487 6488
* 6332 5826
* 6475 5826
+ 6490 6491
= 6492 1
+ 6479 6488
+ 6481 6491
= 6495 6482
= 6491 1
+ 6311 6314
+ 6498 6315
+ 6334 6337
+ 6500 1
+ 6334 6370
= 6501 6502
spec 6435 6314 6436
spec 6503 6315 6504
* 6311 1410
* 17 1410
+ 6506 6507
* 6334 5826
* 112 5826
+ 6509 6510
= 6511 1
+ 6498 6507
+ 6500 6510
= 6514 6501
= 6510 1
+ 2025 1395
+ 1417 2322
= 6518 6388
refl 6517
law 6520
subst 6519 2025 17 2199 6521
* 112 216
+ 1417 606
= 6523 6524
* 127 8
* 127 5
+ 6527 1400
= 6526 6528
all 6529
spec 74 17 1143
spec 6530 51 6531
spec 6525 112 6532
subst 6516 6517 6315 6522 6533
refl 6513
law 6535
subst 6515 6507 6315 6534 6536
+ 1 6510
= 6511 6538
= 6509 1
* 6311 51
* 6311 112
+ 6541 6542
* 6334 51
* 6334 127
+ 6544 6545
= 6546 1
+ 6311 6542
+ 6334 6545
= 6549 6363
= 6545 1
* 1395 112
* 1 6552
* 2322 127
* 5 6554
= 6555 59
* 2322 1
* 112 1400
= 6557 6558
* 6527 1
* 127 59
= 6560 6561
all 6562
spec 86 17 1143
spec 6563 112 6564
spec 6559 112 6565
refl 6553
law 6567
subst 6556 6552 6313 6566 6568
* 6334 1
* 5 6557
= 6570 6571
spec 85 1395 6182
spec 6572 112 6573
subst 6551 6553 6314 6569 6574
refl 6548
law 6576
subst 6550 6542 6314 6575 6577
+ 1 6545
= 6546 6579
spec 53 6311 1143
refl 6543
law 6582
subst 6580 6541 6311 6581 6583
subst 6547 6548 6498 6578 6584
* 6334 216
+ 6544 6570
= 6586 6587
* 6430 8
* 6430 5
* 6430 1
+ 6590 6591
= 6589 6592
all 6593
spec 74 6311 1143
spec 6594 51 6595
spec 6588 112 6596
subst 6540 6543 6498 6585 6597
refl 6508
law 6599
subst 6539 6506 6498 6598 6600
subst 6512 6513 6499 6537 6601
* 6475 1
+ 6570 606
= 6603 6604
* 6431 1
+ 6591 59
= 6606 6607
all 6608
spec 80 6311 1143
spec 6609 17 6610
spec 6605 1410 6611
subst 6497 6508 6499 6602 6612
subst 6497 6499 6328 6505 6613
refl 6494
law 6615
subst 6496 6488 6328 6614 6616
+ 1 6491
= 6492 6618
= 6490 1
* 64 51
* 64 112
+ 6621 6622
* 6332 51
* 6332 127
+ 6624 6625
= 6626 1
+ 64 6622
+ 6332 6625
= 6629 6349
* 6332 1
* 5 70
= 6631 6632
spec 85 5 6182
spec 6633 112 6634
refl 6628
law 6636
subst 6630 6622 6310 6635 6637
+ 1 6625
= 6626 6639
spec 53 64 1143
refl 6623
law 6642
subst 6640 6621 64 6641 6643
subst 6627 6628 6479 6638 6644
* 6332 216
+ 6624 6631
= 6646 6647
* 1395 8
* 1395 5
* 1395 1
+ 6650 6651
= 6649 6652
all 6653
spec 74 64 1143
spec 6654 51 6655
spec 6648 112 6656
subst 6620 6623 6479 6645 6657
refl 6489
law 6659
subst 6619 6487 6479 6658 6660
subst 6493 6494 6480 6617 6661
* 6476 1
+ 6631 6603
= 6663 6664
* 6382 1
+ 6651 59
= 6666 6667
all 6668
spec 80 64 1143
spec 6669 6472 6670
spec 6665 1410 6671
subst 6478 6489 6480 6662 6672
subst 6478 6480 6330 6486 6673
* 6473 222
* 6476 283
= 6676 6663
= 283 1
spec 1414 51 1415
= 1 5856
= 5856 1
= 5864 193
add0 112
law 6683
refl 1462
law 6685
subst 6682 1461 112 6684 6686
addS 112 0
law 6688
subst 6681 1462 222 6687 6689
refl 1456
law 6691
subst 6680 1456 222 6690 6692
subst 6678 1456 1410 6679 6693
refl 6675
law 6695
subst 6677 222 1410 6694 6696
* 1 283
= 6323 6698
= 6322 1
+ 64 6311
+ 6701 17
+ 6332 6334
+ 6703 1
+ 6332 6363
= 6704 6705
spec 6465 6311 6466
spec 6706 17 6707
= 6322 1452
= 6321 1
* 1 6373
* 5 25
+ 6332 59
= 6712 6713
spec 73 5 1850
spec 6714 1395 6715
= 6321 59
= 6306 1
= 6306 42
refl 752
law 6720
subst 6719 662 1395 1403 6721
subst 6718 6382 6373 6391 6722
refl 755
law 6724
subst 6717 752 6373 6723 6725
subst 6710 6711 6701 6716 6726
refl 756
law 6728
subst 6709 755 6701 6727 6729
subst 6700 6702 6473 6708 6730
refl 757
law 6732
subst 6699 756 6473 6731 6733
subst 6471 6675 6474 6697 6734
subst 6471 6474 6330 6674 6735
refl 758
law 6737
subst 6470 757 6330 6736 6738
subst 6326 6331 6320 6469 6739
subst 6325 758 6320 6740 6738
+ 6314 6373
+ 6311 6742
+ 6310 6743
+ 64 6744
+ 17 6745
+ 17 2322
+ 6337 6747
+ 6334 6748
+ 6333 6749
+ 6332 6750
+ 112 6751
= 6752 1
+ 17 6744
+ 64 6754
+ 112 6750
+ 6332 6756
= 6757 6349
= 6756 1
+ 17 6743
+ 6310 6760
+ 112 6749
+ 6333 6762
= 6763 6356
= 6762 1
+ 17 6742
+ 6311 6766
+ 112 6748
+ 6334 6768
= 6769 6363
= 6768 1
+ 6314 6374
+ 112 6747
+ 6337 6773
= 6774 6370
refl 6772
law 6776
subst 6775 6374 6316 6381 6777
+ 112 6370
+ 6337 113
= 6779 6780
spec 6378 6314 6379
spec 6781 6373 6782
subst 6771 6772 6317 6778 6783
refl 6767
law 6785
subst 6770 6766 6317 6784 6786
+ 112 6363
+ 6334 113
= 6788 6789
spec 6378 6311 6379
spec 6790 6742 6791
subst 6765 6767 6318 6787 6792
refl 6761
law 6794
subst 6764 6760 6318 6793 6795
+ 112 6356
+ 6333 113
= 6797 6798
spec 6378 6310 6379
spec 6799 6743 6800
subst 6759 6761 6319 6796 6801
refl 6755
law 6803
subst 6758 6754 6319 6802 6804
+ 112 6349
+ 6332 113
= 6806 6807
spec 6378 64 6379
spec 6808 6744 6809
subst 6753 6755 6320 6805 6810
= 6308 113
= 6307 1
+ 1 497
+ 51 6814
* 6815 6373
+ 5 1483
+ 51 6817
* 6818 6747
= 6819 1
+ 6310 6498
+ 64 6821
+ 6373 6822
+ 6333 6500
+ 6332 6824
+ 6747 6825
= 6826 1
+ 6314 1395
+ 6311 6828
+ 6310 6829
+ 64 6830
+ 5 6831
+ 6337 2322
+ 6334 6833
+ 6333 6834
+ 6332 6835
+ 17 6836
= 6837 1
+ 5 6830
+ 64 6839
+ 17 6835
+ 6332 6841
= 6842 6349
= 6841 1
+ 5 6829
+ 6310 6845
+ 17 6834
+ 6333 6847
= 6848 6356
= 6847 1
+ 5 6828
+ 6311 6851
+ 17 6833
+ 6334 6853
= 6854 6363
+ 17 6370
+ 6337 25
= 6856 6857
spec 5935 6314 5936
spec 6858 1395 6859
refl 6852
law 6861
subst 6855 6851 6742 6860 6862
+ 17 6363
+ 6334 25
= 6864 6865
spec 5935 6311 5936
spec 6866 6828 6867
subst 6850 6852 6743 6863 6868
refl 6846
law 6870
subst 6849 6845 6743 6869 6871
+ 17 6356
+ 6333 25
= 6873 6874
spec 5935 6310 5936
spec 6875 6829 6876
subst 6844 6846 6744 6872 6877
refl 6840
law 6879
subst 6843 6839 6744 6878 6880
+ 17 6349
+ 6332 25
= 6882 6883
spec 5935 64 5936
spec 6884 6830 6885
subst 6838 6840 6745 6881 6886
+ 1395 6822
+ 5 6888
+ 2322 6825
+ 17 6890
= 6891 25
= 6890 1
+ 1395 6821
+ 64 6894
+ 2322 6824
+ 6332 6896
= 6897 6349
= 6896 1
+ 1395 6498
+ 6310 6900
+ 2322 6500
+ 6333 6902
= 6903 6356
= 6902 1
+ 1395 6314
+ 6311 6906
+ 2322 6337
+ 6334 6908
= 6909 6363
spec 6389 6314 6390
refl 6907
law 6912
subst 6910 6906 6828 6911 6913
+ 2322 6363
+ 6334 6387
= 6915 6916
+ 5516 8
+ 5516 1
+ 5 6919
= 6918 6920
all 6921
spec 34 1395 1143
spec 6922 6311 6923
spec 6917 6314 6924
subst 6905 6907 6829 6914 6925
refl 6901
law 6927
subst 6904 6900 6829 6926 6928
+ 2322 6356
+ 6333 6387
= 6930 6931
spec 6922 6310 6923
spec 6932 6498 6933
subst 6899 6901 6830 6929 6934
refl 6895
law 6936
subst 6898 6894 6830 6935 6937
+ 2322 6349
+ 6332 6387
= 6939 6940
spec 6922 64 6923
spec 6941 6821 6942
subst 6893 6895 6831 6938 6943
refl 6889
law 6945
subst 6892 6888 6831 6944 6946
+ 6747 1
+ 17 6387
= 6948 6949
spec 5591 1395 5592
spec 6950 6822 6951
subst 6827 6889 6832 6947 6952
subst 6827 6832 6745 6887 6953
* 51 6373
* 6814 6373
+ 6955 6956
* 51 6747
* 6817 6747
+ 6958 6959
= 6960 1
+ 6373 6956
+ 6747 6959
= 6963 6948
= 6959 1
+ 6310 6314
+ 6701 6966
+ 6333 6337
+ 6703 6968
= 6969 1
+ 6311 6966
+ 64 6971
+ 6334 6968
+ 6332 6973
= 6974 6349
+ 6334 6356
+ 6333 6363
= 6976 6977
+ 6430 1
+ 5 6979
= 6433 6980
all 6981
spec 34 6311 1143
spec 6982 6310 6983
spec 6978 6314 6984
refl 6972
law 6986
subst 6975 6971 6821 6985 6987
spec 6706 6966 6707
subst 6970 6972 6822 6988 6989
* 497 6373
+ 6711 6991
* 5 6747
* 1483 6747
+ 6993 6994
= 6995 1
+ 6701 6991
+ 6703 6994
= 6998 6704
= 6994 1
* 497 5
* 497 1395
+ 7001 7002
* 1483 17
* 1483 2322
+ 7004 7005
= 7006 1
+ 6310 7002
+ 6333 7005
= 7009 6356
= 7005 1
* 112 1395
* 1 7012
* 127 2322
* 5 7014
= 7015 59
= 7014 1
* 662 112
* 1343 127
= 7019 1269
refl 7018
law 7021
subst 7020 662 1395 1403 7022
= 1 7019
* 1343 1
* 127 606
= 7025 7026
all 6197
spec 86 112 1143
spec 7028 17 7029
spec 7027 112 7030
subst 7024 7018 7012 7031 7022
subst 7017 7018 6552 7023 7032
subst 7017 6552 6313 6566 7033
refl 7013
law 7035
subst 7016 7012 6313 7034 7036
* 1483 1
* 5 1400
= 7038 7039
spec 85 112 6182
spec 7040 1395 7041
subst 7011 7013 6314 7037 7042
refl 7008
law 7044
subst 7010 7002 6314 7043 7045
+ 1 7005
= 7006 7047
= 7004 1
* 1 148
* 5 146
= 7051 59
spec 1401 5 1402
refl 7050
law 7054
subst 7052 148 2431 7053 7055
spec 7040 5 7041
subst 7049 7050 6310 7056 7057
refl 7003
law 7059
subst 7048 7001 6310 7058 7060
subst 7007 7008 6966 7046 7061
* 1483 25
+ 7004 7038
= 7063 7064
* 1493 8
* 1493 5
* 1493 1
+ 7067 7068
= 7066 7069
all 7070
spec 74 497 1143
spec 7071 5 7072
spec 7065 1395 7073
subst 7000 7003 6966 7062 7074
refl 6997
law 7076
subst 6999 6991 6966 7075 7077
+ 1 6994
= 6995 7079
refl 6992
law 7081
subst 7080 6711 6701 6716 7082
subst 6996 6997 6967 7078 7083
* 6817 1
+ 59 7038
= 7085 7086
spec 79 497 5757
spec 7087 6373 7088
subst 6965 6992 6967 7084 7089
subst 6965 6967 6822 6990 7090
refl 6962
law 7092
subst 6964 6956 6822 7091 7093
+ 1 6959
= 6960 7095
= 6958 1
* 51 1395
+ 372 7098
* 51 2322
+ 2884 7100
= 7101 1
+ 5 7098
+ 17 7100
= 7104 25
spec 56 1395 1143
refl 7103
law 7107
subst 7105 7098 1395 7106 7108
+ 1 7100
= 7101 7110
spec 56 5 1143
refl 7099
law 7113
subst 7111 372 5 7112 7114
subst 7102 7103 6373 7109 7115
* 51 25
+ 2884 55
= 7117 7118
* 51 8
+ 372 55
= 7120 7121
all 7122
spec 74 51 1143
spec 7123 5 7124
spec 7119 1395 7125
subst 7097 7099 6373 7116 7126
refl 6957
law 7128
subst 7096 6955 6373 7127 7129
subst 6961 6962 6823 7094 7130
* 6818 1
+ 55 7085
= 7132 7133
spec 5847 6814 5848
spec 7134 6373 7135
subst 6820 6957 6823 7131 7136
subst 6820 6823 6745 6954 7137
* 6815 752
* 6818 6306
= 7140 7132
refl 7139
law 7142
subst 7141 752 6373 6723 7143
* 1 6306
= 6307 7145
= 883 1
+ 6814 51
+ 6817 51
= 7149 1
+ 51 497
+ 1 7151
+ 5 216
+ 51 8
= 7153 7154
spec 34 1 1143
spec 33 51 7156
spec 7155 497 7157
+ 497 51
+ 1 7159
+ 1483 51
+ 5 7161
= 7162 8
+ 1 1483
= 1484 7164
spec 15 497 1143
spec 7165 51 7166
refl 7160
law 7168
subst 7163 7159 7151 7167 7169
+ 6817 1
+ 5 1484
= 7171 7172
spec 22 497 5634
spec 7173 51 7174
subst 7150 7160 7152 7170 7175
subst 7150 7152 6815 7158 7176
s 6814
= 1 7149
+ 6814 0
s 7180
+ 6817 0
s 7182
= 7183 193
add0 6814
law 7185
refl 7181
law 7187
subst 7184 7180 6814 7186 7188
addS 6814 0
law 7190
subst 7150 7181 7178 7189 7191
refl 7148
law 7193
subst 7179 7148 7178 7192 7194
= 883 193
= 291 1
* 1410 1
* 5826 5
= 7199 1
+ 55 606
+ 372 6527
= 7202 1
+ 1 606
+ 5 6527
= 7205 8
spec 1401 1 1402
refl 7204
law 7208
subst 7206 606 497 7207 7209
+ 1 6527
= 7202 7211
refl 7201
law 7213
subst 7212 55 1 2321 7214
subst 7203 7204 6814 7210 7215
* 5826 1
+ 55 1400
= 7217 7218
spec 5847 112 5848
spec 7219 1 7220
subst 7200 7201 6814 7216 7221
= 291 64
refl 227
law 7224
subst 7223 222 1410 6694 7225
subst 7197 7198 6814 7222 7226
refl 751
law 7228
subst 7196 227 6814 7227 7229
subst 7147 7178 7148 7195 7230
subst 7147 7148 6815 7177 7231
refl 753
law 7233
subst 7146 751 6815 7232 7234
subst 6813 7139 6816 7144 7235
subst 6813 6816 6745 7138 7236
refl 754
law 7238
subst 6812 753 6745 7237 7239
subst 6309 6746 6320 6811 7240
subst 6309 6320 758 6741 7241
gen 7242
gen 7243
gen 7244
gen 7245
mp 763 6305 7246
intro 7247
imp 732 5043
all 7249
imp 7250 89
all 7251
imp 7252 89
imp 204 7253
all 7254
spec 7254 1 1143
mp 92 7256 1937
intro 7257
imp 226 5043
all 7259
imp 7260 89
all 7261
imp 7262 89
imp 279 7263
imp 7254 7264
all 7265
= 7 0
imp 7267 89
all 7268
imp 7269 89
imp 7270 741
all 7271
imp 7272 89
all 7273
imp 7274 89
imp 97 7275
ind 7254
* 6 112
s 7278
* 7279 1
* 242 0
s 7281
= 7280 7282
imp 7283 89
all 7284
imp 7285 89
imp 7270 7286
all 7287
spec 7273 0 1143
spec 181 1 1143
imp 97 186
imp 512 7291
= 417 17
imp 7293 89
all 7294
imp 7295 89
imp 108 2526
imp 7296 7297
all 7298
spec 125 193 1143
spec 7299 0 7300
spec 7292 1 7301
mp 7270 7302 1143
mp 97 7303 1166
mp 180 7290 7304
intro 7305
dne 7306
intro 7307
gen 7308
mp 7288 7289 7309
intro 7310
intro 7311
mp 7276 7277 7312
spec 4977 5 4978
mp 102 7314 4980
mp 279 7315 1143
mp 204 1143 7316
= 7 283
imp 7318 89
all 7319
imp 7320 89
* 4454 17
s 7322
= 5053 7323
imp 7324 89
all 7325
imp 7326 89
imp 7321 7327
all 7328
imp 7329 89
all 7330
imp 7331 89
* 693 5
= 7333 5256
imp 7334 89
all 7335
imp 7336 89
imp 7337 89
all 7338
* 807 5
= 7340 5268
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
all 7345
imp 7346 89
imp 5034 7347
imp 1698 7348
imp 4452 7349
imp 4445 7350
imp 4018 4502
imp 597 7352
all 7353
* 902 5
s 5294
= 7355 7356
imp 7357 89
all 7358
imp 7359 89
imp 7360 89
all 7361
imp 7362 89
imp 279 7363
imp 4583 7364
imp 7354 7365
imp 4498 7366
all 7367
= 216 393
imp 7369 89
all 7370
imp 7371 89
= 59 450
imp 7373 89
all 7374
imp 7375 89
imp 677 7376
imp 597 7377
all 7378
* 934 5
* 3713 1
s 7381
= 7380 7382
imp 7383 89
all 7384
imp 7385 89
imp 7386 89
all 7387
imp 7388 89
imp 279 7389
imp 688 7390
imp 7379 7391
imp 7372 7392
all 7393
all 7394
spec 709 112 1143
spec 7395 17 7396
spec 7368 17 7397
spec 7351 5 7398
mp 673 7399 1143
mp 684 7400 1143
spec 92 17 1143
mp 1925 7401 7402
mp 956 7403 1143
= 7 286
imp 7405 89
all 7406
imp 7407 89
* 5399 17
s 7409
= 5431 7410
imp 7411 89
all 7412
imp 7413 89
imp 7408 7414
all 7415
imp 7416 89
all 7417
imp 7418 89
= 7 388
imp 7420 89
all 7421
imp 7422 89
* 4727 1
* 4758 17
s 7425
= 7424 7426
imp 7427 89
all 7428
imp 7429 89
imp 7423 7430
all 7431
imp 7432 89
all 7433
imp 7434 89
* 127 7410
+ 7436 17
* 5399 7437
s 7438
= 5431 7439
imp 7440 89
all 7441
imp 7442 89
imp 7408 7443
all 7444
* 17 5256
+ 7446 1
spec 7433 7447 1143
* 934 1
= 7449 5
imp 7450 89
all 7451
imp 7452 89
s 5508
* 5107 7454
* 112 7454
+ 7456 5
* 4454 7457
s 7458
= 1 7439
* 5399 1
s 7461
* 127 7462
+ 7463 1
* 5399 7464
s 7465
* 5401 7462
= 7466 7467
* 4758 1
s 7469
* 5 7470
+ 7471 1
* 4758 7472
s 7473
* 4758 5
s 7475
* 7476 7470
= 7474 7477
all 7478
spec 720 4454 1143
spec 7479 112 7480
spec 7468 5 7481
refl 7459
law 7483
subst 7460 7459 7455 7482 7484
= 1 127
imp 7486 89
* 5401 7410
= 5431 7488
imp 7489 89
all 7490
imp 7491 89
* 4758 285
s 7493
= 7449 7494
imp 7495 89
all 7496
imp 7497 89
* 7494 5
= 7449 7499
imp 7500 89
all 7501
imp 7502 89
imp 7498 7503
= 5351 17
imp 7505 89
all 7506
imp 7507 89
= 5351 69
imp 7509 89
all 7510
imp 7511 89
imp 7508 7512
all 7513
* 193 387
s 7515
spec 617 7516 1143
spec 7514 5107 7517
spec 7504 7454 7518
= 7 285
imp 7520 89
all 7521
imp 7522 89
= 7424 7494
imp 7524 89
all 7525
imp 7526 89
imp 5428 7527
spec 7528 1 1143
spec 210 1 1143
spec 209 127 7530
spec 620 1 1143
spec 619 127 7532
mp 7408 7533 1143
mp 3860 7531 7534
mp 7487 7535 1143
mp 7523 7529 7536
mp 5435 7519 7537
mp 7492 1143 7538
intro 7539
* 4758 112
s 7541
* 7494 7542
= 7424 7543
imp 7544 89
all 7545
imp 7546 89
subst 2035 1 127 1143 1172
* 388 450
s 7549
* 7550 1
= 7551 5
imp 7552 89
all 7553
imp 7554 89
* 7454 5107
= 1 7488
* 5401 1
* 1 5401
= 7558 7559
spec 66 5107 1143
spec 7560 7454 7561
refl 7455
law 7563
subst 7557 7455 7556 7562 7564
* 3683 1
= 7566 7410
imp 7567 89
all 7568
imp 7569 89
= 7551 7542
imp 7571 89
all 7572
imp 7573 89
* 7542 5
= 7551 7575
imp 7576 89
all 7577
imp 7578 89
imp 7574 7579
* 1183 939
s 7581
* 7582 1
= 7583 17
imp 7584 89
all 7585
imp 7586 89
= 7583 69
imp 7588 89
all 7589
imp 7590 89
imp 7587 7591
all 7592
spec 617 3654 1143
spec 7593 7454 7594
spec 7580 5107 7595
* 3654 17
= 7597 7454
spec 7568 17 1143
mp 7598 7599 1143
intro 7600
mp 7570 7596 7601
subst 7555 7556 7455 7565 7602
subst 7547 127 1 7548 7603
mp 7492 1143 7604
intro 7605
mp 7487 7540 7606
intro 7607
dne 7608
subst 7453 7455 7459 7485 7609
intro 7610
gen 7611
mp 7445 7448 7612
intro 7613
mp 7435 1143 7614
intro 7615
gen 7616
mp 7336 1143 7617
intro 7618
dne 7619
mp 7419 1143 7620
intro 7621
gen 7622
mp 7339 7404 7623
intro 7624
dne 7625
mp 7332 1143 7626
intro 7627
gen 7628
mp 7252 7317 7629
intro 7630
dne 7631
intro 7632
intro 7633
gen 7634
mp 7266 7313 7635
mp 7255 7258 7636
intro 7637
intro 7638
gen 7639
gen 7640
mp 750 7248 7641
intro 7642
s 148
* 17 7644
+ 7645 5
* 112 7646
s 7647
= 7648 1
* 17 17
* 5 7650
* 1 7651
* 1 17
+ 7653 6332
+ 7652 7654
+ 51 7655
s 662
* 7657 7644
= 1 7658
= 7658 1
+ 51 6332
+ 51 7653
* 7661 7662
+ 51 1395
+ 51 2431
* 7664 7665
= 7666 1
+ 7652 6332
+ 7662 7668
* 5 6313
+ 7670 1395
+ 7665 7671
= 7672 1
+ 7653 7668
+ 51 7674
+ 2431 7671
+ 51 7676
= 7677 216
+ 7670 1
+ 2431 7679
+ 2431 1
+ 7670 7681
= 7680 7682
+ 2690 8
+ 2690 1
+ 5 7685
= 7684 7686
all 7687
spec 34 7653 1143
spec 7688 7652 7689
spec 7683 6332 7690
refl 7675
law 7692
subst 7678 7674 7655 7691 7693
+ 7665 1
+ 51 7681
= 7695 7696
+ 2260 1
= 7698 7154
all 7699
spec 23 51 1143
spec 7700 7653 7701
spec 7697 7668 7702
subst 7673 7675 7656 7694 7703
* 51 7662
* 6332 7662
+ 7705 7706
* 51 7665
* 1395 7665
+ 7708 7709
= 7710 1
+ 7662 7706
+ 7665 7709
= 7713 7695
= 7709 1
+ 6332 7652
+ 1395 1
+ 1 1395
= 7717 7718
spec 15 6332 1143
spec 7719 7652 7720
* 6332 7653
+ 6624 7722
* 1395 51
* 1395 2431
+ 7724 7725
= 7726 1
+ 6332 7722
+ 1395 7725
= 7729 7717
= 7725 1
* 1 7650
* 5 7732
* 5 6312
* 17 7734
= 7735 1
* 64 7650
spec 6633 7650 6634
* 59 7650
* 69 6312
* 1 6312
= 7740 7741
= 70 7653
spec 66 5 1143
spec 7743 1 7744
refl 7739
law 7746
subst 7742 59 64 7745 7747
= 1 7740
* 148 1
* 112 59
= 7750 7751
all 7752
spec 86 5 1143
spec 7753 1 7754
spec 84 7650 7755
subst 7749 7739 7733 7756 7747
subst 7736 7739 7737 7748 7757
subst 7736 7737 7652 7738 7758
* 17 7653
* 5 7760
* 112 2431
* 17 7762
= 7763 70
= 7762 1
* 7653 17
* 2431 1
* 5 606
= 7767 7768
spec 85 17 6182
spec 7769 17 7770
* 70 17
* 148 112
= 7773 497
= 606 497
spec 66 17 1143
spec 7775 1 7776
refl 7772
law 7778
subst 7774 70 7653 7777 7779
= 1 7773
spec 6563 1 6564
spec 7752 17 7782
subst 7781 7772 7760 7783 7779
subst 7765 7772 7766 7780 7784
subst 7765 7766 7732 7771 7785
refl 7761
law 7787
subst 7764 7760 7732 7786 7788
* 17 606
= 6651 7790
spec 7753 17 7754
spec 7791 7653 7792
subst 7731 7761 7733 7789 7793
subst 7731 7733 7652 7759 7794
refl 7728
law 7796
subst 7730 7722 7652 7795 7797
+ 1 7725
= 7726 7799
spec 53 6332 1143
refl 7723
law 7802
subst 7800 6624 6332 7801 7803
subst 7727 7728 7716 7798 7804
* 1395 216
+ 7724 6651
= 7806 7807
* 2322 8
* 2322 5
+ 7810 6557
= 7809 7811
all 7812
spec 74 6332 1143
spec 7813 51 7814
spec 7808 7653 7815
subst 7715 7723 7716 7805 7816
subst 7715 7716 7668 7721 7817
refl 7712
law 7819
subst 7714 7706 7668 7818 7820
+ 1 7709
= 7710 7822
= 7708 1
* 51 7653
+ 2401 7825
* 51 2431
+ 2401 7827
= 7828 1
+ 51 7825
+ 51 7827
= 7831 216
spec 56 7653 1143
refl 7830
law 7834
subst 7832 7825 7653 7833 7835
+ 1 7827
= 7828 7837
refl 7826
law 7839
subst 7838 2401 51 2467 7840
subst 7829 7830 7662 7836 7841
* 51 216
+ 2401 55
= 7843 7844
spec 7123 51 7124
spec 7845 7653 7846
subst 7824 7826 7662 7842 7847
refl 7707
law 7849
subst 7823 7705 7662 7848 7850
subst 7711 7712 7669 7821 7851
* 7664 1
+ 55 6651
= 7853 7854
spec 5847 6332 5848
spec 7855 7662 7856
subst 7667 7707 7669 7852 7857
subst 7667 7669 7656 7704 7858
* 7661 711
* 7664 7644
= 7861 7853
= 7644 1
+ 7653 51
+ 1 2431
= 7681 7865
spec 15 7653 1143
spec 7866 51 7867
s 7653
+ 2431 51
= 1 7870
= 7870 1
+ 7653 0
s 7873
+ 2431 0
s 7875
= 7876 193
add0 7653
law 7878
refl 7874
law 7880
subst 7877 7873 7653 7879 7881
addS 7653 0
law 7883
subst 7872 7874 7869 7882 7884
refl 7864
law 7886
subst 7871 7864 7869 7885 7887
= 7644 193
refl 711
law 7890
subst 7889 70 7653 7777 7891
subst 7863 7869 7864 7888 7892
subst 7863 7864 7662 7868 7893
refl 7860
law 7895
subst 7862 711 7662 7894 7896
* 1 7644
= 7658 7898
= 7657 1
+ 6332 51
spec 7719 51 7720
s 6332
+ 1395 51
= 1 7904
= 7904 1
+ 6332 0
s 7907
+ 1395 0
s 7909
= 7910 193
add0 6332
law 7912
refl 7908
law 7914
subst 7911 7907 6332 7913 7915
addS 6332 0
law 7917
subst 7906 7908 7903 7916 7918
refl 7901
law 7920
subst 7905 7901 7903 7919 7921
= 7657 193
spec 7775 5 7776
refl 716
law 7925
subst 7923 69 6332 7924 7926
subst 7900 7903 7901 7922 7927
subst 7900 7901 7661 7902 7928
refl 717
law 7930
subst 7899 716 7661 7929 7931
subst 7660 7860 7663 7897 7932
subst 7660 7663 7656 7859 7933
subst 7659 717 7656 7934 7931
+ 7655 51
+ 2431 1395
+ 7670 7937
+ 7938 51
= 7939 1
+ 51 7654
+ 7652 7941
+ 7670 216
+ 51 7679
= 7943 7944
* 17 6336
+ 7946 8
+ 7946 1
+ 5 7948
= 7947 7949
all 7950
spec 34 7652 1143
spec 7951 51 7952
spec 7945 7654 7953
+ 7654 51
+ 7652 7955
+ 7937 51
+ 7670 7957
= 7958 7679
= 7957 1
+ 7653 7661
+ 2431 216
= 7962 7696
spec 7688 51 7689
spec 7963 6332 7964
+ 7653 7901
+ 2431 7904
= 7967 7681
refl 7966
law 7969
subst 7968 7901 7661 7902 7970
+ 7937 1
+ 2431 7717
= 7972 7973
+ 2690 5
+ 7975 1
= 7976 7684
all 7977
spec 23 7653 1143
spec 7978 6332 7979
spec 7974 51 7980
subst 7960 7966 7961 7971 7981
subst 7960 7961 7941 7965 7982
refl 7956
law 7984
subst 7959 7955 7941 7983 7985
+ 7938 1
+ 7670 7972
= 7987 7988
+ 7946 5
+ 7990 1
= 7991 7947
all 7992
spec 23 7652 1143
spec 7993 7654 7994
spec 7989 51 7995
subst 7940 7956 7942 7986 7996
subst 7940 7942 7656 7954 7997
s 7655
= 1 7939
+ 7655 0
s 8001
+ 7938 0
s 8003
= 8004 193
add0 7655
law 8006
refl 8002
law 8008
subst 8005 8001 7655 8007 8009
addS 7655 0
law 8011
subst 7940 8002 7999 8010 8012
refl 7936
law 8014
subst 8000 7936 7999 8013 8015
= 7648 193
= 7647 1
* 1 6332
+ 8019 5
+ 1 8020
* 17 8021
* 5 1395
+ 8023 17
+ 5 8024
* 112 8025
= 8026 1
* 17 8020
+ 70 8028
* 112 8024
+ 148 8030
= 8031 1
+ 7653 8028
+ 2431 8030
= 8034 7681
= 8030 1
* 17 8019
+ 8037 69
* 112 8023
+ 8039 662
= 8040 1
+ 7652 69
+ 7670 662
= 8043 7679
refl 8042
law 8045
subst 8044 69 6332 7924 8046
+ 1 662
= 8040 8048
= 8039 1
* 17 6332
* 1 8051
* 5 7012
= 8053 59
= 7012 1
* 6332 17
spec 7791 17 7792
* 69 17
= 7018 497
refl 8058
law 8060
subst 8059 69 6332 7924 8061
= 1 7018
* 662 1
* 112 70
= 8064 8065
spec 6563 5 6564
spec 8066 17 8067
subst 8063 8058 8051 8068 8061
subst 8055 8058 8056 8062 8069
subst 8055 8056 7651 8057 8070
refl 8052
law 8072
subst 8054 8051 7651 8071 8073
* 7653 6332
spec 7769 6332 7770
* 70 6332
* 148 1395
= 8078 6311
refl 8077
law 8080
subst 8079 70 7653 7777 8081
= 1 8078
spec 7752 6332 7782
subst 8083 8077 8037 8084 8081
subst 8050 8077 8075 8082 8085
subst 8050 8075 8052 8076 8086
subst 8050 8052 7652 8074 8087
refl 8038
law 8089
subst 8049 8037 7652 8088 8090
subst 8041 8042 7668 8047 8091
+ 8023 1
* 112 8093
+ 8039 606
= 8094 8095
spec 6530 8019 6531
spec 8096 5 8097
subst 8036 8038 7668 8092 8098
refl 8033
law 8100
subst 8035 8028 7668 8099 8101
+ 1 8030
= 8031 8103
refl 8029
law 8105
subst 8104 70 7653 7777 8106
subst 8032 8033 7674 8102 8107
spec 6530 1 6531
spec 5699 8020 8109
subst 8027 8029 7674 8108 8110
subst 8027 7674 7655 7691 8111
= 7647 606
= 7646 1
+ 8020 1
+ 8024 5
= 8116 1
+ 8019 13
+ 8023 8
+ 5 8093
= 8119 8120
* 17 2322
+ 8122 8
+ 8122 1
+ 5 8124
= 8123 8125
all 8126
spec 34 8019 1143
spec 8127 1 8128
spec 8121 5 8129
+ 8019 8
+ 8023 18
= 8132 8093
refl 8131
law 8134
subst 8133 8 13 5893 8135
+ 8024 1
+ 8023 25
= 8137 8138
+ 8122 5
+ 8140 1
= 8141 8123
all 8142
spec 23 8019 1143
spec 8143 5 8144
spec 8139 1 8145
subst 8117 8131 8118 8136 8146
subst 8117 8118 8021 8130 8147
= 7646 13
= 7645 1
* 5 7662
* 17 7665
= 8152 1
+ 5 8019
spec 2266 8019 2267
* 5 7653
+ 1831 8156
* 17 2431
+ 2025 8158
= 8159 1
+ 5 8156
+ 17 8158
= 8162 25
= 8158 1
* 64 17
spec 6633 17 6634
* 59 17
* 69 112
= 8168 497
refl 8167
law 8170
subst 8169 59 64 7745 8171
= 1 8168
spec 84 17 7755
subst 8173 8167 8156 8174 8171
subst 8164 8167 8165 8172 8175
subst 8164 8165 8019 8166 8176
refl 8161
law 8178
subst 8163 8156 8019 8177 8179
+ 1 8158
= 8159 8181
refl 8157
law 8183
subst 8182 1831 5 5709 8184
subst 8160 8161 8154 8180 8185
spec 5716 7653 5717
subst 8153 8157 8154 8186 8187
subst 8153 8154 8020 8155 8188
= 7645 70
refl 712
law 8191
subst 8190 711 7662 7894 8192
subst 8150 8151 8020 8189 8193
refl 713
law 8195
subst 8149 712 8020 8194 8196
subst 8114 8115 8021 8148 8197
refl 714
law 8199
subst 8113 713 8021 8198 8200
subst 8018 8022 7655 8112 8201
refl 715
law 8203
subst 8017 714 7655 8202 8204
subst 7649 7999 7936 8016 8205
subst 7649 7936 7656 7998 8206
subst 7649 7656 717 7935 8207
gen 8208
gen 8209
gen 8210
mp 721 7643 8211
intro 8212
* 2987 5
* 3654 1
s 8215
= 8214 8216
imp 8217 89
all 8218
imp 8219 89
imp 8220 89
all 8221
imp 8222 89
= 58 285
imp 8224 89
all 8225
spec 4451 193 1143
spec 220 1 1143
mp 220 8227 8228
= 113 127
imp 8230 89
all 8231
imp 8232 89
imp 853 186
imp 4329 8234
spec 7299 17 7300
spec 8235 112 8236
+ 193 5
= 8238 17
spec 730 5 1143
+ 6 17
= 8241 1
+ 51 13
+ 168 5
= 1 8244
= 8244 1
+ 1408 5
= 8247 1
+ 51 18
= 8249 216
refl 7154
law 8251
subst 8250 8 13 5893 8252
+ 1408 1
+ 51 25
= 8254 8255
spec 7700 5 7701
spec 8256 1 8257
subst 8248 7154 8243 8253 8258
= 8244 13
refl 7
law 8261
subst 8260 6 2260 2285 8262
subst 8246 7698 8243 8259 8263
subst 8245 7 8243 8264 8262
+ 216 5
spec 7700 1 7701
spec 7699 5 8267
= 8241 42
= 6 1
spec 15 1 1143
spec 14 51 8271
= 1 2265
= 2265 1
s 2476
= 2272 193
add0 1
law 8277
refl 8275
law 8279
subst 8276 2476 1 8278 8280
addS 1 0
law 8282
subst 8274 8275 193 8281 8283
refl 2494
law 8285
subst 8273 2494 193 8284 8286
subst 8270 2494 216 8272 8287
refl 8238
law 8289
subst 8269 193 216 8288 8290
subst 8242 8266 8243 8268 8291
subst 8242 8243 7 8265 8292
subst 8242 7 17 1143 8293
mp 8239 8240 8294
intro 8295
mp 732 8237 8296
mp 8233 8297 1143
mp 5034 8229 8298
* 4605 5
s 7566
= 8300 8301
imp 8302 89
all 8303
imp 8304 89
imp 8305 89
all 8306
imp 8307 89
* 2987 1
* 2986 2986
* 2986 8310
s 8311
= 8309 8312
imp 8313 89
all 8314
= 216 2986
imp 8316 89
all 8317
imp 8318 89
spec 660 689 1143
= 216 291
imp 8321 89
all 8322
imp 8323 89
imp 597 8324
imp 5203 8325
spec 604 168 1143
spec 8326 285 8327
mp 5199 8328 5234
mp 4498 8329 1143
mp 8319 8320 8330
* 286 450
s 8332
* 8333 5
s 7551
= 8334 8335
imp 8336 89
all 8337
imp 8338 89
imp 8339 89
all 8340
imp 8341 89
* 283 17
* 283 4604
* 8343 8344
+ 8345 5
* 4605 8346
= 8347 8301
imp 8348 89
all 8349
imp 8350 89
* 222 2986
* 2165 8352
+ 8353 1
spec 8340 8354 1143
* 2987 8354
* 3654 8353
s 8357
= 8356 8358
spec 8349 8353 1143
= 8347 1
* 2987 8353
+ 8362 8309
* 4605 8345
+ 8364 8300
= 8365 1
+ 8362 8312
* 4604 4604
* 4604 8368
s 8369
+ 8364 8370
= 8371 1
* 806 8353
s 8373
+ 8362 8374
* 3567 8345
s 8376
+ 8364 8377
= 8378 1
+ 2987 806
* 8380 8353
s 8381
+ 4605 3567
* 8383 8345
s 8384
* 1 8345
s 8386
= 8385 8387
= 1 3683
= 3683 1
+ 222 168
* 8391 387
s 8392
+ 283 222
* 8394 393
s 8395
= 8396 1
+ 2986 806
s 8398
= 1 8383
+ 4605 1
+ 4604 1
s 8402
= 8401 8403
spec 11 2986 1143
spec 8404 806 8405
refl 8380
law 8407
subst 8400 8380 8399 8406 8408
= 8396 193
* 8394 1
+ 294 227
= 8411 8412
+ 286 5
* 8414 1
* 286 1
+ 8416 59
= 8415 8417
all 8418
spec 80 222 1143
spec 8419 168 8420
spec 8413 387 8421
refl 8393
law 8423
subst 8410 8392 8398 8422 8424
subst 8397 8399 8380 8409 8425
* 1 393
s 8427
= 3683 8428
+ 222 17
s 8430
= 1 8394
addS 222 17
law 8433
refl 8391
law 8435
subst 8432 8391 8431 8434 8436
= 286 193
+ 283 112
= 1 8439
refl 8430
law 8441
subst 8440 8430 127 1143 8442
refl 283
law 8444
subst 8438 127 8430 8443 8445
subst 5855 8431 8391 8437 8446
refl 3654
law 8448
subst 8429 283 8391 8447 8449
subst 8390 8393 8380 8426 8450
subst 8389 3654 8380 8451 8449
refl 8382
law 8453
subst 8388 8380 3654 8452 8454
+ 8362 8373
s 8456
+ 8364 8376
s 8458
= 8459 193
= 1 8384
* 8383 1
* 4605 1
* 3567 1
+ 8463 8464
= 8462 8465
+ 8333 5
* 8467 1
* 8333 1
+ 8469 59
= 8468 8470
all 8471
spec 80 2987 1143
spec 8472 806 8473
spec 8466 8353 8474
refl 8381
law 8476
subst 8461 8381 8456 8475 8477
refl 8457
law 8479
subst 8460 8456 8381 8478 8480
addS 8362 8373
law 8482
subst 8379 8457 8382 8481 8483
subst 8379 8382 8358 8455 8484
+ 8364 193
= 8371 8486
= 1 8376
= 8376 1
* 168 2165
* 387 8352
* 8490 8491
* 393 8344
* 1 8493
= 8494 8369
* 222 8343
= 1 8496
= 8496 1
* 168 5
* 222 8499
* 222 17
* 283 8501
= 8502 294
refl 8500
law 8504
subst 8503 8499 387 1143 8505
+ 8023 2431
+ 6332 8507
+ 5 8508
= 1 8502
= 8502 1
+ 5 6332
* 1410 8512
* 5826 6315
= 8514 1
+ 8512 8507
+ 6315 1
+ 17 7717
= 8517 8518
spec 5591 6332 5592
spec 8519 8507 8520
* 51 8512
* 112 8512
+ 8522 8523
* 51 6315
* 127 6315
+ 8525 8526
= 8527 1
+ 8512 8523
+ 6315 8526
= 8530 8517
= 8526 1
+ 2431 8023
+ 1 2690
= 7685 8534
spec 15 2431 1143
spec 8535 8023 8536
* 112 6332
+ 148 8538
* 127 1395
+ 146 8540
= 8541 1
+ 2431 8538
+ 2690 8540
= 8544 7685
= 8540 1
* 5 662
* 17 1343
= 8548 70
refl 8547
law 8550
subst 8549 662 1395 1403 8551
* 2431 17
* 2690 1
* 17 1400
= 8554 8555
spec 7753 112 7754
spec 8556 17 8557
* 148 17
* 146 112
= 8560 497
refl 8559
law 8562
subst 8561 148 2431 7053 8563
= 1 8560
* 146 1
* 127 70
= 8566 8567
spec 7028 5 7029
spec 8568 17 8569
subst 8565 8559 8538 8570 8563
subst 8546 8559 8553 8564 8571
subst 8546 8553 8547 8558 8572
subst 8546 8547 8023 8552 8573
refl 8543
law 8575
subst 8545 8538 8023 8574 8576
+ 1 8540
= 8541 8578
refl 8539
law 8580
subst 8579 148 2431 7053 8581
subst 8542 8543 8533 8577 8582
* 127 25
+ 146 1400
= 8584 8585
spec 1443 5 1444
spec 8586 6332 8587
subst 8532 8539 8533 8583 8588
subst 8532 8533 8507 8537 8589
refl 8529
law 8591
subst 8531 8523 8507 8590 8592
+ 1 8526
= 8527 8594
= 8525 1
* 51 6332
+ 372 8597
+ 2884 7098
= 8599 1
+ 5 8597
+ 17 7098
= 8602 25
spec 56 6332 1143
refl 8601
law 8605
subst 8603 8597 6332 8604 8606
+ 1 7098
= 8599 8608
refl 8598
law 8610
subst 8609 372 5 7112 8611
subst 8600 8601 8512 8607 8612
spec 7119 6332 7125
subst 8596 8598 8512 8613 8614
refl 8524
law 8616
subst 8595 8522 8512 8615 8617
subst 8528 8529 8516 8593 8618
spec 7219 8512 7220
subst 8515 8524 8516 8619 8620
subst 8515 8516 8509 8521 8621
* 1410 8499
* 5826 8501
= 8624 7217
= 8501 1
* 1408 5
* 1410 17
= 8628 1
+ 372 69
+ 2884 662
= 8631 1
+ 5 69
+ 17 662
= 8634 25
refl 8633
law 8636
subst 8635 69 6332 7924 8637
= 8631 8048
refl 8630
law 8640
subst 8639 372 5 7112 8641
subst 8632 8633 8512 8638 8642
= 7198 7201
spec 5847 17 5848
spec 8644 5 8645
subst 8629 8630 8512 8643 8646
= 8501 7653
refl 8499
law 8649
subst 8648 168 1408 1475 8650
subst 8626 8627 8512 8647 8651
refl 8623
law 8653
subst 8625 8499 8512 8652 8654
* 1 8501
= 8502 8656
subst 8657 222 1410 6694 8505
subst 8511 8623 8513 8655 8658
subst 8511 8513 8509 8622 8659
subst 8510 8500 8509 8660 8505
+ 5 2431
* 1408 8662
+ 17 2690
* 1410 8664
= 8665 1
+ 6332 8023
+ 8662 8667
+ 1395 8122
+ 8664 8669
= 8670 1
+ 2431 8667
+ 5 8672
+ 2690 8669
+ 17 8674
= 8675 25
= 8674 1
+ 6332 8533
+ 2690 8122
+ 1395 8679
= 8680 7717
refl 8678
law 8682
subst 8681 8533 8507 8537 8683
+ 2690 7717
+ 1395 7685
= 8685 8686
+ 989 8
+ 989 1
+ 5 8689
= 8688 8690
all 8691
spec 34 2431 1143
spec 8692 6332 8693
spec 8687 8023 8694
subst 8677 8678 8508 8684 8695
refl 8673
law 8697
subst 8676 8672 8508 8696 8698
+ 8664 1
+ 17 7685
= 8700 8701
spec 5591 2431 5592
spec 8702 8667 8703
subst 8671 8673 8509 8699 8704
* 51 8662
* 17 8662
+ 8706 8707
* 51 8664
* 112 8664
+ 8709 8710
= 8711 1
+ 8662 8707
+ 8664 8710
= 8714 8700
= 8710 1
+ 69 8158
* 112 2690
+ 662 8718
= 8719 1
+ 6332 8158
+ 1395 8718
= 8722 7717
= 8718 1
* 6332 112
spec 7791 112 7792
* 662 127
= 8727 1269
refl 8168
law 8729
subst 8728 69 6332 7924 8730
= 1 8727
spec 8066 112 8067
subst 8732 8168 8158 8733 8730
subst 8724 8168 8725 8731 8734
subst 8724 8725 8023 8726 8735
refl 8721
law 8737
subst 8723 8158 8023 8736 8738
+ 1 8718
= 8719 8740
refl 8717
law 8742
subst 8741 69 6332 7924 8743
subst 8720 8721 8667 8739 8744
* 112 25
+ 662 606
= 8746 8747
spec 6530 5 6531
spec 8748 2431 8749
subst 8716 8717 8667 8745 8750
refl 8713
law 8752
subst 8715 8707 8667 8751 8753
+ 1 8710
= 8711 8755
= 8709 1
+ 372 7827
* 51 2690
+ 2884 8759
= 8760 1
+ 5 7827
+ 17 8759
= 8763 25
spec 56 2431 1143
refl 8762
law 8766
subst 8764 7827 2431 8765 8767
+ 1 8759
= 8760 8769
refl 8758
law 8771
subst 8770 372 5 7112 8772
subst 8761 8762 8662 8768 8773
spec 7119 2431 7125
subst 8757 8758 8662 8774 8775
refl 8708
law 8777
subst 8756 8706 8662 8776 8778
subst 8712 8713 8668 8754 8779
spec 8644 8662 8645
subst 8666 8708 8668 8780 8781
subst 8666 8668 8509 8705 8782
* 1408 2165
* 1410 8343
= 8785 7198
= 8343 1
* 1410 5
* 5826 17
= 8789 1
+ 372 148
+ 2884 146
= 8792 1
+ 5 148
+ 17 146
= 8795 25
refl 8794
law 8797
subst 8796 148 2431 7053 8798
+ 1 146
= 8792 8800
refl 8791
law 8802
subst 8801 372 5 7112 8803
subst 8793 8794 8662 8799 8804
spec 7219 5 7220
subst 8790 8791 8662 8805 8806
= 8343 7653
refl 2165
law 8809
subst 8808 222 1410 6694 8810
subst 8787 8788 8662 8807 8811
refl 8784
law 8813
subst 8786 2165 8662 8812 8814
* 1 8343
= 8496 8816
refl 8490
law 8818
subst 8817 168 1408 1475 8819
subst 8498 8784 8663 8815 8820
subst 8498 8663 8509 8783 8821
subst 8498 8509 8500 8661 8822
subst 8498 8500 2986 8506 8823
subst 8497 8490 2986 8824 8819
* 4604 1
= 8826 8369
= 1 8493
= 8493 1
* 387 222
* 8830 2986
* 393 283
* 8832 4604
* 1 4604
= 8833 8834
* 393 1
= 8836 8427
spec 66 387 1143
spec 8837 222 8838
refl 8831
law 8840
subst 8835 8830 2986 8839 8841
= 1 8833
* 8832 1
* 393 294
= 8844 8845
* 450 5
* 8847 1
* 450 59
= 8848 8849
all 8850
spec 86 387 1143
spec 8851 222 8852
spec 8846 2986 8853
subst 8843 8831 8491 8854 8841
subst 8829 8831 8310 8842 8855
refl 8491
law 8857
subst 8828 8491 8310 8856 8858
refl 8311
law 8860
subst 8827 8310 8491 8859 8861
subst 8495 2986 8490 8825 8862
* 8343 1
* 3567 8864
* 8496 8836
= 8865 8866
* 3613 59
* 450 1
* 291 8869
= 8868 8870
all 8871
* 286 17
* 8873 59
* 470 70
= 8874 8875
all 8876
all 8877
spec 668 168 1143
spec 8878 387 8879
spec 8872 2165 8880
spec 8867 8352 8881
subst 8489 8492 8311 8863 8882
refl 8373
law 8884
subst 8488 8373 8311 8883 8885
refl 8367
law 8887
subst 8487 8311 8373 8886 8888
subst 8372 8375 8358 8485 8889
+ 8364 1
= 8365 8891
refl 8363
law 8893
subst 8892 8309 8312 1143 8894
subst 8366 8367 8358 8890 8895
+ 8345 1
* 4605 8897
+ 8364 8463
= 8898 8899
* 8333 8
+ 8334 8469
= 8901 8902
all 8903
spec 74 2987 1143
spec 8904 8353 8905
spec 8900 1 8906
subst 8361 8363 8358 8896 8907
mp 8359 8360 8908
intro 8909
mp 8351 8355 8910
intro 8911
mp 8342 1143 8912
intro 8913
gen 8914
mp 8315 8331 8915
intro 8916
dne 8917
mp 8308 1143 8918
intro 8919
gen 8920
mp 8226 8299 8921
intro 8922
dne 8923
mp 8223 1143 8924
intro 8925
gen 8926
mp 278 1143 8927
intro 8928
dne 8929
intro 8930
intro 8931
intro 8932
intro 8933
gen 8934
gen 8935
gen 8936
gen 8937
mp 710 8213 8938
intro 8939
* 1343 69
= 8941 1
* 112 83
* 112 69
* 127 8944
= 8945 1
* 112 6632
* 146 148
= 1 8948
spec 8568 70 8569
refl 664
law 8951
subst 8949 664 8947 8950 8952
= 8945 1400
= 8944 1
* 17 148
= 1 8956
= 8956 1
= 8956 70
refl 6632
law 8960
subst 8959 70 7653 7777 8961
subst 8958 8156 8019 8177 8962
subst 8957 6632 8019 8963 8961
* 17 64
= 8538 1
* 1 69
= 8547 59
refl 8967
law 8969
subst 8968 69 6332 7924 8970
* 7653 5
spec 7769 5 7770
* 70 5
= 8559 7653
refl 8974
law 8976
subst 8975 70 7653 7777 8977
= 1 8559
spec 7752 5 7782
subst 8979 8974 8965 8980 8977
subst 8966 8974 8972 8978 8981
subst 8966 8972 8967 8973 8982
subst 8966 8967 8019 8971 8983
= 8944 606
refl 83
law 8986
subst 8985 59 64 7745 8987
subst 8955 8965 8019 8984 8988
subst 8955 8019 6632 8964 8989
refl 8943
law 8991
subst 8954 83 6632 8990 8992
subst 8946 8947 664 8953 8993
spec 7027 59 7030
subst 8942 8943 664 8994 8995
gen 8996
gen 8997
gen 8998
gen 8999
mp 669 8940 9000
intro 9001
spec 651 1 1143
mp 597 9003 1143
* 168 1
* 17 7650
s 9006
= 9005 9007
imp 9008 89
all 9009
imp 9010 89
s 59
* 6 9012
= 9013 655
spec 9009 9012 1143
s 64
* 193 9016
* 1 1
* 1 9018
s 9019
= 9017 9020
subst 1985 5 193 1143 1987
* 6 5
s 9023
* 3241 9024
= 9025 1
+ 9018 9019
+ 9018 9027
+ 9018 9028
+ 1 9029
+ 1 9030
+ 1 9031
+ 51 9032
+ 51 9033
* 193 193
* 193 9035
s 9036
* 6 6
* 6 9038
s 9039
= 1 9040
= 9040 1
+ 9033 51
+ 653 654
+ 653 9044
+ 653 9045
+ 5 9046
+ 5 9047
+ 5 9048
+ 51 9049
+ 9050 51
= 9051 1
+ 9032 51
+ 51 9053
+ 9049 51
+ 51 9055
= 9056 216
= 9055 1
+ 51 9031
+ 1 9059
spec 7155 9031 7157
+ 9031 51
+ 1 9062
+ 9048 51
+ 5 9064
= 9065 8
= 9064 1
+ 51 9030
+ 1 9068
spec 7155 9030 7157
+ 9030 51
+ 1 9071
+ 9047 51
+ 5 9073
= 9074 8
= 9073 1
+ 51 9029
+ 1 9077
spec 7155 9029 7157
+ 9029 51
+ 1 9080
+ 9046 51
+ 5 9082
= 9083 8
= 9082 1
+ 51 9028
+ 9018 9086
+ 653 216
+ 653 1
+ 51 9089
= 9088 9090
+ 7650 8
+ 7650 1
+ 5 9093
= 9092 9094
all 9095
spec 34 9018 1143
spec 9096 51 9097
spec 9091 9028 9098
+ 9028 51
+ 9018 9100
+ 9045 51
+ 653 9102
= 9103 9089
= 9102 1
+ 51 9027
+ 9018 9106
spec 9091 9027 9098
+ 9027 51
+ 9018 9109
+ 9044 51
+ 653 9111
= 9112 9089
= 9111 1
+ 51 9019
+ 9018 9115
spec 9091 9019 9098
+ 9019 51
+ 9018 9118
+ 654 51
+ 653 9120
= 9121 9089
+ 654 1
+ 1 654
= 9123 9124
spec 15 9019 1143
spec 9125 51 9126
refl 9119
law 9128
subst 9122 9118 9115 9127 9129
+ 9044 1
+ 653 9123
= 9131 9132
+ 7650 5
+ 9134 1
= 9135 9092
all 9136
spec 23 9018 1143
spec 9137 9019 9138
spec 9133 51 9139
subst 9114 9119 9116 9130 9140
subst 9114 9116 9106 9117 9141
refl 9110
law 9143
subst 9113 9109 9106 9142 9144
+ 9045 1
+ 653 9131
= 9146 9147
spec 9137 9027 9138
spec 9148 51 9149
subst 9105 9110 9107 9145 9150
subst 9105 9107 9086 9108 9151
refl 9101
law 9153
subst 9104 9100 9086 9152 9154
+ 9046 1
+ 653 9146
= 9156 9157
spec 9137 9028 9138
spec 9158 51 9159
subst 9085 9101 9087 9155 9160
subst 9085 9087 9077 9099 9161
refl 9081
law 9163
subst 9084 9080 9077 9162 9164
+ 9047 1
+ 5 9156
= 9166 9167
spec 22 9029 5634
spec 9168 51 9169
subst 9076 9081 9078 9165 9170
subst 9076 9078 9068 9079 9171
refl 9072
law 9173
subst 9075 9071 9068 9172 9174
+ 9048 1
+ 5 9166
= 9176 9177
spec 22 9030 5634
spec 9178 51 9179
subst 9067 9072 9069 9175 9180
subst 9067 9069 9059 9070 9181
refl 9063
law 9183
subst 9066 9062 9059 9182 9184
+ 9049 1
+ 5 9176
= 9186 9187
spec 22 9031 5634
spec 9188 51 9189
subst 9058 9063 9060 9185 9190
subst 9058 9060 9033 9061 9191
refl 9054
law 9193
subst 9057 9053 9033 9192 9194
+ 9050 1
+ 51 9186
= 9196 9197
spec 7700 9032 7701
spec 9198 51 9199
subst 9052 9054 9034 9195 9200
s 9033
= 1 9051
+ 9033 0
s 9204
+ 9050 0
s 9206
= 9207 193
add0 9033
law 9209
refl 9205
law 9211
subst 9208 9204 9033 9210 9212
addS 9033 0
law 9214
subst 9052 9205 9202 9213 9215
refl 9043
law 9217
subst 9203 9043 9202 9216 9218
= 9040 193
= 9039 1
+ 1 9018
+ 1 9222
+ 51 9223
* 216 9224
+ 5 653
+ 5 9226
+ 51 9227
* 2260 9228
= 9229 1
+ 1 9028
+ 9224 9231
+ 5 9045
+ 9228 9233
= 9234 1
+ 9223 9231
+ 51 9236
+ 9227 9233
+ 51 9238
= 9239 216
= 9238 1
+ 9222 9231
+ 1 9242
+ 9226 9233
+ 5 9244
= 9245 8
= 9244 1
+ 9018 9231
+ 1 9248
+ 653 9233
+ 5 9250
= 9251 8
+ 653 8
+ 5 9089
= 9253 9254
spec 9096 1 9097
spec 9255 9028 9256
refl 9249
law 9258
subst 9252 9248 9030 9257 9259
+ 9226 1
= 9261 9254
spec 22 9018 5634
spec 9262 9231 9263
subst 9247 9249 9031 9260 9264
refl 9243
law 9266
subst 9246 9242 9031 9265 9267
+ 9227 1
+ 5 9261
= 9269 9270
spec 22 9222 5634
spec 9271 9231 9272
subst 9241 9243 9032 9268 9273
refl 9237
law 9275
subst 9240 9236 9032 9274 9276
+ 9228 1
+ 51 9269
= 9278 9279
spec 7700 9223 7701
spec 9280 9231 9281
subst 9235 9237 9033 9277 9282
* 51 9224
* 1 9224
+ 9284 9285
* 51 9228
* 5 9228
+ 9287 9288
= 9289 1
+ 9224 9285
+ 9228 9288
= 9292 9278
= 9288 1
* 1 9223
+ 52 9295
* 5 9227
+ 1831 9297
= 9298 1
+ 1 9295
+ 5 9297
= 9301 8
= 9297 1
* 1 9222
+ 9018 9304
* 5 9226
+ 653 9306
= 9307 9089
* 5 8
+ 653 59
= 9309 9310
spec 73 1 1850
spec 9311 9018 9312
refl 9305
law 9314
subst 9308 9304 9027 9313 9315
spec 9311 9222 9312
subst 9303 9305 9028 9316 9317
refl 9300
law 9319
subst 9302 9295 9028 9318 9320
+ 1 9297
= 9298 9322
refl 9296
law 9324
subst 9323 52 1 1837 9325
subst 9299 9300 9231 9321 9326
spec 1849 9223 1851
subst 9294 9296 9231 9327 9328
refl 9291
law 9330
subst 9293 9285 9231 9329 9331
+ 1 9288
= 9289 9333
= 9287 1
* 51 9223
+ 2401 9336
* 51 9227
+ 2401 9338
= 9339 1
+ 51 9336
+ 51 9338
= 9342 216
= 9338 1
* 51 9222
+ 55 9345
* 51 9226
+ 372 9347
= 9348 1
+ 1 9345
+ 5 9347
= 9351 8
= 9347 1
* 51 9018
+ 55 9354
* 51 653
+ 372 9356
= 9357 1
+ 1 9354
+ 5 9356
= 9360 8
spec 56 9018 1143
refl 9359
law 9363
subst 9361 9354 9018 9362 9364
+ 1 9356
= 9357 9366
refl 9355
law 9368
subst 9367 55 1 2321 9369
subst 9358 9359 9222 9365 9370
spec 7123 1 7124
spec 7122 9018 9372
subst 9353 9355 9222 9371 9373
refl 9350
law 9375
subst 9352 9345 9222 9374 9376
+ 1 9347
= 9348 9378
refl 9346
law 9380
subst 9379 55 1 2321 9381
subst 9349 9350 9223 9377 9382
spec 7122 9222 9372
subst 9344 9346 9223 9383 9384
refl 9341
law 9386
subst 9343 9336 9223 9385 9387
+ 1 9338
= 9339 9389
refl 9337
law 9391
subst 9390 2401 51 2467 9392
subst 9340 9341 9224 9388 9393
spec 7845 9223 7846
subst 9335 9337 9224 9394 9395
refl 9286
law 9397
subst 9334 9284 9224 9396 9398
subst 9290 9291 9232 9332 9399
spec 5847 1 5848
spec 5846 9224 9401
subst 9230 9286 9232 9400 9402
subst 9230 9232 9033 9283 9403
* 216 9035
* 2260 9038
= 9406 5844
= 9038 1
* 216 216
* 2260 2260
= 9410 1
+ 216 9222
spec 7699 9222 8267
* 1 216
+ 7843 9414
* 51 2260
* 5 2260
+ 9416 9417
= 9418 1
+ 216 9414
+ 2260 9417
= 9421 7698
= 9417 1
+ 52 9018
+ 1831 653
+ 1 653
= 9425 9426
refl 9424
law 9428
subst 9427 52 1 1837 9429
spec 1849 1 1851
subst 9423 9424 9222 9430 9431
refl 9420
law 9433
subst 9422 9414 9222 9432 9434
+ 1 9417
= 9418 9436
= 9416 1
+ 2401 372
= 9439 1
+ 51 55
+ 51 372
= 9442 216
refl 9441
law 9444
subst 9443 55 1 2321 9445
+ 1 372
= 9439 9447
refl 7844
law 9449
subst 9448 2401 51 2467 9450
subst 9440 9441 216 9446 9451
spec 7845 1 7846
subst 9438 7844 216 9452 9453
refl 9415
law 9455
subst 9437 7843 216 9454 9456
subst 9419 9420 9412 9435 9457
spec 5846 216 9401
subst 9411 9415 9412 9458 9459
subst 9411 9412 9224 9413 9460
* 216 193
* 2260 6
= 9463 5844
refl 9462
law 9465
subst 9464 193 216 8288 9466
* 1 6
= 9038 9468
refl 9035
law 9470
subst 9469 193 216 8288 9471
subst 9408 9462 9409 9467 9472
subst 9408 9409 9224 9461 9473
refl 9405
law 9475
subst 9407 9035 9224 9474 9476
* 1 9038
= 9039 9478
refl 9036
law 9480
subst 9479 193 216 8288 9481
subst 9221 9405 9225 9477 9482
subst 9221 9225 9033 9404 9483
refl 9037
law 9485
subst 9220 9036 9033 9484 9486
subst 9042 9202 9043 9219 9487
subst 9042 9043 9034 9201 9488
subst 9041 9037 9034 9489 9486
+ 51 216
+ 51 9222
* 9491 9492
+ 51 2260
+ 51 9226
* 9494 9495
= 9496 1
+ 1 9231
+ 51 9498
+ 9492 9499
+ 5 9233
+ 51 9501
+ 9495 9502
= 9503 1
+ 9222 9499
+ 51 9505
+ 9226 9502
+ 51 9507
= 9508 216
= 9507 1
+ 9018 9499
+ 1 9511
+ 653 9502
+ 5 9513
= 9514 8
= 9513 1
+ 9018 9498
+ 51 9517
+ 653 9501
+ 51 9519
= 9520 216
= 9519 1
spec 9255 9231 9256
subst 9522 9249 9031 9260 9523
refl 9518
law 9525
subst 9521 9517 9031 9524 9526
spec 9091 9498 9098
subst 9516 9518 9059 9527 9528
refl 9512
law 9530
subst 9515 9511 9059 9529 9531
spec 9262 9499 9263
subst 9510 9512 9060 9532 9533
subst 9510 9060 9033 9061 9534
refl 9506
law 9536
subst 9509 9505 9033 9535 9537
+ 9495 1
+ 51 9261
= 9539 9540
spec 7700 9222 7701
spec 9541 9499 9542
subst 9504 9506 9034 9538 9543
* 51 9492
* 216 9492
+ 9545 9546
* 51 9495
* 2260 9495
+ 9548 9549
= 9550 1
+ 9492 9546
+ 9495 9549
= 9553 9539
= 9549 1
+ 1 9027
+ 9492 9556
+ 5 9044
+ 9495 9558
= 9559 1
+ 9222 9556
+ 51 9561
+ 9226 9558
+ 51 9563
= 9564 216
= 9563 1
+ 9018 9556
+ 1 9567
+ 653 9558
+ 5 9569
= 9570 8
spec 9255 9027 9256
refl 9568
law 9573
subst 9571 9567 9231 9572 9574
spec 9262 9556 9263
subst 9566 9568 9498 9575 9576
refl 9562
law 9578
subst 9565 9561 9498 9577 9579
spec 9541 9556 9542
subst 9560 9562 9499 9580 9581
* 1 9492
+ 9545 9583
* 5 9495
+ 9548 9585
= 9586 1
+ 9492 9583
+ 9495 9585
= 9589 9539
= 9585 1
+ 52 9304
+ 1831 9306
= 9593 1
+ 1 9304
+ 5 9306
= 9596 8
refl 9595
law 9598
subst 9597 9304 9027 9313 9599
+ 1 9306
= 9593 9601
refl 9592
law 9603
subst 9602 52 1 1837 9604
subst 9594 9595 9556 9600 9605
spec 1849 9222 1851
subst 9591 9592 9556 9606 9607
refl 9588
law 9609
subst 9590 9583 9556 9608 9610
+ 1 9585
= 9586 9612
= 9548 1
+ 2401 9345
+ 2401 9347
= 9616 1
+ 51 9345
+ 51 9347
= 9619 216
refl 9618
law 9621
subst 9620 9345 9222 9374 9622
= 9616 9378
refl 9615
law 9625
subst 9624 2401 51 2467 9626
subst 9617 9618 9492 9623 9627
spec 7845 9222 7846
subst 9614 9615 9492 9628 9629
refl 9584
law 9631
subst 9613 9545 9492 9630 9632
subst 9587 9588 9557 9611 9633
spec 5846 9492 9401
subst 9555 9584 9557 9634 9635
subst 9555 9557 9499 9582 9636
refl 9552
law 9638
subst 9554 9546 9499 9637 9639
+ 1 9549
= 9550 9641
refl 9547
law 9643
subst 9642 9545 9492 9630 9644
subst 9551 9552 9500 9640 9645
* 9494 1
+ 55 5844
= 9647 9648
spec 5847 216 5848
spec 9649 9492 9650
subst 9497 9547 9500 9646 9651
subst 9497 9500 9034 9544 9652
* 193 1
s 9654
* 9491 9655
* 9494 9024
= 9657 9647
= 9024 1
+ 9222 51
+ 9226 51
= 9661 1
+ 51 9018
+ 1 9663
spec 7155 9018 7157
+ 9018 51
+ 1 9666
+ 653 51
+ 5 9668
= 9669 8
= 9089 9426
spec 15 9018 1143
spec 9671 51 9672
refl 9667
law 9674
subst 9670 9666 9663 9673 9675
spec 9262 51 9263
subst 9662 9667 9664 9676 9677
subst 9662 9664 9492 9665 9678
s 9222
= 1 9661
+ 9222 0
s 9682
+ 9226 0
s 9684
= 9685 193
add0 9222
law 9687
refl 9683
law 9689
subst 9686 9682 9222 9688 9690
addS 9222 0
law 9692
subst 9662 9683 9680 9691 9693
refl 9660
law 9695
subst 9681 9660 9680 9694 9696
= 9024 193
= 9023 1
* 216 1
* 2260 5
= 9701 1
+ 55 9018
+ 372 653
= 9704 9426
refl 9703
law 9706
subst 9705 55 1 2321 9707
spec 5846 1 9401
subst 9702 9703 9222 9708 9709
= 9023 64
refl 9654
law 9712
subst 9711 193 216 8288 9713
subst 9699 9700 9222 9710 9714
refl 9655
law 9716
subst 9698 9654 9222 9715 9717
subst 9659 9680 9660 9697 9718
subst 9659 9660 9492 9679 9719
refl 9656
law 9721
subst 9658 9655 9492 9720 9722
* 1 9024
= 9025 9724
s 193
= 3241 1
+ 216 51
+ 2260 51
= 9729 1
+ 51 2494
+ 51 2265
= 9732 216
refl 9731
law 9734
subst 9733 2494 216 8272 9735
spec 7699 51 8267
subst 9730 9731 9491 9736 9737
s 216
= 1 9729
+ 216 0
s 9741
+ 2260 0
s 9743
= 9744 193
add0 216
law 9746
refl 9742
law 9748
subst 9745 9741 216 9747 9749
addS 216 0
law 9751
subst 9730 9742 9739 9750 9752
refl 9728
law 9754
subst 9740 9728 9739 9753 9755
= 3241 193
refl 9726
law 9758
subst 9757 193 216 8288 9759
subst 9727 9739 9728 9756 9760
subst 9727 9728 9491 9738 9761
* 9726 9655
refl 9763
law 9764
subst 9725 9726 9491 9762 9765
subst 9026 9656 9493 9723 9766
subst 9026 9493 9034 9653 9767
subst 9026 9034 9037 9490 9768
subst 9021 193 5 9022 9769
mp 9014 9015 9770
intro 9771
mp 9011 1143 9772
intro 9773
gen 9774
mp 196 9004 9775
intro 9776
dne 9777
intro 9778
gen 9779
mp 661 9002 9780
intro 9781
spec 198 1 1143
imp 597 1751
spec 189 0 1143
spec 9784 1 9785
mp 597 9786 1143
subst 2035 1 0 1143 1172
mp 1750 9787 9788
intro 9789
mp 192 9783 9790
intro 9791
gen 9792
mp 652 9782 9793
intro 9794
= 8 222
imp 9796 89
all 9797
imp 9798 89
imp 9799 636
imp 597 9800
all 9801
imp 9802 640
imp 9803 89
imp 9804 89
imp 597 9805
imp 9806 89
imp 9807 89
all 9808
imp 9809 89
imp 648 9810
all 9811
= 8 0
imp 9813 89
all 9814
imp 9815 89
imp 9816 636
imp 597 9817
all 9818
imp 9819 200
imp 9820 89
imp 9821 89
imp 597 9822
imp 9823 89
imp 9824 89
all 9825
imp 9826 89
ind 648
= 59 168
imp 9829 89
all 9830
imp 9831 89
imp 9816 9832
imp 597 9833
all 9834
imp 102 89
imp 9835 9836
imp 9837 89
imp 9838 89
imp 220 9839
imp 9840 89
spec 9825 193 1143
mp 220 1143 8228
= 216 0
imp 9844 89
all 9845
imp 9846 89
spec 181 0 1143
imp 108 597
imp 593 9849
all 9850
spec 125 51 1143
spec 9851 1 9852
spec 9850 0 9853
mp 597 9854 1143
mp 9816 9855 1143
mp 9847 9848 9856
intro 9857
dne 9858
intro 9859
intro 9860
gen 9861
mp 9835 1143 9862
mp 102 9863 4980
intro 9864
mp 9838 9843 9865
intro 9866
mp 9841 9842 9867
intro 9868
mp 9827 9828 9869
= 8 283
imp 9871 89
all 9872
imp 9873 89
imp 9874 636
imp 597 9875
all 9876
imp 853 89
imp 9877 9878
imp 9879 89
imp 9880 89
imp 597 9881
imp 9882 89
imp 9883 89
all 9884
imp 9885 89
* 5 168
= 216 9887
imp 9888 89
all 9889
imp 9890 89
* 17 222
= 59 9892
imp 9893 89
all 9894
imp 9895 89
imp 9799 9896
imp 597 9897
all 9898
= 113 9887
imp 9900 89
all 9901
imp 9902 89
imp 9903 89
imp 9899 9904
imp 9905 89
imp 9906 89
imp 9891 9907
imp 9908 89
spec 9884 9468 1143
= 216 168
imp 9911 89
all 9912
imp 9913 89
spec 604 1 1143
spec 603 6 9915
mp 597 9916 1143
spec 220 5 1143
mp 9914 9917 9918
mp 9891 1143 9919
= 1 168
imp 9921 89
= 70 112
imp 9923 89
all 9924
imp 9925 89
= 70 148
imp 9927 89
all 9928
imp 9929 89
imp 9926 9930
spec 617 1 1143
spec 616 5 9932
spec 9931 168 9933
imp 677 725
imp 597 9935
spec 9936 1 1143
mp 597 9937 1143
spec 619 17 7532
spec 209 168 7530
mp 9799 9940 1143
mp 9922 9941 1143
mp 226 9939 9942
mp 632 9938 9943
mp 636 9934 9944
mp 9896 1143 9945
intro 9946
= 64 9887
spec 9894 5 1143
= 7653 9892
subst 2035 1 168 1143 1172
* 1 222
= 227 9952
spec 66 168 1143
spec 9953 5 9954
subst 9950 168 1 9951 9955
mp 9948 9949 9956
intro 9957
mp 9896 1143 9958
intro 9959
mp 9922 9947 9960
intro 9961
dne 9962
intro 9963
intro 9964
gen 9965
mp 9899 1143 9966
= 8 9887
imp 9968 89
all 9969
imp 9970 89
spec 4127 1 4128
spec 5158 9468 9972
mp 121 9973 1143
spec 627 1 1143
spec 626 6 9975
mp 9914 9976 9918
mp 9971 9974 9977
mp 9903 9967 9978
intro 9979
mp 9906 9920 9980
intro 9981
mp 9909 9910 9982
intro 9983
intro 9984
mp 121 1143 1143
intro 9986
intro 9987
mp 641 1143 9988
intro 9989
dne 9990
mp 121 9985 9991
intro 9992
mp 639 1143 1143
intro 9994
intro 9995
mp 641 1143 9996
intro 9997
dne 9998
mp 639 9993 9999
intro 10000
mp 642 1143 1143
intro 10002
intro 10003
mp 644 1143 10004
intro 10005
dne 10006
mp 642 10001 10007
intro 10008
mp 644 1143 4307
intro 10010
dne 10011
mp 597 10009 10012
intro 10013
mp 645 10014 1143
mp 9886 1143 10015
intro 10016
gen 10017
mp 647 1143 10018
intro 10019
dne 10020
intro 10021
gen 10022
mp 9812 9870 10023
gen 10024
mp 650 9795 10025
intro 10026
+ 2025 1
= 10028 69
imp 10029 89
all 10030
imp 10031 89
= 25 2025
imp 10033 89
all 10034
imp 10035 89
= 113 1417
imp 10037 89
all 10038
imp 10039 89
+ 1417 1
= 10041 5
imp 10042 89
all 10043
imp 10044 89
imp 10045 121
imp 10040 10046
spec 5159 1831 5160
spec 10047 59 10048
= 5 1831
imp 3219 121
spec 110 5 1143
spec 10051 1831 10052
= 1 2025
refl 1831
law 10055
subst 10054 1831 5 5709 10056
mp 10050 10053 10057
mp 10036 10049 10058
= 10041 148
imp 10060 89
all 10061
imp 10062 89
imp 597 10063
imp 1925 10064
= 147 6527
imp 10066 89
all 10067
imp 10068 89
imp 108 10069
imp 1698 10070
all 10071
= 1557 112
imp 10073 89
all 10074
imp 10075 89
* 285 17
+ 10077 1
= 10078 148
imp 10079 89
all 10080
imp 10081 89
imp 108 10082
imp 10076 10083
all 10084
all 10085
spec 157 5 1143
spec 10086 5 10087
spec 10072 51 10088
spec 10065 1 10089
mp 1911 10090 4340
mp 597 10091 1143
mp 10032 10059 10092
intro 10093
gen 10094
gen 10095
mp 628 10027 10096
intro 10097
+ 1451 1
= 10099 2265
imp 10100 89
all 10101
imp 10102 89
= 6398 18
imp 10104 89
all 10105
imp 10106 89
imp 10107 5156
all 10108
spec 166 5 1143
spec 10109 1 10110
spec 164 51 10111
= 169 2265
imp 10113 89
all 10114
imp 10115 89
= 10099 168
imp 10117 89
all 10118
imp 10119 89
+ 1456 1
= 10121 222
imp 10122 89
all 10123
imp 10124 89
= 10121 5
imp 10126 89
all 10127
imp 10128 89
imp 2526 10129
imp 10125 10130
+ 5856 1
= 10132 17
imp 10133 89
all 10134
imp 10135 89
= 10132 5
imp 10137 89
all 10138
imp 10139 89
imp 108 10140
imp 10136 10141
all 10142
spec 125 2265 1143
spec 10143 6 10144
spec 10131 2494 10145
= 2265 6
imp 2270 10129
spec 110 2265 1143
spec 10148 6 10149
refl 6
law 10151
subst 9921 6 2260 2285 10152
subst 2270 2260 6 10153 2268
mp 10147 10150 10154
mp 10120 10146 10155
= 7 2265
imp 10157 89
all 10158
imp 10159 89
= 417 168
imp 10161 89
all 10162
imp 10163 89
imp 186 2526
imp 10164 10165
spec 2539 193 2540
spec 10166 2494 10167
mp 173 10168 1143
= 193 2494
imp 8270 186
spec 110 193 1143
spec 10171 2494 10172
subst 8273 2494 216 8272 8286
subst 8270 216 2494 10174 8288
mp 10170 10173 10175
mp 10160 10169 10176
mp 10116 10156 10177
mp 10103 10112 10178
intro 10179
gen 10180
gen 10181
mp 621 10098 10182
intro 10183
= 1400 662
imp 10185 89
all 10186
imp 10187 89
* 112 64
= 10189 69
spec 10186 64 1143
* 127 6332
= 10192 1
* 606 5
* 6527 17
= 10195 7653
refl 10194
law 10197
subst 10196 606 17 1143 10198
= 1 10195
spec 7028 1 7029
spec 6562 5 10201
subst 10200 10194 10189 10202 10198
subst 10193 10194 69 10199 10203
mp 10190 10191 10204
intro 10205
mp 10188 1143 10206
intro 10207
gen 10208
mp 609 1143 10209
intro 10210
dne 10211
intro 10212
gen 10213
gen 10214
gen 10215
mp 618 10184 10216
intro 10217
+ 2401 1
= 10219 69
imp 10220 89
all 10221
imp 10222 89
= 216 2401
imp 10224 89
all 10225
imp 10226 89
= 10219 5
imp 10228 89
all 10229
imp 10230 89
imp 10231 597
imp 10227 10232
spec 9851 2401 9852
spec 10233 59 10234
= 51 2401
imp 1941 597
spec 110 51 1143
spec 10237 2401 10238
= 1 2401
refl 2401
law 10241
subst 10240 2401 51 2467 10242
mp 10236 10239 10243
mp 10227 10235 10244
= 10219 148
imp 10246 89
all 10247
imp 10248 89
imp 597 10249
imp 787 10250
= 5214 6527
imp 10252 89
all 10253
imp 10254 89
imp 108 10255
imp 673 10256
all 10257
spec 5229 5 5230
spec 10258 51 10259
spec 10251 1 10260
mp 593 10261 1143
mp 597 10262 1143
mp 10223 10245 10263
intro 10264
intro 10265
gen 10266
gen 10267
mp 605 10218 10268
intro 10269
= 284 1193
imp 10271 89
all 10272
imp 10273 89
+ 1198 127
= 17 10275
imp 10276 89
all 10277
imp 10278 89
imp 10279 89
imp 10274 10280
imp 10281 89
imp 10282 89
imp 1190 10283
imp 10284 89
imp 10285 89
imp 386 10286
imp 10287 89
imp 10288 89
all 10289
imp 10290 89
imp 10291 89
all 10292
imp 10293 89
imp 1218 104
imp 10294 10295
all 10296
all 10297
imp 587 10298
all 10299
imp 512 413
all 10301
all 10302
= 284 373
imp 10304 89
all 10305
imp 10306 89
+ 378 127
= 17 10308
imp 10309 89
all 10310
imp 10311 89
imp 10312 89
imp 10307 10313
imp 10314 89
imp 10315 89
imp 10303 10316
imp 10317 89
imp 10318 89
imp 386 10319
imp 10320 89
imp 10321 89
all 10322
imp 10323 89
imp 10324 89
all 10325
imp 10326 89
imp 10303 544
imp 10328 89
imp 10329 89
imp 386 10330
imp 10331 89
imp 10332 89
all 10333
imp 10334 89
imp 10335 89
all 10336
imp 10337 89
imp 10338 104
imp 10327 10339
all 10340
all 10341
ind 587
imp 512 466
all 10344
all 10345
imp 10346 544
imp 10347 89
imp 10348 89
imp 386 10349
imp 10350 89
imp 10351 89
all 10352
imp 10353 89
imp 10354 89
all 10355
imp 10356 89
imp 10357 556
spec 558 17 1143
spec 10358 1 10359
mp 10338 10360 1143
subst 2035 1 51 10361 1172
spec 10358 5 10359
mp 10327 10363 1143
subst 3219 51 1 10362 10364
intro 10365
intro 10366
gen 10367
gen 10368
mp 10342 10343 10369
= 17 1269
imp 10371 89
imp 1268 10372
imp 10373 89
imp 10374 89
all 10375
= 417 2605
imp 10377 89
all 10378
imp 10379 89
+ 2610 112
= 17 10381
imp 10382 89
all 10383
imp 10384 89
imp 10385 89
imp 10380 10386
imp 10387 89
imp 10388 89
imp 2599 10389
imp 10390 89
imp 10391 89
imp 386 10392
imp 10393 89
imp 10394 89
all 10395
imp 10396 89
imp 10397 89
all 10398
imp 10399 89
imp 4159 1308
all 10401
all 10402
= 417 4142
imp 10404 89
all 10405
imp 10406 89
+ 4147 112
= 17 10408
imp 10409 89
all 10410
imp 10411 89
imp 10412 89
imp 10407 10413
imp 10414 89
imp 10415 89
imp 10403 10416
imp 10417 89
imp 10418 89
imp 386 10419
imp 10420 89
imp 10421 89
all 10422
imp 10423 89
imp 10424 89
all 10425
imp 10426 89
imp 10427 1325
imp 10428 89
imp 10429 89
all 10430
imp 10431 89
imp 10400 10432
imp 392 1308
all 10434
all 10435
imp 10436 434
imp 10437 89
imp 10438 89
imp 386 10439
imp 10440 89
imp 10441 89
all 10442
imp 10443 89
imp 10444 89
all 10445
imp 10446 89
imp 449 2768
all 10448
all 10449
imp 10450 485
imp 10451 89
imp 10452 89
imp 386 10453
imp 10454 89
imp 10455 89
all 10456
imp 10457 89
imp 10458 89
all 10459
imp 10460 89
= 5 5853
imp 10462 89
imp 10461 10463
imp 10464 89
imp 10465 89
all 10466
imp 10467 89
imp 10447 10468
all 10469
spec 507 112 1143
spec 10470 17 10471
spec 10433 5 10472
mp 10294 10473 1143
= 17 1323
imp 10475 89
imp 10427 10476
imp 10477 89
imp 10478 89
all 10479
= 284 2605
imp 10481 89
all 10482
imp 10483 89
+ 2610 127
= 17 10485
imp 10486 89
all 10487
imp 10488 89
imp 10489 89
imp 10484 10490
imp 10491 89
imp 10492 89
imp 2599 10493
imp 10494 89
imp 10495 89
imp 386 10496
imp 10497 89
imp 10498 89
all 10499
imp 10500 89
imp 10501 89
all 10502
imp 10503 89
imp 2671 89
imp 2719 10505
imp 10506 89
imp 10507 89
imp 386 10508
imp 10509 89
imp 10510 89
all 10511
imp 10512 89
imp 10513 89
all 10514
imp 10515 89
imp 3018 2768
all 10517
all 10518
* 2592 5
s 10520
= 417 10521
imp 10522 89
all 10523
imp 10524 89
* 1 10521
+ 10526 112
= 17 10527
imp 10528 89
all 10529
imp 10530 89
imp 10531 89
imp 10525 10532
imp 10533 89
imp 10534 89
imp 10519 10535
imp 10536 89
imp 10537 89
imp 386 10538
imp 10539 89
imp 10540 89
all 10541
imp 10542 89
imp 10543 89
all 10544
imp 10545 89
imp 10546 10463
imp 10547 89
imp 10548 89
all 10549
imp 10550 89
imp 10516 10551
imp 392 2768
all 10553
all 10554
imp 10555 434
imp 10556 89
imp 10557 89
imp 386 10558
imp 10559 89
imp 10560 89
all 10561
imp 10562 89
imp 10563 89
all 10564
imp 10565 89
* 5 3056
s 10567
+ 10568 1
= 10569 399
imp 10570 89
all 10571
imp 10572 89
+ 404 10567
= 127 10574
imp 10575 89
all 10576
imp 10577 89
imp 10578 89
imp 10573 10579
imp 10580 89
imp 264 10581
imp 449 10582
all 10583
all 10584
imp 10585 485
imp 10586 89
imp 10587 89
imp 386 10588
imp 10589 89
imp 10590 89
all 10591
imp 10592 89
imp 10593 89
all 10594
imp 10595 89
= 5 8427
imp 10597 89
imp 10596 10598
imp 10599 89
imp 10600 89
all 10601
imp 10602 89
imp 10566 10603
all 10604
spec 507 127 1143
spec 10605 112 10606
spec 10552 5 10607
mp 10504 10608 1143
= 112 17
= 5536 1
mp 10475 1143 1143
intro 10612
intro 10613
mp 10477 1143 10614
intro 10615
dne 10616
subst 2216 17 1323 10617 2218
= 5536 5853
= 284 4142
imp 10620 89
all 10621
imp 10622 89
+ 4147 127
= 17 10624
imp 10625 89
all 10626
imp 10627 89
imp 10628 89
imp 10623 10629
imp 10630 89
imp 10631 89
imp 10403 10632
imp 10633 89
imp 10634 89
imp 386 10635
imp 10636 89
imp 10637 89
all 10638
imp 10639 89
imp 10640 89
all 10641
imp 10642 89
= 2039 10521
imp 10644 89
all 10645
imp 10646 89
+ 10526 285
= 17 10648
imp 10649 89
all 10650
imp 10651 89
imp 10652 89
imp 10647 10653
imp 10654 89
imp 10655 89
imp 10519 10656
imp 10657 89
imp 10658 89
imp 386 10659
imp 10660 89
imp 10661 89
all 10662
imp 10663 89
imp 10664 89
all 10665
imp 10666 89
imp 10546 3219
imp 10667 10668
= 169 2752
imp 10670 89
all 10671
imp 10672 89
imp 10673 10582
all 10674
all 10675
* 2672 5
s 10677
= 284 10678
imp 10679 89
all 10680
imp 10681 89
* 1 10678
+ 10683 127
= 17 10684
imp 10685 89
all 10686
imp 10687 89
imp 10688 89
imp 10682 10689
imp 10690 89
imp 10691 89
imp 10676 10692
imp 10693 89
imp 10694 89
imp 386 10695
imp 10696 89
imp 10697 89
all 10698
imp 10699 89
imp 10700 89
all 10701
imp 10702 89
= 417 10678
imp 10704 89
all 10705
imp 10706 89
+ 10683 112
= 17 10708
imp 10709 89
all 10710
imp 10711 89
imp 10712 89
imp 10707 10713
imp 10714 89
imp 10715 89
imp 10676 10716
imp 10717 89
imp 10718 89
imp 386 10719
imp 10720 89
imp 10721 89
all 10722
imp 10723 89
imp 10724 89
all 10725
imp 10726 89
imp 10727 104
imp 10703 10728
all 10729
spec 10730 5 1143
spec 10669 1 10731
= 112 1020
imp 10733 89
imp 10643 10734
mp 10643 1143 1143
intro 10736
intro 10737
mp 10735 1143 10738
intro 10739
dne 10740
mp 10643 10732 10741
mp 10427 1143 1143
intro 10743
intro 10744
mp 10477 1143 10745
intro 10746
dne 10747
mp 10427 10742 10748
refl 1020
law 10750
subst 10619 5 1 10749 10751
subst 10611 1323 17 10618 10752
mp 10733 1143 1143
intro 10754
intro 10755
mp 10735 1143 10756
intro 10757
dne 10758
subst 1659 1020 17 10753 10759
mp 10610 1143 10760
intro 10761
gen 10762
mp 10480 10609 10763
intro 10764
dne 10765
mp 37 1143 10766
intro 10767
gen 10768
mp 10376 10474 10769
intro 10770
dne 10771
intro 10772
intro 10773
gen 10774
gen 10775
intro 10776
gen 10777
mp 10300 10370 10778
gen 10779
mp 589 10270 10780
intro 10781
= 5 51
= 17 51
= 284 2885
imp 10785 89
all 10786
imp 10787 89
+ 2890 127
= 112 10789
imp 10790 89
all 10791
imp 10792 89
imp 10793 89
imp 10788 10794
imp 10795 89
= 112 1
imp 2898 10797
imp 10796 10798
= 169 2847
imp 10800 89
all 10801
imp 10802 89
+ 2852 17
= 127 10804
imp 10805 89
all 10806
imp 10807 89
imp 10808 89
imp 10803 10809
imp 10810 89
= 7 2847
imp 10812 89
all 10813
imp 10814 89
+ 2852 5
= 127 10816
imp 10817 89
all 10818
imp 10819 89
imp 10820 89
imp 10815 10821
imp 10822 89
imp 10823 104
imp 10811 10824
all 10825
= 387 343
imp 10827 89
all 10828
imp 10829 89
imp 10830 89
imp 341 10831
imp 10832 89
= 387 355
imp 10834 89
all 10835
imp 10836 89
imp 10837 89
imp 354 10838
imp 10839 89
imp 10840 104
imp 10833 10841
all 10842
all 10843
all 10844
spec 368 5 1143
spec 10845 1 10846
spec 366 0 10847
spec 10826 17 10848
spec 10799 51 10849
mp 543 10850 1143
mp 386 10851 1143
intro 10852
mp 543 1143 1143
intro 10854
intro 10855
mp 545 1143 10856
intro 10857
dne 10858
mp 543 10853 10859
intro 10860
mp 531 1143 1143
intro 10862
intro 10863
mp 545 1143 10864
intro 10865
dne 10866
mp 531 10861 10867
intro 10868
mp 546 1143 1143
intro 10870
intro 10871
mp 548 1143 10872
intro 10873
dne 10874
mp 546 10869 10875
intro 10876
mp 548 1143 3542
intro 10878
dne 10879
mp 386 10877 10880
intro 10881
mp 549 10882 1143
mp 10784 1143 10883
intro 10884
gen 10885
mp 551 1143 10886
intro 10887
dne 10888
mp 10783 1143 10889
intro 10890
gen 10891
mp 554 1143 10892
intro 10893
dne 10894
intro 10895
gen 10896
gen 10897
mp 559 10782 10898
intro 10899
imp 10376 89
= 112 1323
imp 10902 89
imp 10427 10903
imp 10904 89
imp 10905 89
all 10906
imp 10907 89
s 8873
= 7 10909
imp 10910 89
all 10911
imp 10912 89
* 1 10909
+ 10914 5
= 112 10915
imp 10916 89
all 10917
imp 10918 89
imp 10919 89
imp 10913 10920
imp 10921 89
imp 10922 89
all 10923
imp 2816 89
all 10925
imp 10926 89
all 10927
spec 274 5 1143
spec 10928 1 10929
spec 272 112 10930
= 127 5853
imp 10932 89
imp 10546 10933
imp 10934 89
imp 10935 89
all 10936
imp 10937 89
spec 10936 1 1143
= 127 379
imp 10940 89
all 10941
imp 10942 89
imp 10943 89
imp 377 10944
imp 10945 89
= 387 257
imp 10947 89
all 10948
imp 10949 89
imp 10950 89
imp 246 10951
imp 10952 89
= 387 1230
imp 10954 89
all 10955
imp 10956 89
imp 10957 89
imp 1229 10958
imp 10959 89
imp 10953 10960
imp 1222 10961
all 10962
all 10963
= 169 1243
imp 10965 89
all 10966
imp 10967 89
+ 1248 17
= 127 10969
imp 10970 89
all 10971
imp 10972 89
imp 10973 89
imp 10968 10974
imp 10975 89
imp 10976 89
imp 10964 10977
imp 10978 89
imp 10979 89
imp 10946 10980
imp 10981 89
imp 10982 89
all 10983
imp 10984 89
spec 10425 17 1143
= 371 2885
imp 10987 89
all 10988
imp 10989 89
+ 2890 51
= 112 10991
imp 10992 89
all 10993
imp 10994 89
imp 10995 89
imp 10990 10996
imp 10997 89
* 397 127
s 10999
= 453 11000
imp 11001 89
all 11002
imp 11003 89
* 1 11000
+ 11005 451
= 285 11006
imp 11007 89
all 11008
imp 11009 89
imp 11010 89
imp 11004 11011
imp 11012 89
imp 963 11013
imp 449 11014
all 11015
all 11016
imp 11017 10923
imp 11018 89
imp 11019 89
imp 10998 11020
imp 11021 89
spec 10983 5 1143
mp 10998 1143 1143
= 417 2592
imp 11025 89
all 11026
imp 11027 89
* 2929 285
s 11029
= 1225 11030
imp 11031 89
all 11032
imp 11033 89
* 1 11030
+ 11035 1223
= 387 11036
imp 11037 89
all 11038
imp 11039 89
imp 11040 89
imp 11034 11041
imp 11042 89
imp 3652 11043
imp 11028 11044
* 397 387
s 11046
= 1295 11047
imp 11048 89
all 11049
imp 11050 89
* 1 11047
+ 11052 1293
= 393 11053
imp 11054 89
all 11055
imp 11056 89
imp 11057 89
imp 11051 11058
imp 11059 89
imp 820 11060
imp 2676 11061
all 11062
spec 11063 5 1143
spec 11045 1 11064
= 1723 1183
imp 11066 89
all 11067
imp 11068 89
imp 3893 2526
imp 4186 11070
spec 2539 387 2540
spec 11071 388 11072
mp 449 11073 1143
spec 102 387 1143
mp 11069 11074 11075
mp 1187 11065 11076
mp 963 11077 1143
intro 11078
intro 11079
gen 11080
gen 11081
mp 11017 1143 11082
mp 10922 11083 1143
intro 11084
mp 11019 11024 11085
intro 11086
mp 11022 11023 11087
intro 11088
mp 10985 10986 11089
intro 11090
mp 10427 1143 11091
* 1191 17
s 11093
= 515 11094
imp 11095 89
all 11096
imp 11097 89
* 1 11094
+ 11099 513
= 112 11100
imp 11101 89
all 11102
imp 11103 89
imp 11104 89
imp 11098 11105
imp 11106 89
= 284 11094
imp 11108 89
all 11109
imp 11110 89
+ 11099 127
= 112 11112
imp 11113 89
all 11114
imp 11115 89
imp 11116 89
imp 11111 11117
imp 11118 89
* 2603 112
s 11120
= 2039 11121
imp 11122 89
all 11123
imp 11124 89
* 1 11121
+ 11126 285
= 127 11127
imp 11128 89
all 11129
imp 11130 89
imp 11131 89
imp 11125 11132
imp 11133 89
= 7 11121
imp 11135 89
all 11136
imp 11137 89
+ 11126 5
= 127 11139
imp 11140 89
all 11141
imp 11142 89
imp 11143 89
imp 11138 11144
imp 11145 89
imp 11146 1659
imp 11134 11147
* 2656 127
s 11149
= 169 11150
imp 11151 89
all 11152
imp 11153 89
* 1 11150
+ 11155 17
= 285 11156
imp 11157 89
all 11158
imp 11159 89
imp 11160 89
imp 11154 11161
imp 11162 89
= 7 11150
imp 11164 89
all 11165
imp 11166 89
+ 11155 5
= 285 11168
imp 11169 89
all 11170
imp 11171 89
imp 11172 89
imp 11167 11173
imp 11174 89
imp 11175 104
imp 11163 11176
all 11177
imp 3652 104
imp 3640 11179
all 11180
all 11181
= 393 343
imp 11183 89
all 11184
imp 11185 89
imp 11186 89
imp 341 11187
imp 11188 89
= 393 355
imp 11190 89
all 11191
imp 11192 89
imp 11193 89
imp 354 11194
imp 11195 89
imp 11196 104
imp 11189 11197
all 11198
all 11199
all 11200
spec 368 17 1143
spec 11201 5 11202
spec 11182 283 11203
spec 11178 112 11204
spec 11148 1323 11205
mp 11119 11206 1143
= 2039 286
imp 11208 89
all 11209
imp 11210 89
= 4140 388
imp 11212 89
all 11213
imp 11214 89
* 388 112
s 11216
= 7 11217
imp 11218 89
all 11219
imp 11220 89
* 1 11217
+ 11222 5
= 127 11223
imp 11224 89
all 11225
imp 11226 89
imp 11227 89
imp 11221 11228
imp 11229 89
= 396 11121
imp 11231 89
all 11232
imp 11233 89
+ 11126 394
= 127 11235
imp 11236 89
all 11237
imp 11238 89
imp 11239 89
imp 11234 11240
imp 11241 89
imp 11230 11242
imp 11215 11243
imp 1187 11014
all 11245
spec 11246 127 1143
spec 11244 1 11247
spec 92 283 1143
mp 11211 11248 11249
mp 10922 11250 1143
mp 11107 11207 11251
mp 10902 11092 11252
intro 11253
mp 10905 10939 11254
intro 11255
mp 10938 1143 11256
intro 11257
gen 11258
mp 10924 10931 11259
intro 11260
dne 11261
intro 11262
mp 433 1143 1143
intro 11264
intro 11265
mp 435 1143 11266
intro 11267
dne 11268
mp 433 11263 11269
intro 11270
mp 416 1143 1143
intro 11272
intro 11273
mp 435 1143 11274
intro 11275
dne 11276
mp 416 11271 11277
intro 11278
mp 436 1143 1143
intro 11280
intro 11281
mp 438 1143 11282
intro 11283
dne 11284
mp 436 11279 11285
intro 11286
mp 438 1143 3542
intro 11288
dne 11289
mp 386 11287 11290
intro 11291
mp 439 11292 1143
mp 10908 1143 11293
intro 11294
gen 11295
mp 441 1143 11296
intro 11297
dne 11298
mp 10901 1143 11299
intro 11300
gen 11301
mp 444 1143 11302
intro 11303
dne 11304
intro 11305
gen 11306
gen 11307
gen 11308
mp 508 10900 11309
intro 11310
+ 764 5
= 11312 285
imp 11313 89
all 11314
imp 11315 89
imp 11316 89
imp 354 11317
imp 11318 89
+ 764 17
= 11320 285
imp 11321 89
all 11322
imp 11323 89
imp 11324 89
imp 341 11325
imp 11326 89
+ 5255 112
= 11328 387
imp 11329 89
all 11330
imp 11331 89
imp 11332 89
imp 5074 11333
imp 11334 89
= 7 4419
imp 11336 89
all 11337
imp 11338 89
+ 5255 5
= 11340 387
imp 11341 89
all 11342
imp 11343 89
imp 11344 89
imp 11339 11345
imp 11346 89
imp 11347 3219
imp 11335 11348
+ 5267 17
= 11350 393
imp 11351 89
all 11352
imp 11353 89
imp 11354 89
imp 4458 11355
imp 11356 89
= 7 4454
imp 11358 89
all 11359
imp 11360 89
+ 5267 5
= 11362 393
imp 11363 89
all 11364
imp 11365 89
imp 11366 89
imp 11361 11367
imp 11368 89
imp 11369 104
imp 11357 11370
all 11371
= 310 450
imp 11373 89
all 11374
imp 11375 89
imp 11376 89
imp 309 11377
imp 11378 89
= 228 450
imp 11380 89
all 11381
imp 11382 89
imp 11383 89
imp 226 11384
imp 11385 89
imp 11386 104
imp 11379 11387
all 11388
all 11389
spec 329 127 1143
spec 11390 241 11391
spec 11372 5 11392
spec 11349 1 11393
+ 4424 5
= 387 11395
imp 11396 89
all 11397
imp 11398 89
imp 11399 89
imp 11339 11400
imp 11401 89
imp 11402 11347
+ 5289 5
= 11404 393
imp 11405 89
all 11406
imp 11407 89
imp 11408 89
imp 811 11409
imp 11410 89
imp 820 11411
all 11412
= 450 257
imp 11414 89
all 11415
imp 11416 89
imp 11417 89
imp 246 11418
imp 11419 89
= 248 450
imp 11421 89
all 11422
imp 11423 89
imp 11424 89
imp 246 11425
imp 11426 89
imp 11420 11427
all 11428
all 11429
spec 334 127 1143
spec 11430 112 11431
spec 11413 17 11432
spec 11403 5 11433
mp 350 11434 1143
mp 11327 11394 11435
spec 11403 1 11433
mp 362 11437 1143
mp 11319 11436 11438
intro 11439
intro 11440
gen 11441
gen 11442
gen 11443
gen 11444
gen 11445
mp 369 11311 11446
intro 11447
mp 246 1143 1143
intro 11449
intro 11450
mp 263 1143 11451
intro 11452
dne 11453
mp 246 1143 11454
spec 11322 1 1143
+ 5093 17
= 11457 1
= 11457 42
= 764 342
spec 66 242 1143
spec 11460 1 11461
refl 248
law 11463
subst 11459 247 256 11462 11464
subst 11458 257 127 5013 11465
mp 249 11456 11466
intro 11467
mp 11324 1143 11468
intro 11469
gen 11470
mp 260 5003 11471
intro 11472
dne 11473
mp 252 11455 11474
intro 11475
intro 11476
gen 11477
gen 11478
gen 11479
gen 11480
mp 335 11448 11481
intro 11482
imp 296 89
all 11484
+ 291 17
= 292 11486
= 1398 1452
= 127 112
imp 11488 11489
= 5857 13
= 285 5
imp 11491 11492
all 11493
spec 46 112 1143
spec 11494 17 11495
spec 11490 291 11496
+ 8873 127
= 11498 1
= 387 1
+ 8416 112
+ 8873 112
= 11501 11502
imp 632 3219
imp 121 11504
spec 214 5 1143
spec 11505 1 11506
= 417 286
imp 11508 89
all 11509
imp 11510 89
= 284 388
imp 11512 89
all 11513
imp 11514 89
+ 470 112
= 11516 387
+ 8416 127
= 11518 387
imp 11519 204
imp 11517 11520
imp 11515 11521
= 2039 1183
imp 11523 89
all 11524
imp 11525 89
+ 1242 127
= 11527 393
* 388 1
+ 11529 285
= 11530 393
imp 11531 204
imp 11528 11532
imp 11526 11533
all 11534
= 4140 2592
imp 11536 89
all 11537
imp 11538 89
+ 4141 285
= 11540 450
* 1183 1
+ 11542 17
= 11543 450
imp 11544 204
imp 11541 11545
imp 11539 11546
all 11547
all 11548
= 284 2672
imp 11550 89
all 11551
imp 11552 89
+ 10520 112
= 11554 939
* 2592 1
+ 11556 17
= 11557 939
imp 11558 204
imp 11555 11559
imp 11553 11560
all 11561
all 11562
all 11563
= 292 1292
= 295 1292
imp 11566 204
imp 11565 11567
imp 290 11568
all 11569
all 11570
all 11571
all 11572
spec 304 285 1143
spec 11573 127 11574
spec 11564 17 11575
spec 11549 112 11576
spec 11535 1 11577
spec 11522 5 11578
mp 11511 11579 1143
mp 296 11580 1143
mp 293 11581 1143
mp 108 11507 11582
= 2039 388
imp 11584 89
all 11585
imp 11586 89
= 11498 387
= 11501 387
imp 11589 632
imp 11588 11590
imp 11587 11591
= 4140 1183
imp 11593 89
all 11594
imp 11595 89
+ 1242 285
= 11597 393
+ 11529 127
= 11599 393
imp 11600 204
imp 11598 11601
imp 11596 11602
all 11603
= 3289 2592
imp 11605 89
all 11606
imp 11607 89
+ 4141 387
= 11609 450
imp 11610 11545
imp 11608 11611
all 11612
all 11613
spec 11564 112 11575
spec 11614 17 11615
spec 11604 5 11616
spec 11592 1 11617
mp 290 11618 1143
mp 293 11619 1143
mp 296 11620 1143
mp 204 11583 11621
subst 1985 5 1 11622 1987
subst 2035 1 5 11623 1172
refl 11486
law 11625
subst 11503 5 1 11624 11626
= 1 11516
refl 295
law 11629
subst 11628 295 285 1143 11630
subst 11500 295 11486 11627 11631
subst 11499 285 11486 11632 1143
mp 11487 11497 11633
mp 10610 1143 11634
intro 11635
gen 11636
mp 11485 1143 11637
intro 11638
dne 11639
mp 37 1143 11640
intro 11641
gen 11642
mp 313 1143 11643
intro 11644
dne 11645
intro 11646
mp 321 1143 1143
intro 11648
intro 11649
mp 323 1143 11650
intro 11651
dne 11652
mp 321 11647 11653
intro 11654
mp 226 1143 1143
intro 11656
intro 11657
mp 323 1143 11658
intro 11659
dne 11660
mp 226 11655 11661
intro 11662
mp 324 11663 1143
intro 11664
mp 314 1143 1143
intro 11666
intro 11667
mp 316 1143 11668
intro 11669
dne 11670
mp 314 11665 11671
intro 11672
mp 309 1143 1143
intro 11674
intro 11675
mp 316 1143 11676
intro 11677
dne 11678
mp 309 11673 11679
intro 11680
mp 317 11681 1143
intro 11682
intro 11683
gen 11684
gen 11685
gen 11686
gen 11687
mp 330 11483 11688
intro 11689
s 11498
+ 11691 1
= 11692 11498
imp 11693 89
all 11694
imp 11695 89
spec 181 292 1143
+ 11516 1
= 11698 11498
imp 11699 89
all 11700
imp 11701 89
= 11692 11516
imp 11703 89
all 11704
imp 11705 89
+ 11216 285
s 11707
+ 11708 1
* 388 17
+ 11710 127
= 11709 11711
imp 11712 89
all 11713
imp 11714 89
+ 11711 1
= 11716 5
imp 11717 89
all 11718
imp 11719 89
= 11709 5
imp 11721 89
all 11722
imp 11723 89
imp 11720 11724
imp 11715 11725
* 1183 127
+ 11727 387
s 11728
+ 11729 1
= 11730 17
imp 11731 89
all 11732
imp 11733 89
= 11730 5
imp 11735 89
all 11736
imp 11737 89
imp 108 11738
imp 11734 11739
all 11740
s 292
spec 125 11742 1143
spec 11741 295 11743
spec 11726 292 11744
+ 8873 286
+ 11746 1
= 11747 11516
imp 11748 89
all 11749
imp 11750 89
= 11692 11746
imp 11752 89
all 11753
imp 11754 89
+ 11216 388
= 11709 11756
imp 11757 89
all 11758
imp 11759 89
+ 11756 1
= 11761 5
imp 11762 89
all 11763
imp 11764 89
imp 11765 11724
imp 11760 11766
+ 291 283
spec 11741 11768 11743
spec 11767 295 11769
+ 8873 283
+ 11771 1
= 11772 11746
imp 11773 89
all 11774
imp 11775 89
= 11692 11771
imp 11777 89
all 11778
imp 11779 89
+ 11216 286
= 11709 11781
imp 11782 89
all 11783
imp 11784 89
+ 11781 1
= 11786 5
imp 11787 89
all 11788
imp 11789 89
imp 11790 11724
imp 11785 11791
+ 291 222
spec 11741 11793 11743
spec 11792 11768 11794
= 11742 11793
= 11691 1
imp 11797 11724
spec 110 11742 1143
spec 11798 11793 11799
= 1 11771
addS 291 112
law 11802
refl 11793
law 11804
subst 11801 11793 11742 11803 11805
mp 11796 11800 11806
mp 11780 11795 11807
+ 8873 1
= 11809 8873
imp 11810 89
all 11811
imp 11812 89
+ 11216 1
= 11814 11216
imp 11815 89
all 11816
imp 11817 89
= 2039 5
imp 11819 89
all 11820
imp 11821 89
+ 11216 5
= 11786 11823
imp 11824 89
all 11825
imp 11826 89
imp 11822 11827
imp 11818 11828
+ 11727 1
= 11830 11727
imp 11831 89
all 11832
imp 11833 89
+ 11727 17
+ 11835 1
+ 11727 5
= 11836 11837
imp 11838 89
all 11839
imp 11840 89
imp 108 11841
imp 11834 11842
all 11843
+ 3403 1
= 11845 112
imp 11846 89
all 11847
imp 11848 89
+ 3403 17
+ 11850 1
= 11851 135
imp 11852 89
all 11853
imp 11854 89
imp 108 11855
imp 11849 11856
all 11857
all 11858
spec 144 291 1143
spec 11859 291 11860
spec 11844 222 11861
spec 11829 283 11862
spec 92 291 1143
mp 11813 11863 11864
mp 290 11865 1143
mp 11776 11808 11866
mp 11755 11770 11867
+ 470 1
= 11869 11516
imp 11870 89
all 11871
imp 11872 89
= 11747 470
imp 11874 89
all 11875
imp 11876 89
= 11761 11710
imp 11878 89
all 11879
imp 11880 89
+ 11710 1
= 11882 5
imp 11883 89
all 11884
imp 11885 89
imp 11886 11765
imp 11881 11887
+ 11727 1183
+ 11889 1
= 11890 17
imp 11891 89
all 11892
imp 11893 89
= 11890 5
imp 11895 89
all 11896
imp 11897 89
imp 108 11898
imp 11894 11899
all 11900
spec 125 11768 1143
spec 11901 294 11902
spec 11888 295 11903
* 286 168
+ 11905 1
= 11906 470
imp 11907 89
all 11908
imp 11909 89
= 11747 11905
imp 11911 89
all 11912
imp 11913 89
* 388 222
= 11761 11915
imp 11916 89
all 11917
imp 11918 89
+ 11915 1
= 11920 5
imp 11921 89
all 11922
imp 11923 89
imp 11924 11765
imp 11919 11925
* 283 6
spec 11901 11927 11902
spec 11926 294 11928
= 11768 11927
= 11746 1
imp 11931 11765
spec 110 11768 1143
spec 11932 11927 11933
= 1 11905
mulS 283 5
law 11936
refl 11927
law 11938
subst 11935 11927 11768 11937 11939
mp 11930 11934 11940
mp 11914 11929 11941
= 11920 1242
imp 11943 89
all 11944
imp 11945 89
imp 2526 11946
imp 11215 11947
= 3289 1183
imp 11949 89
all 11950
imp 11951 89
* 1183 17
+ 11953 1
= 11954 4141
imp 11955 89
all 11956
imp 11957 89
imp 108 11958
imp 11952 11959
all 11960
= 3302 112
imp 11962 89
all 11963
imp 11964 89
* 2592 17
+ 11966 1
= 11967 148
imp 11968 89
all 11969
imp 11970 89
imp 108 11971
imp 11965 11972
all 11973
all 11974
spec 157 283 1143
spec 11975 283 11976
spec 11961 6 11977
spec 11948 1 11978
mp 11211 11979 11249
mp 186 11980 1143
mp 11910 11942 11981
mp 11877 11904 11982
= 295 295
spec 11871 17 1143
mp 11984 11985 11630
intro 11986
mp 11873 11983 11987
mp 11751 11868 11988
mp 11706 11745 11989
= 295 292
= 11516 1
imp 11992 11720
spec 110 295 1143
spec 11993 292 11994
= 1 11498
refl 292
law 11997
subst 11996 292 285 1143 11998
subst 11992 285 292 11999 1143
mp 11991 11995 12000
mp 11702 11990 12001
mp 11696 11697 12002
intro 12003
imp 204 89
spec 281 1 1143
spec 280 5 12006
mp 12005 12007 1143
mp 186 12004 12008
intro 12009
dne 12010
intro 12011
intro 12012
intro 12013
gen 12014
gen 12015
gen 12016
gen 12017
gen 12018
gen 12019
mp 305 11690 12020
intro 12021
imp 2035 89
spec 209 5 7530
imp 640 632
spec 206 5 1143
spec 12025 1 12026
mp 200 12027 1143
mp 204 12024 12028
spec 10051 1 10052
subst 2035 1 5 1143 1172
mp 104 12030 12031
mp 108 1143 12032
intro 12033
mp 12023 12029 12034
intro 12035
gen 12036
gen 12037
mp 282 12022 12038
intro 12039
imp 255 89
all 12041
= 11312 17
imp 12043 89
all 12044
imp 12045 89
imp 12046 89
imp 354 12047
imp 12048 89
imp 12049 89
all 12050
imp 12051 89
* 193 5
spec 239 12053 1143
spec 12052 17 12054
imp 362 89
all 12056
imp 12057 89
spec 12056 1 1143
imp 11319 362
* 690 1
+ 12061 5
= 12062 387
imp 12063 89
all 12064
imp 12065 89
imp 12066 89
imp 2634 12067
imp 12068 89
imp 12069 2643
all 12070
= 248 393
imp 12072 89
all 12073
imp 12074 89
imp 12075 89
imp 246 12076
imp 12077 89
= 393 257
imp 12079 89
all 12080
imp 12081 89
imp 12082 89
imp 246 12083
imp 12084 89
imp 12078 12085
all 12086
all 12087
spec 268 112 1143
spec 12088 17 12089
spec 12071 5 12090
spec 12060 1 12091
mp 255 12092 1143
mp 264 12059 12093
intro 12094
mp 12058 1143 12095
intro 12096
gen 12097
mp 12042 12055 12098
intro 12099
dne 12100
gen 12101
gen 12102
gen 12103
mp 275 12040 12104
intro 12105
mp 254 1143 11451
intro 12107
dne 12108
mp 246 1143 12109
mp 252 1143 1143
intro 12111
intro 12112
mp 254 1143 12113
intro 12114
dne 12115
spec 345 1 1143
= 285 1
= 1 11457
subst 12119 248 127 1143 11464
subst 12118 248 257 11465 12120
mp 258 12117 12121
intro 12122
mp 347 1143 12123
intro 12124
gen 12125
mp 251 12116 12126
intro 12127
dne 12128
mp 261 12110 12129
intro 12130
intro 12131
gen 12132
gen 12133
gen 12134
gen 12135
mp 269 12106 12136
intro 12137
= 228 168
imp 12139 89
all 12140
imp 12141 89
imp 12142 89
imp 226 12143
imp 12144 89
imp 12145 89
all 12146
imp 12147 89
imp 238 12148
all 12149
= 7 168
imp 12151 89
all 12152
imp 12153 89
+ 9005 5
= 12155 0
imp 12156 89
all 12157
imp 12158 89
imp 12159 89
imp 12154 12160
imp 12161 89
imp 12162 89
all 12163
imp 12164 89
ind 238
+ 58 0
= 12167 0
imp 12168 89
all 12169
imp 12170 89
imp 12171 89
imp 220 12172
imp 12173 89
spec 12163 0 1143
* 193 0
+ 12176 0
= 12177 0
spec 12169 0 1143
* 6 0
+ 12180 0
= 12181 1
mul0 193
law 12183
add0 12176
law 12185
subst 12182 12176 0 12184 12186
mp 12178 12179 12187
intro 12188
mp 12171 9843 12189
intro 12190
mp 12174 12175 12191
intro 12192
mp 12165 12166 12193
+ 294 5
= 12195 222
imp 12196 89
all 12197
imp 12198 89
imp 12199 89
imp 7321 12200
imp 12201 89
imp 12202 89
all 12203
imp 12204 89
mp 232 1143 1143
intro 12206
intro 12207
mp 234 1143 12208
intro 12209
dne 12210
+ 8416 5
= 12212 283
imp 12213 89
all 12214
imp 12215 89
imp 12216 89
imp 7408 12217
imp 12218 89
imp 12219 89
all 12220
imp 12221 89
= 6 222
imp 12223 89
= 2924 283
imp 12225 89
all 12226
imp 12227 89
+ 294 168
= 12229 222
imp 12230 89
all 12231
imp 12232 89
imp 12233 89
imp 12228 12234
imp 12235 89
spec 12220 6 1143
imp 2264 89
= 2930 5
imp 12239 89
all 12240
imp 12241 89
imp 12238 12242
imp 2526 12243
spec 210 6 1143
spec 12244 222 12245
mp 4346 12246 1143
mp 12224 12247 1143
mp 12228 1143 12248
+ 227 6
= 12250 168
spec 12231 1 1143
+ 291 168
= 12253 1
s 228
s 11486
= 12256 193
refl 12255
law 12258
subst 12257 228 17 1143 12259
addS 227 5
law 12261
subst 12254 12255 168 12260 12262
mp 12251 12252 12263
intro 12264
mp 12233 12249 12265
intro 12266
mp 12236 12237 12267
intro 12268
mp 12222 1143 12269
intro 12270
+ 294 0
= 12272 222
imp 12273 89
all 12274
imp 12275 89
imp 12276 89
imp 5203 12277
imp 12278 89
spec 12220 0 1143
spec 220 112 1143
mp 5203 1143 12281
* 222 193
+ 12283 0
= 12284 168
spec 12274 193 1143
+ 11927 0
= 12287 1
+ 227 222
= 11768 1
+ 64 1
+ 64 168
= 12291 12292
= 1 283
subst 9921 6 222 1143 10152
refl 222
law 12296
subst 12294 222 6 12295 12297
+ 58 6
refl 12299
law 12300
subst 12293 6 222 12298 12301
subst 12290 12250 168 12263 12302
mulS 222 1
law 12304
add0 12283
law 12306
subst 12288 12283 12289 12305 12307
subst 12288 12289 168 12303 12308
mp 12285 12286 12309
intro 12310
mp 12276 12282 12311
intro 12312
mp 12279 12280 12313
intro 12314
mp 12222 1143 12315
intro 12316
mp 12224 12271 12317
intro 12318
dne 12319
mp 12222 1143 12320
intro 12321
gen 12322
mp 231 12211 12323
intro 12324
dne 12325
intro 12326
mp 234 1143 11658
intro 12328
dne 12329
mp 226 12327 12330
mp 12205 1143 12331
intro 12332
gen 12333
mp 237 1143 12334
intro 12335
dne 12336
intro 12337
gen 12338
mp 12150 12194 12339
gen 12340
mp 240 12138 12341
intro 12342
imp 97 220
spec 175 0 1143
spec 12344 1 12345
mp 97 12346 1166
gen 12347
mp 221 12343 12348
intro 12349
spec 2539 1 2540
spec 7298 5 12351
spec 3222 1 3223
mp 108 12353 1143
mp 187 12354 1143
mp 186 12352 12355
mp 204 12356 1143
mp 2517 2518 12357
intro 12358
dne 12359
intro 12360
intro 12361
gen 12362
gen 12363
mp 215 12350 12364
intro 12365
mp 192 9783 1143
= 284 112
imp 12368 89
all 12369
imp 12370 89
spec 12369 1 1143
+ 283 5
= 12373 1
= 1 133
refl 135
law 12376
subst 12375 135 17 1143 12377
subst 2216 17 135 12378 2218
= 12373 128
+ 51 1452
+ 112 193
+ 127 6
= 1 12383
= 12383 1
+ 112 216
+ 127 2260
= 12387 1
+ 51 113
+ 51 3936
= 12390 216
spec 1414 1 1415
refl 12389
law 12393
subst 12391 113 1452 12392 12394
+ 127 216
+ 51 128
= 12396 12397
spec 6092 51 6093
spec 12398 1 12399
subst 12388 12389 12381 12395 12400
= 12383 128
refl 12382
law 12403
subst 12402 193 216 8288 12404
subst 12385 12386 12381 12401 12405
subst 12384 12382 12381 12406 12404
+ 1410 1
+ 5826 5
= 12409 1
+ 5826 1
= 12411 12397
spec 7700 112 7701
spec 12412 1 12413
subst 12410 12389 12381 12395 12414
= 12373 13
refl 417
law 12417
subst 12416 222 1410 6694 12418
subst 12374 12408 12381 12415 12419
subst 12374 12381 12382 12407 12420
subst 12380 193 5 9022 12421
subst 12374 135 17 12379 12422
mp 7293 12372 12423
intro 12424
mp 12371 1143 12425
intro 12426
gen 12427
mp 196 12367 12428
intro 12429
dne 12430
mp 7296 1143 12431
intro 12432
= 112 113
= 1 1461
refl 1459
law 12436
subst 12435 1459 17 1465 12437
subst 12434 0 1 9788 12438
subst 10797 25 5 1143 12439
mp 37 1143 12440
intro 12441
dne 12442
mp 7296 1143 12443
intro 12444
mp 192 12433 12445
intro 12446
dne 12447
mp 7296 1143 12448
intro 12449
gen 12450
mp 107 1143 12451
intro 12452
dne 12453
intro 12454
intro 12455
gen 12456
gen 12457
mp 211 12366 12458
intro 12459
imp 186 89
= 8 168
imp 12462 89
all 12463
imp 12464 89
imp 12461 12465
all 12466
imp 206 12467
all 12468
imp 97 89
imp 12470 9816
all 12471
ind 206
mp 97 1143 1166
intro 12474
dne 12475
intro 12476
gen 12477
mp 12472 12473 12478
= 25 222
imp 12480 89
all 12481
imp 12482 89
spec 175 1 1143
spec 174 17 12484
imp 9878 677
spec 12486 1 1143
= 284 6
imp 12488 89
all 12489
imp 12490 89
imp 853 12491
spec 175 17 1143
spec 12492 1 12493
mp 121 12494 1143
subst 2536 193 5 9022 12495
mp 7296 1143 12496
intro 12497
mp 640 12487 12498
mp 632 12485 12499
subst 9874 193 5 9022 12500
mp 12483 1143 12501
intro 12502
gen 12503
mp 196 12367 12504
intro 12505
dne 12506
mp 12465 1143 12507
intro 12508
spec 97 6 1143
subst 9799 0 1 9788 12510
mp 12465 1143 12511
intro 12512
mp 192 12509 12513
intro 12514
dne 12515
intro 12516
gen 12517
intro 12518
gen 12519
mp 12469 12479 12520
mp 207 12460 12521
intro 12522
= 193 0
imp 12524 89
= 6 193
imp 12526 89
all 12527
imp 12528 89
imp 12525 12529
imp 198 12530
all 12531
= 0 0
imp 12533 89
= 0 193
imp 12535 89
all 12536
imp 12537 89
imp 12534 12538
ind 198
mp 12533 1143 1759
intro 12541
dne 12542
intro 12543
mp 12539 12540 12544
= 193 193
spec 12527 1 1143
refl 193
law 12548
mp 12546 12547 12549
intro 12550
intro 12551
intro 12552
gen 12553
mp 12532 12545 12554
mp 199 12523 12555
intro 12556
mp 186 12352 1143
spec 109 5 1169
subst 1985 5 1 1143 1987
mp 2035 12559 12560
mp 204 12558 12561
mp 2517 2518 12562
intro 12563
intro 12564
gen 12565
gen 12566
mp 190 12557 12567
intro 12568
nz 1
law 12570
+ 5 193
= 12572 2271
+ 1 6
= 12574 2476
= 6 0
imp 12575 12576
+ 1 168
= 12578 13
= 168 5
imp 12579 12580
all 12581
spec 46 193 1143
spec 12582 0 12583
spec 12577 5 12584
+ 17 6
= 12586 1
= 1 1459
refl 2271
law 12589
subst 12588 2271 5 2275 12590
subst 8246 5 2271 12591 1143
+ 17 2260
= 12593 1
+ 17 216
= 12595 8255
spec 5935 51 5936
spec 12596 1 12597
subst 12594 7154 8243 8253 12598
= 12586 25
refl 12572
law 12601
subst 12600 193 216 8288 12602
subst 12587 7153 8243 12599 12603
subst 12587 8243 7 8265 12604
subst 12587 7 2271 12592 12605
mp 12573 12585 12606
mp 12524 12571 12607
mp 89 1143 12608
intro 12609
gen 12610
mp 179 1143 12611
intro 12612
dne 12613
intro 12614
gen 12615
mp 182 12569 12616
intro 12617
spec 10162 1 1143
+ 222 5
= 12620 193
= 1 135
refl 25
law 12623
subst 12622 25 5 1143 12624
subst 1985 5 25 12625 1987
= 12620 1
+ 51 42
s 25
s 135
= 1 12630
= 12630 1
+ 42 51
+ 5 112
+ 12634 51
= 12635 1
+ 1 1408
spec 7155 17 7157
+ 1 1451
+ 5 1456
= 12640 8
refl 12639
law 12642
subst 12641 1451 1408 1455 12643
+ 12634 1
= 12645 5933
spec 22 17 5634
spec 12646 51 12647
subst 12636 12639 12637 12644 12648
subst 12636 12637 12628 12638 12649
s 42
= 1 12635
+ 42 0
s 12653
+ 12634 0
s 12655
= 12656 193
add0 42
law 12658
refl 12654
law 12660
subst 12657 12653 42 12659 12661
addS 42 0
law 12663
subst 12636 12654 12651 12662 12664
refl 12633
law 12666
subst 12652 12633 12651 12665 12667
= 12630 193
spec 1453 1 1454
refl 12629
law 12671
subst 12669 25 42 12670 12672
subst 12632 12651 12633 12668 12673
subst 12632 12633 12628 12650 12674
subst 12631 12629 12628 12675 12672
+ 1410 5
= 12677 1
+ 51 135
= 12679 216
refl 8255
law 12681
subst 12680 25 42 12670 12682
= 12408 12389
spec 7700 17 7701
spec 12684 1 12685
subst 12678 8255 12628 12683 12686
= 12620 13
refl 169
law 12689
subst 12688 168 1408 1475 12690
subst 12627 8254 12628 12687 12691
subst 12627 12628 12629 12676 12692
subst 12621 25 5 12626 12693
mp 170 12619 12694
intro 12695
mp 10164 1143 12696
intro 12697
gen 12698
mp 107 1143 12699
intro 12700
dne 12701
intro 12702
gen 12703
gen 12704
mp 176 12618 12705
intro 12706
spec 130 1 1143
+ 113 5
= 12709 18
= 6398 113
= 3936 112
imp 12711 12712
= 3808 8
= 3807 5
imp 12714 12715
all 12716
spec 40 113 1143
spec 12717 17 12718
spec 12713 5 12719
+ 3936 17
= 12721 1
+ 1 12634
+ 133 5
= 1 12724
= 12724 1
+ 17 127
+ 12727 5
= 12728 1
+ 5 1452
spec 32 112 5951
+ 17 3936
= 12732 25
refl 5933
law 12734
subst 12733 113 1452 12392 12735
+ 12727 1
+ 17 128
= 12737 12738
spec 5591 112 5592
spec 12739 1 12740
subst 12729 5933 12730 12736 12741
subst 12729 12730 12723 12731 12742
= 12724 13
spec 1414 5 1415
refl 159
law 12746
subst 12744 135 12634 12745 12747
subst 12726 12645 12723 12743 12748
subst 12725 159 12723 12749 12747
+ 1452 5
+ 5 127
+ 12752 17
= 12753 1
+ 1 135
+ 5 133
= 12756 8
refl 12755
law 12758
subst 12757 135 12634 12745 12759
+ 12752 1
= 12761 6101
spec 22 112 5634
spec 12762 5 12763
subst 12754 12755 12723 12760 12764
= 12721 42
refl 12709
law 12767
subst 12766 113 1452 12392 12768
subst 12722 12751 12723 12765 12769
subst 12722 12723 159 12750 12770
subst 12722 159 18 1143 12771
mp 12710 12720 12772
mp 114 12708 12773
intro 12774
mp 132 1143 12775
intro 12776
gen 12777
mp 162 1143 12778
intro 12779
dne 12780
intro 12781
gen 12782
gen 12783
gen 12784
mp 167 12707 12785
intro 12786
* 285 112
+ 12788 1
= 12789 146
imp 12790 89
all 12791
imp 12792 89
* 387 127
+ 12794 1
= 12795 12788
imp 12796 89
all 12797
imp 12798 89
+ 2431 1400
+ 12788 12800
= 12801 146
spec 12797 12800 1143
+ 2690 64
+ 12794 12804
= 12805 497
= 1 5477
refl 769
law 12808
subst 12807 769 127 1143 12809
subst 5010 127 769 12810 5012
* 5477 5
+ 2690 12812
+ 12794 12813
* 5477 1
= 12814 12815
= 1 3936
refl 113
law 12818
subst 12817 113 17 1143 12819
subst 2216 17 113 12820 2218
= 12814 1
+ 2431 989
+ 1323 12823
+ 64 12824
* 769 113
* 5477 3936
= 1 12827
= 12827 1
+ 5 285
* 12830 1452
+ 17 387
* 12832 12752
= 12833 1
+ 64 2431
+ 1323 989
+ 12835 12836
+ 6332 2690
+ 513 2565
+ 12838 12839
= 12840 1
+ 2431 12836
+ 64 12842
+ 2690 12839
+ 6332 12844
= 12845 6349
+ 2690 5561
+ 513 7685
= 12847 12848
spec 8692 1323 8693
spec 12849 989 12850
refl 12843
law 12852
subst 12846 12842 12824 12851 12853
+ 12838 1
+ 6332 7685
= 12855 12856
spec 6465 2431 6466
spec 12857 12836 12858
subst 12841 12843 12825 12854 12859
* 5 1452
* 285 1452
+ 12861 12862
* 17 12752
* 387 12752
+ 12864 12865
= 12866 1
+ 12835 12862
+ 12838 12865
= 12869 12855
= 12865 1
+ 1440 12788
+ 1715 12794
= 12873 1
+ 1323 12788
+ 513 12794
= 12876 5561
spec 6166 112 6167
refl 12875
law 12879
subst 12877 12788 989 12878 12880
+ 1 12794
= 12873 12882
refl 12872
law 12884
subst 12883 1440 1323 6168 12885
subst 12874 12875 12836 12881 12886
* 387 8
+ 1715 6165
= 12888 12889
* 393 8
* 393 5
+ 12892 8836
= 12891 12893
all 12894
spec 74 285 1143
spec 12895 1 12896
spec 12890 112 12897
subst 12871 12872 12836 12887 12898
refl 12868
law 12900
subst 12870 12862 12836 12899 12901
+ 1 12865
= 12866 12903
= 12864 1
+ 59 2431
+ 69 2690
= 12907 8534
refl 12906
law 12909
subst 12908 59 64 7745 12910
spec 5700 1 5701
spec 72 112 12912
subst 12905 12906 12835 12911 12913
refl 12863
law 12915
subst 12904 12861 12835 12914 12916
subst 12867 12868 12837 12902 12917
* 12832 1
+ 70 6165
= 12919 12920
* 135 1
+ 606 59
= 12922 12923
all 12924
spec 80 5 1143
spec 12925 285 12926
spec 12921 1452 12927
subst 12834 12863 12837 12918 12928
subst 12834 12837 12825 12860 12929
* 12830 113
* 12832 3936
= 12932 12919
refl 12931
law 12934
subst 12933 113 1452 12392 12935
* 1 3936
= 12827 12937
spec 5788 5 5789
refl 12826
law 12940
subst 12938 769 12830 12939 12941
subst 12829 12931 12831 12936 12942
subst 12829 12831 12825 12930 12943
subst 12828 12826 12825 12944 12941
+ 1323 2431
+ 64 12946
+ 989 12947
+ 513 2690
+ 6332 12949
+ 2565 12950
= 12951 1
+ 989 12946
+ 64 12953
+ 2565 12949
+ 6332 12955
= 12956 6349
= 12955 1
+ 989 2431
+ 1323 12959
+ 2565 2690
+ 513 12961
= 12962 5561
+ 2565 1
+ 1 2565
= 12964 12965
spec 15 989 1143
spec 12966 2431 12967
refl 12960
law 12969
subst 12963 12959 12823 12968 12970
+ 2565 5561
+ 513 12964
= 12972 12973
+ 2600 8
+ 2600 1
+ 5 12976
= 12975 12977
all 12978
spec 34 989 1143
spec 12979 1323 12980
spec 12974 2431 12981
subst 12958 12960 12824 12971 12982
refl 12954
law 12984
subst 12957 12953 12824 12983 12985
+ 2565 6349
+ 6332 12964
= 12987 12988
spec 12979 64 12980
spec 12989 12946 12990
subst 12952 12954 12825 12986 12991
* 769 1
+ 2431 12993
+ 989 12994
+ 2565 12813
= 12996 12964
= 12813 1
+ 64 1323
+ 2431 12999
+ 6332 513
+ 2690 13001
= 13002 1
+ 2431 1323
+ 64 13004
+ 2690 513
+ 6332 13006
= 13007 6349
spec 8535 1323 8536
refl 13005
law 13010
subst 13008 13004 12946 13009 13011
+ 2690 6349
= 13013 12856
spec 8692 64 8693
spec 13014 1323 13015
subst 13003 13005 12947 13012 13016
= 12813 7685
= 12812 1
* 12830 1
* 12832 5
= 13021 1
+ 59 1440
+ 69 1715
= 13024 1
+ 64 1440
+ 6332 1715
= 13027 6349
refl 13026
law 13029
subst 13028 1440 1323 6168 13030
= 13024 6172
refl 13023
law 13033
subst 13032 59 64 7745 13034
subst 13025 13026 12999 13031 13035
spec 12921 1 12927
subst 13022 13023 12999 13036 13037
= 12812 64
refl 12993
law 13040
subst 13039 769 12830 12939 13041
subst 13019 13020 12999 13038 13042
refl 12994
law 13044
subst 13018 12993 12999 13043 13045
subst 12998 13000 12947 13017 13046
refl 12995
law 13048
subst 12997 12994 12947 13047 13049
+ 1 12813
= 12814 13051
+ 12788 12994
refl 13053
law 13054
subst 13052 12788 989 12878 13055
subst 12822 12995 12948 13050 13056
subst 12822 12948 12825 12992 13057
subst 12822 12825 12826 12945 13058
subst 12816 113 17 12821 13059
subst 12806 769 127 12811 13060
mp 12802 12803 13061
intro 13062
mp 12799 1143 13063
intro 13064
gen 13065
mp 116 1143 13066
intro 13067
dne 13068
mp 12793 1143 13069
intro 13070
gen 13071
mp 131 1143 13072
intro 13073
dne 13074
intro 13075
intro 13076
gen 13077
gen 13078
gen 13079
gen 13080
mp 158 12787 13081
intro 13082
+ 285 112
+ 13084 1
= 13085 133
imp 13086 89
all 13087
imp 13088 89
+ 387 127
+ 13090 1
= 13091 13084
imp 13092 89
all 13093
imp 13094 89
+ 13084 8
= 13096 133
spec 13093 8 1143
+ 13090 18
= 13099 1452
+ 5477 1
= 13099 13101
= 13099 1
+ 112 285
+ 5 13104
+ 1 13105
+ 769 113
+ 5477 3936
= 1 13108
= 13108 1
+ 12830 1452
+ 12832 12752
= 13112 1
+ 1 13104
+ 5 13114
spec 32 13104 5951
+ 285 1452
+ 5 13117
+ 387 12752
+ 17 13119
= 13120 25
= 13119 1
+ 1 13084
+ 5 13090
= 13124 8
spec 5788 112 5789
refl 13123
law 13127
subst 13125 13084 13104 13126 13128
+ 387 8
+ 5 1620
= 13130 13131
+ 393 8
+ 5 1723
= 13133 13134
all 13135
spec 34 285 1143
spec 13136 1 13137
spec 13132 112 13138
subst 13122 13123 13114 13129 13139
refl 13118
law 13141
subst 13121 13117 13114 13140 13142
+ 12832 1
+ 17 1620
= 13144 13145
spec 5591 285 5592
spec 13146 1452 13147
subst 13113 13118 13115 13143 13148
subst 13113 13115 13106 13116 13149
+ 12830 113
+ 12832 3936
= 13152 13144
refl 13151
law 13154
subst 13153 113 1452 12392 13155
+ 1 3936
= 13108 13157
refl 13107
law 13159
subst 13158 769 12830 12939 13160
subst 13110 13151 13111 13156 13161
subst 13110 13111 13106 13150 13162
subst 13109 13107 13106 13163 13160
+ 13104 13
+ 127 387
+ 13166 5643
= 13167 1
+ 1 12830
+ 112 13169
+ 5 12832
+ 127 13171
= 13172 1
+ 112 12830
+ 1 13174
+ 127 12832
+ 5 13176
= 13177 8
+ 127 25
= 13179 12738
spec 6092 5 6093
spec 13180 285 13181
refl 13175
law 13183
subst 13178 13174 13105 13182 13184
spec 6102 12830 6103
subst 13173 13175 13106 13185 13186
+ 285 13
+ 112 13188
+ 387 5643
+ 127 13190
= 13191 128
= 13190 1
+ 1 769
+ 5 5477
= 13195 8
refl 13194
law 13197
subst 13196 769 12830 12939 13198
spec 13132 5 13138
subst 13193 13194 13169 13199 13200
refl 13189
law 13202
subst 13192 13188 13169 13201 13203
+ 13166 1
+ 127 1620
= 13205 13206
+ 769 1
= 13208 6089
all 13209
spec 23 112 1143
spec 13210 285 13211
spec 13207 13 13212
subst 13168 13189 13170 13204 13213
subst 13168 13170 13106 13187 13214
+ 13104 8
+ 13166 18
= 13217 13205
refl 13216
law 13219
subst 13218 8 13 5893 13220
+ 1 18
= 13099 13222
refl 13096
law 13224
subst 13223 13084 13104 13126 13225
subst 13103 13216 13165 13221 13226
subst 13103 13165 13106 13215 13227
subst 13103 13106 13107 13164 13228
subst 13102 113 17 12821 13229
subst 13100 769 127 12811 13230
mp 13097 13098 13231
intro 13232
mp 13095 1143 13233
intro 13234
gen 13235
mp 116 1143 13236
intro 13237
dne 13238
mp 13089 1143 13239
intro 13240
gen 13241
mp 131 1143 13242
intro 13243
dne 13244
intro 13245
intro 13246
gen 13247
gen 13248
gen 13249
gen 13250
mp 145 13083 13251
intro 13252
= 6100 17
spec 10074 8 1143
+ 285 18
= 13256 1
= 13256 13
= 1 3807
subst 13259 3936 112 1143 3943
refl 112
law 13261
subst 7486 112 3936 13260 13262
+ 1 12752
+ 3807 5
= 1 13265
= 13265 1
+ 4131 5
= 13268 1
+ 5 1398
spec 32 127 5951
+ 17 769
= 13272 25
spec 5858 1 5859
refl 6101
law 13275
subst 13273 128 1398 13274 13276
+ 4131 1
+ 17 1557
= 13278 13279
spec 5591 127 5592
spec 13280 1 13281
subst 13269 6101 13270 13277 13282
subst 13269 13270 13264 13271 13283
= 13265 13
spec 5858 5 5859
refl 6398
law 13287
subst 13285 3936 12752 13286 13288
subst 13267 12761 13264 13284 13289
subst 13266 6398 13264 13290 13288
+ 127 13
+ 285 5643
= 13293 1
+ 5 3807
= 13295 8
refl 13157
law 13297
subst 13296 3936 12752 13286 13298
all 13132
spec 34 127 1143
spec 13300 1 13301
spec 6091 5 13302
subst 13294 13157 13264 13299 13303
= 13256 1557
refl 6100
law 13306
subst 13305 8 13 5893 13307
subst 13257 13292 13264 13304 13308
subst 13257 13264 6398 13291 13309
subst 13258 3936 112 13263 13310
subst 13257 113 17 12821 13311
mp 13254 13255 13312
intro 13313
mp 10076 1143 13314
intro 13315
gen 13316
mp 116 1143 13317
intro 13318
dne 13319
mp 5156 1143 13320
intro 13321
gen 13322
mp 116 1143 13323
intro 13324
dne 13325
intro 13326
intro 13327
gen 13328
gen 13329
gen 13330
mp 126 13253 13331
intro 13332
= 2271 1
spec 106 0 1143
= 1459 1
subst 13336 5 1 1143 2275
mp 13334 13335 13337
intro 13338
intro 13339
gen 13340
gen 13341
mp 111 13333 13342
intro 13343
= 2494 193
spec 100 51 1143
= 1 6
subst 13347 193 216 8288 12549
subst 8274 216 193 13348 8272
mp 13345 13346 13349
intro 13350
gen 13351
mp 103 13344 13352
intro 13353
spec 95 1 1143
spec 3 1 1143
mp 3 13355 13356
intro 13357
gen 13358
mp 98 13354 13359
intro 13360
= 2476 1
spec 90 0 1143
mp 13362 13363 8278
intro 13364
gen 13365
mp 93 13361 13366
intro 13367
* 69 193
* 5 193
* 17 13370
= 13369 13371
imp 84 13372
all 13373
* 59 0
* 1 0
* 5 13376
= 13375 13377
ind 84
* 69 0
= 13380 1
= 1104 70
= 1 1142
mul0 1
law 13384
refl 13376
law 13386
subst 13383 13376 0 13385 13387
refl 1142
law 13389
subst 13382 0 13376 13388 13390
= 1 1104
subst 13392 1142 0 1153 13390
subst 1750 1142 13377 13391 13393
mul0 59
law 13395
subst 13381 0 13377 13394 13396
mp 13378 13379 13397
* 662 6
= 13399 1
+ 82 69
* 662 5
+ 13402 662
= 13403 1
+ 83 69
+ 8944 662
= 13406 1
+ 59 5
* 17 13408
+ 69 17
* 112 13410
= 13411 606
* 17 6
= 1 13413
mulS 5 1
law 13415
refl 13370
law 13417
subst 13414 13370 13408 13416 13418
refl 13409
law 13420
subst 13412 13408 13370 13419 13421
= 1 13411
+ 69 1
* 112 13424
+ 8944 606
= 13425 13426
spec 6530 59 6531
spec 13427 5 13428
subst 13423 13409 13405 13429 13421
subst 13407 13409 13371 13422 13430
= 13403 8048
refl 13401
law 13433
subst 13432 82 83 1143 13434
subst 13404 13405 13371 13431 13435
mulS 69 1
law 13437
subst 13400 13401 13371 13436 13438
intro 13439
gen 13440
mp 13374 13398 13441
gen 13442
gen 13443
mp 87 13368 13444
intro 13445
+ 112 17
* 13447 5
= 13448 1
* 1 18
* 5 13447
= 13451 1
+ 7653 64
+ 2431 6332
= 13454 1
+ 70 64
+ 148 6332
+ 148 1
= 13457 13458
spec 66 1 1143
spec 65 5 13460
refl 13456
law 13462
subst 13459 64 59 13461 13463
+ 1 6332
= 13454 13465
spec 65 17 13460
refl 13453
law 13468
subst 13466 7653 70 13467 13469
subst 13455 13456 77 13464 13470
* 5 113
+ 2431 59
= 13472 13473
spec 73 17 1850
spec 13474 5 13475
subst 13452 13453 77 13471 13476
* 13447 1
* 1 13447
= 13478 13479
spec 66 18 1143
spec 13480 1 13481
subst 13449 13450 77 13477 13482
gen 13483
gen 13484
gen 13485
mp 81 13446 13486
intro 13487
* 17 12572
* 17 193
+ 69 13490
= 13489 13491
imp 72 13492
all 13493
* 5 2476
+ 59 1142
= 13495 13496
ind 72
* 17 2271
= 13499 1
= 69 1
+ 59 0
+ 69 0
= 13503 13424
refl 13502
law 13505
subst 13504 0 1142 13393 13506
= 1 13503
add0 59
law 13509
subst 13508 13502 59 13510 13506
subst 13501 13502 13496 13507 13511
= 13499 70
refl 13495
law 13514
subst 13513 2476 1 8278 13515
subst 13500 59 13496 13512 13516
mp 13497 13498 13517
* 112 12586
= 13519 1
* 17 9
s 18
* 112 13522
= 13523 1
+ 68 17
* 112 18
+ 13526 112
= 13527 1
+ 71 17
+ 662 148
+ 13530 112
= 13531 1
+ 70 17
+ 69 13533
+ 148 112
+ 662 13535
= 13536 1087
* 112 6
= 1 13538
mulS 17 1
law 13540
refl 13490
law 13542
subst 13539 13490 13533 13541 13543
refl 13534
law 13545
subst 13537 13533 13490 13544 13546
+ 13530 1
+ 662 13458
= 13548 13549
+ 1343 5
+ 13551 1
+ 1343 8
= 13552 13553
all 13554
spec 23 69 1143
spec 13555 70 13556
spec 13550 17 13557
subst 13532 13534 13491 13547 13558
= 13527 1452
refl 13525
law 13561
subst 13560 68 71 1143 13562
subst 13528 13529 13491 13559 13563
mulS 17 8
law 13565
subst 13524 13525 13491 13564 13566
= 13519 606
addS 5 1
law 13569
refl 13489
law 13571
subst 13568 12572 9 13570 13572
subst 13520 13521 13491 13567 13573
intro 13574
gen 13575
mp 13494 13518 13576
gen 13577
gen 13578
mp 75 13488 13579
intro 13580
= 13370 12053
imp 65 13582
all 13583
= 13376 48
ind 65
= 1142 1
* 0 5
= 1 13588
spec 49 1 1143
refl 48
law 13591
subst 13589 48 0 13590 13592
subst 13587 0 48 13593 13385
mp 13585 13586 13594
= 13413 1
= 13410 1
+ 64 5
* 6 17
= 1 13599
spec 62 1 1143
spec 61 5 13601
refl 12053
law 13603
subst 13600 12053 13598 13602 13604
= 13410 42
refl 13408
law 13607
subst 13606 59 64 1143 13608
subst 13597 13598 12053 13605 13609
subst 13596 13408 12053 13610 13416
intro 13611
gen 13612
mp 13584 13595 13613
gen 13614
mp 67 13581 13615
intro 13616
* 6 193
+ 13370 193
= 13618 13619
imp 61 13620
all 13621
+ 13376 0
= 12176 13623
ind 61
= 12180 1
+ 1142 0
= 1 13627
add0 13376
law 13629
refl 13623
law 13631
subst 13628 13623 13376 13630 13632
subst 1750 13376 13623 13633 13388
subst 13626 0 13623 13634 12184
mp 13624 13625 13635
* 168 6
= 13637 1
+ 8499 168
= 13639 1
+ 60 6
+ 69 5
+ 13642 168
= 13643 1
+ 60 5
s 13645
+ 13642 17
s 13647
= 13648 1
+ 13408 1
s 13650
+ 13410 5
s 13652
= 13653 1
+ 13408 193
+ 13410 6
= 13656 12574
refl 13655
law 13658
subst 13657 13408 13370 13419 13659
= 1 13656
addS 13408 1
law 13662
subst 13661 13655 13651 13663 13659
subst 13654 13655 13619 13660 13664
= 13648 193
+ 13642 1
+ 13424 5
= 13667 13668
+ 752 1
+ 1087 5
= 13670 13671
all 13672
spec 29 59 1143
spec 13673 1 13674
spec 13669 5 13675
refl 13646
law 13677
subst 13666 13645 13650 13676 13678
subst 13649 13651 13619 13665 13679
addS 60 5
law 13681
subst 13644 13646 13619 13680 13682
= 13639 12578
subst 13684 58 60 1143 12301
subst 13640 13641 13619 13683 13685
mulS 6 1
law 13687
subst 13638 12299 13619 13686 13688
intro 13689
gen 13690
mp 13622 13636 13691
gen 13692
mp 63 13617 13693
intro 13694
* 51 193
= 13696 193
imp 56 13697
all 13698
* 51 0
= 13700 0
ind 56
mul0 51
law 13703
mp 13701 13702 13704
* 51 6
= 13706 1
+ 55 51
+ 372 51
= 13709 1
+ 55 0
s 13711
+ 372 0
s 13713
= 13714 1
s 55
= 373 193
refl 13716
law 13718
subst 13717 55 1 1143 13719
= 13714 193
add0 55
law 13722
refl 13712
law 13724
subst 13721 13711 55 13723 13725
subst 13715 13716 193 13720 13726
addS 55 0
law 13728
subst 13710 13712 193 13727 13729
mulS 51 1
law 13731
subst 13707 13708 193 13730 13732
intro 13733
gen 13734
mp 13699 13705 13735
mp 57 13695 13736
intro 13737
= 1831 1
+ 13376 1
+ 1142 5
= 13741 1
= 13741 13
refl 13740
law 13744
subst 13743 13376 0 13385 13745
subst 13742 2 1 13356 13746
mulS 1 0
law 13748
subst 13739 13740 1 13747 13749
gen 13750
mp 54 13738 13751
intro 13752
* 0 193
= 13754 0
imp 49 13755
all 13756
* 0 0
= 13758 0
ind 49
mul0 0
law 13761
mp 13759 13760 13762
= 2251 1
+ 48 0
+ 13588 0
= 13766 1
add0 48
law 13768
subst 13767 48 0 1143 13769
mulS 0 1
law 13771
subst 13764 13765 0 13770 13772
intro 13773
gen 13774
mp 13757 13763 13775
mp 50 13753 13776
intro 13777
= 113 25
imp 13779 10610
= 128 8
= 127 5
imp 13781 13782
all 13783
spec 40 17 1143
spec 13784 5 13785
spec 13780 1 13786
= 135 1
= 12634 1
spec 14 5 8271
subst 13789 13 8 13790 1143
subst 13788 42 8 13791 12670
mp 36 13787 13792
intro 13793
gen 13794
gen 13795
gen 13796
mp 47 13778 13797
intro 13798
+ 17 193
= 13800 12572
imp 13801 37
imp 38 13802
all 13803
= 2271 2476
imp 13805 104
ind 38
subst 13336 2476 1 8278 1143
subst 3219 2271 1 13808 12591
intro 13809
mp 13806 13807 13810
= 12629 9
inj 25 8
law 13813
+ 112 6
= 13815 1
subst 13816 12572 9 13570 1143
= 1 13815
addS 17 1
law 13819
refl 13800
law 13821
subst 13818 13800 12629 13820 13822
subst 12632 13800 9 13817 13823
mp 13812 13814 13824
mp 36 1143 13825
intro 13826
intro 13827
gen 13828
mp 13804 13811 13829
gen 13830
gen 13831
mp 41 13799 13832
intro 13833
+ 112 18
= 13835 1
+ 13447 5
= 13837 1
+ 5643 1
+ 17 112
+ 13840 1
= 13841 6376
spec 5591 17 5592
spec 13842 1 13843
= 13837 13
spec 1453 5 1454
refl 19
law 13847
subst 13845 18 5643 13846 13848
subst 13838 13839 31 13844 13849
= 1 13837
+ 13447 1
= 13852 6375
spec 6400 5 6401
spec 13853 1 13854
subst 13851 19 20 13855 13848
subst 13836 19 31 13850 13856
gen 13857
gen 13858
gen 13859
mp 35 13834 13860
intro 13861
+ 17 13
+ 135 17
= 1 13864
spec 6400 1 6401
spec 5590 5 13866
refl 26
law 13868
subst 13865 26 13863 13867 13869
= 13835 113
refl 20
law 13872
subst 13871 8 13 5893 13873
subst 13836 13863 26 13870 13874
subst 13838 20 26 13875 13855
gen 13876
gen 13877
gen 13878
mp 30 13862 13879
intro 13880
+ 18 193
+ 17 12572
= 13882 13883
imp 21 13884
all 13885
+ 8 0
+ 5 2476
= 13887 13888
ind 21
+ 18 0
= 13891 1
= 18 25
= 1 2271
refl 2476
law 13895
subst 13894 2476 1 8278 13896
refl 8
law 13898
subst 13893 1 2476 13897 13899
add0 8
law 13901
subst 13892 8 13888 13900 13902
mp 13889 13890 13903
+ 13447 6
= 13905 1
s 19
s 13837
= 13908 1
s 20
s 13835
= 13911 1
+ 17 9
+ 112 13522
= 13914 113
= 1 12586
subst 13916 12572 9 13570 12602
refl 13913
law 13918
subst 13915 9 12572 13917 13919
= 1 13914
addS 17 8
law 13922
subst 13921 13913 13910 13923 13919
subst 13912 13913 13883 13920 13924
= 13908 193
refl 13907
law 13927
subst 13926 19 20 1143 13928
subst 13909 13910 13883 13925 13929
addS 18 1
law 13931
subst 13906 13907 13883 13930 13932
intro 13933
gen 13934
mp 13886 13904 13935
gen 13936
gen 13937
mp 24 13881 13938
intro 13939
= 12572 8238
imp 14 13941
all 13942
= 2476 2
ind 14
+ 0 5
= 1 13946
refl 2
law 13948
subst 13947 2 1 13356 13949
subst 13334 1 2 13950 8278
mp 13944 13945 13951
= 13522 1
s 13
= 1 8241
spec 11 1 1143
spec 10 5 13956
subst 13955 8238 13954 13957 8290
= 13522 193
refl 9
law 13960
subst 13959 8 13 1143 13961
subst 13953 13954 8238 13958 13962
subst 12587 9 8238 13963 13570
intro 13964
gen 13965
mp 13943 13952 13966
gen 13967
mp 16 13940 13968
intro 13969
+ 6 193
s 12572
= 13971 13972
imp 10 13973
all 13974
+ 193 0
= 13976 8275
ind 10
+ 6 0
= 13979 1
subst 12526 1 2476 13897 12549
add0 193
law 13982
subst 13980 193 8275 13981 13983
mp 13977 13978 13984
+ 168 6
= 13986 1
s 7
s 8244
= 13989 1
s 9
s 13522
= 13992 193
refl 13991
law 13994
subst 13993 9 12572 13917 13995
= 13989 193
refl 13988
law 13998
subst 13997 7 9 1143 13999
subst 13990 13991 13972 13996 14000
addS 6 1
law 14002
subst 13987 13988 13972 14001 14003
intro 14004
gen 14005
mp 13975 13985 14006
gen 14007
mp 12 13970 14008
intro 14009
+ 0 193
= 14011 193
imp 3 14012
all 14013
+ 0 0
= 14015 0
ind 3
add0 0
law 14018
mp 14016 14017 14019
+ 0 6
= 14021 1
s 2
s 13946
= 14024 193
refl 14023
law 14026
subst 14025 2 1 1143 14027
addS 0 1
law 14029
subst 14022 14023 193 14028 14030
intro 14031
gen 14032
mp 14014 14020 14033
mp 4 14010 14034"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 3
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 2
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 4 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 3 result6
    (link Peanis.Theory.pa target part6.rest 4 result7
    (link Peanis.Theory.pa target part7.rest 2 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((n0 = (Nat.succ 0)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((n0 * n1) + n3) = n2) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((n0 = (Nat.succ 0)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (∃ n3 : Nat, (((n0 * n1) + n3) = n2))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Peanlib.Checked.nat_mul_le_pow

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace Peanlib.Checked.nat_mul_le_pow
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

end Peanlib.Checked.nat_mul_le_pow


namespace Peanlib.Checked.nat_prime_dvd_mul
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n3
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n4
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
* 5 3
v n2
* 28 11
= 27 29
imp 30 7
all 31
imp 32 7
= 27 28
imp 34 7
all 35
imp 36 7
imp 37 7
= 27 11
imp 39 7
all 40
imp 41 7
imp 38 42
imp 33 43
imp 43 33
imp 45 7
imp 44 46
imp 47 7
imp 26 48
all 49
all 50
all 51"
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
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
+ 137 17
+ 143 1
+ 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
* 137 17
+ 156 1
* 122 5
= 157 158
imp 159 89
all 160
imp 161 89
imp 118 162
imp 142 163
all 164
all 165
all 166
all 167
+ 145 1
= 169 18
imp 170 89
all 171
imp 172 89
imp 173 127
all 174
all 175
all 176
s 17
+ 178 1
= 179 6
imp 180 89
all 181
imp 182 89
imp 118 183
all 184
all 185
= 7 5
imp 187 89
all 188
imp 189 89
imp 190 89
all 191
= 179 5
imp 193 89
all 194
imp 195 89
imp 114 89
imp 196 197
all 198
all 199
= 1 0
imp 201 89
s 1
= 5 203
imp 204 89
all 205
imp 206 89
imp 202 207
all 208
imp 118 89
= 8 17
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
imp 197 196
imp 118 218
all 219
all 220
imp 214 114
imp 118 222
all 223
all 224
= 8 0
imp 226 201
all 227
all 228
* 17 203
* 5 203
= 230 231
imp 232 37
imp 127 233
all 234
all 235
all 236
all 233
all 238
all 239
imp 226 89
all 241
imp 242 89
imp 243 201
all 244
= 59 17
imp 246 89
all 247
imp 248 89
imp 249 249
imp 102 250
all 251
imp 252 89
imp 92 253
imp 254 89
imp 255 89
imp 102 256
imp 257 89
all 258
+ 51 1
= 260 5
imp 261 89
all 262
imp 263 89
imp 264 207
all 265
= 260 6
imp 267 89
all 268
imp 269 89
all 270
s 122
= 7 272
imp 273 89
all 274
imp 275 89
* 272 1
+ 277 5
= 278 17
imp 279 89
all 280
imp 281 89
imp 282 89
imp 276 283
imp 284 89
imp 285 89
all 286
imp 287 89
all 288
all 289
= 7 122
imp 291 89
all 292
imp 293 89
+ 69 1
= 295 122
imp 296 89
imp 294 297
imp 298 89
imp 299 89
all 300
imp 301 89
imp 302 89
all 303
imp 304 89
imp 264 305
all 306
all 307
= 17 0
= 1 122
imp 309 310
= 260 122
imp 312 89
all 313
imp 314 89
* 122 1
+ 316 5
= 317 137
imp 318 89
all 319
imp 320 89
imp 321 89
imp 294 322
imp 323 89
imp 315 324
imp 325 89
imp 311 326
imp 327 89
imp 299 328
all 329
all 330
all 331
all 332
= 5 0
= 1 17
imp 334 335
= 260 17
imp 337 89
all 338
imp 339 89
= 7 17
imp 341 89
all 342
imp 343 89
+ 70 5
= 345 122
imp 346 89
all 347
imp 348 89
imp 349 89
imp 344 350
imp 351 89
imp 340 352
imp 353 89
imp 336 354
imp 355 89
imp 356 89
all 357
imp 358 89
all 359
all 360
imp 183 118
all 362
all 363
= 59 122
imp 365 89
all 366
imp 367 89
= 59 137
imp 369 89
all 370
imp 371 89
imp 368 249
imp 372 373
all 374
imp 375 89
imp 249 376
imp 377 89
imp 378 89
imp 368 379
imp 380 89
imp 372 249
imp 368 382
all 383
imp 384 89
imp 368 385
imp 386 89
imp 387 89
imp 249 388
imp 389 89
imp 381 390
all 391
all 392
all 393
= 316 17
imp 395 89
all 396
imp 397 89
= 316 18
imp 399 89
all 400
imp 401 89
= 316 5
imp 403 89
all 404
imp 405 89
imp 402 406
imp 398 407
all 408
all 409
all 410
imp 402 398
imp 406 412
all 413
all 414
all 415
+ 17 158
+ 0 316
= 417 418
imp 419 89
all 420
imp 421 89
imp 422 89
all 423
imp 424 89
= 70 5
imp 426 89
all 427
imp 428 89
imp 425 429
all 430
all 431
v n5
* 433 5
+ 137 434
* 433 1
+ 122 436
= 435 437
imp 438 89
all 439
imp 440 89
imp 441 89
all 442
imp 443 89
+ 122 434
+ 17 436
= 445 446
imp 447 89
all 448
imp 449 89
imp 450 89
all 451
imp 452 89
= 435 446
imp 454 89
all 455
imp 456 89
imp 457 89
all 458
imp 459 89
imp 453 460
imp 444 461
all 462
all 463
all 464
all 465
* 137 5
+ 122 467
* 137 1
+ 17 469
= 468 470
imp 471 89
all 472
imp 473 89
imp 474 89
all 475
imp 476 89
+ 17 467
+ 122 469
= 478 479
imp 480 89
all 481
imp 482 89
imp 483 89
all 484
imp 485 89
imp 477 486
all 487
all 488
all 489
= 469 122
imp 491 89
all 492
imp 493 89
imp 477 453
imp 494 495
all 496
all 497
all 498
all 499
imp 429 425
all 501
all 502
= 59 433
imp 504 89
all 505
imp 506 89
imp 507 249
imp 372 508
all 509
imp 510 89
imp 372 511
imp 512 89
imp 513 89
imp 368 514
imp 515 89
imp 368 508
all 517
imp 518 89
imp 372 519
imp 520 89
imp 521 89
imp 249 522
imp 523 89
imp 516 524
imp 444 525
all 526
all 527
all 528
all 529
imp 309 334
= 7 137
imp 532 89
all 533
imp 534 89
* 122 17
+ 536 1
= 537 137
imp 538 89
imp 535 539
imp 540 89
imp 541 89
all 542
imp 543 89
imp 315 544
imp 545 89
imp 531 546
imp 547 89
imp 299 548
all 549
all 550
all 551
all 552
imp 334 201
imp 340 302
imp 555 89
imp 554 556
imp 557 89
imp 558 89
all 559
imp 560 89
all 561
all 562
imp 210 344
all 564
all 565
s 137
+ 567 1
s 433
= 568 569
imp 570 89
all 571
imp 572 89
* 567 5
+ 574 122
= 575 433
* 567 1
+ 577 17
= 578 433
imp 579 214
imp 576 580
imp 573 581
all 582
all 583
all 584
all 585
all 586
all 587
+ 272 1
= 589 433
imp 590 89
all 591
imp 592 89
* 137 122
+ 594 17
= 595 433
imp 596 89
imp 593 597
imp 598 89
= 7 433
imp 600 89
all 601
imp 602 89
+ 467 1
= 604 433
imp 605 89
imp 603 606
imp 607 89
= 122 5
= 17 1
imp 610 89
imp 609 611
imp 612 89
imp 608 613
imp 599 614
all 615
all 616
all 617
all 618
all 619
all 620
imp 328 299
imp 548 622
imp 315 623
all 624
all 625
all 626
all 627
imp 328 296
imp 548 629
all 630
all 631
all 632
all 633
+ 137 316
= 417 635
imp 636 89
all 637
imp 638 89
imp 639 89
all 640
imp 641 89
imp 356 642
all 643
all 644
all 645
= 122 0
= 5 17
imp 647 648
= 260 137
imp 650 89
all 651
imp 652 89
= 179 137
imp 654 89
all 655
imp 656 89
+ 469 17
= 658 122
imp 659 89
all 660
imp 661 89
imp 662 89
imp 657 663
imp 664 89
imp 653 665
imp 666 89
imp 649 667
imp 668 89
imp 507 382
all 670
imp 671 89
imp 368 672
imp 673 89
imp 674 89
imp 372 675
imp 676 89
imp 524 677
imp 669 678
all 679
all 680
all 681
all 682
= 25 122
imp 684 89
all 685
imp 686 89
imp 381 89
all 688
imp 689 89
imp 687 690
all 691
all 692
all 693
all 690
all 695
imp 429 406
imp 398 697
all 698
all 699
all 700
* 536 1
= 702 158
imp 703 89
all 704
imp 705 89
imp 429 706
all 707
all 708
all 709
imp 309 89
imp 706 429
imp 711 712
all 713
all 714
all 715
= 316 433
imp 717 89
all 718
imp 719 89
= 316 137
imp 721 89
all 722
imp 723 89
v n6
= 59 725
imp 726 89
all 727
imp 728 89
imp 507 372
imp 729 730
all 731
imp 732 89
imp 724 733
imp 734 89
imp 735 89
imp 720 736
imp 737 89
* 17 433
= 59 739
imp 740 89
all 741
imp 742 89
* 17 137
= 59 744
imp 745 89
all 746
imp 747 89
* 17 122
= 59 749
imp 750 89
all 751
imp 752 89
imp 748 753
imp 743 754
imp 738 755
all 756
all 757
all 758
all 759
all 760
imp 114 429
all 762
all 763
= 1 51
imp 249 765
imp 368 766
all 767
= 55 17
imp 769 89
all 770
imp 771 89
= 59 51
imp 773 89
all 774
imp 775 89
imp 249 776
imp 368 777
all 778
imp 779 89
imp 97 780
imp 781 89
imp 782 89
imp 772 783
imp 784 89
imp 768 785
all 786
all 787
= 316 69
imp 789 89
all 790
imp 791 89
imp 398 792
all 793
all 794
all 795
imp 368 765
imp 249 797
all 798
= 59 536
imp 800 89
all 801
imp 802 89
imp 803 368
imp 368 803
imp 805 89
imp 804 806
imp 807 89
imp 799 808
all 809
all 810
all 811
imp 372 765
imp 249 813
all 814
imp 803 249
imp 249 803
imp 817 89
imp 816 818
imp 819 89
imp 815 820
all 821
all 822
all 823
imp 398 89
imp 825 406
imp 826 792
imp 792 826
hyp
imp 792 406
imp 406 792
imp 831 89
imp 830 832
imp 372 797
all 834
imp 507 765
imp 249 836
all 837
= 59 156
imp 839 89
all 840
imp 841 89
imp 842 249
imp 249 842
imp 844 89
imp 843 845
imp 846 89
imp 838 847
all 848
spec 823 5 829
spec 849 1 850
spec 821 17 851
imp 765 89
= 1 137
imp 853 854
imp 507 855
s 51
+ 857 1
= 858 137
imp 859 89
all 860
imp 861 89
all 856
imp 863 89
imp 862 864
mp 863 829 829
intro 866
intro 867
mp 865 829 868
intro 869
dne 870
spec 856 1 871
mp 372 872 829
mp 853 873 829
subst 372 1 122 874 829
mp 494 829 875
intro 876
dne 877
intro 878
intro 879
gen 880
mp 835 852 881
mp 830 829 829
intro 883
intro 884
mp 833 882 885
intro 886
dne 887
mp 792 888 829
intro 889
intro 890
mp 828 829 891
= 469 5
imp 893 89
all 894
imp 895 89
= 1 69
* 1 17
= 70 898
spec 66 5 829
spec 899 1 900
refl 59
law 902
subst 897 59 64 901 903
= 469 17
imp 905 89
all 906
imp 907 89
= 469 69
imp 909 89
all 910
imp 911 89
imp 908 912
= 436 17
imp 914 89
all 915
imp 916 89
= 436 69
imp 918 89
all 919
imp 920 89
imp 917 921
all 922
spec 795 17 829
spec 923 1 924
spec 913 5 925
mp 825 829 829
mp 406 926 927
subst 896 64 59 904 928
mp 792 829 929
intro 930
= 469 158
imp 932 89
all 933
imp 934 89
imp 494 935
spec 923 5 924
spec 936 1 937
mp 398 938 829
mp 792 829 939
intro 940
mp 825 931 941
intro 942
dne 943
intro 944
mp 827 892 945
intro 946
intro 947
gen 948
gen 949
gen 950
intro 951
imp 753 249
imp 249 753
imp 954 89
imp 953 955
* 122 137
= 59 957
imp 958 89
all 959
imp 960 89
imp 961 368
imp 368 961
imp 963 89
imp 962 964
imp 965 89
imp 838 966
imp 842 372
imp 372 842
imp 969 89
imp 968 970
imp 971 89
imp 799 972
all 973
spec 811 5 829
spec 974 17 975
spec 967 1 976
mp 815 977 829
mp 953 829 829
intro 979
intro 980
mp 956 978 981
intro 982
dne 983
* 5 17
* 1 122
= 316 986
spec 66 17 829
spec 987 5 988
subst 429 69 985 989 829
mp 753 984 990
intro 991
mp 816 829 992
= 1 536
refl 69
law 995
subst 994 69 985 989 996
= 70 122
imp 998 89
all 999
imp 1000 89
= 70 158
imp 1002 89
all 1003
imp 1004 89
imp 1001 1005
spec 795 1 829
spec 794 5 1007
spec 1006 17 1008
mp 249 1009 829
subst 429 985 69 997 1010
intro 1011
mp 817 993 1012
intro 1013
intro 1014
gen 1015
gen 1016
gen 1017
mp 824 952 1018
intro 1019
* 17 51
spec 53 17 829
= 59 158
imp 1023 89
all 1024
imp 1025 89
imp 368 776
imp 249 1027
all 1028
imp 1029 89
imp 772 1030
imp 1031 89
imp 1032 89
imp 97 1033
imp 1034 89
= 55 122
imp 1036 89
all 1037
imp 1038 89
imp 372 776
imp 368 1040
all 1041
imp 1042 89
imp 1039 1043
imp 1044 89
imp 1045 89
imp 772 1046
imp 1047 89
= 59 594
imp 1049 89
all 1050
imp 1051 89
* 137 51
= 59 1053
imp 1054 89
all 1055
imp 1056 89
imp 1052 1057
imp 842 1058
imp 1048 1059
= 55 137
imp 1061 89
all 1062
imp 1063 89
imp 507 776
imp 372 1065
all 1066
imp 1067 89
imp 1064 1068
imp 1069 89
imp 1070 89
imp 1039 1071
imp 1072 89
= 59 1021
imp 1074 89
all 1075
imp 1076 89
imp 748 1077
imp 753 1078
imp 1073 1079
all 1080
imp 729 372
imp 507 1082
all 1083
imp 1084 89
imp 720 1085
imp 1086 89
imp 1087 89
imp 724 1088
imp 1089 89
imp 743 753
imp 748 1091
imp 1090 1092
all 1093
all 1094
spec 760 1 829
spec 759 5 1096
spec 1095 51 1097
spec 1081 17 1098
spec 1060 1 1099
spec 787 1 829
spec 786 5 1101
mp 799 1102 829
mp 1035 1100 1103
= 898 70
spec 1024 17 829
= 1 158
spec 987 1 988
refl 70
law 1109
subst 1107 70 898 1108 1110
mp 1105 1106 1111
intro 1112
mp 1026 1104 1113
mp 803 1114 829
subst 429 1021 17 1022 1115
intro 1116
mp 804 829 1117
= 70 137
imp 1119 89
all 1120
imp 1121 89
= 70 467
imp 1123 89
all 1124
imp 1125 89
imp 1122 1126
spec 794 17 1007
spec 1127 5 1128
mp 368 1129 829
intro 1130
mp 805 1118 1131
intro 1132
intro 1133
gen 1134
gen 1135
gen 1136
mp 812 1020 1137
intro 1138
= 469 536
imp 1140 89
all 1141
imp 1142 89
* 122 64
= 1144 69
spec 1141 64 829
* 137 985
= 1147 1
* 316 5
* 467 17
= 1150 898
refl 1149
law 1152
subst 1151 316 17 829 1153
= 1 1150
* 467 1
* 137 59
= 1156 1157
* 434 1
* 433 59
= 1159 1160
all 1161
spec 86 122 829
spec 1162 1 1163
spec 1158 5 1164
subst 1155 1149 1144 1165 1153
subst 1148 1149 69 1154 1166
mp 1145 1146 1167
intro 1168
mp 1143 829 1169
intro 1170
gen 1171
mp 397 829 1172
intro 1173
dne 1174
intro 1175
gen 1176
gen 1177
gen 1178
mp 796 1139 1179
intro 1180
spec 97 5 829
mp 772 829 1182
spec 97 1 829
mp 97 829 1184
spec 763 1 829
spec 762 51 1186
spec 834 1 829
mp 368 1188 829
mp 249 1189 829
mp 765 1187 1190
intro 1191
intro 1192
gen 1193
mp 779 1185 1194
intro 1195
mp 782 1183 1196
intro 1197
intro 1198
gen 1199
gen 1200
mp 788 1181 1201
intro 1202
spec 92 5 829
subst 406 5 1 829 1204
intro 1205
gen 1206
gen 1207
mp 764 1203 1208
intro 1209
imp 334 89
* 122 725
= 59 1212
imp 1213 89
all 1214
imp 1215 89
* 122 433
= 59 1217
imp 1218 89
all 1219
imp 1220 89
v n7
* 137 1222
= 59 1223
imp 1224 89
all 1225
imp 1226 89
* 137 725
= 59 1228
imp 1229 89
all 1230
imp 1231 89
imp 1232 249
imp 1227 1233
all 1234
imp 1235 89
imp 1221 1236
imp 1237 89
imp 1238 89
imp 1216 1239
imp 1240 89
imp 1241 89
all 1242
v n8
* 433 1244
= 59 1245
imp 1246 89
all 1247
imp 1248 89
imp 1249 373
all 1250
imp 1251 89
imp 249 1252
imp 1253 89
imp 1254 89
imp 1227 1255
imp 1256 89
imp 1257 89
all 1258
imp 1259 89
* 5 122
* 5 137
spec 695 1262 829
spec 1260 1261 1263
= 70 957
imp 1265 89
all 1266
imp 1267 89
= 316 1217
imp 1269 89
all 1270
imp 1271 89
= 316 1212
imp 1273 89
all 1274
imp 1275 89
mp 1238 829 829
intro 1277
intro 1278
mp 1240 829 1279
intro 1280
dne 1281
mp 1235 829 829
intro 1283
intro 1284
mp 1237 1282 1285
intro 1286
dne 1287
spec 1234 17 1288
= 739 739
spec 1274 433 829
refl 739
law 1292
mp 1290 1291 1293
intro 1294
mp 1276 1289 1295
= 744 744
spec 1270 137 829
refl 744
law 1299
mp 1297 1298 1300
intro 1301
mp 1272 1296 1302
* 137 433
= 316 1304
imp 1305 89
all 1306
imp 1307 89
= 70 1304
imp 1309 89
all 1310
imp 1311 89
imp 406 896
imp 494 1313
= 436 5
imp 1315 89
all 1316
imp 1317 89
imp 429 1318
imp 917 1319
all 1320
spec 700 17 829
spec 1321 5 1322
spec 1314 957 1323
= 316 1228
imp 1325 89
all 1326
imp 1327 89
= 316 1223
imp 1329 89
all 1330
imp 1331 89
* 433 1222
= 59 1333
imp 1334 89
all 1335
imp 1336 89
imp 1337 368
imp 1249 1338
= 70 1228
imp 1340 89
all 1341
imp 1342 89
all 1339
imp 1344 89
imp 1343 1345
= 70 1223
imp 1347 89
all 1348
imp 1349 89
imp 1346 89
imp 1351 89
imp 1350 1352
mp 1351 829 829
intro 1354
intro 1355
mp 1353 829 1356
intro 1357
dne 1358
mp 1344 829 829
intro 1360
intro 1361
mp 1346 1359 1362
intro 1363
dne 1364
spec 1339 17 1365
mp 1332 1366 829
mp 1328 1367 829
mp 398 1324 1368
* 433 725
= 59 1370
imp 1371 89
all 1372
imp 1373 89
* 433 17
* 1375 1
= 1376 434
imp 1377 89
all 1378
imp 1379 89
imp 429 1380
* 725 17
* 1382 1
* 725 5
= 1383 1384
imp 1385 89
all 1386
imp 1387 89
imp 429 1388
all 1389
spec 709 122 829
spec 1390 1 1391
spec 1381 137 1392
= 59 1222
imp 1394 89
all 1395
imp 1396 89
= 59 1244
imp 1398 89
all 1399
imp 1400 89
imp 1397 729
imp 1401 1402
= 436 725
imp 1404 89
all 1405
imp 1406 89
all 1403
imp 1408 89
imp 1407 1409
= 436 1222
imp 1411 89
all 1412
imp 1413 89
imp 1410 89
imp 1415 89
imp 1414 1416
mp 1415 829 829
intro 1418
intro 1419
mp 1417 829 1420
intro 1421
dne 1422
mp 1408 829 829
intro 1424
intro 1425
mp 1410 1423 1426
intro 1427
dne 1428
spec 1403 1 1429
= 1156 1223
imp 1431 89
all 1432
imp 1433 89
imp 647 89
= 137 0
imp 1436 89
imp 1380 429
imp 1437 1438
= 433 0
imp 1440 89
imp 1388 429
imp 1441 1442
all 1443
spec 715 122 829
spec 1444 1 1445
spec 1439 725 1446
mp 1435 1447 829
= 1 467
refl 316
law 1450
subst 1449 316 5 829 1451
mp 1350 829 829
intro 1453
intro 1454
mp 1353 829 1455
intro 1456
dne 1457
subst 1249 5 316 1452 1458
mp 1434 1448 1459
mp 1397 1430 1460
= 1156 1228
imp 1462 89
all 1463
imp 1464 89
spec 1439 433 1446
mp 1435 1466 829
mp 1343 829 829
intro 1468
intro 1469
mp 1346 1359 1470
intro 1471
dne 1472
subst 1337 5 316 1452 1473
mp 1465 1467 1474
mp 729 1461 1475
mp 507 1393 1476
subst 1374 316 5 829 1477
mp 1312 1369 1478
mp 1308 829 1479
intro 1480
gen 1481
mp 405 1303 1482
intro 1483
dne 1484
mp 1268 829 1485
intro 1486
gen 1487
mp 1243 1264 1488
intro 1489
dne 1490
mp 753 829 1491
intro 1492
= 1 749
= 986 0
refl 5
law 1496
subst 335 5 0 829 1497
spec 49 17 829
subst 1495 0 5 1498 1499
refl 985
law 1501
subst 1494 985 0 1500 1502
spec 102 1 829
subst 429 0 985 1503 1504
mp 753 829 1505
intro 1506
mp 1211 1493 1507
intro 1508
dne 1509
intro 1510
intro 1511
intro 1512
gen 1513
gen 1514
gen 1515
gen 1516
gen 1517
mp 761 1210 1518
intro 1519
spec 396 1 829
= 137 203
imp 1522 89
all 1523
spec 208 122 829
mp 1435 1525 829
= 158 17
* 158 203
= 1528 230
* 156 203
* 122 203
= 1530 1531
= 156 122
imp 1532 1533
* 433 122
* 1535 203
= 1536 231
= 1535 5
imp 1537 1538
all 1539
spec 239 158 829
spec 1540 17 1541
spec 1534 1 1542
* 156 1
= 1544 316
* 156 433
= 1546 1
* 594 5
* 433 137
* 1549 17
= 1550 1
* 1 433
= 436 1552
spec 66 137 829
spec 1553 17 1554
subst 1551 156 744 1555 829
* 5 957
= 1 1550
* 957 5
* 1304 17
= 1560 1
* 122 1262
* 137 739
= 1563 1
* 1261 137
* 744 1
* 17 469
= 1566 1567
* 158 1
* 122 59
= 1569 1570
all 1571
spec 86 5 829
spec 1572 122 1573
spec 1568 137 1574
* 158 137
= 1546 1552
* 1 137
= 469 1578
spec 66 122 829
spec 1579 5 1580
refl 1576
law 1582
subst 1577 158 1261 1581 1583
= 1 1546
* 137 70
= 1544 1586
spec 1162 5 1163
spec 1587 137 1588
subst 1585 1576 1562 1589 1583
subst 1564 1576 1565 1584 1590
subst 1564 1565 1557 1575 1591
* 122 467
* 137 1375
= 1594 469
spec 1553 5 1554
refl 1593
law 1597
subst 1595 467 1262 1596 1598
* 1304 1
* 137 436
= 1600 1601
spec 1162 137 1163
spec 1602 5 1603
subst 1561 1593 1562 1599 1604
subst 1561 1562 1557 1592 1605
= 1550 898
spec 1553 122 1554
refl 1548
law 1609
subst 1607 594 957 1608 1610
subst 1551 1559 1557 1606 1611
subst 1558 1548 1557 1612 1610
subst 1547 1565 1557 1575 1584
subst 1547 1557 1548 1613 1614
subst 1547 1548 744 1556 1615
subst 1545 137 203 829 1616
mp 1529 1543 1617
mp 1527 829 1618
intro 1619
gen 1620
mp 1524 1526 1621
intro 1622
dne 1623
mp 426 1521 1624
intro 1625
mp 398 829 1626
intro 1627
gen 1628
mp 705 829 1629
intro 1630
dne 1631
intro 1632
intro 1633
gen 1634
gen 1635
gen 1636
mp 716 1520 1637
intro 1638
* 594 1
= 1640 156
imp 1641 89
all 1642
imp 1643 89
spec 1642 1 829
= 1548 1
* 122 70
* 137 158
= 1648 469
refl 1647
law 1650
subst 1649 70 5 829 1651
* 1 749
= 1 1648
= 1648 1
* 122 898
* 137 1261
= 1657 1
* 1 536
* 5 594
= 1660 59
spec 1579 17 1580
refl 1659
law 1663
subst 1661 536 749 1662 1664
* 986 17
* 1262 1
* 5 469
= 1667 1668
spec 86 1 829
spec 85 122 1670
spec 1669 17 1671
* 316 17
* 467 122
= 1674 986
spec 1579 1 1580
refl 1673
law 1677
subst 1675 316 986 1676 1678
= 1 1674
spec 1158 17 1164
subst 1680 1673 1656 1681 1678
subst 1658 1673 1666 1679 1682
subst 1658 1666 1659 1672 1683
subst 1658 1659 1653 1665 1684
subst 1649 70 898 1108 1651
subst 1655 1656 1653 1685 1686
subst 1654 1647 1653 1687 1651
* 749 1
= 1559 1
* 17 986
= 1562 1
* 898 122
* 1261 1
* 5 316
= 1694 1695
spec 85 17 1670
spec 1696 122 1697
* 70 122
= 1576 1578
refl 1699
law 1701
subst 1700 70 898 1108 1702
= 1 1576
all 1158
spec 86 17 829
spec 1705 1 1706
spec 1571 122 1707
subst 1704 1699 1691 1708 1702
subst 1692 1699 1693 1703 1709
subst 1692 1693 1653 1698 1710
* 17 316
= 1593 316
refl 1712
law 1714
subst 1713 316 986 1676 1715
* 957 1
* 122 469
= 1717 1718
spec 1705 122 1706
spec 1719 1 1720
subst 1690 1712 1691 1716 1721
subst 1690 1691 1653 1711 1722
= 1548 64
refl 702
law 1725
subst 1724 536 749 1662 1726
subst 1646 1689 1653 1723 1727
subst 1646 1653 1647 1688 1728
subst 1646 1647 158 1652 1729
mp 703 1645 1730
intro 1731
mp 1644 829 1732
intro 1733
gen 1734
mp 428 829 1735
intro 1736
dne 1737
intro 1738
gen 1739
gen 1740
gen 1741
mp 710 1639 1742
intro 1743
= 436 122
imp 1745 89
all 1746
imp 1747 89
= 1157 17
spec 1746 59 829
* 433 69
= 1751 1
* 1375 5
= 1753 1
= 1753 64
refl 1156
law 1756
subst 1755 467 122 829 1757
subst 1754 316 17 829 1758
= 1 1753
* 433 70
= 1376 1761
* 1384 1
* 725 59
= 1763 1764
all 1765
spec 86 137 829
spec 1766 5 1767
spec 1762 1 1768
subst 1760 1156 1157 1769 1757
subst 1752 1156 17 1759 1770
mp 1749 1750 1771
intro 1772
mp 1748 829 1773
intro 1774
gen 1775
mp 397 829 1776
intro 1777
dne 1778
mp 908 829 1779
intro 1780
gen 1781
mp 397 829 1782
intro 1783
dne 1784
intro 1785
intro 1786
gen 1787
gen 1788
gen 1789
mp 701 1744 1790
intro 1791
= 25 17
imp 1793 89
all 1794
imp 1795 89
= 123 122
imp 1797 89
all 1798
imp 1799 89
imp 507 373
all 1801
imp 1802 89
imp 249 1803
imp 1804 89
imp 1805 89
imp 372 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
imp 1800 1811
= 25 137
imp 1813 89
all 1814
imp 1815 89
imp 1816 690
all 1817
spec 693 5 829
spec 1818 5 1819
spec 1812 1 1820
spec 107 5 829
mp 1796 1821 1822
gen 1823
gen 1824
mp 696 1792 1825
intro 1826
= 25 272
imp 1828 89
all 1829
imp 1830 89
imp 1831 690
all 1832
all 1833
imp 693 1834
all 1835
= 25 0
imp 1837 89
all 1838
imp 1839 89
imp 1840 690
all 1841
all 1842
ind 693
imp 368 250
all 1845
imp 1846 89
imp 92 1847
imp 1848 89
imp 1849 89
imp 249 1850
imp 1851 89
spec 688 1 829
= 70 17
imp 1854 89
all 1855
imp 1856 89
imp 368 368
imp 249 1858
all 1859
imp 1860 89
imp 1857 1861
imp 1862 89
imp 1863 89
imp 429 1864
imp 1865 89
spec 244 5 829
mp 1840 1867 829
subst 335 5 0 1868 1497
spec 258 1 829
subst 1866 0 5 1869 1870
mp 1852 1853 1871
intro 1872
intro 1873
gen 1874
gen 1875
mp 1843 1844 1876
= 1 5
imp 309 1878
= 317 17
imp 1880 89
all 1881
imp 1882 89
imp 1883 89
imp 294 1884
imp 1885 89
imp 315 1886
imp 1887 89
imp 1879 1888
imp 1889 89
imp 1890 89
all 1891
spec 360 1 829
spec 359 5 1893
imp 677 89
all 1895
imp 1896 89
imp 524 89
all 1898
= 8 137
imp 1900 89
all 1901
imp 1902 89
= 25 433
imp 1904 89
all 1905
imp 1906 89
imp 1907 690
= 25 725
imp 1909 89
all 1910
imp 1911 89
imp 1912 690
all 1913
spec 1914 1 829
spec 1908 17 1915
= 7 567
imp 1917 89
all 1918
imp 1919 89
spec 363 1 829
spec 362 122 1921
= 123 567
imp 1923 89
all 1924
imp 1925 89
= 138 5
imp 1927 89
all 1928
imp 1929 89
imp 1930 196
imp 657 1931
= 589 17
imp 1933 89
all 1934
imp 1935 89
= 589 5
imp 1937 89
all 1938
imp 1939 89
imp 118 1940
imp 1936 1941
all 1942
spec 135 203 829
spec 1943 17 1944
spec 1932 272 1945
mp 1887 829 829
intro 1947
intro 1948
mp 1889 829 1949
intro 1950
dne 1951
= 0 17
imp 1953 89
= 2 122
imp 1955 89
all 1956
imp 1957 89
= 0 1
imp 1959 89
imp 1960 264
imp 112 1961
spec 220 0 829
spec 1962 17 1963
spec 112 17 829
mp 1958 1964 1965
refl 0
law 1967
subst 201 0 17 829 1968
mp 309 829 1969
intro 1970
mp 1954 1966 1971
mp 315 1952 1972
mp 294 829 829
intro 1974
intro 1975
mp 1885 1973 1976
intro 1977
dne 1978
mp 294 1946 1979
mp 1926 1980 829
mp 1920 1922 1981
mp 1903 1916 1982
imp 729 508
all 1984
imp 1985 89
imp 372 1986
imp 1987 89
imp 1988 89
imp 507 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
spec 1992 1 829
= 17 122
imp 1436 1996
= 260 433
imp 1998 89
all 1999
imp 2000 89
+ 436 122
= 2002 137
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
imp 593 2007
imp 2008 89
imp 2001 2009
imp 2010 89
imp 1997 2011
imp 2012 89
imp 729 249
imp 372 2014
all 2015
imp 2016 89
imp 507 2017
imp 2018 89
imp 2019 89
imp 368 2020
imp 2021 89
imp 2022 1991
imp 2013 2023
= 5 137
imp 1440 2025
= 260 725
imp 2027 89
all 2028
imp 2029 89
= 179 725
imp 2031 89
all 2032
imp 2033 89
* 725 1
+ 2035 17
= 2036 433
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
imp 2034 2041
imp 2042 89
imp 2030 2043
imp 2044 89
imp 2026 2045
imp 2046 89
imp 1397 249
imp 368 2048
all 2049
imp 2050 89
imp 729 2051
imp 2052 89
imp 2053 89
imp 249 2054
imp 2055 89
imp 1397 2014
all 2057
imp 2058 89
imp 507 2059
imp 2060 89
imp 2061 89
imp 729 2062
imp 2063 89
imp 2056 2064
imp 2047 2065
all 2066
= 725 0
imp 2068 648
= 260 1222
imp 2070 89
all 2071
imp 2072 89
= 179 1222
imp 2074 89
all 2075
imp 2076 89
* 1222 1
+ 2078 17
= 2079 122
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
imp 2077 2084
imp 2085 89
imp 2073 2086
imp 2087 89
imp 2069 2088
imp 2089 89
imp 1401 249
imp 368 2091
all 2092
imp 2093 89
imp 1397 2094
imp 2095 89
imp 2096 89
imp 249 2097
imp 2098 89
imp 1401 382
all 2100
imp 2101 89
imp 368 2102
imp 2103 89
imp 2104 89
imp 1397 2105
imp 2106 89
imp 2099 2107
imp 2090 2108
all 2109
all 2110
spec 682 122 829
spec 2111 17 2112
spec 2067 5 2113
spec 2024 1 2114
mp 669 2115 829
mp 524 2116 829
mp 677 1995 2117
intro 2118
mp 1994 829 2119
intro 2120
gen 2121
mp 1899 1983 2122
intro 2123
dne 2124
mp 1897 829 2125
intro 2126
gen 2127
mp 1892 1894 2128
intro 2129
dne 2130
mp 690 829 2131
intro 2132
subst 1866 0 5 1498 1870
mp 1852 1853 2134
intro 2135
mp 690 829 2136
intro 2137
mp 1211 2133 2138
intro 2139
dne 2140
intro 2141
gen 2142
gen 2143
intro 2144
gen 2145
mp 1836 1877 2146
mp 694 1827 2147
intro 2148
imp 507 2014
all 2150
imp 2151 89
imp 507 2152
imp 2153 89
imp 2154 89
imp 372 2155
imp 2156 89
imp 2157 1991
imp 729 373
all 2159
imp 2160 89
imp 249 2161
imp 2162 89
imp 2163 89
imp 507 2164
imp 2165 89
imp 368 2014
all 2167
imp 2168 89
imp 507 2169
imp 2170 89
imp 2171 89
imp 249 2172
imp 2173 89
imp 2166 2174
all 2175
spec 393 17 829
spec 2176 122 2177
spec 2158 1 2178
+ 137 436
= 445 2180
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
+ 137 1384
+ 433 2035
= 2188 2189
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
imp 2022 2157
imp 2196 2197
* 1222 5
+ 433 2199
+ 122 2078
= 2200 2201
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
imp 507 2048
all 2209
imp 2210 89
imp 729 2211
imp 2212 89
imp 2213 89
imp 372 2214
imp 2215 89
imp 2216 2056
imp 2208 2217
all 2218
* 1244 5
+ 137 2220
* 1244 1
+ 122 2222
= 2221 2223
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
imp 372 2091
all 2231
imp 2232 89
imp 1397 2233
imp 2234 89
imp 2235 89
imp 368 2236
imp 2237 89
imp 2238 2099
imp 2230 2239
all 2240
all 2241
spec 529 122 829
spec 2242 5 2243
spec 2219 17 2244
spec 2198 1 2245
imp 1436 310
+ 436 5
= 2248 137
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
imp 603 2253
imp 2254 89
imp 2001 2255
imp 2256 89
imp 2247 2257
imp 2258 89
+ 17 1384
= 2260 2189
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 2259 2267
imp 334 854
= 345 433
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
imp 344 2274
imp 2275 89
imp 340 2276
imp 2277 89
imp 2269 2278
imp 2279 89
+ 725 316
= 417 2281
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
imp 2280 2288
all 2289
spec 645 17 829
spec 2290 122 2291
spec 2268 5 2292
mp 669 2293 829
mp 2187 2246 2294
mp 524 2295 829
mp 516 2179 2296
intro 2297
intro 2298
gen 2299
gen 2300
gen 2301
gen 2302
mp 683 2149 2303
intro 2304
imp 309 201
+ 158 1
= 2307 137
imp 2308 89
imp 535 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
imp 315 2314
imp 2315 89
imp 2306 2316
imp 2317 89
imp 2318 89
all 2319
= 295 433
imp 2321 89
imp 294 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
imp 340 2327
imp 2328 89
imp 554 2329
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
spec 562 17 829
spec 2334 5 2335
+ 433 469
= 468 2337
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
spec 2342 1 829
+ 5 70
* 17 0
+ 122 2347
= 2346 2348
spec 637 0 829
= 417 1
+ 158 17
= 2352 1
* 122 0
+ 137 2354
= 1 2355
= 2355 1
+ 122 0
add0 122
law 2359
= 2355 138
mul0 17
law 2362
refl 2348
law 2364
subst 2361 2347 0 2363 2365
subst 2357 2358 122 2360 2366
subst 2356 2348 122 2367 2365
= 5 122
imp 309 2369
= 179 122
imp 2371 89
all 2372
imp 2373 89
+ 316 17
= 2375 137
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
imp 2374 2380
imp 2381 89
imp 315 2382
imp 2383 89
imp 2370 2384
imp 2385 89
imp 647 334
= 157 433
imp 2388 89
imp 603 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
imp 653 2394
imp 2395 89
imp 2387 2396
imp 2397 89
imp 647 854
+ 469 5
= 2400 433
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
imp 535 2405
imp 2406 89
imp 653 2407
imp 2408 89
imp 2399 2409
imp 2410 89
imp 2411 2308
imp 2398 2412
imp 1436 334
= 7 725
imp 2415 89
all 2416
imp 2417 89
+ 1375 1
= 2419 725
imp 2420 89
imp 2418 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
imp 2001 2426
imp 2427 89
imp 2414 2428
imp 2429 89
= 1 433
imp 1436 2431
= 2248 725
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
imp 603 2437
imp 2438 89
imp 2001 2439
imp 2440 89
imp 2432 2441
imp 2442 89
imp 2443 605
imp 2430 2444
all 2445
= 537 1222
imp 2447 89
imp 535 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
imp 315 2453
imp 2454 89
imp 531 2455
imp 2456 89
= 1 725
imp 309 2458
= 317 1222
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
imp 294 2464
imp 2465 89
imp 315 2466
imp 2467 89
imp 2459 2468
imp 2469 89
= 295 725
imp 2470 2471
imp 2457 2472
all 2473
all 2474
spec 633 122 829
spec 2475 17 2476
spec 2446 1 2477
spec 2413 5 2478
mp 2318 2479 829
mp 2386 2480 829
subst 2353 122 2348 2368 2481
+ 898 5
= 1 2352
= 2352 42
refl 345
law 2486
subst 2485 70 898 1108 2487
subst 2484 345 2483 2488 2487
+ 5 898
= 25 42
spec 15 5 829
spec 2491 898 2492
= 417 25
refl 2346
law 2495
subst 2494 70 898 1108 2496
subst 2351 2490 2483 2493 2497
subst 2351 2483 345 2489 2498
subst 2351 345 2348 2482 2499
mp 2349 2350 2500
intro 2501
mp 639 2345 2502
intro 2503
mp 2344 829 2504
intro 2505
gen 2506
mp 2320 2336 2507
intro 2508
dne 2509
intro 2510
gen 2511
gen 2512
gen 2513
mp 646 2305 2514
intro 2515
imp 647 309
+ 594 1
= 2518 433
imp 2519 89
imp 603 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 653 2525
imp 2526 89
imp 2517 2527
imp 2528 89
imp 2411 541
imp 2529 2530
imp 653 2531
imp 2443 608
imp 2430 2533
imp 2001 2534
all 2535
imp 2471 89
imp 294 2537
imp 2538 89
imp 2470 2539
imp 2457 2540
imp 315 2541
all 2542
all 2543
spec 627 122 829
spec 2544 17 2545
spec 2536 5 2546
spec 2532 1 2547
mp 315 2548 1972
mp 548 2549 829
mp 328 2550 829
mp 296 829 829
intro 2552
intro 2553
mp 298 2551 2554
intro 2555
dne 2556
mp 296 829 2557
intro 2558
+ 536 5
= 2560 1
mp 311 829 829
intro 2562
intro 2563
mp 327 829 2564
intro 2565
dne 2566
mp 309 2567 829
spec 3 1 829
= 2560 13
= 536 1
* 0 5
spec 49 5 829
= 536 898
subst 2574 17 0 829 996
subst 2571 2572 0 2573 2575
refl 295
law 2577
subst 2570 69 0 2576 2578
subst 2561 2 1 2569 2579
subst 2561 1 122 2568 2580
mp 296 829 2581
intro 2582
mp 711 2559 2583
intro 2584
dne 2585
intro 2586
intro 2587
gen 2588
gen 2589
gen 2590
gen 2591
mp 634 2516 2592
intro 2593
mp 545 829 829
intro 2595
intro 2596
mp 547 829 2597
intro 2598
dne 2599
mp 315 2600 829
= 2560 137
imp 2602 89
imp 657 2603
imp 2604 89
= 658 433
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
imp 657 2610
imp 2611 89
imp 593 2607
imp 2613 89
+ 1549 1
= 2615 725
imp 2616 89
imp 2418 2617
imp 2618 89
= 122 1
imp 648 89
imp 2620 2621
= 179 433
imp 2623 89
all 2624
imp 2625 89
+ 594 5
= 2627 433
imp 2628 89
imp 2626 2629
imp 2630 89
= 589 725
imp 2632 89
all 2633
imp 2634 89
+ 1549 17
= 2636 725
imp 2637 89
imp 2635 2638
imp 2639 89
+ 434 1
= 2641 725
imp 2642 89
imp 2418 2643
imp 2644 89
= 137 5
imp 2646 611
imp 2647 89
imp 2645 2648
imp 2640 2649
= 568 1222
imp 2651 89
all 2652
imp 2653 89
* 725 433
+ 2655 122
= 2656 1222
imp 2657 89
imp 2654 2658
imp 2659 89
= 7 1222
imp 2661 89
all 2662
imp 2663 89
+ 1384 1
= 2665 1222
imp 2666 89
imp 2664 2667
imp 2668 89
= 433 5
imp 2620 89
imp 2670 2671
imp 2672 89
imp 2669 2673
imp 2660 2674
all 2675
= 589 1244
imp 2677 89
all 2678
imp 2679 89
* 1222 725
+ 2681 17
= 2682 1244
imp 2683 89
imp 2680 2684
imp 2685 89
= 7 1244
imp 2687 89
all 2688
imp 2689 89
+ 2199 1
= 2691 1244
imp 2692 89
imp 2690 2693
imp 2694 89
= 725 5
imp 2696 611
imp 2697 89
imp 2695 2698
imp 2686 2699
all 2700
all 2701
v n9
= 589 2703
imp 2704 89
all 2705
imp 2706 89
* 1244 122
+ 2708 17
= 2709 2703
imp 2710 89
imp 2707 2711
imp 2712 89
= 7 2703
imp 2714 89
all 2715
imp 2716 89
+ 2220 1
= 2718 2703
imp 2719 89
imp 2717 2720
imp 2721 89
imp 2722 613
imp 2713 2723
all 2724
all 2725
all 2726
v n10
= 595 2728
imp 2729 89
imp 593 2730
imp 2731 89
= 604 2728
imp 2733 89
imp 603 2734
imp 2735 89
imp 2736 613
imp 2732 2737
all 2738
all 2739
all 2740
all 2741
spec 620 433 829
spec 2742 137 2743
spec 2727 122 2744
spec 2702 5 2745
spec 2676 1 2746
spec 2650 17 2747
mp 2631 2748 829
mp 2614 2749 829
mp 648 829 829
intro 2751
intro 2752
mp 2622 2750 2753
intro 2754
dne 2755
subst 2619 5 17 2756 829
intro 2757
mp 593 829 829
mp 2606 2759 829
intro 2760
mp 2614 2758 2761
mp 599 829 2762
intro 2763
gen 2764
mp 2608 829 2765
intro 2766
dne 2767
intro 2768
mp 2609 829 829
intro 2770
intro 2771
mp 2611 829 2772
intro 2773
dne 2774
mp 2609 2769 2775
intro 2776
mp 657 829 829
intro 2778
intro 2779
mp 2611 829 2780
intro 2781
dne 2782
mp 657 2777 2783
intro 2784
imp 647 2025
imp 653 2612
imp 2787 89
imp 2786 2788
mp 2787 829 829
intro 2790
intro 2791
mp 2789 829 2792
intro 2793
dne 2794
mp 653 2795 829
mp 2612 2785 2796
intro 2797
mp 538 829 829
intro 2799
intro 2800
mp 540 829 2801
intro 2802
dne 2803
mp 538 2798 2804
intro 2805
mp 535 829 829
intro 2807
intro 2808
mp 540 829 2809
intro 2810
dne 2811
mp 535 2806 2812
intro 2813
mp 541 2814 829
mp 2605 829 2815
intro 2816
gen 2817
mp 543 2601 2818
intro 2819
dne 2820
intro 2821
intro 2822
intro 2823
gen 2824
gen 2825
gen 2826
gen 2827
mp 628 2594 2828
intro 2829
= 433 203
imp 2831 89
all 2832
spec 265 137 829
= 260 272
imp 2835 89
all 2836
imp 2837 89
= 260 567
imp 2839 89
all 2840
imp 2841 89
= 568 5
imp 2843 89
all 2844
imp 2845 89
imp 2846 264
imp 2842 2847
imp 118 264
imp 340 2849
all 2850
spec 135 51 829
spec 2851 178 2852
spec 2848 137 2853
imp 112 270
spec 185 0 829
spec 2855 17 2856
mp 1958 2857 1965
mp 2838 2854 2858
intro 2759
intro 2860
mp 598 829 2861
intro 2862
dne 2863
mp 593 2859 2864
mp 2001 2834 2865
= 137 17
imp 609 89
imp 2867 2868
imp 2869 89
= 568 6
imp 2871 89
all 2872
imp 2873 89
* 203 137
+ 2875 122
= 2876 725
imp 2877 89
imp 2874 2878
imp 2879 89
* 203 17
+ 2881 5
= 2882 725
imp 2883 89
imp 183 2884
imp 2885 89
= 123 433
imp 2887 89
all 2888
imp 2889 89
+ 433 1
= 2891 122
imp 2892 89
all 2893
imp 2894 89
+ 725 1
= 2896 5
imp 2897 89
all 2898
imp 2899 89
= 8 725
imp 2901 89
all 2902
imp 2903 89
= 433 1
imp 2904 2905
imp 2900 2906
spec 224 137 829
spec 2907 17 2908
= 589 178
imp 2910 89
all 2911
imp 2912 89
* 6 122
+ 2914 17
= 2915 1222
+ 58 137
= 2917 1222
imp 2918 1903
imp 2916 2919
imp 2913 2920
= 568 272
imp 2922 89
all 2923
imp 2924 89
* 178 5
+ 2926 122
= 2927 1244
* 178 1
+ 2929 433
= 2930 1244
imp 2931 214
imp 2928 2932
imp 2925 2933
all 2934
+ 569 1
= 2936 567
imp 2937 89
all 2938
imp 2939 89
* 272 5
+ 2941 137
= 2942 2703
+ 277 17
= 2944 2703
imp 2945 214
imp 2943 2946
imp 2940 2947
all 2948
all 2949
= 575 2728
= 578 2728
imp 2952 214
imp 2951 2953
imp 573 2954
all 2955
all 2956
all 2957
v n11
= 575 2959
= 578 2959
imp 2961 214
imp 2960 2962
imp 573 2963
all 2964
all 2965
all 2966
all 2967
spec 587 725 829
spec 2968 1 2969
spec 2958 5 2970
spec 2950 122 2971
spec 2935 17 2972
spec 2921 137 2973
mp 183 2974 829
mp 2883 2975 829
mp 2877 2976 829
mp 2895 2909 2977
= 2936 178
imp 2979 89
all 2980
imp 2981 89
* 6 433
+ 2983 137
= 2984 1222
+ 58 17
= 2986 1222
imp 2987 2904
imp 2985 2988
imp 2982 2989
s 725
+ 2991 1
= 2992 272
imp 2993 89
all 2994
imp 2995 89
+ 2926 433
= 2997 1244
+ 2929 122
= 2999 1244
imp 3000 214
imp 2998 3001
imp 2996 3002
all 3003
s 1222
+ 3005 1
= 3006 567
imp 3007 89
all 3008
imp 3009 89
+ 2941 725
= 3011 2703
imp 3012 2946
imp 3010 3013
all 3014
all 3015
spec 2958 122 2970
spec 3016 5 3017
spec 3004 137 3018
spec 2990 17 3019
mp 2874 3020 829
mp 2877 3021 829
mp 2883 3022 829
mp 2890 2978 3023
mp 2867 829 3024
+ 2875 5
= 2876 3026
+ 1 137
= 3028 42
imp 3029 2867
+ 1 433
= 3031 13
imp 3032 2670
all 3033
spec 46 122 829
spec 3034 5 3035
spec 3030 2875 3036
= 2984 1
= 1222 1
= 2915 2986
refl 137
law 3041
subst 2431 137 17 3024 3042
refl 2882
law 3044
subst 3040 17 137 3043 3045
= 1 2915
subst 3047 2882 725 829 3045
subst 3039 2882 3026 3046 3048
subst 3038 725 3026 3049 829
mp 3027 3037 3050
mp 609 3025 3051
intro 3052
intro 3053
mp 2883 829 829
intro 3055
intro 3056
mp 2885 829 3057
intro 3058
dne 3059
mp 2883 3054 3060
intro 3061
mp 183 829 829
intro 3063
intro 3064
mp 2885 829 3065
intro 3066
dne 3067
mp 183 3062 3068
intro 3069
+ 986 17
= 3071 1222
imp 3072 89
imp 1940 3073
imp 3074 89
subst 3075 433 203 829 829
mp 2886 3070 3076
intro 3077
mp 2877 829 829
intro 3079
intro 3080
mp 2879 829 3081
intro 3082
dne 3083
mp 2877 3078 3084
intro 3085
mp 2874 829 829
intro 3087
intro 3088
mp 2879 829 3089
intro 3090
dne 3091
mp 2874 3086 3092
intro 3093
= 2936 5
imp 3095 89
all 3096
imp 3097 89
+ 1552 137
= 3099 1222
imp 3100 89
imp 3098 3101
imp 3102 89
subst 3103 433 203 829 829
mp 2880 3094 3104
mp 2870 829 3105
intro 3106
gen 3107
mp 2833 2866 3108
intro 3109
dne 3110
intro 3111
intro 3112
gen 3113
gen 3114
gen 3115
gen 3116
gen 3117
gen 3118
mp 621 2830 3119
intro 3120
* 569 17
+ 3122 137
s 3123
+ 3124 1
= 3125 3123
imp 3126 89
all 3127
imp 3128 89
spec 191 575 829
* 569 5
+ 3131 122
+ 3132 1
= 3133 3123
imp 3134 89
all 3135
imp 3136 89
= 3125 3132
imp 3138 89
all 3139
imp 3140 89
* 2991 122
+ 3142 433
s 3143
+ 3144 1
* 2991 17
+ 3146 137
= 3145 3147
imp 3148 89
all 3149
imp 3150 89
+ 3147 1
= 3152 5
imp 3153 89
all 3154
imp 3155 89
= 3145 5
imp 3157 89
all 3158
imp 3159 89
imp 3156 3160
imp 3151 3161
* 3005 137
+ 3163 725
s 3164
+ 3165 1
= 3166 17
imp 3167 89
all 3168
imp 3169 89
= 3166 5
imp 3171 89
all 3172
imp 3173 89
imp 118 3174
imp 3170 3175
all 3176
s 575
spec 135 3178 829
spec 3177 578 3179
spec 3162 575 3180
+ 3122 569
+ 3182 1
= 3183 3132
imp 3184 89
all 3185
imp 3186 89
= 3125 3182
imp 3188 89
all 3189
imp 3190 89
+ 3142 2991
= 3145 3192
imp 3193 89
all 3194
imp 3195 89
+ 3192 1
= 3197 5
imp 3198 89
all 3199
imp 3200 89
imp 3201 3160
imp 3196 3202
+ 574 567
spec 3177 3204 3179
spec 3203 578 3205
+ 3122 567
+ 3207 1
= 3208 3182
imp 3209 89
all 3210
imp 3211 89
= 3125 3207
imp 3213 89
all 3214
imp 3215 89
+ 3142 569
= 3145 3217
imp 3218 89
all 3219
imp 3220 89
+ 3217 1
= 3222 5
imp 3223 89
all 3224
imp 3225 89
imp 3226 3160
imp 3221 3227
+ 574 272
spec 3177 3229 3179
spec 3228 3204 3230
= 3178 3229
= 3124 1
imp 3233 3160
spec 120 3178 829
spec 3234 3229 3235
= 1 3207
addS 574 122
law 3238
refl 3229
law 3240
subst 3237 3229 3178 3239 3241
mp 3232 3236 3242
mp 3216 3231 3243
+ 3122 1
= 3245 3122
imp 3246 89
all 3247
imp 3248 89
+ 3142 1
= 3250 3142
imp 3251 89
all 3252
imp 3253 89
+ 3142 5
= 3222 3255
imp 3256 89
all 3257
imp 3258 89
imp 3098 3259
imp 3254 3260
+ 3163 1
= 3262 3163
imp 3263 89
all 3264
imp 3265 89
+ 3163 17
+ 3267 1
+ 3163 5
= 3268 3269
imp 3270 89
all 3271
imp 3272 89
imp 118 3273
imp 3266 3274
all 3275
s 1244
* 3277 433
+ 3278 1
= 3279 122
imp 3280 89
all 3281
imp 3282 89
+ 3278 17
+ 3284 1
= 3285 145
imp 3286 89
all 3287
imp 3288 89
imp 118 3289
imp 3283 3290
all 3291
all 3292
spec 154 574 829
spec 3293 574 3294
spec 3276 272 3295
spec 3261 567 3296
spec 107 574 829
mp 3249 3297 3298
mp 573 3299 829
mp 3212 3244 3300
mp 3191 3206 3301
+ 3131 1
= 3303 3132
imp 3304 89
all 3305
imp 3306 89
= 3183 3131
imp 3308 89
all 3309
imp 3310 89
= 3197 3146
imp 3312 89
all 3313
imp 3314 89
+ 3146 1
= 3316 5
imp 3317 89
all 3318
imp 3319 89
imp 3320 3201
imp 3315 3321
+ 3163 3005
+ 3323 1
= 3324 17
imp 3325 89
all 3326
imp 3327 89
= 3324 5
imp 3329 89
all 3330
imp 3331 89
imp 118 3332
imp 3328 3333
all 3334
spec 135 3204 829
spec 3335 577 3336
spec 3322 578 3337
* 569 178
+ 3339 1
= 3340 3131
imp 3341 89
all 3342
imp 3343 89
= 3183 3339
imp 3345 89
all 3346
imp 3347 89
* 2991 272
= 3197 3349
imp 3350 89
all 3351
imp 3352 89
+ 3349 1
= 3354 5
imp 3355 89
all 3356
imp 3357 89
imp 3358 3201
imp 3353 3359
* 567 6
spec 3335 3361 3336
spec 3360 577 3362
= 3204 3361
= 3182 1
imp 3365 3201
spec 120 3204 829
spec 3366 3361 3367
= 1 3339
mulS 567 5
law 3370
refl 3361
law 3372
subst 3369 3361 3204 3371 3373
mp 3364 3368 3374
mp 3348 3363 3375
= 2936 569
imp 3377 89
all 3378
imp 3379 89
= 2992 2991
imp 3381 89
all 3382
imp 3383 89
* 2991 5
= 3354 3385
imp 3386 89
all 3387
imp 3388 89
imp 1940 3389
imp 3384 3390
= 3006 3005
imp 3392 89
all 3393
imp 3394 89
* 3005 17
+ 3396 1
* 3005 5
= 3397 3398
imp 3399 89
all 3400
imp 3401 89
imp 118 3402
imp 3395 3403
all 3404
+ 3277 1
= 3406 122
imp 3407 89
all 3408
imp 3409 89
* 3277 17
+ 3411 1
= 3412 158
imp 3413 89
all 3414
imp 3415 89
imp 118 3416
imp 3410 3417
all 3418
all 3419
spec 167 567 829
spec 3420 567 3421
spec 3405 6 3422
spec 3391 1 3423
spec 107 567 829
mp 3380 3424 3425
mp 196 3426 829
mp 3344 3376 3427
mp 3311 3338 3428
= 578 578
spec 3305 17 829
refl 578
law 3432
mp 3430 3431 3433
intro 3434
mp 3307 3429 3435
mp 3187 3302 3436
mp 3141 3181 3437
= 578 575
= 3132 1
imp 3440 3156
spec 120 578 829
spec 3441 575 3442
= 1 3123
refl 575
law 3445
subst 3444 575 433 829 3446
subst 3440 433 575 3447 829
mp 3439 3443 3448
mp 3137 3438 3449
mp 3129 3130 3450
intro 3451
imp 214 89
spec 565 1 829
spec 564 5 3454
mp 3453 3455 829
mp 196 3452 3456
intro 3457
dne 3458
intro 3459
intro 3460
intro 3461
gen 3462
gen 3463
gen 3464
gen 3465
gen 3466
gen 3467
mp 588 3121 3468
intro 3469
imp 1878 89
spec 220 1 829
spec 219 5 3472
imp 131 89
= 8 122
imp 3475 89
all 3476
imp 3477 89
imp 3474 3478
spec 216 5 829
spec 3479 1 3480
mp 210 3481 829
mp 214 3473 3482
imp 610 131
spec 120 5 829
spec 3484 1 3485
refl 1
law 3487
subst 1878 1 5 829 3488
mp 114 3486 3489
mp 118 829 3490
intro 3491
mp 3471 3483 3492
intro 3493
gen 3494
gen 3495
mp 566 3470 3496
intro 3497
= 295 137
imp 3499 89
imp 294 3500
imp 3501 89
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
all 3506
imp 3507 89
imp 264 3508
spec 307 5 829
spec 3509 1 3510
spec 1962 1 1963
spec 112 1 829
mp 112 3512 3513
subst 201 0 1 829 1968
mp 201 829 3515
intro 3516
mp 1960 3514 3517
mp 264 3511 3518
imp 2320 89
imp 647 201
imp 608 89
all 3522
imp 3523 89
imp 653 3524
imp 3525 89
imp 3521 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
spec 3529 5 829
imp 541 2529
imp 608 2430
all 3534
imp 2539 2457
all 3536
all 3537
spec 552 122 829
spec 3538 17 3539
spec 3535 5 3540
spec 3533 1 3541
mp 299 3542 829
mp 548 3532 3543
intro 3544
mp 3531 829 3545
intro 3546
gen 3547
mp 301 829 3548
intro 3549
dne 3550
mp 3520 829 3551
intro 3552
gen 3553
mp 304 3519 3554
intro 3555
dne 3556
mp 561 829 3557
intro 3558
= 0 0
imp 201 3560
* 5 0
+ 3562 1
= 3563 17
imp 3564 89
imp 344 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
imp 264 3570
imp 3571 89
imp 3561 3572
imp 3573 89
spec 559 0 829
intro 1968
mp 3561 829 3576
imp 264 1960
spec 199 0 829
spec 3578 1 3579
mp 264 3580 829
subst 1878 1 0 829 3488
mp 1959 3581 3582
intro 3583
dne 3584
intro 3585
mp 3571 3577 3586
intro 3587
mp 3574 3575 3588
intro 3589
mp 561 829 3590
intro 3591
mp 202 3559 3592
intro 3593
dne 3594
gen 3595
gen 3596
mp 563 3498 3597
intro 3598
spec 3578 17 3579
= 260 178
imp 3601 89
all 3602
imp 3603 89
imp 196 264
imp 3604 3605
spec 2851 203 2852
spec 3606 17 3607
spec 2855 1 2856
mp 112 3609 3513
mp 270 3608 3610
mp 298 829 1976
intro 3612
dne 3613
mp 294 3611 3614
mp 315 3600 3615
refl 17
law 3617
subst 310 17 0 829 3618
mp 1953 3616 3619
intro 3620
dne 3621
intro 3622
mp 531 829 3623
spec 542 1 829
mp 299 3625 829
intro 3626
intro 3627
mp 545 3624 3628
intro 3629
intro 3630
gen 3631
gen 3632
gen 3633
gen 3634
mp 553 3599 3635
intro 3636
+ 122 69
+ 0 70
= 3638 3639
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
spec 431 1 829
spec 430 5 3647
+ 137 69
= 3649 3639
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
+ 137 70
= 3638 3657
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
+ 137 158
+ 433 316
= 3665 3666
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
+ 433 158
+ 17 316
= 3674 3675
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
= 3665 3675
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
all 3687
imp 3688 89
imp 3682 3689
imp 3673 3690
+ 433 467
= 3692 479
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
= 3692 470
imp 3700 89
all 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
imp 477 3706
imp 3699 3707
all 3708
spec 465 1 829
spec 464 5 3710
spec 3709 17 3711
spec 3691 0 3712
+ 122 70
= 3649 3714
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
all 3719
imp 3720 89
= 417 3666
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
imp 3682 3728
spec 489 1 829
spec 488 17 3730
spec 3729 5 3731
= 70 433
imp 3733 89
all 3734
imp 3735 89
+ 433 1384
+ 17 2035
= 3737 3738
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
imp 3745 3682
imp 3736 3746
= 316 725
imp 3748 89
all 3749
imp 3750 89
+ 122 2199
+ 17 2078
= 3752 3753
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
imp 3760 477
imp 3751 3761
all 3762
spec 499 1 829
spec 498 122 3764
spec 3763 17 3765
spec 3747 5 3766
mp 513 829 829
intro 3768
intro 3769
mp 515 829 3770
intro 3771
dne 3772
mp 372 829 829
intro 3774
intro 3775
mp 512 3773 3776
intro 3777
dne 3778
mp 372 3767 3779
mp 444 3780 829
mp 3721 3732 3781
mp 3664 3713 3782
spec 502 1 829
spec 501 17 3784
mp 368 829 829
intro 3786
intro 3787
mp 515 829 3788
intro 3789
dne 3790
mp 368 3785 3791
mp 3656 3783 3792
mp 3646 3648 3793
mp 249 829 3794
mp 372 829 3779
imp 729 368
imp 507 3797
all 3798
imp 3799 89
imp 3736 3800
imp 3801 89
imp 3802 89
imp 1122 3803
mp 3802 829 829
intro 3805
intro 3806
mp 3804 829 3807
intro 3808
dne 3809
mp 3799 829 829
intro 3811
intro 3812
mp 3801 3810 3813
intro 3814
dne 3815
spec 3798 1 3816
+ 433 69
= 3818 3639
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
spec 430 122 3647
= 3818 3657
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
+ 725 158
= 3834 3666
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
= 3834 3675
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
imp 3682 3848
imp 3841 3849
+ 1222 467
= 3851 479
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
= 3851 470
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 477 3865
imp 3858 3866
all 3867
spec 464 122 3710
spec 3868 17 3869
spec 3850 0 3870
+ 433 70
= 3649 3872
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
spec 3729 122 3731
= 70 725
imp 3881 89
all 3882
imp 3883 89
= 2200 3753
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
all 3889
imp 3890 89
imp 3891 3682
imp 3884 3892
= 316 1222
imp 3894 89
all 3895
imp 3896 89
+ 122 2220
+ 17 2222
= 3898 3899
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
imp 3906 477
imp 3897 3907
all 3908
spec 498 137 3764
spec 3909 17 3910
spec 3893 122 3911
mp 507 3912 829
+ 137 2035
= 3737 3914
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
+ 725 2199
= 3922 3753
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
+ 17 2199
+ 725 2078
= 3930 3931
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
imp 3929 3938
+ 17 2220
= 3940 2223
imp 3941 89
all 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 3906 3947
all 3948
spec 489 137 829
spec 3949 122 3950
spec 3939 17 3951
mp 3921 3952 829
mp 2196 3913 3953
mp 3879 3880 3954
mp 3833 3871 3955
mp 368 3785 829
mp 3656 3956 3957
mp 3825 3826 3958
mp 372 3817 3959
mp 507 3960 829
intro 3961
intro 3962
gen 3963
mp 518 3796 3964
intro 3965
mp 521 3795 3966
intro 3967
intro 3968
intro 3969
gen 3970
gen 3971
gen 3972
gen 3973
mp 530 3637 3974
intro 3975
+ 0 469
= 468 3977
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
+ 17 2354
= 3985 418
imp 3986 89
all 3987
imp 3988 89
spec 3982 0 829
+ 5 2347
= 3991 3639
spec 3987 1 829
= 3985 1
= 158 1
+ 0 158
= 1 3996
= 3996 1
+ 0 898
spec 3 898 829
= 3996 2
refl 3639
law 4002
subst 4001 70 898 1108 4003
subst 3998 3999 898 4000 4004
subst 3997 3639 898 4005 4003
subst 3995 898 3639 4006 1108
subst 1107 70 5 829 1110
subst 610 70 3639 4007 4008
+ 5 0
add0 5
law 4011
= 3985 25
refl 3991
law 4014
subst 4013 2347 0 2363 4015
subst 3994 4010 5 4012 4016
subst 3994 5 3639 4009 4017
mp 3992 3993 4018
intro 4019
mp 3989 3990 4020
intro 4021
mp 3984 829 4022
intro 4023
gen 4024
mp 428 829 4025
intro 4026
dne 4027
intro 4028
gen 4029
gen 4030
mp 503 3976 4031
intro 4032
+ 122 2035
= 2188 4034
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
+ 137 2078
= 2200 4042
imp 4043 89
all 4044
imp 4045 89
imp 4046 89
all 4047
imp 4048 89
+ 725 2220
+ 433 2222
= 4050 4051
imp 4052 89
all 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
* 1222 536
+ 433 4059
= 4060 4042
imp 4061 89
all 4062
imp 4063 89
spec 4056 69 829
* 725 69
+ 137 4066
* 725 70
+ 122 4068
= 4067 4069
spec 4062 70 829
= 4060 1
* 1382 5
+ 137 4073
* 1222 122
* 4075 17
+ 433 4076
= 4077 1
+ 433 1382
= 4079 1
= 2188 1
+ 122 1383
* 4075 5
+ 137 4083
= 4084 1
* 17 725
* 1 4086
+ 4087 122
* 1222 158
+ 137 4089
= 1 4090
= 4090 1
+ 122 4087
= 138 3028
spec 15 122 829
spec 4094 4087 4095
= 4090 138
= 4089 1
* 725 898
* 1222 1261
= 4100 1
* 1 1382
* 5 4075
= 4103 59
* 1 1222
= 2078 4105
spec 66 725 829
spec 4106 17 4107
refl 4102
law 4109
subst 4104 1382 4086 4108 4110
* 1 725
* 4112 17
* 5 1222
* 4114 1
* 5 2078
= 4115 4116
spec 85 725 1670
spec 4117 17 4118
* 2035 17
* 2199 122
= 4121 986
spec 4106 1 4107
refl 4120
law 4124
subst 4122 2035 4112 4123 4125
= 1 4121
* 2199 1
* 1222 59
= 4128 4129
* 2220 1
* 1244 59
= 4131 4132
all 4133
spec 86 725 829
spec 4134 1 4135
spec 4130 17 4136
subst 4127 4120 4099 4137 4125
subst 4101 4120 4113 4126 4138
subst 4101 4113 4102 4119 4139
subst 4101 4102 4087 4111 4140
= 4089 2078
refl 4068
law 4143
subst 4142 70 898 1108 4144
subst 4098 4099 4087 4141 4145
refl 4069
law 4147
subst 4097 4068 4087 4146 4148
subst 4092 4093 4088 4096 4149
subst 4091 4069 4088 4150 4148
= 4084 138
= 4083 1
* 4086 1
* 122 1222
* 4155 5
= 4156 1
* 17 4112
* 122 4114
= 4159 1
* 898 725
spec 1696 725 1697
* 70 725
* 158 1222
= 4164 4105
refl 4163
law 4166
subst 4165 70 898 1108 4167
= 1 4164
spec 1571 725 1707
subst 4169 4163 4158 4170 4167
subst 4160 4163 4161 4168 4171
subst 4160 4161 4087 4162 4172
* 17 2035
* 122 2199
= 4175 316
refl 4174
law 4177
subst 4176 2035 4112 4123 4178
* 4155 1
* 122 2078
= 4180 4181
spec 1705 725 1706
spec 4182 1 4183
subst 4157 4174 4158 4179 4184
subst 4157 4158 4087 4173 4185
= 4083 64
refl 1383
law 4188
subst 4187 1382 4086 4108 4189
subst 4153 4154 4087 4186 4190
refl 4082
law 4192
subst 4152 1383 4087 4191 4193
subst 4085 4093 4088 4096 4194
subst 4085 4088 4069 4151 4195
+ 137 64
= 2188 4197
= 1 4075
refl 1382
law 4200
subst 4199 1382 433 829 4201
refl 437
law 4203
subst 4198 433 1382 4202 4204
subst 4081 4082 4069 4196 4205
subst 4080 437 4069 4206 829
+ 433 898
= 4077 4208
refl 4074
law 4210
subst 4209 1382 433 829 4211
subst 4078 435 4069 4207 4212
* 5 4086
+ 4214 137
= 1 4077
+ 137 4214
= 2891 3031
spec 15 137 829
spec 4218 4214 4219
= 4077 2891
= 4076 1
* 4086 5
* 4155 17
= 4224 1
* 5 725
* 17 4226
* 17 1222
* 122 4228
= 4229 1
* 985 725
= 1689 1712
spec 1572 17 1573
spec 4232 725 4233
* 69 725
* 536 1222
= 4236 4105
refl 4235
law 4238
subst 4237 69 985 989 4239
= 1 4236
= 702 1647
spec 1705 5 1706
spec 4242 725 4243
subst 4241 4235 4227 4244 4239
subst 4230 4235 4231 4240 4245
subst 4230 4231 4214 4234 4246
* 17 1384
* 1222 17
* 122 4249
= 4250 316
spec 4106 5 4107
refl 4248
law 4253
subst 4251 1384 4226 4252 4254
spec 4182 5 4183
subst 4225 4248 4227 4255 4256
subst 4225 4227 4214 4247 4257
= 4076 898
refl 4073
law 4260
subst 4259 1382 4086 4108 4261
subst 4222 4223 4214 4258 4262
subst 4221 4073 4214 4263 4211
subst 4078 4217 4215 4220 4264
subst 4216 4074 4215 4265 4211
= 4060 2891
= 4059 1
* 725 985
* 1222 749
= 4270 1
* 5 1382
* 17 4075
= 4273 70
refl 4272
law 4275
subst 4274 1382 4086 4108 4276
* 4226 17
* 4228 1
* 17 2078
= 4279 4280
spec 1572 725 1573
spec 4281 17 4282
* 1384 17
* 4249 122
= 4285 986
refl 4284
law 4287
subst 4286 1384 4226 4252 4288
= 1 4285
* 4249 1
* 1222 70
= 4291 4292
spec 4134 5 4135
spec 4293 17 4294
subst 4290 4284 4269 4295 4288
subst 4271 4284 4278 4289 4296
subst 4271 4278 4272 4283 4297
subst 4271 4272 4214 4277 4298
= 4059 2078
refl 4066
law 4301
subst 4300 69 985 989 4302
subst 4268 4269 4214 4299 4303
refl 4067
law 4305
subst 4267 4066 4214 4304 4306
subst 4072 4217 4215 4220 4307
subst 4072 4215 4074 4266 4308
subst 4072 4074 4069 4213 4309
mp 4070 4071 4310
intro 4311
mp 4064 4065 4312
intro 4313
mp 4058 829 4314
intro 4315
gen 4316
mp 440 829 4317
intro 4318
dne 4319
mp 4049 829 4320
intro 4321
gen 4322
mp 443 829 4323
intro 4324
dne 4325
mp 4041 829 4326
intro 4327
gen 4328
mp 493 829 4329
intro 4330
dne 4331
intro 4332
intro 4333
gen 4334
gen 4335
gen 4336
gen 4337
mp 500 4033 4338
intro 4339
spec 2194 1 829
= 470 468
spec 2182 5 829
+ 137 1375
= 1 4344
refl 468
law 4346
subst 4345 468 470 829 4347
mp 4342 4343 4348
intro 4349
mp 2184 4341 4350
intro 4351
mp 2196 829 4352
intro 4353
gen 4354
mp 473 829 4355
intro 4356
dne 4357
mp 2187 829 4358
intro 4359
gen 4360
mp 476 829 4361
intro 4362
dne 4363
intro 4364
gen 4365
gen 4366
gen 4367
mp 490 4340 4368
intro 4369
= 3737 4034
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
= 3922 4042
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
+ 1222 2220
= 4385 4051
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
* 2703 5
+ 1244 4393
* 2703 1
+ 725 4395
= 4394 4396
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
* 1244 143
+ 1222 4404
= 4405 4051
imp 4406 89
all 4407
imp 4408 89
spec 4401 145 829
* 1222 145
+ 725 4411
* 1222 25
+ 137 4413
= 4412 4414
spec 4407 25 829
= 4405 1
+ 725 4075
+ 4418 2199
* 1244 137
+ 1222 4420
* 1244 17
+ 4421 4422
= 4423 1
+ 433 4249
+ 4425 2199
+ 725 2708
+ 4427 4422
= 4428 1
+ 2200 4249
+ 725 4422
+ 4431 2708
= 4432 1
+ 4042 4249
+ 433 2220
+ 4435 2708
= 4436 1
+ 4228 137
+ 4105 4438
* 1244 145
+ 433 4440
= 1 4441
= 4441 1
+ 4105 4228
+ 137 4444
* 5 1244
* 122 1244
+ 4446 4447
+ 433 4448
= 4449 1
+ 137 4228
+ 4105 4451
+ 433 4447
+ 4446 4453
+ 4446 1
= 4454 4455
spec 4218 4228 4219
refl 4452
law 4458
subst 4456 4451 4438 4457 4459
+ 433 4455
+ 4446 2891
= 4461 4462
+ 725 8
+ 5 2896
= 4464 4465
all 4466
spec 34 137 829
spec 4467 4105 4468
spec 4463 4228 4469
subst 4450 4452 4439 4460 4470
= 4441 2891
= 4440 1
* 1222 42
+ 5 122
* 1244 4475
= 4476 1
+ 2078 4249
+ 2220 2708
= 4479 1
+ 4105 4249
+ 4446 2708
= 4482 4455
* 1 1244
= 2222 4484
spec 66 1222 829
spec 4485 17 4486
refl 4481
law 4488
subst 4483 4249 4228 4487 4489
+ 1 2708
= 4479 4491
spec 4485 1 4486
refl 4478
law 4494
subst 4492 2078 4105 4493 4495
subst 4480 4481 4444 4490 4496
* 1244 8
+ 2220 2222
= 4498 4499
* 2703 8
+ 4393 4395
= 4501 4502
all 4503
spec 74 1222 829
spec 4504 1 4505
spec 4500 17 4506
subst 4477 4478 4444 4497 4507
= 4440 2222
+ 1 122
= 123 4510
spec 15 17 829
spec 4511 1 4512
refl 4413
law 4514
subst 4509 25 42 4513 4515
subst 4473 4474 4444 4508 4516
refl 4414
law 4518
subst 4472 4413 4444 4517 4519
subst 4443 4445 4439 4471 4520
subst 4442 4414 4439 4521 4519
+ 4105 137
+ 4523 4228
+ 4446 433
+ 4525 4447
= 4526 1
+ 4525 1
= 4528 4462
* 17 2703
+ 4530 5
+ 4531 1
+ 4530 8
= 4532 4533
all 4534
spec 23 4105 829
spec 4535 137 4536
spec 4529 4228 4537
subst 4527 4452 4439 4460 4538
+ 4523 4249
+ 4525 2708
= 4541 4528
refl 4540
law 4543
subst 4542 4249 4228 4487 4544
= 4436 4491
= 4435 1
+ 137 4105
spec 4218 4105 4219
= 4435 2891
refl 4042
law 4551
subst 4550 2078 4105 4493 4552
subst 4547 4548 4523 4549 4553
refl 4434
law 4555
subst 4546 4042 4523 4554 4556
subst 4437 4540 4524 4545 4557
subst 4437 4524 4439 4539 4558
subst 4437 4439 4414 4522 4559
= 4432 4491
refl 4430
law 4562
subst 4561 2200 4042 829 4563
subst 4433 4434 4414 4560 4564
+ 4228 433
+ 4114 4566
= 1 4432
+ 4114 433
+ 4569 4228
* 17 1244
+ 4571 725
+ 4572 4447
= 4573 1
+ 433 4228
+ 4114 4575
+ 725 4447
+ 4571 4577
+ 4571 1
= 4578 4579
+ 1 725
= 2896 4581
spec 15 433 829
spec 4582 4228 4583
refl 4576
law 4585
subst 4580 4575 4566 4584 4586
+ 4572 1
+ 4571 2896
= 4588 4589
* 122 2703
+ 4591 5
+ 4592 1
+ 4591 8
= 4593 4594
all 4595
spec 23 4114 829
spec 4596 433 4597
spec 4590 4228 4598
subst 4574 4576 4567 4587 4599
+ 4569 4249
+ 4572 2708
= 4602 4588
refl 4601
law 4604
subst 4603 4249 4228 4487 4605
= 4431 1
+ 433 4114
spec 4582 4114 4583
= 4431 2896
spec 4485 5 4486
refl 2200
law 4612
subst 4610 2199 4114 4611 4613
subst 4607 4608 4569 4609 4614
subst 4561 2200 4569 4615 4563
subst 4433 4601 4570 4606 4616
subst 4433 4570 4567 4600 4617
subst 4568 4430 4567 4618 4563
+ 4566 4114
+ 4447 725
+ 4621 4571
= 4622 1
+ 4228 4569
+ 4447 4579
+ 4447 1
+ 4571 4626
= 4625 4627
* 137 2703
+ 4629 8
+ 4629 1
+ 5 4631
= 4630 4632
all 4633
spec 34 4228 829
spec 4634 4114 4635
spec 4628 433 4636
+ 4228 4608
+ 725 4571
+ 4447 4639
= 4640 4626
refl 4638
law 4642
subst 4641 4608 4569 4609 4643
+ 4621 1
+ 4447 2896
= 4645 4646
+ 4629 5
+ 4648 1
= 4649 4630
all 4650
spec 23 4228 829
spec 4651 433 4652
spec 4647 4114 4653
subst 4623 4638 4624 4644 4654
subst 4623 4624 4567 4637 4655
+ 4566 2199
+ 4621 4422
= 4658 4645
refl 4657
law 4660
subst 4659 2199 4114 4611 4661
+ 1 4422
= 4428 4663
= 4427 1
= 4427 2896
refl 4425
law 4667
subst 4666 4249 4228 4487 4668
subst 4665 4575 4566 4584 4669
refl 4426
law 4671
subst 4664 4425 4566 4670 4672
subst 4429 4657 4620 4662 4673
subst 4429 4620 4567 4656 4674
subst 4429 4567 4430 4619 4675
subst 4429 4430 4414 4565 4676
= 4423 4663
refl 4419
law 4679
subst 4678 4418 4425 829 4680
subst 4424 4426 4414 4677 4681
+ 4155 725
+ 4114 4683
= 1 4423
+ 4683 4114
* 137 1244
+ 4687 1222
+ 4688 4571
= 4689 1
+ 4114 725
+ 4155 4691
+ 4687 4579
+ 4687 1
+ 4571 4694
= 4693 4695
* 433 2703
+ 4697 8
+ 4697 1
+ 5 4699
= 4698 4700
all 4701
spec 34 4155 829
spec 4702 4114 4703
spec 4696 725 4704
+ 725 4114
+ 4155 4706
+ 1222 4571
+ 4687 4708
= 4709 4694
+ 1222 1
+ 1 1222
= 4711 4712
spec 15 725 829
spec 4713 4114 4714
refl 4707
law 4716
subst 4710 4706 4691 4715 4717
+ 4688 1
+ 4687 4711
= 4719 4720
+ 4697 5
+ 4722 1
= 4723 4698
all 4724
spec 23 4155 829
spec 4725 725 4726
spec 4721 4114 4727
subst 4690 4707 4692 4718 4728
subst 4690 4692 4684 4705 4729
+ 4683 2199
+ 4688 4422
= 4732 4719
refl 4731
law 4734
subst 4733 2199 4114 4611 4735
= 4421 1
+ 725 4155
spec 4713 4155 4714
= 4421 4711
spec 4485 122 4486
refl 4418
law 4742
subst 4740 4075 4155 4741 4743
subst 4737 4738 4683 4739 4744
subst 4678 4418 4683 4745 4680
subst 4424 4731 4686 4736 4746
subst 4424 4686 4684 4730 4747
subst 4685 4419 4684 4748 4680
+ 4114 4155
+ 725 4750
+ 4571 4687
+ 1222 4752
= 4753 1
+ 4114 4738
+ 1222 4687
+ 4571 4756
= 4757 4579
refl 4755
law 4759
subst 4758 4738 4683 4739 4760
+ 1222 4579
+ 4571 4711
= 4762 4763
+ 1244 8
+ 1244 1
+ 5 4766
= 4765 4767
all 4768
spec 34 725 829
spec 4769 4114 4770
spec 4764 4155 4771
subst 4754 4755 4684 4761 4772
= 4405 4711
= 4404 1
* 1222 4475
+ 17 137
* 1244 4777
= 4778 1
+ 2199 4075
+ 4422 4420
= 4781 1
+ 4114 4075
+ 4571 4420
= 4784 4579
refl 4783
law 4786
subst 4785 4075 4155 4741 4787
+ 1 4420
= 4781 4789
refl 4780
law 4791
subst 4790 2199 4114 4611 4792
subst 4782 4783 4750 4788 4793
* 1244 25
+ 4422 2222
= 4795 4796
spec 4504 5 4505
spec 4797 122 4798
subst 4779 4780 4750 4794 4799
= 4404 2222
spec 4094 5 4095
refl 4411
law 4803
subst 4801 145 4475 4802 4804
subst 4775 4776 4750 4800 4805
refl 4412
law 4807
subst 4774 4411 4750 4806 4808
subst 4417 4751 4684 4773 4809
subst 4417 4684 4419 4749 4810
subst 4417 4419 4414 4682 4811
mp 4415 4416 4812
intro 4813
mp 4409 4410 4814
intro 4815
mp 4403 829 4816
intro 4817
gen 4818
mp 4045 829 4819
intro 4820
dne 4821
mp 4392 829 4822
intro 4823
gen 4824
mp 4048 829 4825
intro 4826
dne 4827
mp 4384 829 4828
intro 4829
gen 4830
mp 440 829 4831
intro 4832
dne 4833
mp 4377 829 4834
intro 4835
gen 4836
mp 443 829 4837
intro 4838
dne 4839
intro 4840
intro 4841
gen 4842
gen 4843
gen 4844
gen 4845
mp 466 4370 4846
intro 4847
+ 122 156
= 469 4849
imp 4850 89
all 4851
imp 4852 89
= 469 156
imp 4854 89
all 4855
imp 4856 89
+ 137 5
= 436 4858
imp 4859 89
all 4860
imp 4861 89
= 436 137
imp 4863 89
all 4864
imp 4865 89
imp 4862 4866
imp 1318 4867
= 2035 5
imp 4869 89
all 4870
imp 4871 89
= 2035 18
imp 4873 89
all 4874
imp 4875 89
= 2035 17
imp 4877 89
all 4878
imp 4879 89
imp 4876 4880
imp 4872 4881
all 4882
spec 415 122 829
spec 4883 17 4884
spec 4868 158 4885
= 158 158
spec 4855 5 829
refl 158
law 4889
mp 4887 4888 4890
intro 4891
mp 4857 4886 4892
= 316 417
spec 4851 1 829
= 467 1
= 1 4849
refl 417
law 4898
subst 4897 417 418 829 4899
+ 0 467
= 1 4901
= 4901 1
+ 0 986
spec 3 986 829
= 4901 2
refl 418
law 4907
subst 4906 316 986 1676 4908
subst 4903 4904 986 4905 4909
subst 4902 418 986 4910 4908
subst 4896 986 418 4911 1676
subst 4896 418 417 4900 4912
mp 4894 4895 4913
intro 4914
mp 4853 4893 4915
mp 494 829 4916
intro 4917
gen 4918
mp 421 829 4919
intro 4920
dne 4921
mp 398 829 4922
intro 4923
gen 4924
mp 424 829 4925
intro 4926
dne 4927
intro 4928
gen 4929
gen 4930
mp 432 4848 4931
intro 4932
+ 5 17
= 316 4934
imp 4935 89
all 4936
imp 4937 89
= 469 18
imp 4939 89
all 4940
imp 4941 89
imp 4942 896
imp 908 4943
= 436 18
imp 4945 89
all 4946
imp 4947 89
imp 4948 1318
imp 917 4949
all 4950
spec 410 17 829
spec 4951 1 4952
spec 4944 5 4953
mp 406 4954 829
spec 2491 1 2492
subst 896 8 13 4956 829
mp 4938 4955 4957
intro 4958
intro 4959
gen 4960
gen 4961
gen 4962
mp 416 4933 4963
intro 4964
+ 122 17
= 469 4966
imp 4967 89
all 4968
+ 137 122
+ 4970 1
= 4971 137
imp 4972 89
all 4973
imp 4974 89
spec 102 137 829
subst 4872 0 17 3619 4976
intro 4977
= 123 0
imp 4979 89
all 4980
imp 4981 89
spec 244 17 829
+ 122 137
+ 4984 1
+ 0 137
= 4985 4986
imp 4987 89
all 4988
imp 4989 89
+ 4858 1
+ 0 5
= 4991 4992
imp 4993 89
all 4994
imp 4995 89
= 138 0
imp 4997 89
all 4998
imp 4999 89
imp 4996 5000
+ 433 5
+ 5002 1
= 5003 18
imp 5004 89
all 5005
imp 5006 89
= 2891 17
imp 5008 89
all 5009
imp 5010 89
imp 5007 5011
all 5012
spec 176 17 829
spec 5013 0 5014
spec 5001 122 5015
= 4971 4986
imp 5017 89
all 5018
imp 5019 89
= 4985 4970
imp 5021 89
all 5022
imp 5023 89
+ 137 433
+ 5025 1
+ 433 137
= 5026 5027
imp 5028 89
all 5029
imp 5030 89
+ 5027 1
= 5032 5
imp 5033 89
all 5034
imp 5035 89
= 5026 5
imp 5037 89
all 5038
imp 5039 89
imp 5036 5040
imp 5031 5041
+ 0 122
+ 433 725
+ 5044 1
= 5045 17
imp 5046 89
all 5047
imp 5048 89
= 5045 5
imp 5050 89
all 5051
imp 5052 89
imp 118 5053
imp 5049 5054
all 5055
+ 17 122
spec 135 5057 829
spec 5056 4966 5058
spec 5042 5043 5059
= 5057 4966
= 4984 1
imp 5062 5040
spec 120 5057 829
spec 5063 4966 5064
= 1 4970
spec 4094 17 4095
refl 4966
law 5068
subst 5066 4966 5057 5067 5069
mp 5061 5065 5070
mp 5024 5060 5071
= 138 4986
imp 5073 89
all 5074
imp 5075 89
= 5032 433
imp 5077 89
all 5078
imp 5079 89
= 2891 5
imp 5081 89
all 5082
imp 5083 89
imp 5084 5036
imp 5080 5085
+ 725 433
+ 5087 1
= 5088 17
imp 5089 89
all 5090
imp 5091 89
= 5088 5
imp 5093 89
all 5094
imp 5095 89
imp 118 5096
imp 5092 5097
all 5098
spec 135 4966 829
spec 5099 122 5100
spec 5086 5043 5101
mp 4975 5102 829
= 122 5043
= 137 1
imp 5105 5084
spec 120 122 829
spec 5106 5043 5107
= 1 4986
spec 3 122 829
refl 5043
law 5111
subst 5109 5043 122 5110 5112
mp 5104 5108 5113
mp 5076 5103 5114
mp 5020 5072 5115
mp 4990 5016 5116
mp 4982 4983 5117
mp 309 4978 5118
intro 5119
= 2641 137
imp 5121 89
all 5122
imp 5123 89
= 4971 434
imp 5125 89
all 5126
imp 5127 89
= 5032 1382
imp 5129 89
all 5130
imp 5131 89
+ 1382 1
= 5133 5
imp 5134 89
all 5135
imp 5136 89
imp 5137 5036
imp 5132 5138
spec 5099 469 5100
spec 5139 122 5140
= 4966 469
= 4970 1
imp 5143 5036
spec 120 4966 829
spec 5144 469 5145
= 1 434
refl 469
law 5148
subst 5147 469 4966 829 5149
mp 5142 5146 5150
mp 5128 5141 5151
= 2419 137
imp 5153 89
all 5154
imp 5155 89
= 2641 1375
imp 5157 89
all 5158
imp 5159 89
* 725 122
= 5133 5161
imp 5162 89
all 5163
imp 5164 89
+ 5161 1
= 5166 5
imp 5167 89
all 5168
imp 5169 89
imp 5170 5137
imp 5165 5171
+ 4075 1
= 5173 17
imp 5174 89
all 5175
imp 5176 89
= 5173 5
imp 5178 89
all 5179
imp 5180 89
imp 118 5181
imp 5177 5182
all 5183
spec 135 469 829
spec 5184 467 5185
spec 5172 122 5186
= 2891 433
imp 5188 89
all 5189
imp 5190 89
= 2896 725
imp 5192 89
all 5193
imp 5194 89
= 5133 1384
imp 5196 89
all 5197
imp 5198 89
imp 118 5199
imp 5195 5200
= 4711 1222
imp 5202 89
all 5203
imp 5204 89
+ 4249 1
= 5206 2199
imp 5207 89
all 5208
imp 5209 89
imp 118 5210
imp 5205 5211
all 5212
= 4766 122
imp 5214 89
all 5215
imp 5216 89
+ 4422 1
= 5218 158
imp 5219 89
all 5220
imp 5221 89
imp 118 5222
imp 5217 5223
all 5224
all 5225
spec 167 137 829
spec 5226 137 5227
spec 5213 1 5228
spec 5201 5 5229
spec 107 137 829
mp 5191 5230 5231
mp 214 5232 3482
mp 5160 5187 5233
= 467 122
= 1375 1
imp 5236 5170
spec 120 467 829
spec 5237 122 5238
mp 5235 5239 829
mp 5156 5234 5240
mp 5124 5152 5241
mp 4975 5120 5242
mp 1748 829 5243
intro 5244
= 2035 137
imp 5246 89
all 5247
imp 5248 89
spec 5247 1 829
= 2180 4970
+ 1 1384
= 5252 3028
= 1384 137
imp 5253 5254
+ 1 4249
= 5256 13
= 4249 5
imp 5257 5258
all 5259
spec 46 436 829
spec 5260 122 5261
spec 5255 137 5262
= 3737 1
+ 1375 436
+ 5161 1384
= 5266 1
* 433 25
* 725 145
= 5269 1
= 5269 2035
refl 5268
law 5272
subst 5271 25 5 829 5273
subst 5270 434 4970 829 5274
= 1 5269
* 725 123
+ 5161 2035
= 5277 5278
* 1222 8
+ 2199 2078
= 5280 5281
all 5282
spec 74 433 829
spec 5283 17 5284
spec 5279 1 5285
subst 5276 5268 5265 5286 5273
subst 5267 5268 4970 5275 5287
= 3737 5252
= 1 5161
refl 1375
law 5291
subst 5290 1375 137 829 5292
refl 2180
law 5294
subst 5289 137 1375 5293 5295
subst 5264 5265 4970 5288 5296
mp 5251 5263 5297
mp 1745 5250 5298
intro 5299
mp 5249 829 5300
intro 5301
gen 5302
mp 117 829 5303
intro 5304
dne 5305
mp 1748 829 5306
intro 5307
mp 210 5245 5308
intro 5309
dne 5310
mp 1748 829 5311
intro 5312
gen 5313
mp 4969 829 5314
intro 5315
dne 5316
mp 908 829 5317
intro 5318
gen 5319
mp 397 829 5320
intro 5321
dne 5322
intro 5323
intro 5324
gen 5325
gen 5326
gen 5327
mp 411 4965 5328
intro 5329
mp 378 829 829
intro 5331
intro 5332
mp 380 829 5333
intro 5334
dne 5335
mp 249 829 829
intro 5337
intro 5338
mp 377 5336 5339
intro 5340
dne 5341
mp 249 829 5342
mp 380 829 3788
intro 5344
dne 5345
mp 368 829 5346
imp 372 368
imp 507 5348
all 5349
imp 5350 89
imp 1001 5351
imp 5352 89
imp 5353 89
imp 1122 5354
mp 5353 829 829
intro 5356
intro 5357
mp 5355 829 5358
intro 5359
dne 5360
mp 5350 829 829
intro 5362
intro 5363
mp 5352 5361 5364
intro 5365
dne 5366
spec 5349 1 5367
mp 372 5368 829
mp 368 5369 829
intro 5370
intro 5371
gen 5372
mp 384 5347 5373
intro 5374
mp 387 5343 5375
intro 5376
intro 5377
gen 5378
gen 5379
gen 5380
mp 394 5330 5381
intro 5382
+ 17 51
+ 5384 1
+ 5 51
= 5385 5386
imp 5387 89
all 5388
imp 5389 89
= 4991 18
imp 5391 89
all 5392
imp 5393 89
= 138 17
imp 5395 89
all 5396
imp 5397 89
imp 5394 5398
all 5399
spec 176 5 829
spec 5400 1 5401
spec 174 51 5402
= 179 5386
imp 5404 89
all 5405
imp 5406 89
= 5385 178
imp 5408 89
all 5409
imp 5410 89
+ 122 51
+ 5412 1
= 5413 272
imp 5414 89
all 5415
imp 5416 89
= 5413 5
imp 5418 89
all 5419
imp 5420 89
imp 1940 5421
imp 5417 5422
+ 1 51
+ 137 51
+ 5425 1
= 5426 17
imp 5427 89
all 5428
imp 5429 89
= 5426 5
imp 5431 89
all 5432
imp 5433 89
imp 118 5434
imp 5430 5435
all 5436
spec 135 5386 829
spec 5437 6 5438
spec 5423 5424 5439
= 5386 6
= 5384 1
imp 5442 5421
spec 120 5386 829
spec 5443 6 5444
+ 51 5
= 1 178
= 178 1
spec 2491 51 2492
= 1 5384
s 4010
+ 17 0
s 5452
= 5453 203
refl 5451
law 5455
subst 5454 4010 5 4012 5456
addS 5 0
law 5458
subst 5442 5451 6 5457 5459
refl 5386
law 5461
subst 5450 5386 6 5460 5462
subst 5448 5386 5446 5449 5463
refl 6
law 5465
subst 5447 6 5446 5464 5466
subst 5442 5446 6 5467 5449
mp 5441 5445 5468
mp 5411 5440 5469
= 7 5386
imp 5471 89
all 5472
imp 5473 89
imp 196 1940
imp 2913 5475
= 568 17
imp 5477 89
all 5478
imp 5479 89
imp 118 2846
imp 5480 5481
all 5482
spec 135 6 829
spec 5483 203 5484
spec 5476 5424 5485
mp 183 5486 829
= 203 5424
= 6 1
imp 5489 196
spec 120 203 829
spec 5490 5424 5491
= 1 5386
spec 15 1 829
spec 14 51 5494
refl 5424
law 5496
subst 5493 5424 260 5495 5497
= 5386 1
+ 1 0
s 5500
= 5451 203
add0 1
law 5503
refl 5501
law 5505
subst 5502 5500 1 5504 5506
addS 1 0
law 5508
subst 5499 5501 203 5507 5509
subst 5493 5424 203 5510 5497
subst 5489 5424 260 5495 5511
subst 5489 260 5424 5498 5512
mp 5488 5492 5513
mp 5474 5487 5514
mp 5407 5470 5515
mp 5390 5403 5516
intro 5517
gen 5518
gen 5519
mp 364 5383 5520
intro 5521
imp 328 89
all 5523
imp 5524 89
imp 2411 89
all 5526
imp 5527 89
spec 5526 1 829
imp 541 2411
imp 608 2443
all 5531
imp 2539 2470
all 5533
all 5534
spec 332 122 829
spec 5535 17 5536
spec 5532 5 5537
spec 5530 1 5538
mp 299 5539 829
mp 328 5529 5540
intro 5541
mp 5528 829 5542
intro 5543
gen 5544
mp 301 829 5545
intro 5546
dne 5547
mp 5525 829 5548
intro 5549
gen 5550
mp 304 3519 5551
intro 5552
dne 5553
mp 359 829 5554
intro 5555
= 5 5
imp 201 5557
+ 59 17
= 5559 17
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
imp 196 5564
imp 5565 89
imp 264 5566
imp 5567 89
imp 5558 5568
imp 5569 89
spec 357 5 829
intro 1497
mp 5558 829 5572
mp 5567 5573 3586
intro 5574
mp 5570 5571 5575
intro 5576
mp 359 829 5577
intro 5578
mp 202 5556 5579
intro 5580
dne 5581
gen 5582
gen 5583
mp 361 5522 5584
intro 5585
mp 311 829 3623
mp 294 829 3614
spec 319 5 829
mp 298 829 2554
intro 5590
dne 5591
mp 296 5589 5592
intro 5593
mp 321 5588 5594
intro 5595
intro 5596
mp 325 5587 5597
intro 5598
intro 5599
gen 5600
gen 5601
gen 5602
gen 5603
mp 333 5586 5604
intro 5605
spec 265 1 829
mp 264 5607 829
imp 2314 89
all 5609
imp 5610 89
imp 2327 89
all 5612
imp 5613 89
subst 335 5 203 829 1497
= 7 178
imp 5616 89
all 5617
imp 5618 89
+ 2929 5
= 5620 137
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
imp 5619 5625
imp 5626 89
imp 5627 89
all 5628
spec 289 1 829
spec 288 17 5630
+ 2941 1
= 5632 433
imp 5633 89
imp 1920 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
= 7 569
imp 5643 89
all 5644
imp 5645 89
+ 574 1
= 5647 725
imp 5648 89
imp 5646 5649
imp 5650 89
imp 5651 89
all 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
spec 5655 1 829
= 179 272
imp 5659 89
all 5660
imp 5661 89
imp 5662 5622
imp 5663 89
spec 5637 5 829
mp 5662 829 829
mp 5621 5666 829
intro 5667
mp 5664 5665 5668
intro 5669
mp 5639 5658 5670
intro 5671
mp 5657 829 5672
intro 5673
gen 5674
mp 5623 829 5675
intro 5676
dne 5677
intro 5678
mp 5624 829 829
intro 5680
intro 5681
mp 5626 829 5682
intro 5683
dne 5684
mp 5624 5679 5685
intro 5686
mp 5619 829 829
intro 5688
intro 5689
mp 5626 829 5690
intro 5691
dne 5692
mp 5619 5687 5693
intro 5694
mp 5627 5695 829
mp 5642 829 5696
intro 5697
gen 5698
mp 5629 5631 5699
intro 5700
dne 5701
subst 5614 203 5 5615 5702
mp 5611 829 5703
intro 5704
gen 5705
mp 206 5608 5706
intro 5707
dne 5708
intro 5709
gen 5710
gen 5711
mp 308 5606 5712
intro 5713
= 278 178
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
imp 276 5719
imp 5720 89
imp 5721 89
all 5722
imp 5723 89
imp 288 5724
all 5725
= 5620 0
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
imp 5619 5731
imp 5732 89
imp 5733 89
all 5734
imp 5735 89
ind 288
+ 58 0
= 5738 0
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
imp 270 5743
imp 5744 89
spec 5734 0 829
spec 270 1 829
mp 270 829 5747
* 203 0
+ 5749 0
= 5750 0
spec 5740 0 829
* 6 0
+ 5753 0
= 5754 1
mul0 203
law 5756
add0 5749
law 5758
subst 5755 5749 0 5757 5759
mp 5751 5752 5760
intro 5761
mp 5742 5748 5762
intro 5763
mp 5745 5746 5764
intro 5765
mp 5736 5737 5766
+ 577 5
= 5768 272
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
imp 1920 5773
imp 5774 89
imp 5775 89
all 5776
imp 5777 89
mp 282 829 829
intro 5779
intro 5780
mp 284 829 5781
intro 5782
dne 5783
* 569 1
+ 5785 5
= 5786 567
imp 5787 89
all 5788
imp 5789 89
imp 5790 89
imp 5646 5791
imp 5792 89
imp 5793 89
all 5794
imp 5795 89
= 6 272
imp 5797 89
s 178
+ 5799 1
= 5800 567
imp 5801 89
all 5802
imp 5803 89
+ 577 178
= 5805 272
imp 5806 89
all 5807
imp 5808 89
imp 5809 89
imp 5804 5810
imp 5811 89
spec 5794 6 829
= 179 567
imp 5814 89
all 5815
imp 5816 89
imp 5448 89
s 272
+ 5819 1
= 5820 5
imp 5821 89
all 5822
imp 5823 89
imp 5818 5824
imp 1940 5825
spec 220 6 829
spec 5826 272 5827
mp 5817 5828 829
mp 5798 5829 829
mp 5804 829 5830
+ 277 6
= 5832 178
spec 5807 1 829
+ 574 178
= 5835 1
s 278
+ 574 17
s 5838
= 5839 203
refl 5837
law 5841
subst 5840 278 17 829 5842
addS 277 5
law 5844
subst 5836 5837 178 5843 5845
mp 5833 5834 5846
intro 5847
mp 5809 5831 5848
intro 5849
mp 5812 5813 5850
intro 5851
mp 5796 829 5852
intro 5853
+ 577 0
= 5855 272
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
imp 2842 5860
imp 5861 89
spec 5794 0 829
spec 270 122 829
mp 2842 829 5864
* 272 203
+ 5866 0
= 5867 178
spec 5857 203 829
+ 3361 0
= 5870 1
+ 277 272
= 3204 1
+ 64 1
+ 64 178
= 5874 5875
= 1 567
subst 5447 6 272 829 5466
refl 272
law 5879
subst 5877 272 6 5878 5880
+ 58 6
refl 5882
law 5883
subst 5876 6 272 5881 5884
subst 5873 5832 178 5846 5885
mulS 272 1
law 5887
add0 5866
law 5889
subst 5871 5866 5872 5888 5890
subst 5871 5872 178 5886 5891
mp 5868 5869 5892
intro 5893
mp 5859 5865 5894
intro 5895
mp 5862 5863 5896
intro 5897
mp 5796 829 5898
intro 5899
mp 5798 5854 5900
intro 5901
dne 5902
mp 5796 829 5903
intro 5904
gen 5905
mp 281 5784 5906
intro 5907
dne 5908
intro 5909
mp 276 829 829
intro 5911
intro 5912
mp 284 829 5913
intro 5914
dne 5915
mp 276 5910 5916
mp 5778 829 5917
intro 5918
gen 5919
mp 287 829 5920
intro 5921
dne 5922
intro 5923
gen 5924
mp 5726 5767 5925
gen 5926
mp 290 5714 5927
intro 5928
gen 3610
mp 271 5929 5930
intro 5931
spec 208 1 829
mp 202 5933 3584
intro 5934
gen 5935
mp 266 5932 5936
intro 5937
mp 102 829 1504
spec 92 1 829
mp 92 829 5940
intro 829
intro 5942
gen 5943
mp 252 5941 5944
intro 5945
mp 255 5939 5946
intro 5947
gen 5948
mp 259 5938 5949
intro 5950
spec 224 1 829
spec 223 0 5952
mp 243 5953 829
mp 112 5954 3513
intro 5955
gen 5956
mp 245 5951 5957
intro 5958
imp 127 89
= 231 230
= 123 137
imp 5962 89
all 5963
imp 5964 89
= 230 1531
imp 5966 1996
imp 5965 5967
= 1531 231
imp 5969 609
imp 5398 5970
all 5971
spec 236 5 829
spec 5972 17 5973
spec 5968 1 5974
imp 1930 89
imp 5976 1903
spec 216 17 829
spec 5977 5 5978
mp 5960 5979 829
mp 687 5975 5980
* 122 6
= 1 5982
refl 230
law 5984
subst 5983 230 231 829 5985
mp 5961 5981 5986
subst 335 5 17 5987 1497
mp 37 829 5988
intro 5989
= 1531 230
= 122 17
imp 5991 5992
imp 142 5993
* 137 203
= 5995 231
imp 5996 2646
imp 5011 5997
all 5998
spec 236 17 829
spec 5999 5 6000
spec 5994 1 6001
mp 127 6002 829
mp 232 6003 829
mp 37 829 6004
intro 6005
mp 5960 5990 6006
intro 6007
dne 6008
intro 6009
gen 6010
gen 6011
gen 6012
mp 240 5959 6013
intro 6014
* 1 6
= 6016 0
= 137 138
+ 137 0
= 1 6019
refl 2358
law 6021
subst 6020 2358 122 2360 6022
subst 6018 0 1 3582 6023
subst 5105 123 17 829 6024
intro 6025
= 5874 0
+ 985 1
= 6028 0
imp 6029 201
spec 228 64 829
spec 6030 1 6031
+ 985 5
= 6033 1
* 5 178
= 1 6035
mulS 1 5
law 6037
refl 6016
law 6039
subst 6036 6016 5874 6038 6040
subst 6034 6016 0 829 6041
mp 6027 6032 6042
mp 201 6026 6043
intro 6044
+ 5982 6016
+ 5982 0
= 6046 6047
+ 1 6035
= 6049 5500
= 6035 0
imp 6050 6051
* 17 272
+ 1 6053
= 6054 13
= 6053 5
imp 6055 6056
all 6057
spec 46 6016 829
spec 6058 0 6059
spec 6052 5982 6060
* 137 178
+ 6062 6035
= 6063 1
* 123 6
* 4858 178
= 6066 1
* 17 6
* 122 178
= 6069 1
+ 6062 0
= 1 6071
add0 5982
law 6073
refl 6047
law 6075
subst 6072 6047 5982 6074 6076
= 1 6062
refl 5982
law 6079
subst 6078 5982 6068 829 6080
subst 6070 5982 6047 6077 6081
* 1 178
= 6066 6083
refl 6065
law 6085
subst 6084 123 17 829 6086
subst 6067 6068 6047 6082 6087
+ 1261 122
+ 64 6089
+ 1 6090
= 1 6066
* 4510 5446
+ 5 137
+ 51 17
* 6094 6095
= 6096 1
+ 1 64
+ 6098 6089
+ 5 985
+ 6100 1
+ 5 6028
= 6101 6102
spec 23 1 829
spec 22 64 6104
spec 6103 6089 6105
* 1 5446
* 122 5446
+ 6107 6108
* 5 6095
* 137 6095
+ 6110 6111
= 6112 1
+ 6098 6108
+ 6100 6111
= 6115 6101
= 6111 1
+ 122 1261
spec 4094 1261 4095
* 122 51
+ 6120 158
+ 1053 156
= 6122 1
+ 122 158
+ 137 156
= 6125 138
refl 6124
law 6127
subst 6126 158 1261 1581 6128
+ 1 156
= 6122 6130
spec 53 122 829
refl 6121
law 6133
subst 6131 6120 122 6132 6134
subst 6123 6124 6118 6129 6135
* 137 260
+ 1053 469
= 6137 6138
* 433 8
+ 434 436
= 6140 6141
all 6142
spec 74 122 829
spec 6143 51 6144
spec 6139 5 6145
subst 6117 6121 6118 6136 6146
subst 6117 6118 6089 6119 6147
refl 6114
law 6149
subst 6116 6108 6089 6148 6150
+ 1 6111
= 6112 6152
= 6110 1
+ 52 64
* 5 51
+ 6156 985
+ 1 985
= 6157 6158
spec 53 1 829
refl 6155
law 6161
subst 6159 52 1 6160 6162
* 5 260
+ 6156 59
= 6164 6165
spec 74 1 829
spec 73 51 6167
spec 6166 5 6168
subst 6154 6155 6098 6163 6169
refl 6109
law 6171
subst 6153 6107 6098 6170 6172
subst 6113 6114 6099 6151 6173
* 6094 1
+ 59 469
= 6175 6176
spec 80 1 829
spec 79 122 6178
spec 6177 5446 6179
subst 6097 6109 6099 6174 6180
subst 6097 6099 6091 6106 6181
* 4510 6
* 6094 178
= 6184 6175
refl 6183
law 6186
subst 6185 6 5446 5464 6187
spec 4094 1 4095
subst 6084 123 4510 6189 6086
subst 6067 6183 6093 6188 6190
subst 6067 6093 6091 6182 6191
subst 6092 6065 6091 6192 6086
+ 6089 6098
+ 744 137
+ 6195 6100
= 6196 1
+ 64 122
+ 1 6198
+ 1261 6199
+ 985 137
+ 5 6201
+ 744 6202
= 6203 1
+ 1261 6198
+ 1 6205
+ 744 6201
+ 5 6207
= 6208 8
+ 744 6028
+ 744 1
+ 985 6211
= 6210 6212
+ 1217 8
+ 1217 1
+ 5 6215
= 6214 6216
all 6217
spec 34 1261 829
spec 6218 64 6219
spec 6213 122 6220
refl 6206
law 6222
subst 6209 6205 6090 6221 6223
+ 744 8
+ 5 6211
= 6225 6226
spec 6218 1 6219
spec 6227 6198 6228
subst 6204 6206 6091 6224 6229
+ 122 6098
+ 1261 6231
+ 137 6100
+ 744 6233
= 6234 6211
= 6233 1
+ 122 64
+ 1 6237
+ 137 985
+ 5 6239
= 6240 8
spec 4094 64 4095
refl 6238
law 6243
subst 6241 6237 6198 6242 6244
+ 137 8
+ 5 138
= 6246 6247
+ 433 8
+ 5 2891
= 6249 6250
all 6251
spec 34 122 829
spec 6252 1 6253
spec 6248 64 6254
subst 6236 6238 6199 6245 6255
refl 6232
law 6257
subst 6235 6231 6199 6256 6258
+ 6195 1
+ 744 138
= 6260 6261
+ 1217 5
+ 6263 1
= 6264 6214
all 6265
spec 23 1261 829
spec 6266 122 6267
spec 6262 6098 6268
subst 6197 6232 6200 6259 6269
subst 6197 6200 6091 6230 6270
+ 6089 6016
+ 6195 6035
= 6273 6260
= 6035 1
= 6035 59
subst 6276 6 5446 5464 6040
subst 6275 6107 6098 6170 6277
refl 6272
law 6279
subst 6274 6016 6098 6278 6280
= 6063 6049
= 6062 1
= 6062 469
subst 6284 6 5446 5464 6080
subst 6283 6108 6089 6148 6285
refl 6046
law 6287
subst 6282 5982 6089 6286 6288
subst 6064 6272 6194 6281 6289
subst 6064 6194 6091 6271 6290
subst 6064 6091 6065 6193 6291
subst 6064 6065 6047 6088 6292
mp 6048 6061 6293
mp 6017 6045 6294
mp 5992 829 6295
intro 6296
gen 6297
mp 126 829 6298
intro 6299
dne 6300
intro 6301
intro 6302
gen 6303
gen 6304
gen 6305
mp 237 6015 6306
intro 6307
+ 5 203
= 6309 0
= 203 0
imp 6310 6311
imp 227 6312
all 6313
= 5500 0
imp 6315 3560
ind 227
mp 6316 6317 3576
= 9 0
nz 8
law 6320
s 18
= 6322 1
+ 17 6
= 1 6324
addS 5 1
law 6326
refl 6309
law 6328
subst 6325 6309 9 6327 6329
subst 6323 6309 0 829 6330
mp 6319 6321 6331
intro 6332
dne 6333
intro 6334
intro 6335
gen 6336
mp 6314 6318 6337
gen 6338
mp 229 6308 6339
intro 6340
= 179 17
imp 6342 89
all 6343
imp 6344 89
spec 191 5 829
spec 5483 1 5484
spec 1942 5 6347
imp 611 1940
imp 131 6349
spec 220 5 829
spec 6350 1 6351
mp 118 6352 829
mp 197 6353 829
mp 196 6348 6354
mp 214 6355 829
mp 6345 6346 6356
intro 6357
dne 6358
intro 6359
intro 6360
gen 6361
gen 6362
mp 225 6341 6363
intro 6364
mp 202 5933 829
= 568 122
imp 6367 89
all 6368
imp 6369 89
spec 6368 1 829
+ 567 5
= 6372 1
= 1 143
refl 145
law 6375
subst 6374 145 17 829 6376
subst 310 17 145 6377 3618
= 6372 138
+ 51 4510
+ 122 203
+ 137 6
= 1 6382
= 6382 1
+ 122 260
+ 137 5446
= 6386 1
+ 51 123
+ 51 4858
= 6389 260
refl 6388
law 6391
subst 6390 123 4510 6189 6392
+ 137 260
+ 51 138
= 6394 6395
spec 6252 51 6253
spec 6396 1 6397
subst 6387 6388 6380 6393 6398
= 6382 138
refl 6381
law 6401
subst 6400 203 260 5512 6402
subst 6384 6385 6380 6399 6403
subst 6383 6381 6380 6404 6402
+ 51 122
+ 6406 1
+ 51 137
+ 6408 5
= 6409 1
+ 6408 1
= 6411 6395
+ 5446 1
+ 51 8
= 6413 6414
all 6415
spec 23 51 829
spec 6416 122 6417
spec 6412 1 6418
subst 6410 6388 6380 6393 6419
= 6372 13
= 567 1
spec 4094 51 4095
= 1 5425
= 5425 1
s 2358
s 6019
= 6427 203
refl 6426
law 6429
subst 6428 2358 122 2360 6430
addS 122 0
law 6432
subst 6425 6426 272 6431 6433
refl 5412
law 6435
subst 6424 5412 272 6434 6436
subst 6422 5412 6406 6423 6437
refl 589
law 6439
subst 6421 272 6406 6438 6440
subst 6373 6407 6380 6420 6441
subst 6373 6380 6381 6405 6442
subst 6379 203 5 5615 6443
subst 6373 145 17 6378 6444
mp 1933 6371 6445
intro 6446
mp 6370 829 6447
intro 6448
gen 6449
mp 206 6366 6450
intro 6451
dne 6452
mp 1936 829 6453
intro 6454
= 122 123
= 1 2358
add0 17
law 6458
refl 5452
law 6460
subst 6457 5452 17 6459 6461
subst 6456 0 1 3582 6462
subst 2620 25 5 829 6463
mp 37 829 6464
intro 6465
dne 6466
mp 1936 829 6467
intro 6468
mp 202 6455 6469
intro 6470
dne 6471
mp 1936 829 6472
intro 6473
gen 6474
mp 117 829 6475
intro 6476
dne 6477
intro 6478
intro 6479
gen 6480
gen 6481
mp 221 6365 6482
intro 6483
imp 196 89
= 8 178
imp 6486 89
all 6487
imp 6488 89
imp 6485 6489
all 6490
imp 216 6491
all 6492
imp 112 89
imp 6494 243
all 6495
ind 216
mp 112 829 3513
intro 6498
dne 6499
intro 6500
gen 6501
mp 6496 6497 6502
= 8 567
imp 6504 89
all 6505
imp 6506 89
spec 185 1 829
spec 184 17 6508
spec 5977 1 829
imp 1930 2874
spec 185 17 829
spec 6511 1 6512
mp 131 6513 829
subst 2846 203 5 5615 6514
mp 1936 829 6515
intro 6516
mp 3474 6510 6517
mp 3478 6509 6518
subst 6507 203 5 5615 6519
mp 1831 829 6520
intro 6521
gen 6522
mp 206 6366 6523
intro 6524
dne 6525
mp 6489 829 6526
intro 6527
= 8 272
imp 6529 89
all 6530
imp 6531 89
spec 112 6 829
subst 6532 0 1 3582 6533
mp 6489 829 6534
intro 6535
mp 202 6528 6536
intro 6537
dne 6538
intro 6539
gen 6540
intro 6541
gen 6542
mp 6493 6503 6543
mp 217 6484 6544
intro 6545
imp 6311 89
= 6 203
imp 6548 89
all 6549
imp 6550 89
imp 6547 6551
imp 208 6552
all 6553
imp 3560 89
= 0 203
imp 6556 89
all 6557
imp 6558 89
imp 6555 6559
ind 208
mp 3560 829 1968
intro 6562
dne 6563
intro 6564
mp 6560 6561 6565
= 203 203
spec 6549 1 829
refl 203
law 6569
mp 6567 6568 6570
intro 6571
intro 6572
intro 6573
gen 6574
mp 6554 6566 6575
mp 209 6546 6576
intro 6577
mp 196 6348 829
spec 120 1 829
spec 119 5 6580
subst 335 5 1 829 1497
mp 1878 6581 6582
mp 214 6579 6583
mp 6345 6346 6584
intro 6585
intro 6586
gen 6587
gen 6588
mp 200 6578 6589
intro 6590
nz 1
law 6592
= 6309 4010
+ 1 6
= 6595 5500
= 6 0
imp 6596 6597
+ 1 178
= 6599 13
= 178 5
imp 6600 6601
all 6602
spec 46 203 829
spec 6603 0 6604
spec 6598 5 6605
= 6324 1
+ 178 5
= 6608 1
= 1 5452
refl 4010
law 6611
subst 6610 4010 5 4012 6612
subst 6609 5 4010 6613 829
+ 51 13
= 1 6608
+ 6095 5
= 6617 1
+ 51 18
= 6619 260
refl 6414
law 6621
subst 6620 8 13 4956 6622
+ 6095 1
+ 51 25
= 6624 6625
spec 6416 5 6417
spec 6626 1 6627
subst 6618 6414 6615 6623 6628
= 6608 13
refl 7
law 6631
subst 6630 6 5446 5464 6632
subst 6609 6413 6615 6629 6633
subst 6616 7 6615 6634 6632
+ 5 260
+ 17 5446
= 6637 1
+ 17 260
= 6639 6625
+ 122 8
+ 5 123
= 6641 6642
all 6643
spec 34 5 829
spec 6644 51 6645
spec 6640 1 6646
subst 6638 6414 6615 6623 6647
= 6324 25
subst 6649 203 260 5512 6329
subst 6607 6636 6615 6648 6650
subst 6607 6615 7 6635 6651
subst 6607 7 4010 6614 6652
mp 6594 6606 6653
mp 6311 6593 6654
mp 89 829 6655
intro 6656
gen 6657
mp 189 829 6658
intro 6659
dne 6660
intro 6661
gen 6662
mp 192 6591 6663
intro 6664
spec 2911 1 829
+ 272 5
= 6667 203
= 1 145
refl 25
law 6670
subst 6669 25 5 829 6671
subst 335 5 25 6672 1497
= 6667 1
+ 51 42
s 25
s 145
= 1 6677
= 6677 1
+ 42 51
+ 4475 51
= 6681 1
+ 1 6095
= 6636 6414
spec 34 1 829
spec 33 51 6685
spec 6684 17 6686
+ 1 5384
+ 5 5412
= 6689 8
spec 4511 51 4512
refl 6688
law 6692
subst 6690 5384 6095 6691 6693
+ 4475 1
= 6695 6642
spec 22 17 6104
spec 6696 51 6697
subst 6682 6688 6683 6694 6698
subst 6682 6683 6675 6687 6699
s 42
= 1 6681
+ 42 0
s 6703
+ 4475 0
s 6705
= 6706 203
add0 42
law 6708
refl 6704
law 6710
subst 6707 6703 42 6709 6711
addS 42 0
law 6713
subst 6682 6704 6701 6712 6714
refl 6680
law 6716
subst 6702 6680 6701 6715 6717
= 6677 203
refl 6676
law 6720
subst 6719 25 42 4513 6721
subst 6679 6701 6680 6718 6722
subst 6679 6680 6675 6700 6723
subst 6678 6676 6675 6724 6721
+ 6406 5
= 6726 1
+ 51 145
= 6728 260
refl 6625
law 6730
subst 6729 25 42 4513 6731
= 6407 6388
spec 6416 17 6417
spec 6733 1 6734
subst 6727 6625 6675 6732 6735
= 6667 13
= 272 1
= 1 5412
= 5412 1
= 6426 203
refl 5453
law 6742
subst 6741 5452 17 6459 6743
addS 17 0
law 6745
subst 6740 5453 178 6744 6746
refl 5384
law 6748
subst 6739 5384 178 6747 6749
subst 6738 5384 6095 6691 6750
refl 179
law 6752
subst 6737 178 6095 6751 6753
subst 6674 6624 6675 6736 6754
subst 6674 6675 6676 6725 6755
subst 6668 25 5 6673 6756
mp 180 6666 6757
intro 6758
mp 2913 829 6759
intro 6760
gen 6761
mp 117 829 6762
intro 6763
dne 6764
intro 6765
gen 6766
gen 6767
mp 186 6665 6768
intro 6769
spec 140 1 829
+ 123 5
= 6772 18
= 4991 123
= 4858 122
imp 6774 6775
+ 433 17
+ 6777 1
= 6778 8
= 6777 5
imp 6779 6780
all 6781
spec 40 123 829
spec 6782 17 6783
spec 6776 5 6784
+ 4858 17
= 6786 1
+ 1 4475
+ 143 5
= 1 6789
= 6789 1
+ 4777 5
= 6792 1
+ 5 4510
spec 6644 1 6645
spec 32 122 6795
+ 17 4858
= 6797 25
refl 6642
law 6799
subst 6798 123 4510 6189 6800
+ 4777 1
+ 17 138
= 6802 6803
= 169 6641
all 6805
spec 23 5 829
spec 6806 122 6807
spec 6804 1 6808
subst 6793 6642 6794 6801 6809
subst 6793 6794 6788 6796 6810
= 6789 13
refl 169
law 6813
subst 6812 145 4475 4802 6814
subst 6791 6695 6788 6811 6815
subst 6790 169 6788 6816 6814
+ 4510 5
+ 6094 17
= 6819 1
+ 1 145
+ 5 143
= 6822 8
refl 6821
law 6824
subst 6823 145 4475 4802 6825
+ 6094 1
= 6827 6247
spec 22 122 6104
spec 6828 5 6829
subst 6820 6821 6788 6826 6830
= 6786 42
refl 6772
law 6833
subst 6832 123 4510 6189 6834
subst 6787 6818 6788 6831 6835
subst 6787 6788 169 6817 6836
subst 6787 169 18 829 6837
mp 6773 6785 6838
mp 124 6771 6839
intro 6840
mp 142 829 6841
intro 6842
gen 6843
mp 172 829 6844
intro 6845
dne 6846
intro 6847
gen 6848
gen 6849
gen 6850
mp 177 6770 6851
intro 6852
+ 1535 1
= 6854 156
imp 6855 89
all 6856
imp 6857 89
* 725 137
+ 6859 1
= 6860 1535
imp 6861 89
all 6862
imp 6863 89
+ 1261 469
+ 1535 6865
= 6866 156
spec 6862 6865 829
+ 744 64
+ 6859 6869
= 6870 986
+ 725 17
= 1 6872
refl 5002
law 6874
subst 6873 5002 137 829 6875
subst 2431 137 5002 6876 3042
* 6872 5
+ 744 6878
+ 6859 6879
* 6872 1
= 6880 6881
= 1 4858
refl 123
law 6884
subst 6883 123 17 829 6885
subst 310 17 123 6886 3618
= 6880 1
+ 1261 1217
+ 1552 6889
+ 64 6890
* 5002 123
* 6872 4858
= 1 6893
= 6893 1
+ 5 433
* 6896 4510
+ 17 725
* 6898 6094
= 6899 1
+ 64 1261
+ 1552 1217
+ 6901 6902
+ 985 744
+ 4226 1228
+ 6904 6905
= 6906 1
+ 1261 6902
+ 64 6908
+ 744 6905
+ 985 6910
= 6911 6028
+ 4226 1
+ 744 6913
+ 4226 6211
= 6914 6915
spec 6218 1552 6219
spec 6916 1217 6917
refl 6909
law 6919
subst 6912 6908 6890 6918 6920
+ 6904 1
= 6922 6212
+ 749 5
+ 6924 1
+ 749 8
= 6925 6926
all 6927
spec 23 64 829
spec 6928 1261 6929
spec 6923 6902 6930
subst 6907 6909 6891 6921 6931
* 5 4510
* 433 4510
+ 6933 6934
* 17 6094
* 725 6094
+ 6936 6937
= 6938 1
+ 6901 6934
+ 6904 6937
= 6941 6922
= 6937 1
+ 436 1535
+ 1384 6859
= 6945 1
+ 1552 1535
+ 4226 6859
= 6948 6913
= 2035 4112
spec 66 433 829
spec 6950 122 6951
refl 6947
law 6953
subst 6949 1535 1217 6952 6954
+ 1 6859
= 6945 6956
spec 6950 1 6951
refl 6944
law 6959
subst 6957 436 1552 6958 6960
subst 6946 6947 6902 6955 6961
* 725 8
+ 1384 2035
= 6963 6964
spec 5283 1 5284
spec 6965 122 6966
subst 6943 6944 6902 6962 6967
refl 6940
law 6969
subst 6942 6934 6902 6968 6970
+ 1 6937
= 6938 6972
= 6936 1
+ 59 1261
+ 69 744
+ 1 744
= 6976 6977
refl 6975
law 6979
subst 6978 59 64 901 6980
* 122 8
+ 158 316
= 6982 6983
all 6984
spec 74 5 829
spec 6985 1 6986
spec 72 122 6987
subst 6974 6975 6901 6981 6988
refl 6935
law 6990
subst 6973 6933 6901 6989 6991
subst 6939 6940 6903 6971 6992
* 6898 1
+ 70 2035
= 6994 6995
* 145 1
+ 316 59
= 6997 6998
all 6999
spec 80 5 829
spec 7000 433 7001
spec 6996 4510 7002
subst 6900 6935 6903 6993 7003
subst 6900 6903 6891 6932 7004
* 6896 123
* 6898 4858
= 7007 6994
refl 7006
law 7009
subst 7008 123 4510 6189 7010
* 1 4858
= 6893 7012
spec 4582 5 4583
refl 6892
law 7015
subst 7013 5002 6896 7014 7016
subst 6895 7006 6897 7011 7017
subst 6895 6897 6891 7005 7018
subst 6894 6892 6891 7019 7016
+ 1552 1261
+ 64 7021
+ 1217 7022
+ 4226 744
+ 985 7024
+ 1228 7025
= 7026 1
+ 1217 7021
+ 64 7028
+ 1228 7024
+ 985 7030
= 7031 6028
= 7030 1
+ 1217 1261
+ 1552 7034
+ 1228 744
+ 4226 7036
= 7037 6913
+ 1228 1
+ 1 1228
= 7039 7040
spec 15 1217 829
spec 7041 1261 7042
refl 7035
law 7044
subst 7038 7034 6889 7043 7045
+ 1228 6913
+ 4226 7039
= 7047 7048
+ 1333 8
+ 1333 1
+ 5 7051
= 7050 7052
all 7053
spec 34 1217 829
spec 7054 1552 7055
spec 7049 1261 7056
subst 7033 7035 6890 7046 7057
refl 7029
law 7059
subst 7032 7028 6890 7058 7060
+ 1228 6028
+ 985 7039
= 7062 7063
spec 7054 64 7055
spec 7064 7021 7065
subst 7027 7029 6891 7061 7066
* 5002 1
+ 1261 7068
+ 1217 7069
+ 1228 6879
= 7071 7039
= 6879 1
+ 64 1552
+ 1261 7074
+ 985 4226
+ 744 7076
= 7077 1
+ 1261 1552
+ 64 7079
+ 744 4226
+ 985 7081
= 7082 6028
= 6211 6977
spec 15 1261 829
spec 7084 1552 7085
refl 7080
law 7087
subst 7083 7079 7021 7086 7088
spec 6213 1552 6220
subst 7078 7080 7022 7089 7090
= 6879 6211
= 6878 1
* 6896 1
* 6898 5
= 7095 1
+ 59 436
+ 69 1384
= 7098 1
+ 64 436
+ 985 1384
= 7101 6028
refl 7100
law 7103
subst 7102 436 1552 6958 7104
= 7098 5252
refl 7097
law 7107
subst 7106 59 64 901 7108
subst 7099 7100 7074 7105 7109
spec 6996 1 7002
subst 7096 7097 7074 7110 7111
= 6878 64
refl 7068
law 7114
subst 7113 5002 6896 7014 7115
subst 7093 7094 7074 7112 7116
refl 7069
law 7118
subst 7092 7068 7074 7117 7119
subst 7073 7075 7022 7091 7120
refl 7070
law 7122
subst 7072 7069 7022 7121 7123
+ 1 6879
= 6880 7125
+ 1535 7069
refl 7127
law 7128
subst 7126 1535 1217 6952 7129
subst 6888 7070 7023 7124 7130
subst 6888 7023 6891 7067 7131
subst 6888 6891 6892 7020 7132
subst 6882 123 17 6887 7133
subst 6871 5002 137 6877 7134
mp 6867 6868 7135
intro 7136
mp 6864 829 7137
intro 7138
gen 7139
mp 126 829 7140
intro 7141
dne 7142
mp 6858 829 7143
intro 7144
gen 7145
mp 141 829 7146
intro 7147
dne 7148
intro 7149
intro 7150
gen 7151
gen 7152
gen 7153
gen 7154
mp 168 6853 7155
intro 7156
+ 433 122
+ 7158 1
= 7159 143
imp 7160 89
all 7161
imp 7162 89
+ 725 137
+ 7164 1
= 7165 7158
imp 7166 89
all 7167
imp 7168 89
+ 7158 8
= 7170 143
spec 7167 8 829
+ 7164 18
= 7173 4510
+ 6872 1
= 7173 7175
= 7173 1
+ 122 433
+ 5 7178
+ 1 7179
+ 5002 123
+ 6872 4858
= 1 7182
= 7182 1
+ 6896 4510
+ 6898 6094
= 7186 1
+ 1 7178
+ 5 7188
spec 32 7178 6795
+ 433 4510
+ 5 7191
+ 725 6094
+ 17 7193
= 7194 25
= 7193 1
+ 1 7158
+ 5 7164
= 7198 8
spec 4582 122 4583
refl 7197
law 7201
subst 7199 7158 7178 7200 7202
+ 1222 8
+ 5 4711
= 7204 7205
all 7206
spec 34 433 829
spec 7207 1 7208
spec 4466 122 7209
subst 7196 7197 7188 7203 7210
refl 7192
law 7212
subst 7195 7191 7188 7211 7213
+ 6898 1
+ 17 2896
= 7215 7216
spec 6806 433 6807
spec 7217 4510 7218
subst 7187 7192 7189 7214 7219
subst 7187 7189 7180 7190 7220
+ 6896 123
+ 6898 4858
= 7223 7215
refl 7222
law 7225
subst 7224 123 4510 6189 7226
+ 1 4858
= 7182 7228
refl 7181
law 7230
subst 7229 5002 6896 7014 7231
subst 7184 7222 7185 7227 7232
subst 7184 7185 7180 7221 7233
subst 7183 7181 7180 7234 7231
+ 7178 13
+ 137 725
+ 7237 4934
= 7238 1
+ 1 6896
+ 122 7240
+ 5 6898
+ 137 7242
= 7243 1
+ 122 6896
+ 1 7245
+ 137 6898
+ 5 7247
= 7248 8
+ 137 25
= 7250 6803
spec 6252 5 6253
spec 7251 433 7252
refl 7246
law 7254
subst 7249 7245 7179 7253 7255
spec 6248 6896 6254
subst 7244 7246 7180 7256 7257
+ 433 13
+ 122 7259
+ 725 4934
+ 137 7261
= 7262 138
= 7261 1
+ 1 5002
+ 5 6872
= 7266 8
refl 7265
law 7268
subst 7267 5002 6896 7014 7269
spec 4466 5 7209
subst 7264 7265 7240 7270 7271
refl 7260
law 7273
subst 7263 7259 7240 7272 7274
+ 7237 1
+ 137 2896
= 7276 7277
= 5003 6249
all 7279
spec 23 122 829
spec 7280 433 7281
spec 7278 13 7282
subst 7239 7260 7241 7275 7283
subst 7239 7241 7180 7258 7284
+ 7178 8
+ 7237 18
= 7287 7276
refl 7286
law 7289
subst 7288 8 13 4956 7290
+ 1 18
= 7173 7292
refl 7170
law 7294
subst 7293 7158 7178 7200 7295
subst 7177 7286 7236 7291 7296
subst 7177 7236 7180 7285 7297
subst 7177 7180 7181 7235 7298
subst 7176 123 17 6887 7299
subst 7174 5002 137 6877 7300
mp 7171 7172 7301
intro 7302
mp 7169 829 7303
intro 7304
gen 7305
mp 126 829 7306
intro 7307
dne 7308
mp 7163 829 7309
intro 7310
gen 7311
mp 141 829 7312
intro 7313
dne 7314
intro 7315
intro 7316
gen 7317
gen 7318
gen 7319
gen 7320
mp 155 7157 7321
intro 7322
= 6246 17
spec 2893 8 829
+ 433 18
= 7326 1
= 7326 13
= 1 6777
refl 4858
law 7330
subst 7329 4858 122 829 7331
refl 122
law 7333
subst 854 122 4858 7332 7334
+ 1 6094
+ 6777 5
= 1 7337
= 7337 1
+ 17 433
+ 7340 5
= 7341 1
+ 5 3028
spec 32 137 6795
+ 17 5002
= 7345 25
spec 4218 1 4219
refl 6247
law 7348
subst 7346 138 3028 7347 7349
+ 7340 1
+ 17 2891
= 7351 7352
spec 6806 137 6807
spec 7353 1 7354
subst 7342 6247 7343 7350 7355
subst 7342 7343 7336 7344 7356
= 7337 13
spec 4218 5 4219
refl 4991
law 7360
subst 7358 4858 6094 7359 7361
subst 7339 6827 7336 7357 7362
subst 7338 4991 7336 7363 7361
+ 137 13
+ 433 4934
= 7366 1
+ 5 6777
= 7368 8
refl 7228
law 7370
subst 7369 4858 6094 7359 7371
spec 4467 1 4468
spec 6251 5 7373
subst 7367 7228 7336 7372 7374
= 7326 2891
refl 6246
law 7377
subst 7376 8 13 4956 7378
subst 7327 7365 7336 7375 7379
subst 7327 7336 4991 7364 7380
subst 7328 4858 122 7335 7381
subst 7327 123 17 6887 7382
mp 7324 7325 7383
intro 7384
mp 2895 829 7385
intro 7386
gen 7387
mp 126 829 7388
intro 7389
dne 7390
mp 5398 829 7391
intro 7392
gen 7393
mp 126 829 7394
intro 7395
dne 7396
intro 7397
intro 7398
gen 7399
gen 7400
gen 7401
mp 136 7323 7402
intro 7403
= 4010 1
spec 116 0 829
= 5452 1
subst 7407 5 1 829 4012
mp 7405 7406 7408
intro 7409
intro 7410
gen 7411
gen 7412
mp 121 7404 7413
intro 7414
spec 110 1 829
mp 3 7416 2569
intro 7417
gen 7418
mp 113 7415 7419
intro 7420
= 5500 1
spec 105 0 829
mp 7422 7423 5504
intro 7424
gen 7425
mp 108 7421 7426
intro 7427
* 1 0
= 7429 0
spec 100 0 829
mul0 1
law 7432
mp 7430 7431 7433
intro 7434
gen 7435
mp 103 7428 7436
intro 7437
spec 95 1 829
spec 56 1 829
mp 56 7439 7440
intro 7441
gen 7442
mp 98 7438 7443
intro 7444
spec 90 51 829
mp 53 7446 6160
intro 7447
gen 7448
mp 93 7445 7449
intro 7450
* 69 203
* 17 231
= 7452 7453
imp 84 7454
all 7455
* 59 0
* 5 7429
= 7457 7458
ind 84
* 69 0
= 7461 1
= 2347 70
= 1 3562
refl 7429
law 7465
subst 7464 7429 0 7433 7466
refl 3562
law 7468
subst 7463 0 7429 7467 7469
= 1 2347
mul0 5
law 7472
subst 7471 3562 0 7473 7469
subst 1959 3562 7458 7470 7474
mul0 59
law 7476
subst 7462 0 7458 7475 7477
mp 7459 7460 7478
* 536 6
= 7480 1
+ 82 69
* 536 5
+ 7483 536
= 7484 1
+ 83 69
* 122 69
+ 7487 536
= 7488 1
+ 59 5
* 17 7490
+ 69 17
* 122 7492
= 7493 316
= 1 6068
mulS 5 1
law 7496
refl 231
law 7498
subst 7495 231 7490 7497 7499
refl 7491
law 7501
subst 7494 7490 231 7500 7502
= 1 7493
* 122 295
+ 7487 316
= 7505 7506
* 137 8
+ 467 469
= 7508 7509
all 7510
spec 74 17 829
spec 7511 59 7512
spec 7507 5 7513
subst 7504 7491 7486 7514 7502
subst 7489 7491 7453 7503 7515
+ 1 536
= 7484 7517
refl 7482
law 7519
subst 7518 82 83 829 7520
subst 7485 7486 7453 7516 7521
mulS 69 1
law 7523
subst 7481 7482 7453 7522 7524
intro 7525
gen 7526
mp 7456 7479 7527
gen 7528
gen 7529
mp 87 7451 7530
intro 7531
* 4966 5
= 7533 1
* 1 18
* 5 4966
= 7536 1
+ 898 64
+ 1261 985
= 7539 1
+ 70 64
+ 158 985
= 7542 2307
spec 66 1 829
spec 65 5 7544
refl 7541
law 7546
subst 7543 64 59 7545 7547
= 7539 6158
spec 65 17 7544
refl 7538
law 7551
subst 7549 898 70 7550 7552
subst 7540 7541 77 7548 7553
* 5 123
+ 1261 59
= 7555 7556
spec 73 17 6167
spec 7557 5 7558
subst 7537 7538 77 7554 7559
* 4966 1
* 1 4966
= 7561 7562
spec 66 18 829
spec 7563 1 7564
subst 7534 7535 77 7560 7565
gen 7566
gen 7567
gen 7568
mp 81 7532 7569
intro 7570
* 17 6309
+ 69 230
= 7572 7573
imp 72 7574
all 7575
* 5 5500
+ 59 3562
= 7577 7578
ind 72
* 17 4010
= 7581 1
= 69 1
+ 59 0
+ 69 0
= 7585 295
refl 7584
law 7587
subst 7586 0 3562 7474 7588
= 1 7585
add0 59
law 7591
subst 7590 7584 59 7592 7588
subst 7583 7584 7578 7589 7593
= 7581 70
refl 7577
law 7596
subst 7595 5500 1 5504 7597
subst 7582 59 7578 7594 7598
mp 7579 7580 7599
* 122 6324
= 7601 1
* 17 9
* 122 6322
= 7604 1
+ 68 17
* 122 18
+ 7607 122
= 7608 1
+ 71 17
+ 536 158
+ 7611 122
= 7612 1
+ 70 17
+ 69 7614
+ 158 122
+ 536 7616
= 7617 537
mulS 17 1
law 7619
subst 5983 230 7614 7620 5985
refl 7615
law 7622
subst 7618 7614 230 7621 7623
+ 7611 1
+ 536 2307
= 7625 7626
+ 2627 1
+ 594 8
= 7628 7629
all 7630
spec 23 69 829
spec 7631 70 7632
spec 7627 17 7633
subst 7613 7615 7573 7624 7634
= 7608 4510
refl 7606
law 7637
subst 7636 68 71 829 7638
subst 7609 7610 7573 7635 7639
mulS 17 8
law 7641
subst 7605 7606 7573 7640 7642
= 7601 316
refl 7572
law 7645
subst 7644 6309 9 6327 7646
subst 7602 7603 7573 7643 7647
intro 7648
gen 7649
mp 7576 7600 7650
gen 7651
gen 7652
mp 75 7571 7653
intro 7654
* 203 5
= 231 7656
imp 65 7657
all 7658
= 7429 48
ind 65
= 3562 1
= 1 2572
spec 49 1 829
refl 48
law 7665
subst 7663 48 0 7664 7666
subst 7662 0 48 7667 7433
mp 7660 7661 7668
= 6068 1
= 7492 1
+ 64 5
* 6 17
= 1 7673
spec 62 1 829
spec 61 5 7675
refl 7656
law 7677
subst 7674 7656 7672 7676 7678
= 7492 42
refl 7490
law 7681
subst 7680 59 64 829 7682
subst 7671 7672 7656 7679 7683
subst 7670 7490 7656 7684 7497
intro 7685
gen 7686
mp 7659 7669 7687
gen 7688
mp 67 7655 7689
intro 7690
* 6 203
+ 231 203
= 7692 7693
imp 61 7694
all 7695
+ 7429 0
= 5749 7697
ind 61
= 5753 1
+ 3562 0
= 1 7701
add0 7429
law 7703
refl 7697
law 7705
subst 7702 7697 7429 7704 7706
subst 1959 7429 7697 7707 7467
subst 7700 0 7697 7708 5757
mp 7698 7699 7709
* 178 6
= 7711 1
+ 2926 178
= 7713 1
+ 60 6
+ 69 5
+ 7716 178
= 7717 1
+ 60 5
s 7719
+ 7716 17
s 7721
= 7722 1
+ 7490 1
s 7724
+ 7492 5
s 7726
= 7727 1
+ 7490 203
+ 7492 6
= 7730 6595
refl 7729
law 7732
subst 7731 7490 231 7500 7733
= 1 7730
addS 7490 1
law 7736
subst 7735 7729 7725 7737 7733
subst 7728 7729 7693 7734 7738
= 7722 203
+ 7716 1
+ 295 5
= 7741 7742
+ 2560 1
+ 537 5
= 7744 7745
all 7746
spec 29 59 829
spec 7747 1 7748
spec 7743 5 7749
refl 7720
law 7751
subst 7740 7719 7724 7750 7752
subst 7723 7725 7693 7739 7753
addS 60 5
law 7755
subst 7718 7720 7693 7754 7756
= 7713 6599
subst 7758 58 60 829 5884
subst 7714 7715 7693 7757 7759
mulS 6 1
law 7761
subst 7712 5882 7693 7760 7762
intro 7763
gen 7764
mp 7696 7710 7765
gen 7766
mp 63 7691 7767
intro 7768
* 51 203
= 7770 203
imp 56 7771
all 7772
* 51 0
= 7774 0
ind 56
mul0 51
law 7777
mp 7775 7776 7778
* 51 6
= 7780 1
+ 55 51
* 51 5
+ 7783 51
= 7784 1
+ 55 0
s 7786
+ 7783 0
s 7788
= 7789 1
s 55
s 7783
= 7792 203
refl 7791
law 7794
subst 7793 55 1 829 7795
= 7789 203
add0 55
law 7798
refl 7787
law 7800
subst 7797 7786 55 7799 7801
subst 7790 7791 203 7796 7802
addS 55 0
law 7804
subst 7785 7787 203 7803 7805
mulS 51 1
law 7807
subst 7781 7782 203 7806 7808
intro 7809
gen 7810
mp 7773 7779 7811
mp 57 7769 7812
intro 7813
= 6156 1
+ 7429 1
+ 3562 5
= 7817 1
= 7817 13
refl 7816
law 7820
subst 7819 7429 0 7433 7821
subst 7818 2 1 2569 7822
mulS 1 0
law 7824
subst 7815 7816 1 7823 7825
gen 7826
mp 54 7814 7827
intro 7828
* 0 203
= 7830 0
imp 49 7831
all 7832
* 0 0
= 7834 0
ind 49
mul0 0
law 7837
mp 7835 7836 7838
* 0 6
= 7840 1
+ 48 0
+ 2572 0
= 7843 1
add0 48
law 7845
subst 7844 48 0 829 7846
mulS 0 1
law 7848
subst 7841 7842 0 7847 7849
intro 7850
gen 7851
mp 7833 7839 7852
mp 50 7829 7853
intro 7854
= 123 25
imp 7856 5992
= 138 8
imp 7858 2646
all 7859
spec 40 17 829
spec 7860 5 7861
spec 7857 1 7862
= 145 1
= 4475 1
spec 14 5 5494
subst 7865 13 8 7866 829
subst 7864 42 8 7867 4513
mp 36 7863 7868
intro 7869
gen 7870
gen 7871
gen 7872
mp 47 7855 7873
intro 7874
+ 17 203
= 7876 6309
imp 7877 37
imp 38 7878
all 7879
= 4010 5500
imp 7881 114
ind 38
subst 7407 5500 1 5504 829
subst 610 4010 1 7884 6613
intro 7885
mp 7882 7883 7886
= 6676 9
inj 25 8
law 7889
+ 122 6
= 7891 1
subst 7892 6309 9 6327 829
= 1 7891
addS 17 1
law 7895
refl 7876
law 7897
subst 7894 7876 6676 7896 7898
subst 6679 7876 9 7893 7899
mp 7888 7890 7900
mp 36 829 7901
intro 7902
intro 7903
gen 7904
mp 7880 7887 7905
gen 7906
gen 7907
mp 41 7875 7908
intro 7909
+ 122 18
= 7911 1
+ 4966 5
= 7913 1
+ 4934 1
+ 5057 1
+ 17 123
= 7916 7917
spec 6806 17 6807
spec 7918 1 7919
= 7913 13
spec 4511 5 4512
refl 19
law 7923
subst 7921 18 4934 7922 7924
subst 7914 7915 31 7920 7925
= 1 7913
+ 4966 1
+ 122 25
= 7928 7929
= 4991 6246
all 7931
spec 23 17 829
spec 7932 5 7933
spec 7930 1 7934
subst 7927 19 20 7935 7924
subst 7912 19 31 7926 7936
gen 7937
gen 7938
gen 7939
mp 35 7910 7940
intro 7941
+ 17 13
+ 145 17
= 1 7944
spec 7932 1 7933
spec 6805 5 7946
refl 26
law 7948
subst 7945 26 7943 7947 7949
= 7911 123
refl 20
law 7952
subst 7951 8 13 4956 7953
subst 7912 7943 26 7950 7954
subst 7914 20 26 7955 7935
gen 7956
gen 7957
gen 7958
mp 30 7942 7959
intro 7960
+ 18 203
+ 17 6309
= 7962 7963
imp 21 7964
all 7965
+ 8 0
+ 5 5500
= 7967 7968
ind 21
+ 18 0
= 7971 1
= 18 25
= 1 4010
refl 5500
law 7975
subst 7974 5500 1 5504 7976
refl 8
law 7978
subst 7973 1 5500 7977 7979
add0 8
law 7981
subst 7972 8 7968 7980 7982
mp 7969 7970 7983
+ 4966 6
= 7985 1
s 19
s 7913
= 7988 1
s 20
s 7911
= 7991 1
+ 17 9
+ 122 6322
= 7994 123
refl 7993
law 7996
subst 7995 9 6309 6330 7997
= 1 7994
addS 17 8
law 8000
subst 7999 7993 7990 8001 7997
subst 7992 7993 7963 7998 8002
= 7988 203
refl 7987
law 8005
subst 8004 19 20 829 8006
subst 7989 7990 7963 8003 8007
addS 18 1
law 8009
subst 7986 7987 7963 8008 8010
intro 8011
gen 8012
mp 7966 7984 8013
gen 8014
gen 8015
mp 24 7961 8016
intro 8017
+ 203 5
= 6309 8019
imp 14 8020
all 8021
= 5500 2
ind 14
= 1 4992
refl 2
law 8026
subst 8025 2 1 2569 8027
subst 7405 1 2 8028 5504
mp 8023 8024 8029
s 13
+ 6 17
= 1 8032
spec 11 1 829
spec 10 5 8034
refl 8019
law 8036
subst 8033 8019 8031 8035 8037
= 6322 203
refl 9
law 8040
subst 8039 8 13 829 8041
subst 6323 8031 8019 8038 8042
subst 6607 9 8019 8043 6327
intro 8044
gen 8045
mp 8022 8030 8046
gen 8047
mp 16 8018 8048
intro 8049
+ 6 203
s 6309
= 8051 8052
imp 10 8053
all 8054
+ 203 0
= 8056 5501
ind 10
+ 6 0
= 8059 1
subst 6548 1 5500 7977 6570
add0 203
law 8062
subst 8060 203 5501 8061 8063
mp 8057 8058 8064
+ 178 6
= 8066 1
s 7
s 6608
= 8069 1
s 9
s 6322
= 8072 203
refl 8071
law 8074
subst 8073 9 6309 6330 8075
= 8069 203
refl 8068
law 8078
subst 8077 7 9 829 8079
subst 8070 8071 8052 8076 8080
addS 6 1
law 8082
subst 8067 8068 8052 8081 8083
intro 8084
gen 8085
mp 8055 8065 8086
gen 8087
mp 12 8050 8088
intro 8089
+ 0 203
= 8091 203
imp 3 8092
all 8093
+ 0 0
= 8095 0
ind 3
add0 0
law 8098
mp 8096 8097 8099
+ 0 6
= 8101 1
s 2
s 4992
= 8104 203
refl 8103
law 8106
subst 8105 2 1 829 8107
addS 0 1
law 8109
subst 8102 8103 203 8108 8110
intro 8111
gen 8112
mp 8094 8100 8113
mp 4 8090 8114"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 13
theorem result5 : part5.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part5.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 13 result5 bodyOk))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → (((((∀ n3 : Nat, (((n0 * n3) = (n1 * n2)) → False)) → False) → ((((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → False) → ((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False))) → ((((((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → False) → ((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False)) → ((∀ n3 : Nat, (((n0 * n3) = (n1 * n2)) → False)) → False)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → (((∃ n3 : Nat, ((n0 * n3) = (n1 * n2))) → (((∃ n3 : Nat, ((n0 * n3) = n1)) → False) → (∃ n3 : Nat, ((n0 * n3) = n2)))) ∧ ((((∃ n3 : Nat, ((n0 * n3) = n1)) → False) → (∃ n3 : Nat, ((n0 * n3) = n2))) → (∃ n3 : Nat, ((n0 * n3) = (n1 * n2))))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Peanlib.Checked.nat_prime_dvd_mul

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace Peanlib.Checked.nat_prime_dvd_mul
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

end Peanlib.Checked.nat_prime_dvd_mul


namespace Peanlib.Checked.nat_prime_two
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
= 4 2
bot
imp 5 6
all 7
imp 8 6
v n1
* 10 3
= 11 2
imp 12 6
all 13
imp 14 6
= 3 1
imp 16 6
= 3 2
imp 17 18
imp 15 19
all 20
imp 21 6
imp 9 22
imp 23 6"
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
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 8 6
imp 93 83
all 94
imp 95 83
all 96
= 5 1
= 25 5
imp 99 83
all 100
imp 101 83
imp 98 102
all 103
all 104
v n3
+ 106 1
= 107 17
imp 108 83
all 109
imp 110 83
= 107 5
imp 112 83
all 113
imp 114 83
imp 102 115
imp 111 116
all 117
all 118
all 119
v n4
+ 121 1
= 122 106
imp 123 83
all 124
imp 125 83
+ 121 17
+ 127 1
+ 106 5
= 128 129
imp 130 83
all 131
imp 132 83
imp 102 133
imp 126 134
all 135
all 136
all 137
all 138
* 121 17
+ 140 1
* 106 5
= 141 142
imp 143 83
all 144
imp 145 83
imp 102 146
imp 126 147
all 148
all 149
all 150
all 151
s 17
+ 153 1
= 154 6
imp 155 83
all 156
imp 157 83
imp 102 158
all 159
all 160
= 7 5
imp 162 83
all 163
imp 164 83
imp 165 83
all 166
= 154 5
imp 168 83
all 169
imp 170 83
imp 98 83
imp 171 172
all 173
all 174
= 1 0
imp 176 83
s 1
= 5 178
imp 179 83
all 180
imp 181 83
imp 177 182
all 183
imp 102 83
= 8 17
imp 186 83
all 187
imp 188 83
imp 185 189
all 190
all 191
imp 172 171
imp 102 193
all 194
all 195
imp 189 98
imp 102 197
all 198
all 199
* 0 0
+ 201 1
= 202 0
imp 203 83
all 204
imp 205 83
+ 51 1
* 51 51
= 207 208
imp 209 83
all 210
imp 211 83
imp 212 83
imp 206 213
imp 214 83
= 7 17
imp 216 83
all 217
imp 218 83
imp 185 219
all 220
all 221
imp 171 83
imp 223 189
all 224
all 225
* 5 5
s 227
+ 228 1
* 6 6
= 229 230
imp 231 83
all 232
imp 233 83
all 234
+ 227 1
= 236 227
imp 237 83
all 238
imp 239 83
imp 234 83
imp 240 241
imp 242 83
all 243
= 236 17
imp 245 83
all 246
imp 247 83
= 154 230
imp 249 83
all 250
imp 251 83
imp 252 83
imp 248 253
imp 254 83
s 106
= 236 256
imp 257 83
all 258
imp 259 83
s 256
+ 261 1
= 262 230
imp 263 83
all 264
imp 265 83
imp 266 83
imp 260 267
imp 268 83
imp 269 83
all 270
imp 271 83
imp 255 272
all 273
all 274
imp 255 83
all 276
imp 277 83
all 278
= 70 5
imp 280 83
all 281
imp 282 83
= 5 51
imp 284 83
s 51
+ 286 1
= 287 5
imp 288 83
all 289
imp 290 83
= 59 17
imp 292 83
all 293
imp 294 83
= 1 51
imp 296 83
= 1 5
imp 297 298
imp 295 299
all 300
imp 301 83
imp 291 302
imp 303 83
imp 304 83
imp 172 305
imp 285 306
imp 283 307
all 308
all 309
= 287 17
imp 311 83
all 312
imp 313 83
imp 171 305
imp 314 315
imp 283 316
all 317
all 318
s 121
+ 320 1
= 321 106
imp 322 83
all 323
imp 324 83
= 207 17
imp 326 83
all 327
imp 328 83
s 140
+ 330 1
= 331 142
imp 332 83
all 333
imp 334 83
imp 102 335
imp 329 336
imp 325 337
all 338
all 339
all 340
all 341
= 7 227
imp 343 83
all 344
imp 345 83
imp 291 346
all 347
imp 255 219
imp 314 349
all 350
all 351
all 349
imp 291 353
all 354
imp 298 83
imp 356 83
imp 297 357
imp 358 83
imp 359 83
imp 295 360
imp 361 83
imp 362 83
all 363
imp 364 83
imp 305 365
imp 291 366
all 367
= 48 5
imp 369 83
all 370
imp 371 83
imp 372 176
all 373
= 5 0
imp 375 83
imp 177 376
imp 283 377
all 378
all 379
= 207 5
imp 381 83
all 382
imp 383 83
= 25 69
imp 385 83
all 386
imp 387 83
imp 384 388
all 389
all 390
imp 177 102
imp 283 392
all 393
all 394
imp 219 83
imp 291 396
imp 397 83
imp 398 83
imp 295 399
imp 400 83
imp 401 83
all 402
imp 403 83
imp 305 404
imp 291 405
all 406
* 17 17
+ 408 1
= 409 106
imp 410 83
all 411
imp 412 83
= 236 106
imp 414 83
all 415
imp 416 83
+ 256 1
= 418 230
imp 419 83
all 420
imp 421 83
imp 422 83
imp 417 423
imp 424 83
imp 425 102
imp 413 426
all 427
all 428
all 429
all 426
imp 295 83
imp 431 432
imp 291 433
all 434
imp 435 83
imp 291 436
imp 437 83
imp 304 438
imp 438 304
imp 440 83
imp 439 441
imp 442 83
all 443
= 59 106
imp 445 83
all 446
imp 447 83
imp 448 83
imp 189 449
imp 291 450
all 451
= 1 17
imp 297 453
imp 448 454
all 455
imp 456 83
imp 314 457
imp 458 83
imp 452 459
imp 252 460
imp 314 461
all 462
all 463
= 8 51
imp 465 83
all 466
imp 467 83
= 59 286
imp 469 83
all 470
imp 471 83
imp 472 83
imp 468 473
imp 291 474
all 475
s 286
+ 477 1
* 286 286
= 478 479
imp 480 83
all 481
imp 482 83
= 287 286
imp 484 83
all 485
imp 486 83
= 478 230
imp 488 83
all 489
imp 490 83
imp 189 473
imp 291 492
all 493
= 1 286
imp 297 495
imp 472 496
all 497
imp 498 83
imp 487 499
imp 500 83
imp 494 501
imp 491 502
imp 487 503
hyp
spec 463 286 505
spec 504 51 506
+ 286 0
= 508 286
spec 485 0 505
= 508 1
+ 51 51
= 1 512
= 512 1
+ 51 0
s 515
= 516 178
add0 51
law 518
refl 516
law 520
subst 517 515 51 519 521
addS 51 0
law 523
subst 514 516 286 522 524
refl 512
law 526
subst 513 512 286 525 527
refl 286
law 529
subst 495 286 512 528 530
+ 512 0
add0 512
law 533
+ 1 0
= 508 535
refl 508
law 537
subst 536 286 512 528 538
subst 511 532 512 534 539
subst 511 512 286 531 540
mp 509 510 541
intro 542
mp 487 507 543
+ 477 51
= 545 479
spec 481 51 505
= 545 1
+ 51 512
+ 51 549
= 1 479
= 479 1
* 512 512
= 553 1
+ 512 512
+ 512 1
+ 51 207
= 556 557
+ 51 5
+ 559 1
+ 51 8
= 560 561
all 562
spec 23 51 505
spec 563 51 564
spec 558 512 565
* 51 512
+ 567 567
= 568 1
+ 512 567
= 570 556
= 567 1
+ 208 208
= 573 1
+ 51 208
= 575 207
spec 56 51 505
refl 575
law 578
subst 576 208 51 577 579
+ 1 208
= 573 581
refl 573
law 583
subst 582 208 51 577 584
subst 574 575 512 580 585
* 51 207
+ 208 55
= 587 588
* 51 8
* 51 5
+ 591 55
= 590 592
all 593
spec 74 51 505
spec 594 51 595
spec 589 51 596
subst 572 573 512 586 597
refl 570
law 599
subst 571 567 512 598 600
+ 1 567
= 568 602
refl 568
law 604
subst 603 567 512 598 605
subst 569 570 555 601 606
* 512 1
+ 55 55
= 608 609
* 559 1
+ 55 59
= 611 612
all 613
spec 80 51 505
spec 614 51 615
spec 610 512 616
subst 554 568 555 607 617
subst 554 555 550 566 618
* 512 286
= 620 608
refl 620
law 622
subst 621 286 512 528 623
* 1 286
= 479 625
refl 479
law 627
subst 626 286 512 528 628
subst 552 620 553 624 629
subst 552 553 550 619 630
subst 551 479 550 631 628
+ 549 51
= 633 1
+ 512 51
+ 51 635
= 636 207
spec 558 51 565
refl 636
law 639
subst 637 635 549 638 640
+ 549 1
+ 51 556
= 642 643
spec 563 512 564
spec 644 51 645
subst 634 636 550 641 646
+ 1 51
= 545 648
= 477 1
s 512
= 1 635
= 635 1
s 532
= 654 178
refl 654
law 656
subst 655 532 512 534 657
addS 512 0
law 659
subst 653 654 651 658 660
refl 635
law 662
subst 652 635 651 661 663
= 477 178
refl 477
law 666
subst 665 286 512 528 667
subst 650 651 635 664 668
subst 650 635 549 638 669
refl 545
law 671
subst 649 477 549 670 672
subst 548 633 550 647 673
subst 548 550 479 632 674
mp 546 547 675
intro 676
mp 483 544 677
= 287 51
imp 679 83
all 680
imp 681 83
spec 166 51 505
imp 102 291
imp 314 684
all 685
spec 119 286 505
spec 686 1 687
spec 685 51 688
mp 291 689 505
mp 468 690 505
mp 682 683 691
intro 692
intro 693
intro 694
gen 695
mp 476 678 696
intro 697
= 236 121
imp 699 83
all 700
imp 701 83
= 321 230
imp 703 83
all 704
imp 705 83
imp 706 83
imp 702 707
imp 708 83
imp 709 102
all 710
imp 711 449
imp 291 712
all 713
imp 714 83
imp 314 715
imp 716 83
imp 459 717
imp 717 459
imp 719 83
imp 718 720
spec 443 5 505
mp 719 505 505
intro 723
intro 724
mp 721 722 725
intro 726
dne 727
mp 314 505 505
= 8 106
imp 730 83
all 731
imp 732 83
= 59 121
imp 734 83
all 735
imp 736 83
imp 737 83
imp 733 738
imp 291 739
spec 740 1 505
mp 291 741 505
= 418 5
imp 743 83
all 744
imp 745 83
imp 746 83
imp 747 733
spec 225 5 505
spec 748 1 749
imp 709 83
all 751
spec 278 17 505
= 321 121
imp 754 83
all 755
imp 756 83
spec 166 106 505
* 256 256
+ 759 1
= 760 121
imp 761 83
all 762
imp 763 83
= 321 759
imp 765 83
all 766
imp 767 83
v n5
s 769
+ 770 1
* 320 320
= 771 772
imp 773 83
all 774
imp 775 83
+ 772 1
= 777 5
imp 778 83
all 779
imp 780 83
= 771 5
imp 782 83
all 783
imp 784 83
imp 781 785
imp 776 786
v n6
s 788
+ 789 1
= 790 17
imp 791 83
all 792
imp 793 83
= 790 5
imp 795 83
all 796
imp 797 83
imp 102 798
imp 794 799
all 800
* 153 153
spec 119 256 505
spec 801 802 803
spec 787 106 804
mp 768 805 505
= 760 227
imp 807 83
all 808
imp 809 83
= 777 408
imp 811 83
all 812
imp 813 83
= 409 5
imp 815 83
all 816
imp 817 83
imp 818 781
imp 814 819
* 770 770
+ 821 1
= 822 17
imp 823 83
all 824
imp 825 83
= 822 5
imp 827 83
all 828
imp 829 83
imp 102 830
imp 826 831
all 832
* 1 1
spec 119 802 505
spec 833 834 835
spec 820 106 836
= 321 17
imp 838 83
all 839
imp 840 83
= 321 5
imp 842 83
all 843
imp 844 83
= 777 69
imp 846 83
all 847
imp 848 83
imp 845 849
imp 841 850
= 771 106
imp 852 83
all 853
imp 854 83
* 770 17
+ 856 1
= 857 142
imp 858 83
all 859
imp 860 83
imp 102 861
imp 855 862
all 863
= 790 106
imp 865 83
all 866
imp 867 83
* 789 17
+ 869 1
= 870 142
imp 871 83
all 872
imp 873 83
imp 102 874
imp 868 875
all 876
all 877
spec 151 153 505
spec 878 1 879
spec 864 153 880
spec 851 1 881
= 418 17
imp 883 83
all 884
imp 885 83
imp 115 845
imp 325 887
= 771 17
imp 889 83
all 890
imp 891 83
imp 102 785
imp 892 893
all 894
spec 119 153 505
spec 895 5 896
spec 888 1 897
mp 886 898 505
= 236 769
imp 900 83
all 901
imp 902 83
= 771 230
imp 904 83
all 905
imp 906 83
imp 907 83
imp 903 908
imp 909 83
imp 910 115
spec 911 1 505
mp 709 912 505
mp 102 899 913
mp 746 882 914
mp 746 915 914
mp 810 837 916
mp 702 505 505
intro 918
intro 919
mp 708 505 920
intro 921
dne 922
mp 702 917 923
mp 764 806 924
mp 757 758 925
mp 83 505 926
intro 927
gen 928
mp 752 753 929
intro 930
dne 931
intro 932
mp 223 750 933
mp 189 742 934
mp 448 935 505
intro 936
intro 937
intro 938
gen 939
mp 714 729 940
intro 941
mp 717 728 942
intro 943
intro 944
intro 945
gen 946
gen 947
mp 464 698 948
intro 949
mp 291 505 505
intro 951
intro 952
mp 303 505 953
intro 954
dne 955
mp 291 505 956
imp 425 83
all 958
spec 278 5 505
= 287 106
imp 961 83
all 962
imp 963 83
= 1 106
imp 297 965
imp 737 966
all 967
imp 968 83
imp 964 969
imp 970 83
= 154 106
imp 972 83
all 973
imp 974 83
= 70 106
imp 976 83
all 977
imp 978 83
* 106 1
= 980 5
imp 981 83
all 982
imp 983 83
imp 746 305
imp 964 985
imp 984 986
spec 318 5 505
spec 987 17 988
mp 979 989 505
mp 314 990 505
= 7 106
imp 992 83
all 993
imp 994 83
= 418 153
imp 996 83
all 997
imp 998 83
imp 171 746
imp 999 1000
imp 102 845
imp 841 1002
all 1003
spec 119 6 505
spec 1004 178 1005
spec 1001 17 1006
= 418 6
imp 1008 83
all 1009
imp 1010 83
imp 115 1011
spec 160 5 505
spec 1012 1 1013
imp 709 115
spec 1015 1 505
mp 425 1016 505
mp 102 1014 1017
mp 158 1007 1018
= 7 121
imp 1020 83
all 1021
imp 1022 83
imp 709 1023
spec 354 17 505
mp 964 505 505
intro 1026
intro 1027
mp 970 505 1028
intro 1029
dne 1030
mp 964 1025 1031
spec 1024 1 1032
mp 425 1033 505
mp 995 1019 1034
mp 975 991 1035
mp 971 1036 505
mp 83 505 1037
intro 1038
gen 1039
mp 959 960 1040
intro 1041
dne 1042
intro 1043
intro 1044
intro 1045
gen 1046
mp 435 957 1047
intro 1048
intro 1049
mp 439 505 1050
spec 406 1 505
mp 291 1052 505
mp 305 1053 505
imp 910 102
all 1055
imp 1056 738
imp 291 1057
spec 1058 1 505
= 51 1
imp 1060 83
imp 1061 291
imp 384 1062
spec 195 51 505
spec 1063 1 1064
= 0 1
imp 1066 83
imp 1067 384
imp 91 1068
spec 195 0 505
spec 1069 1 1070
spec 91 1 505
mp 91 1071 1072
= 17 0
imp 1074 83
spec 379 1 505
spec 378 17 1076
= 64 17
spec 446 5 505
* 5 17
= 1080 1
= 1 69
* 1 17
= 70 1083
spec 66 5 505
spec 1084 1 1085
refl 59
law 1087
subst 1082 59 64 1086 1088
subst 1081 59 17 505 1089
mp 1078 1079 1090
intro 1091
mp 448 1077 1092
= 0 17
= 207 106
imp 1095 83
all 1096
imp 1097 83
imp 384 1067
spec 174 0 505
spec 1099 17 1100
= 207 286
imp 1102 83
all 1103
imp 1104 83
imp 291 384
imp 1105 1106
imp 102 384
imp 329 1108
all 1109
spec 119 51 505
spec 1110 286 1111
spec 1107 17 1112
spec 96 51 505
mp 1105 1113 1114
mp 964 1115 505
mp 1098 1101 1116
refl 17
law 1118
subst 965 17 0 505 1119
mp 1094 1117 1120
intro 1121
mp 1075 1093 1122
refl 0
law 1124
subst 176 0 1 505 1125
mp 176 1123 1126
intro 1127
mp 1067 1073 1128
mp 384 1065 1129
= 5 17
= 17 1
imp 1132 83
imp 746 1133
spec 174 5 505
spec 1134 17 1135
mp 975 1136 505
= 70 17
refl 1
law 1139
subst 298 1 51 505 1140
spec 53 5 505
subst 1138 51 1 1141 1142
subst 1082 59 5 1143 1088
subst 1132 59 17 505 1144
mp 1131 1137 1145
intro 1146
refl 51
law 1148
subst 296 51 1 505 1149
mp 296 1147 1150
intro 1151
mp 1061 1130 1152
mp 291 1059 1153
= 409 121
imp 1155 83
all 1156
imp 1157 83
* 106 106
+ 1159 1
= 1160 769
imp 1161 83
all 1162
imp 1163 83
imp 1164 911
= 409 788
imp 1166 83
all 1167
imp 1168 83
= 236 788
imp 1170 83
all 1171
imp 1172 83
= 790 230
imp 1174 83
all 1175
imp 1176 83
imp 1177 83
imp 1173 1178
imp 1179 83
imp 1180 102
imp 1169 1181
all 1182
spec 429 106 505
spec 1183 5 1184
spec 1165 1 1185
* 106 17
+ 1187 1
= 1188 121
imp 1189 83
all 1190
imp 1191 83
= 409 1187
imp 1193 83
all 1194
imp 1195 83
* 121 106
= 1160 1197
imp 1198 83
all 1199
imp 1200 83
+ 1197 1
= 1202 5
imp 1203 83
all 1204
imp 1205 83
= 1160 5
imp 1207 83
all 1208
imp 1209 83
imp 1206 1210
imp 1201 1211
* 121 121
+ 1213 1
= 1214 17
imp 1215 83
all 1216
imp 1217 83
= 1214 5
imp 1219 83
all 1220
imp 1221 83
imp 102 1222
imp 1218 1223
all 1224
spec 119 227 505
spec 1225 69 1226
spec 1212 106 1227
= 25 17
imp 1229 83
all 1230
imp 1231 83
= 25 106
imp 1233 83
all 1234
imp 1235 83
= 107 121
imp 1237 83
all 1238
imp 1239 83
* 121 5
= 1160 1241
imp 1242 83
all 1243
imp 1244 83
imp 115 1245
imp 1240 1246
= 122 769
imp 1248 83
all 1249
imp 1250 83
* 769 5
= 141 1252
imp 1253 83
all 1254
imp 1255 83
imp 102 1256
imp 1251 1257
all 1258
+ 769 1
= 1260 106
imp 1261 83
all 1262
imp 1263 83
* 769 17
+ 1265 1
= 1266 142
imp 1267 83
all 1268
imp 1269 83
imp 102 1270
imp 1264 1271
all 1272
all 1273
spec 151 5 505
spec 1274 17 1275
spec 1259 5 1276
spec 1247 5 1277
imp 111 83
= 122 5
imp 1280 83
all 1281
imp 1282 83
imp 1283 83
= 8 121
imp 1285 83
all 1286
imp 1287 83
imp 1284 1288
spec 191 17 505
spec 1289 5 1290
mp 1279 1291 505
mp 1236 1278 1292
spec 86 5 505
mp 1232 1293 1294
mp 1196 1228 1295
= 69 106
= 1187 1
imp 1298 1206
spec 104 69 505
spec 1299 106 1300
mp 1297 1301 505
mp 1192 1296 1302
mp 1158 1186 1303
mp 709 1304 505
intro 1305
gen 1306
mp 711 1154 1307
mp 448 1308 1092
mp 83 505 1309
intro 1310
all 1015
spec 1058 5 505
mp 314 1313 505
= 1160 121
imp 1315 83
all 1316
imp 1317 83
= 1214 769
imp 1319 83
all 1320
imp 1321 83
imp 910 1283
imp 1322 1323
spec 1183 17 1184
spec 1324 1 1325
= 1160 1187
imp 1327 83
all 1328
imp 1329 83
= 1214 1197
imp 1331 83
all 1332
imp 1333 83
imp 1206 1222
imp 1334 1335
* 769 769
+ 1337 1
= 1338 17
imp 1339 83
all 1340
imp 1341 83
= 1338 5
imp 1343 83
all 1344
imp 1345 83
imp 102 1346
imp 1342 1347
all 1348
spec 119 408 505
spec 1349 69 1350
spec 1336 106 1351
= 107 106
imp 1353 83
all 1354
imp 1355 83
= 122 121
imp 1357 83
all 1358
imp 1359 83
= 1214 1241
imp 1361 83
all 1362
imp 1363 83
imp 1283 1364
imp 1360 1365
= 1260 769
imp 1367 83
all 1368
imp 1369 83
= 1266 1252
imp 1371 83
all 1372
imp 1373 83
imp 102 1374
imp 1370 1375
all 1376
+ 788 1
= 1378 106
imp 1379 83
all 1380
imp 1381 83
* 788 17
+ 1383 1
= 1384 142
imp 1385 83
all 1386
imp 1387 83
imp 102 1388
imp 1382 1389
all 1390
all 1391
spec 151 17 505
spec 1392 17 1393
spec 1377 17 1394
spec 1366 5 1395
spec 86 17 505
mp 1356 1396 1397
mp 111 1398 505
mp 1330 1352 1399
mp 1192 1400 1302
mp 1318 1326 1401
mp 709 1402 505
intro 1403
gen 1404
mp 1312 1314 1405
mp 979 1406 505
mp 83 505 1407
intro 1408
mp 185 1311 1409
intro 1410
dne 1411
mp 83 505 1412
intro 1413
gen 1414
mp 294 505 1415
intro 1416
dne 1417
intro 1418
mp 219 505 505
intro 1420
intro 1421
mp 397 505 1422
intro 1423
dne 1424
mp 219 1419 1425
intro 1426
mp 397 505 953
intro 1428
dne 1429
mp 291 1427 1430
intro 1431
mp 398 505 505
intro 1433
intro 1434
mp 400 505 1435
intro 1436
dne 1437
mp 398 1432 1438
intro 1439
mp 295 505 505
intro 1441
intro 1442
mp 400 505 1443
intro 1444
dne 1445
mp 295 1440 1446
intro 1447
mp 401 1448 505
mp 83 505 1449
intro 1450
gen 1451
mp 403 1054 1452
intro 1453
dne 1454
intro 1455
dne 1456
intro 1457
mp 435 505 505
intro 1459
intro 1460
mp 437 505 1461
intro 1462
dne 1463
mp 435 1458 1464
intro 1465
mp 437 505 953
intro 1467
dne 1468
mp 291 1466 1469
intro 1470
mp 438 1471 505
intro 1472
mp 440 1051 1473
intro 1474
gen 1475
mp 444 950 1476
intro 1477
spec 225 1 505
spec 224 5 1479
= 418 106
imp 1481 83
all 1482
imp 1483 83
spec 166 17 505
+ 230 1
= 1486 106
imp 1487 83
all 1488
imp 1489 83
= 321 802
imp 1491 83
all 1492
imp 1493 83
+ 802 1
= 1495 5
imp 1496 83
all 1497
imp 1498 83
imp 1499 845
imp 1494 1500
* 178 178
spec 895 1502 896
spec 1501 17 1503
mp 422 505 505
intro 1505
intro 1506
mp 424 505 1507
intro 1508
dne 1509
mp 422 1504 1510
= 1486 408
imp 1512 83
all 1513
imp 1514 83
= 1495 1159
imp 1516 83
all 1517
imp 1518 83
imp 1210 1499
imp 1519 1520
= 760 17
imp 1522 83
all 1523
imp 1524 83
= 760 5
imp 1526 83
all 1527
imp 1528 83
imp 102 1529
imp 1525 1530
all 1531
spec 119 1502 505
spec 1532 227 1533
spec 1521 17 1534
= 1495 142
imp 1536 83
all 1537
imp 1538 83
imp 171 1539
imp 975 1540
= 418 121
imp 1542 83
all 1543
imp 1544 83
* 256 17
+ 1546 1
= 1547 1241
imp 1548 83
all 1549
imp 1550 83
imp 102 1551
imp 1545 1552
all 1553
* 320 17
+ 1555 1
= 1556 142
imp 1557 83
all 1558
imp 1559 83
imp 102 1560
imp 325 1561
all 1562
all 1563
spec 151 178 505
spec 1564 5 1565
spec 1554 178 1566
spec 1541 5 1567
mp 219 1568 505
mp 219 1569 505
mp 1515 1535 1570
mp 413 1571 505
mp 1490 1511 1572
mp 1484 1485 1573
intro 1574
mp 396 1480 1575
intro 1576
intro 1577
gen 1578
gen 1579
gen 1580
mp 430 1478 1581
intro 1582
spec 367 1 505
mp 291 1584 505
mp 305 1585 505
imp 995 83
imp 291 1587
imp 1588 83
imp 1589 83
imp 448 1590
imp 1591 83
imp 1592 83
all 1593
imp 1594 83
spec 1593 1 505
spec 378 5 1076
mp 295 1597 505
= 0 5
spec 1099 5 1100
spec 1107 5 1112
mp 1105 1601 1114
mp 314 1602 505
mp 329 1600 1603
refl 5
law 1605
subst 453 5 0 505 1606
mp 1599 1604 1607
intro 1608
mp 376 1598 1609
mp 176 1610 1126
intro 1611
mp 1067 1073 1612
mp 384 1065 1613
mp 296 505 1150
intro 1615
mp 1061 1614 1616
mp 291 505 1617
spec 195 1 505
spec 194 5 1619
spec 394 1 505
spec 393 5 1621
mp 295 1622 505
mp 376 1623 1609
mp 189 1620 1624
mp 356 1625 505
mp 219 1618 1626
intro 1627
mp 398 1441 1628
intro 1629
mp 401 1596 1630
intro 1631
intro 1632
mp 356 505 505
intro 1634
intro 1635
mp 358 505 1636
intro 1637
dne 1638
mp 356 1633 1639
intro 1640
mp 297 505 505
intro 1642
intro 1643
mp 358 505 1644
intro 1645
dne 1646
mp 297 1641 1647
intro 1648
mp 359 505 505
intro 1650
intro 1651
mp 361 505 1652
intro 1653
dne 1654
mp 359 1649 1655
intro 1656
mp 361 505 1443
intro 1658
dne 1659
mp 295 1657 1660
intro 1661
mp 362 1662 505
mp 1595 505 1663
intro 1664
gen 1665
mp 364 1586 1666
intro 1667
dne 1668
intro 1669
intro 1670
gen 1671
mp 407 1583 1672
intro 1673
+ 142 1
= 1675 17
imp 1676 83
all 1677
imp 1678 83
= 107 142
imp 1680 83
all 1681
imp 1682 83
= 122 140
imp 1684 83
all 1685
imp 1686 83
= 141 5
imp 1688 83
all 1689
imp 1690 83
imp 1691 1283
imp 1687 1692
= 1260 17
imp 1694 83
all 1695
imp 1696 83
= 1260 5
imp 1698 83
all 1699
imp 1700 83
imp 102 1701
imp 1697 1702
all 1703
spec 119 17 505
spec 1704 70 1705
spec 1693 5 1706
= 122 1241
imp 1708 83
all 1709
imp 1710 83
imp 384 1711
spec 390 17 505
spec 1712 1 1713
mp 176 505 1126
intro 1715
mp 1067 1073 1716
mp 384 1714 1717
mp 1683 1707 1718
= 142 1
imp 1720 1691
spec 104 70 505
spec 1721 5 1722
mp 280 1723 505
mp 1679 1719 1724
intro 1725
* 17 0
mul0 17
law 1728
= 142 980
refl 70
law 1731
subst 1730 1 0 505 1732
subst 1720 1727 0 1729 1733
= 1 142
subst 1735 70 5 505 1732
subst 1132 70 0 1734 1736
mp 375 505 1737
intro 1738
mp 177 1726 1739
mp 111 505 1740
intro 1741
gen 1742
mp 282 505 1743
intro 1744
dne 1745
intro 1746
intro 1747
gen 1748
gen 1749
mp 395 1674 1750
intro 1751
* 17 51
+ 1753 1
= 1754 69
imp 1755 83
all 1756
imp 1757 83
= 25 1753
imp 1759 83
all 1760
imp 1761 83
* 106 51
= 107 1763
imp 1764 83
all 1765
imp 1766 83
+ 1763 1
= 1768 5
imp 1769 83
all 1770
imp 1771 83
imp 1772 115
imp 1767 1773
= 122 17
imp 1775 83
all 1776
imp 1777 83
imp 102 1283
imp 1778 1779
all 1780
* 5 51
spec 119 5 505
spec 1781 1782 1783
spec 1774 59 1784
= 5 1782
imp 1132 115
spec 104 5 505
spec 1787 1782 1788
= 1 1753
refl 1782
law 1791
subst 1790 1782 5 1142 1792
mp 1786 1789 1793
mp 1762 1785 1794
= 1768 142
imp 1796 83
all 1797
imp 1798 83
imp 384 1799
imp 1356 1800
= 141 1241
imp 1802 83
all 1803
imp 1804 83
imp 102 1805
imp 1360 1806
all 1807
spec 1274 5 1275
spec 1808 51 1809
spec 1801 1 1810
mp 1232 1811 1294
mp 384 1812 505
mp 1758 1795 1813
intro 1814
gen 1815
gen 1816
mp 391 1752 1817
intro 1818
spec 373 1 505
subst 295 5 0 505 505
mp 372 1820 1821
mp 176 505 1822
intro 1823
intro 1824
intro 1825
gen 1826
gen 1827
mp 380 1819 1828
intro 1829
spec 49 1 505
* 0 5
= 1 1832
refl 48
law 1834
subst 1833 48 5 505 1835
subst 1132 48 0 1831 1836
mp 375 505 1837
intro 1838
gen 1839
mp 371 505 1840
intro 1841
dne 1842
intro 1843
gen 1844
mp 374 1830 1845
intro 1846
imp 453 83
imp 1848 83
imp 297 1849
imp 1850 83
imp 1851 83
imp 448 1852
imp 1853 83
imp 1854 83
all 1855
imp 1856 83
spec 1855 1 505
mp 356 1642 505
intro 1859
mp 359 1441 1860
intro 1861
mp 362 1858 1862
intro 1863
mp 1857 505 1864
intro 1865
dne 1866
intro 1867
intro 1868
gen 1869
mp 301 951 1870
intro 1871
mp 304 505 1872
intro 1873
dne 1874
intro 1875
intro 1876
gen 1877
mp 368 1847 1878
intro 1879
imp 425 995
imp 964 1881
spec 351 5 505
spec 1882 1 1883
mp 314 1884 505
mp 255 1885 505
intro 1886
gen 1887
intro 1888
gen 1889
mp 355 1880 1890
intro 1891
imp 115 83
imp 1893 995
spec 221 5 505
spec 1894 1 1895
= 154 17
imp 1897 83
all 1898
imp 1899 83
spec 166 5 505
= 409 17
imp 1902 83
all 1903
imp 1904 83
= 154 408
imp 1906 83
all 1907
imp 1908 83
= 418 1159
imp 1910 83
all 1911
imp 1912 83
imp 1210 746
imp 1913 1914
spec 1004 227 1005
spec 1915 5 1916
spec 347 5 505
mp 314 1918 505
mp 1909 1917 1919
= 409 227
imp 1921 83
all 1922
imp 1923 83
= 1160 408
imp 1925 83
all 1926
imp 1927 83
imp 818 1210
imp 1928 1929
spec 1225 834 1226
spec 1930 5 1931
= 1160 69
imp 1933 83
all 1934
imp 1935 83
imp 115 1936
imp 111 1937
spec 1274 1 1275
spec 149 5 1939
spec 1938 1 1940
mp 102 1941 505
mp 102 1942 505
mp 1924 1932 1943
mp 248 505 505
intro 1945
intro 1946
mp 254 505 1947
intro 1948
dne 1949
mp 248 1944 1950
mp 1905 1920 1951
mp 1900 1901 1952
intro 1953
mp 185 1896 1954
intro 1955
intro 1956
gen 1957
gen 1958
mp 352 1892 1959
intro 1960
s 591
+ 1962 1
= 1963 227
imp 1964 83
all 1965
imp 1966 83
= 7 1962
imp 1968 83
all 1969
imp 1970 83
* 51 17
s 1972
= 154 1973
imp 1974 83
all 1975
imp 1976 83
+ 1973 1
= 1978 5
imp 1979 83
all 1980
imp 1981 83
imp 1982 171
imp 1977 1983
imp 102 746
imp 886 1985
all 1986
s 55
spec 119 178 505
spec 1987 1988 1989
spec 1984 834 1990
= 178 1988
= 6 1
imp 1993 171
spec 104 178 505
spec 1994 1988 1995
= 1 1962
= 1962 1
spec 15 1 505
spec 14 51 1999
+ 5 51
= 1 2001
= 2001 1
s 535
+ 5 0
s 2005
= 2006 178
add0 1
law 2008
refl 2004
law 2010
subst 2007 535 1 2009 2011
addS 1 0
law 2013
subst 2003 2004 178 2012 2014
refl 648
law 2016
subst 2002 648 178 2015 2017
= 1962 178
spec 56 1 505
refl 1988
law 2021
subst 2019 55 1 2020 2022
subst 1998 178 648 2018 2023
subst 1998 648 207 2000 2024
subst 1997 1988 207 2025 2022
subst 1993 648 207 2000 2018
subst 1993 207 1988 2026 2027
mp 1992 1996 2028
mp 1971 1991 2029
= 1978 408
imp 2031 83
all 2032
imp 2033 83
imp 818 1982
imp 2034 2035
* 51 106
s 2037
+ 2038 1
= 2039 17
imp 2040 83
all 2041
imp 2042 83
= 2039 5
imp 2044 83
all 2045
imp 2046 83
imp 102 2047
imp 2043 2048
all 2049
spec 119 1988 505
spec 2050 834 2051
spec 2036 834 2052
= 1978 69
imp 2054 83
all 2055
imp 2056 83
imp 102 2057
imp 329 2058
imp 314 2059
= 1978 142
imp 2061 83
all 2062
imp 2063 83
imp 102 2064
imp 329 2065
imp 964 2066
all 2067
all 2068
spec 341 51 505
spec 2069 1 2070
spec 2068 1 2071
spec 2060 1 2072
mp 291 2073 505
spec 1107 1 1112
mp 1105 2075 1114
mp 291 2076 505
mp 384 2074 2077
spec 86 1 505
mp 86 2078 2079
mp 1967 2053 2080
= 834 834
= 227 1
imp 2083 818
spec 104 834 505
spec 2084 834 2085
refl 834
law 2087
mp 2082 2086 2088
mp 240 2081 2089
mp 1967 2030 2090
intro 2091
gen 2092
mp 348 1961 2093
intro 2094
= 331 1555
imp 2096 83
all 2097
imp 2098 83
* 769 106
s 2100
+ 2101 1
* 770 106
= 2102 2103
imp 2104 83
all 2105
imp 2106 83
+ 2103 1
= 2108 5
imp 2109 83
all 2110
imp 2111 83
= 2102 5
imp 2113 83
all 2114
imp 2115 83
imp 2112 2116
imp 2107 2117
* 788 121
s 2119
+ 2120 1
= 2121 17
imp 2122 83
all 2123
imp 2124 83
= 2121 5
imp 2126 83
all 2127
imp 2128 83
imp 102 2129
imp 2125 2130
all 2131
* 256 5
s 142
spec 119 2134 505
spec 2132 2133 2135
spec 2118 70 2136
+ 140 51
+ 2138 1
= 2139 1555
imp 2140 83
all 2141
imp 2142 83
= 331 2138
imp 2144 83
all 2145
imp 2146 83
+ 2100 51
= 2102 2148
imp 2149 83
all 2150
imp 2151 83
+ 2148 1
= 2153 5
imp 2154 83
all 2155
imp 2156 83
imp 2157 2116
imp 2152 2158
+ 142 51
spec 2132 2160 2135
spec 2159 2133 2161
= 2134 2160
= 330 1
imp 2164 2116
spec 104 2134 505
spec 2165 2160 2166
* 5 106
+ 51 2168
= 1 2138
= 2138 1
+ 2168 51
* 17 121
+ 2173 1
+ 1 2173
= 2174 2175
spec 15 2168 505
spec 2176 51 2177
= 2138 648
* 121 1
* 1 121
= 2180 2181
spec 66 106 505
spec 2182 5 2183
refl 2160
law 2185
subst 2179 142 2168 2184 2186
subst 2171 2172 2169 2178 2187
subst 2170 2160 2169 2188 2186
s 2168
+ 2173 51
= 1 2191
= 2191 1
+ 2168 0
s 2194
+ 2173 0
s 2196
= 2197 178
add0 2168
law 2199
refl 2195
law 2201
subst 2198 2194 2168 2200 2202
addS 2168 0
law 2204
subst 2193 2195 2190 2203 2205
refl 2172
law 2207
subst 2192 2172 2190 2206 2208
= 330 178
refl 2134
law 2211
subst 2210 142 2168 2184 2212
subst 2164 2190 2172 2209 2213
subst 2164 2172 2169 2178 2214
subst 2164 2169 2160 2189 2215
mp 2163 2167 2216
mp 2147 2162 2217
+ 140 17
+ 2219 1
= 2220 1555
imp 2221 83
all 2222
imp 2223 83
= 2139 2219
imp 2225 83
all 2226
imp 2227 83
+ 2100 106
= 2153 2229
imp 2230 83
all 2231
imp 2232 83
+ 2229 1
= 2234 5
imp 2235 83
all 2236
imp 2237 83
imp 2238 2157
imp 2233 2239
+ 2119 51
+ 2241 1
= 2242 17
imp 2243 83
all 2244
imp 2245 83
= 2242 5
imp 2247 83
all 2248
imp 2249 83
imp 102 2250
imp 2246 2251
all 2252
+ 142 5
spec 119 2160 505
spec 2253 2254 2255
spec 2240 2133 2256
= 141 140
imp 2258 83
all 2259
imp 2260 83
+ 2100 1
= 2262 2100
imp 2263 83
all 2264
imp 2265 83
+ 2100 5
= 2153 2267
imp 2268 83
all 2269
imp 2270 83
imp 384 2271
imp 2266 2272
+ 2119 1
= 2274 2119
imp 2275 83
all 2276
imp 2277 83
+ 2119 17
+ 2279 1
+ 2119 5
= 2280 2281
imp 2282 83
all 2283
imp 2284 83
imp 102 2285
imp 2278 2286
all 2287
v n7
* 2289 769
+ 2290 1
= 2291 106
imp 2292 83
all 2293
imp 2294 83
+ 2290 17
+ 2296 1
= 2297 129
imp 2298 83
all 2299
imp 2300 83
imp 102 2301
imp 2295 2302
all 2303
all 2304
spec 138 142 505
spec 2305 142 2306
spec 2288 51 2307
spec 2273 5 2308
spec 86 142 505
mp 2261 2309 2310
mp 329 2311 505
mp 2228 2257 2312
= 2254 2133
= 2219 1
imp 2315 2238
spec 104 2254 505
spec 2316 2133 2317
+ 5 2168
= 1 1555
= 1555 1
+ 51 106
* 2322 5
+ 51 121
* 2324 17
= 2325 1
+ 591 142
+ 1972 140
= 2328 1
+ 5 142
+ 17 140
= 2331 25
refl 2330
law 2333
subst 2332 142 2168 2184 2334
+ 1 140
= 2328 2336
spec 56 5 505
refl 2327
law 2339
subst 2337 591 5 2338 2340
subst 2329 2330 2319 2335 2341
* 2324 1
+ 55 2180
= 2343 2344
spec 614 106 615
spec 2345 5 2346
subst 2326 2327 2319 2342 2347
= 1555 1083
= 320 1
+ 106 51
+ 1 121
= 122 2352
spec 15 106 505
spec 2353 51 2354
+ 121 51
= 1 2356
= 2356 1
+ 106 0
s 2359
+ 121 0
s 2361
= 2362 178
add0 106
law 2364
refl 2360
law 2366
subst 2363 2359 106 2365 2367
addS 106 0
law 2369
subst 2358 2360 256 2368 2370
refl 2351
law 2372
subst 2357 2351 256 2371 2373
subst 2350 2351 2322 2355 2374
refl 2133
law 2376
subst 2349 256 2322 2375 2377
subst 2321 2323 2319 2348 2378
subst 2320 2133 2319 2379 2377
+ 2168 5
spec 2176 5 2177
= 2219 42
refl 2254
law 2384
subst 2383 142 2168 2184 2385
subst 2315 2381 2319 2382 2386
subst 2315 2319 2133 2380 2387
mp 2314 2318 2388
mp 2224 2313 2389
mp 2143 2218 2390
mp 2099 2137 2391
= 771 121
imp 2393 83
all 2394
imp 2395 83
= 2108 1241
imp 2397 83
all 2398
imp 2399 83
imp 115 2400
imp 2396 2401
= 790 769
imp 2403 83
all 2404
imp 2405 83
= 870 1252
imp 2407 83
all 2408
imp 2409 83
imp 102 2410
imp 2406 2411
all 2412
s 2289
+ 2414 1
= 2415 106
imp 2416 83
all 2417
imp 2418 83
* 2414 17
+ 2420 1
= 2421 142
imp 2422 83
all 2423
imp 2424 83
imp 102 2425
imp 2419 2426
all 2427
all 2428
spec 151 256 505
spec 2429 17 2430
spec 2413 5 2431
spec 2402 1 2432
mp 325 2433 505
mp 102 2434 505
mp 1560 2392 2435
intro 2436
intro 2437
intro 2438
gen 2439
gen 2440
gen 2441
gen 2442
mp 342 2095 2443
intro 2444
= 17 51
imp 2446 83
imp 1133 305
imp 2447 2448
imp 984 2449
spec 309 5 505
spec 2450 1 2451
mp 283 2452 505
= 51 5
imp 291 1061
spec 174 51 505
spec 2455 5 2456
mp 314 2457 505
subst 453 5 51 505 1606
mp 2454 2458 2459
intro 2460
mp 285 2453 2461
spec 1134 1 1135
mp 171 2463 505
mp 172 2462 2464
intro 2465
intro 2466
intro 2467
gen 2468
gen 2469
mp 319 2445 2470
intro 2471
mp 301 505 505
intro 2473
intro 2474
mp 303 505 2475
intro 2476
dne 2477
spec 300 5 2478
mp 283 2479 505
mp 285 2480 505
mp 98 505 2481
intro 2482
intro 2483
intro 2484
intro 2485
gen 2486
gen 2487
mp 310 2472 2488
intro 2489
= 236 153
imp 2491 83
all 2492
imp 2493 83
s 153
+ 2495 1
= 2496 230
imp 2497 83
all 2498
imp 2499 83
imp 2500 83
imp 2494 2501
imp 2502 83
imp 2503 83
all 2504
imp 2505 83
imp 278 2506
all 2507
= 236 0
imp 2509 83
all 2510
imp 2511 83
= 207 230
imp 2513 83
all 2514
imp 2515 83
imp 2516 83
imp 2512 2517
imp 2518 83
imp 2519 83
all 2520
imp 2521 83
ind 278
spec 2520 0 505
mp 215 2524 505
intro 2525
mp 2522 2523 2526
= 236 320
imp 2528 83
all 2529
imp 2530 83
s 320
+ 2532 1
= 2533 230
imp 2534 83
all 2535
imp 2536 83
imp 2537 83
imp 2531 2538
imp 2539 83
imp 2540 83
all 2541
imp 2542 83
imp 425 2543
spec 274 5 505
spec 2544 1 2545
mp 255 2546 505
mp 272 505 2547
intro 2548
gen 2549
mp 277 505 2550
intro 2551
dne 2552
intro 2553
gen 2554
mp 2508 2527 2555
mp 279 2490 2556
intro 2557
= 1486 153
imp 2559 83
all 2560
imp 2561 83
s 6
* 2563 2563
= 2496 2564
imp 2565 83
all 2566
imp 2567 83
imp 2568 83
imp 2562 2569
imp 2570 83
spec 270 178 505
* 2495 2495
= 7 2573
imp 2574 83
all 2575
imp 2576 83
imp 2577 83
imp 1499 2578
imp 2579 83
= 8 802
imp 2581 83
all 2582
imp 2583 83
= 230 1
imp 2584 2585
imp 1499 2586
spec 199 1502 505
spec 2587 6 2588
= 262 5
imp 2590 83
all 2591
imp 2592 83
imp 2593 83
= 8 256
imp 2595 83
all 2596
imp 2597 83
imp 2594 2598
spec 225 6 505
spec 2599 1502 2600
mp 2501 2601 505
mp 2562 2589 2602
mp 252 505 505
intro 2604
intro 2605
mp 254 505 2606
intro 2607
dne 2608
mp 252 2603 2609
spec 243 178 505
subst 2580 1502 6 2610 2611
mp 2571 2572 2612
intro 2613
mp 272 505 2614
intro 2615
spec 270 1 505
= 25 153
imp 2618 83
all 2619
imp 2620 83
imp 115 818
imp 413 2622
= 1160 17
imp 2624 83
all 2625
imp 2626 83
imp 102 1210
imp 2627 2628
all 2629
spec 119 834 505
spec 2630 5 2631
spec 2623 6 2632
mp 248 2633 1950
spec 96 5 505
mp 2621 2634 2635
mp 2494 505 2636
mp 2500 2637 505
intro 2638
mp 2503 2617 2639
intro 2640
mp 272 505 2641
intro 2642
mp 2501 2616 2643
intro 2644
dne 2645
intro 2646
gen 2647
gen 2648
mp 275 2558 2649
intro 2650
spec 86 834 505
mp 240 505 2652
spec 234 1 505
mp 234 2653 2654
intro 2655
gen 2656
mp 244 2651 2657
intro 2658
s 834
+ 1 1
+ 2660 2661
= 2662 1502
spec 232 2661 505
+ 5 5
+ 228 2665
= 2666 1
+ 1 834
+ 1 2668
+ 51 2669
= 1 230
* 207 207
* 559 559
= 2673 1
+ 207 2668
spec 563 1 564
spec 562 2668 2676
* 1 207
+ 587 2678
* 51 559
* 5 559
+ 2680 2681
= 2682 1
+ 207 2678
+ 559 2681
= 2685 560
= 2681 1
+ 52 834
+ 1782 227
+ 1 227
= 2689 2690
spec 53 1 505
refl 2688
law 2693
subst 2691 52 1 2692 2694
* 5 207
+ 1782 59
= 2696 2697
spec 74 1 505
spec 73 51 2699
spec 2698 1 2700
subst 2687 2688 2668 2695 2701
refl 2684
law 2703
subst 2686 2678 2668 2702 2704
+ 1 2681
= 2682 2706
= 2680 1
+ 208 591
= 2709 1
+ 51 55
+ 51 591
= 2712 207
refl 2711
law 2714
subst 2713 55 1 2020 2715
+ 1 591
= 2709 2717
refl 588
law 2719
subst 2718 208 51 577 2720
subst 2710 2711 207 2716 2721
spec 589 1 596
subst 2708 588 207 2722 2723
refl 2679
law 2725
subst 2707 587 207 2724 2726
subst 2683 2684 2675 2705 2727
spec 614 1 615
spec 613 207 2729
subst 2674 2679 2675 2728 2730
subst 2674 2675 2670 2677 2731
* 207 178
* 559 6
= 2734 611
refl 2733
law 2736
subst 2735 178 207 2027 2737
* 1 6
= 230 2739
refl 1502
law 2741
subst 2740 178 207 2027 2742
subst 2585 2733 2672 2738 2743
subst 2585 2672 2670 2732 2744
subst 2671 1502 2670 2745 2742
+ 51 834
+ 2747 2661
+ 51 227
+ 2749 2665
= 2750 1
+ 834 2661
+ 51 2752
+ 227 2665
+ 51 2754
= 2755 207
= 2754 1
+ 834 1
+ 1 2758
+ 227 5
+ 5 2760
= 2761 8
= 236 2690
spec 15 834 505
spec 2763 1 2764
refl 2759
law 2766
subst 2762 2758 2668 2765 2767
+ 227 8
+ 5 236
= 2769 2770
+ 408 8
+ 5 409
= 2772 2773
all 2774
spec 34 834 505
spec 2775 1 2776
spec 2771 1 2777
subst 2757 2759 2669 2768 2778
refl 2753
law 2780
subst 2756 2752 2669 2779 2781
+ 2749 1
+ 51 236
= 2783 2784
spec 563 834 564
spec 2785 2661 2786
subst 2751 2753 2670 2782 2787
+ 1 2665
= 2666 2789
= 228 1
+ 834 51
spec 2763 51 2764
+ 227 51
= 1 2794
= 2794 1
+ 834 0
s 2797
+ 227 0
s 2799
= 2800 178
add0 834
law 2802
refl 2798
law 2804
subst 2801 2797 834 2803 2805
addS 834 0
law 2807
subst 2796 2798 2660 2806 2808
refl 2792
law 2810
subst 2795 2792 2660 2809 2811
subst 2791 2792 2747 2793 2812
refl 2662
law 2814
subst 2790 2660 2747 2813 2815
subst 2667 2748 2670 2788 2816
subst 2667 2670 1502 2746 2817
mp 2663 2664 2818
intro 2819
gen 2820
mp 235 2659 2821
intro 2822
imp 189 83
spec 221 1 505
spec 220 5 2825
mp 2824 2826 505
mp 171 505 2827
intro 2828
dne 2829
intro 2830
gen 2831
gen 2832
mp 226 2823 2833
intro 2834
imp 1893 733
spec 191 5 505
spec 2836 1 2837
mp 185 2838 505
mp 189 1620 2839
spec 1787 1 1788
subst 298 1 5 505 1140
mp 98 2841 2842
mp 102 505 2843
intro 2844
mp 356 2840 2845
intro 2846
gen 2847
gen 2848
mp 222 2835 2849
intro 2850
+ 201 0
= 2852 0
spec 204 0 505
= 2852 1
+ 0 0
add0 0
law 2857
= 2852 535
mul0 0
law 2860
refl 2852
law 2862
subst 2859 201 0 2861 2863
subst 2855 2856 0 2858 2864
mp 2853 2854 2865
intro 2866
mp 206 505 2867
= 515 208
spec 210 0 505
= 515 1
= 1 208
refl 208
law 2873
subst 2872 208 51 577 2874
subst 2871 51 208 2875 519
mp 2869 2870 2876
intro 2877
mp 212 2868 2878
intro 2879
mp 215 2851 2880
intro 2881
spec 1004 1 1005
spec 1986 5 2883
imp 1133 746
imp 115 2885
spec 195 5 505
spec 2886 1 2887
mp 102 2888 505
mp 172 2889 505
mp 171 2884 2890
mp 189 2891 505
mp 1900 1901 2892
intro 2893
dne 2894
intro 2895
intro 2896
gen 2897
gen 2898
mp 200 2882 2899
intro 2900
spec 183 1 505
mp 177 2902 505
spec 323 1 505
+ 320 5
= 2905 1
= 1 127
refl 129
law 2908
subst 2907 129 17 505 2909
subst 965 17 129 2910 1119
= 2905 122
subst 453 5 178 505 1606
+ 1 106
+ 51 2914
+ 106 178
+ 121 6
= 1 2917
= 2917 1
+ 106 207
+ 121 559
= 2921 1
+ 51 107
+ 121 5
+ 51 2924
= 2925 207
spec 2353 1 2354
refl 2923
law 2928
subst 2926 107 2914 2927 2929
+ 121 207
+ 51 122
= 2931 2932
+ 769 8
+ 5 1260
= 2934 2935
all 2936
spec 34 106 505
spec 2937 51 2938
spec 2933 1 2939
subst 2922 2923 2915 2930 2940
= 2917 122
refl 2916
law 2943
subst 2942 178 207 2027 2944
subst 2919 2920 2915 2941 2945
subst 2918 2916 2915 2946 2944
+ 2322 1
+ 2324 5
= 2949 1
+ 2324 1
= 2951 2932
spec 563 106 564
spec 2952 1 2953
subst 2950 2923 2915 2930 2954
= 2905 13
refl 418
law 2957
subst 2956 256 2322 2375 2958
subst 2906 2948 2915 2955 2959
subst 2906 2915 2916 2947 2960
subst 2912 178 5 2913 2961
subst 2906 129 17 2911 2962
mp 883 2904 2963
intro 2964
mp 325 505 2965
intro 2966
gen 2967
mp 181 2903 2968
intro 2969
dne 2970
mp 886 505 2971
intro 2972
= 106 1
= 106 107
subst 298 1 0 505 1140
= 1 2359
+ 17 0
add0 17
law 2979
refl 2978
law 2981
subst 2977 2978 17 2980 2982
subst 2975 0 1 2976 2983
subst 2974 25 5 505 2984
mp 37 505 2985
intro 2986
dne 2987
mp 886 505 2988
intro 2989
mp 177 2973 2990
intro 2991
dne 2992
mp 886 505 2993
intro 2994
gen 2995
mp 101 505 2996
intro 2997
dne 2998
intro 2999
intro 3000
gen 3001
gen 3002
mp 196 2901 3003
intro 3004
= 8 153
imp 3006 83
all 3007
imp 3008 83
imp 223 3009
all 3010
imp 191 3011
all 3012
imp 91 83
= 8 0
imp 3015 83
all 3016
imp 3017 83
imp 3014 3018
all 3019
ind 191
mp 91 505 1072
intro 3022
dne 3023
intro 3024
gen 3025
mp 3020 3021 3026
= 25 256
imp 3028 83
all 3029
imp 3030 83
= 8 320
imp 3032 83
all 3033
imp 3034 83
spec 160 1 505
spec 159 17 3036
spec 1289 1 505
= 321 6
imp 3039 83
all 3040
imp 3041 83
imp 1283 3042
spec 160 17 505
spec 3043 1 3044
mp 115 3045 505
subst 845 178 5 2913 3046
mp 886 505 3047
intro 3048
mp 1893 3038 3049
mp 733 3037 3050
subst 3035 178 5 2913 3051
mp 3031 505 3052
intro 3053
gen 3054
mp 181 2903 3055
intro 3056
dne 3057
mp 3009 505 3058
intro 3059
spec 91 6 505
subst 2598 0 1 2976 3061
mp 3009 505 3062
intro 3063
mp 177 3060 3064
intro 3065
dne 3066
intro 3067
gen 3068
intro 3069
gen 3070
mp 3013 3027 3071
mp 192 3005 3072
intro 3073
= 178 0
imp 3075 83
= 6 178
imp 3077 83
all 3078
imp 3079 83
imp 3076 3080
imp 183 3081
all 3082
= 0 0
imp 3084 83
= 0 178
imp 3086 83
all 3087
imp 3088 83
imp 3085 3089
ind 183
mp 3084 505 1125
intro 3092
dne 3093
intro 3094
mp 3090 3091 3095
= 178 178
spec 3078 1 505
refl 178
law 3099
mp 3097 3098 3100
intro 3101
intro 3102
intro 3103
gen 3104
mp 3083 3096 3105
mp 184 3074 3106
intro 3107
mp 171 2884 505
spec 104 1 505
spec 103 5 3110
subst 453 5 1 505 1606
mp 298 3111 3112
mp 189 3109 3113
mp 1900 1901 3114
intro 3115
intro 3116
gen 3117
gen 3118
mp 175 3108 3119
intro 3120
nz 1
law 3122
+ 5 178
= 3124 2005
+ 1 6
= 3126 535
= 6 0
imp 3127 3128
+ 1 153
= 3130 13
= 153 5
imp 3131 3132
all 3133
spec 46 178 505
spec 3134 0 3135
spec 3129 5 3136
+ 17 6
= 3138 1
+ 153 5
= 3140 1
= 1 2978
add0 5
law 3143
refl 2005
law 3145
subst 3142 2005 5 3144 3146
subst 3141 5 2005 3147 505
+ 51 13
= 1 3140
+ 51 17
+ 3151 5
= 3152 1
+ 51 18
= 3154 207
= 25 42
spec 15 5 505
spec 3156 1 3157
refl 561
law 3159
subst 3155 8 13 3158 3160
+ 3151 1
+ 51 25
= 3162 3163
spec 563 5 564
spec 3164 1 3165
subst 3153 561 3149 3161 3166
= 3140 13
= 153 1
spec 3156 51 3157
+ 17 51
= 1 3171
= 3171 1
s 2978
= 3174 178
refl 2006
law 3176
subst 3175 2005 5 3144 3177
addS 5 0
law 3179
subst 3173 2006 6 3178 3180
refl 2001
law 3182
subst 3172 2001 6 3181 3183
subst 3169 2001 559 3170 3184
refl 7
law 3186
subst 3168 6 559 3185 3187
subst 3141 560 3149 3167 3188
subst 3150 7 3149 3189 3187
+ 5 207
+ 17 559
= 3192 1
+ 17 207
= 3194 3163
+ 106 8
+ 5 107
= 3196 3197
all 3198
spec 34 5 505
spec 3199 51 3200
spec 3195 1 3201
subst 3193 561 3149 3161 3202
= 3138 25
refl 3124
law 3205
subst 3204 178 207 2027 3206
subst 3139 3191 3149 3203 3207
subst 3139 3149 7 3190 3208
subst 3139 7 2005 3148 3209
mp 3125 3137 3210
mp 3075 3123 3211
mp 83 505 3212
intro 3213
gen 3214
mp 164 505 3215
intro 3216
dne 3217
intro 3218
gen 3219
mp 167 3121 3220
intro 3221
spec 997 1 505
+ 256 5
= 3224 178
= 1 129
refl 25
law 3227
subst 3226 25 5 505 3228
subst 453 5 25 3229 1606
= 3224 1
+ 51 42
s 25
s 129
= 1 3234
= 3234 1
+ 42 51
+ 5 106
+ 3238 51
= 3239 1
+ 1 3151
= 3191 561
spec 34 1 505
spec 33 51 3243
spec 3242 17 3244
+ 1 3171
+ 5 2351
= 3247 8
= 107 2914
spec 15 17 505
spec 3249 51 3250
refl 3246
law 3252
subst 3248 3171 3151 3251 3253
+ 3238 1
= 3255 3197
spec 23 1 505
spec 22 17 3257
spec 3256 51 3258
subst 3240 3246 3241 3254 3259
subst 3240 3241 3232 3245 3260
s 42
= 1 3239
+ 42 0
s 3264
+ 3238 0
s 3266
= 3267 178
add0 42
law 3269
refl 3265
law 3271
subst 3268 3264 42 3270 3272
addS 42 0
law 3274
subst 3240 3265 3262 3273 3275
refl 3237
law 3277
subst 3263 3237 3262 3276 3278
= 3234 178
spec 3249 1 3250
refl 3233
law 3282
subst 3280 25 42 3281 3283
subst 3236 3262 3237 3279 3284
subst 3236 3237 3232 3261 3285
subst 3235 3233 3232 3286 3283
+ 2322 5
= 3288 1
+ 51 129
= 3290 207
refl 3163
law 3292
subst 3291 25 42 3281 3293
= 2948 2923
spec 563 17 564
spec 3295 1 3296
subst 3289 3163 3232 3294 3297
= 3224 13
= 256 1
= 1 2351
= 2351 1
= 2360 178
refl 3174
law 3304
subst 3303 2978 17 2980 3305
addS 17 0
law 3307
subst 3302 3174 153 3306 3308
refl 3171
law 3310
subst 3301 3171 153 3309 3311
subst 3300 3171 3151 3251 3312
refl 154
law 3314
subst 3299 153 3151 3313 3315
subst 3231 3162 3232 3298 3316
subst 3231 3232 3233 3287 3317
subst 3225 25 5 3230 3318
mp 155 3223 3319
intro 3320
mp 999 505 3321
intro 3322
gen 3323
mp 101 505 3324
intro 3325
dne 3326
intro 3327
gen 3328
gen 3329
mp 161 3222 3330
intro 3331
= 2262 140
imp 3333 83
all 3334
imp 3335 83
= 2274 2100
imp 3337 83
all 3338
imp 3339 83
+ 2168 2180
+ 2100 3341
= 3342 140
spec 3338 3341 505
+ 2173 64
+ 2119 3345
* 1 106
= 3346 3347
+ 769 5
= 1 769
+ 788 17
= 1 3351
refl 3349
law 3353
subst 3352 3349 121 505 3354
refl 121
law 3356
subst 3350 121 3349 3355 3357
* 3351 5
+ 2173 3359
+ 2119 3360
* 3351 1
= 3361 3362
= 1 2924
refl 107
law 3365
subst 3364 107 17 505 3366
subst 965 17 107 3367 1119
= 3361 1
* 1 769
* 106 769
+ 2168 3371
+ 3370 3372
+ 64 3373
* 3349 107
* 3351 2924
= 1 3376
= 3376 1
+ 5 769
* 3379 2914
+ 17 788
+ 5 121
* 3381 3382
= 3383 1
+ 64 2168
+ 3370 3371
+ 3385 3386
+ 1080 2173
* 5 788
* 121 788
+ 3389 3390
+ 3388 3391
= 3392 1
+ 2168 3386
+ 64 3394
+ 2173 3391
+ 1080 3396
+ 1080 1
= 3397 3398
+ 3389 1
+ 2173 3400
+ 3389 2174
= 3401 3402
+ 3371 8
+ 3371 1
+ 5 3405
= 3404 3406
all 3407
spec 34 2168 505
spec 3408 3370 3409
spec 3403 3371 3410
refl 3395
law 3412
subst 3399 3394 3373 3411 3413
+ 3388 1
+ 1080 2174
= 3415 3416
* 17 106
+ 3418 5
+ 3419 1
+ 3418 8
= 3420 3421
all 3422
spec 23 64 505
spec 3423 2168 3424
spec 3417 3386 3425
subst 3393 3395 3374 3414 3426
* 5 2914
* 769 2914
+ 3428 3429
* 17 3382
* 788 3382
+ 3431 3432
= 3433 1
+ 3385 3429
+ 3388 3432
= 3436 3415
= 3432 1
* 769 1
+ 3439 2100
* 788 5
+ 3441 2119
= 3442 1
+ 3370 2100
+ 3389 2119
= 3445 3400
* 788 1
* 1 788
= 3447 3448
spec 66 769 505
spec 3449 106 3450
refl 3444
law 3452
subst 3446 2100 3371 3451 3453
+ 1 2119
= 3442 3455
spec 3449 1 3450
refl 3440
law 3458
subst 3456 3439 3370 3457 3459
subst 3443 3444 3386 3454 3460
* 788 8
+ 3441 3447
= 3462 3463
* 2289 8
* 2289 5
* 2289 1
+ 3466 3467
= 3465 3468
all 3469
spec 74 769 505
spec 3470 1 3471
spec 3464 106 3472
subst 3438 3440 3386 3461 3473
refl 3435
law 3475
subst 3437 3429 3386 3474 3476
+ 1 3432
= 3433 3478
= 3431 1
+ 59 2168
+ 69 2173
= 3482 2175
refl 3481
law 3484
subst 3483 59 64 1086 3485
* 106 8
+ 142 980
= 3487 3488
all 3489
spec 74 5 505
spec 3490 1 3491
spec 72 106 3492
subst 3480 3481 3385 3486 3493
refl 3430
law 3495
subst 3479 3428 3385 3494 3496
subst 3434 3435 3387 3477 3497
* 3381 1
+ 70 3447
= 3499 3500
* 129 1
+ 980 59
= 3502 3503
all 3504
spec 80 5 505
spec 3505 769 3506
spec 3501 2914 3507
subst 3384 3430 3387 3498 3508
subst 3384 3387 3374 3427 3509
* 3379 107
* 3381 2924
= 3512 3499
refl 3511
law 3514
subst 3513 107 2914 2927 3515
* 1 2924
= 3376 3517
+ 1 788
= 1378 3519
spec 15 769 505
spec 3520 5 3521
refl 3375
law 3523
subst 3518 3349 3379 3522 3524
subst 3378 3511 3380 3516 3525
subst 3378 3380 3374 3510 3526
subst 3377 3375 3374 3527 3524
+ 3370 2168
+ 64 3529
+ 3371 3530
+ 3389 2173
+ 1080 3532
+ 3390 3533
= 3534 1
+ 3371 3529
+ 64 3536
+ 3390 3532
+ 1080 3538
= 3539 3398
= 3538 1
+ 3371 2168
+ 3370 3542
+ 3390 2173
+ 3389 3544
= 3545 3400
+ 3390 1
+ 1 3390
= 3547 3548
spec 15 3371 505
spec 3549 2168 3550
refl 3543
law 3552
subst 3546 3542 3372 3551 3553
+ 3390 3400
+ 3389 3547
= 3555 3556
* 769 2289
+ 3558 8
+ 3558 1
+ 5 3560
= 3559 3561
all 3562
spec 34 3371 505
spec 3563 3370 3564
spec 3557 2168 3565
subst 3541 3543 3373 3554 3566
refl 3537
law 3568
subst 3540 3536 3373 3567 3569
+ 3390 3398
+ 1080 3547
= 3571 3572
spec 3563 64 3564
spec 3573 3529 3574
subst 3535 3537 3374 3570 3575
* 3349 1
+ 2168 3577
+ 3371 3578
+ 3390 3360
= 3580 3547
= 3360 1
+ 64 3370
+ 2168 3583
+ 1080 3389
+ 2173 3585
= 3586 1
+ 2168 3370
+ 64 3588
+ 2173 3389
+ 1080 3590
= 3591 3398
spec 2176 3370 2177
refl 3589
law 3594
subst 3592 3588 3529 3593 3595
+ 2173 3398
= 3597 3416
spec 3408 64 3409
spec 3598 3370 3599
subst 3587 3589 3530 3596 3600
= 3360 2174
= 3359 1
* 3379 1
* 3381 5
= 3605 1
+ 59 3439
+ 69 3441
= 3608 1
+ 64 3439
+ 1080 3441
= 3611 3398
refl 3610
law 3613
subst 3612 3439 3370 3457 3614
+ 1 3441
= 3608 3616
refl 3607
law 3618
subst 3617 59 64 1086 3619
subst 3609 3610 3583 3615 3620
spec 3501 1 3507
subst 3606 3607 3583 3621 3622
= 3359 64
refl 3577
law 3625
subst 3624 3349 3379 3522 3626
subst 3603 3604 3583 3623 3627
refl 3578
law 3629
subst 3602 3577 3583 3628 3630
subst 3582 3584 3530 3601 3631
refl 3579
law 3633
subst 3581 3578 3530 3632 3634
+ 1 3360
= 3361 3636
+ 2100 3578
refl 3638
law 3639
subst 3637 2100 3371 3451 3640
subst 3369 3579 3531 3635 3641
subst 3369 3531 3374 3576 3642
subst 3369 3374 3375 3528 3643
subst 3363 107 17 3368 3644
subst 3348 3349 121 3358 3645
mp 3343 3344 3646
intro 3647
mp 3340 505 3648
intro 3649
gen 3650
mp 110 505 3651
intro 3652
dne 3653
mp 3336 505 3654
intro 3655
gen 3656
mp 125 505 3657
intro 3658
dne 3659
intro 3660
intro 3661
gen 3662
gen 3663
gen 3664
gen 3665
mp 152 3332 3666
intro 3667
+ 769 106
+ 3669 1
= 3670 127
imp 3671 83
all 3672
imp 3673 83
+ 788 121
+ 3675 1
= 3676 3669
imp 3677 83
all 3678
imp 3679 83
+ 3669 8
= 3681 127
spec 3678 8 505
+ 3675 18
= 3684 2914
+ 3351 1
= 3684 3686
= 3684 1
+ 106 769
+ 5 3689
+ 1 3690
+ 3349 107
+ 3351 2924
= 1 3693
= 3693 1
+ 3379 2914
+ 3381 3382
= 3697 1
+ 1 3689
+ 5 3699
spec 3199 1 3200
spec 32 3689 3701
+ 769 2914
+ 5 3703
+ 788 3382
+ 17 3705
= 3706 25
= 3705 1
+ 1 3669
+ 5 3675
= 3710 8
spec 3520 106 3521
refl 3709
law 3713
subst 3711 3669 3689 3712 3714
+ 788 8
+ 5 1378
= 3716 3717
+ 2289 8
+ 2289 1
+ 5 3720
= 3719 3721
all 3722
spec 34 769 505
spec 3723 1 3724
spec 3718 106 3725
subst 3708 3709 3699 3715 3726
refl 3704
law 3728
subst 3707 3703 3699 3727 3729
+ 3381 1
+ 17 1378
= 3731 3732
+ 129 1
= 3734 3196
all 3735
spec 23 5 505
spec 3736 769 3737
spec 3733 2914 3738
subst 3698 3704 3700 3730 3739
subst 3698 3700 3691 3702 3740
+ 3379 107
+ 3381 2924
= 3743 3731
refl 3742
law 3745
subst 3744 107 2914 2927 3746
+ 1 2924
= 3693 3748
refl 3692
law 3750
subst 3749 3349 3379 3522 3751
subst 3695 3742 3696 3747 3752
subst 3695 3696 3691 3741 3753
subst 3694 3692 3691 3754 3751
+ 3689 13
+ 121 788
+ 5 17
+ 3757 3758
= 3759 1
+ 1 3379
+ 106 3761
+ 5 3381
+ 121 3763
= 3764 1
+ 106 3379
+ 1 3766
+ 121 3381
+ 5 3768
= 3769 8
+ 121 25
+ 17 122
= 3771 3772
spec 2937 5 2938
spec 3773 769 3774
refl 3767
law 3776
subst 3770 3766 3690 3775 3777
+ 121 8
+ 5 122
= 3779 3780
spec 2937 1 2938
spec 3781 3379 3782
subst 3765 3767 3691 3778 3783
+ 769 13
+ 106 3785
+ 788 3758
+ 121 3787
= 3788 122
= 3787 1
+ 1 3349
+ 5 3351
= 3792 8
refl 3791
law 3794
subst 3793 3349 3379 3522 3795
spec 3718 5 3725
subst 3790 3791 3761 3796 3797
refl 3786
law 3799
subst 3789 3785 3761 3798 3800
+ 3757 1
+ 121 1378
= 3802 3803
+ 3349 1
= 3805 2934
all 3806
spec 23 106 505
spec 3807 769 3808
spec 3804 13 3809
subst 3760 3786 3762 3801 3810
subst 3760 3762 3691 3784 3811
+ 3689 8
+ 3757 18
= 3814 3802
refl 3813
law 3816
subst 3815 8 13 3158 3817
+ 1 18
= 3684 3819
refl 3681
law 3821
subst 3820 3669 3689 3712 3822
subst 3688 3813 3756 3818 3823
subst 3688 3756 3691 3812 3824
subst 3688 3691 3692 3755 3825
subst 3687 107 17 3368 3826
subst 3685 3349 121 3358 3827
mp 3682 3683 3828
intro 3829
mp 3680 505 3830
intro 3831
gen 3832
mp 110 505 3833
intro 3834
dne 3835
mp 3674 505 3836
intro 3837
gen 3838
mp 125 505 3839
intro 3840
dne 3841
intro 3842
intro 3843
gen 3844
gen 3845
gen 3846
gen 3847
mp 139 3668 3848
intro 3849
= 3779 17
spec 1262 8 505
+ 769 18
= 3853 1
= 3853 13
= 1 121
+ 769 17
= 1 3857
refl 2924
law 3859
subst 3858 2924 106 505 3860
refl 106
law 3862
subst 3856 106 2924 3861 3863
+ 1 3382
+ 2924 1
+ 3857 5
= 1 3867
= 3867 1
+ 3382 1
+ 17 769
+ 3871 5
= 3872 1
+ 5 2352
spec 32 121 3701
+ 17 3349
= 3876 25
+ 1 769
= 1260 3878
spec 15 121 505
spec 3879 1 3880
refl 3780
law 3882
subst 3877 122 2352 3881 3883
+ 3871 1
+ 17 1260
= 3885 3886
spec 3736 121 3737
spec 3887 1 3888
subst 3873 3780 3874 3884 3889
subst 3873 3874 3865 3875 3890
= 3867 13
spec 3879 5 3880
refl 3866
law 3894
subst 3892 2924 3382 3893 3895
subst 3869 3870 3865 3891 3896
subst 3868 3866 3865 3897 3895
+ 121 13
+ 769 3758
= 3900 1
+ 5 3857
= 3902 8
refl 3748
law 3904
subst 3903 2924 3382 3893 3905
all 3718
spec 34 121 505
spec 3907 1 3908
spec 2936 5 3909
subst 3901 3748 3865 3906 3910
= 3853 1260
refl 3779
law 3913
subst 3912 8 13 3158 3914
subst 3854 3899 3865 3911 3915
subst 3854 3865 3866 3898 3916
subst 3855 2924 106 3864 3917
subst 3854 107 17 3368 3918
mp 3851 3852 3919
intro 3920
mp 1264 505 3921
intro 3922
gen 3923
mp 110 505 3924
intro 3925
dne 3926
mp 1778 505 3927
intro 3928
gen 3929
mp 110 505 3930
intro 3931
dne 3932
intro 3933
intro 3934
gen 3935
gen 3936
gen 3937
mp 120 3850 3938
intro 3939
= 2005 1
spec 100 0 505
= 2978 1
subst 3943 5 1 505 3144
mp 3941 3942 3944
intro 3945
intro 3946
gen 3947
gen 3948
mp 105 3940 3949
intro 3950
= 648 178
spec 94 51 505
= 1 6
subst 3954 178 207 2027 3100
subst 2003 207 178 3955 2000
mp 3952 3953 3956
intro 3957
gen 3958
mp 97 3951 3959
intro 3960
spec 89 1 505
spec 3 1 505
mp 3 3962 3963
intro 3964
gen 3965
mp 92 3961 3966
intro 3967
= 535 1
spec 84 0 505
mp 3969 3970 2009
intro 3971
gen 3972
mp 87 3968 3973
intro 3974
+ 106 17
* 3976 5
= 3977 1
* 1 18
* 5 3976
= 3980 1
+ 1083 64
+ 2168 1080
= 3983 1
+ 70 64
+ 142 1080
= 3986 1675
spec 66 1 505
spec 65 5 3988
refl 3985
law 3990
subst 3987 64 59 3989 3991
+ 1 1080
= 3983 3993
spec 65 17 3988
refl 3982
law 3996
subst 3994 1083 70 3995 3997
subst 3984 3985 77 3992 3998
* 5 107
+ 2168 59
= 4000 4001
spec 73 17 2699
spec 4002 5 4003
subst 3981 3982 77 3999 4004
* 3976 1
* 1 3976
= 4006 4007
spec 66 18 505
spec 4008 1 4009
subst 3978 3979 77 4005 4010
gen 4011
gen 4012
gen 4013
mp 81 3975 4014
intro 4015
* 17 3124
* 17 178
+ 69 4018
= 4017 4019
imp 72 4020
all 4021
* 5 535
* 5 0
+ 59 4024
= 4023 4025
ind 72
* 17 2005
= 4028 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 4032 4033
= 1 1727
mul0 5
law 4036
refl 4024
law 4038
subst 4035 4024 0 4037 4039
refl 4031
law 4041
subst 4034 0 4024 4040 4042
= 1 4032
add0 59
law 4045
subst 4044 4031 59 4046 4042
subst 4030 4031 4025 4043 4047
= 4028 70
refl 4023
law 4050
subst 4049 535 1 2009 4051
subst 4029 59 4025 4048 4052
mp 4026 4027 4053
* 106 3138
= 4055 1
* 17 9
s 18
* 106 4058
= 4059 1
+ 68 17
* 106 18
+ 4062 106
= 4063 1
+ 71 17
+ 1187 142
+ 4066 106
= 4067 1
+ 70 17
+ 69 4069
+ 142 106
+ 1187 4071
= 4072 1188
* 106 6
= 1 4074
mulS 17 1
law 4076
refl 4018
law 4078
subst 4075 4018 4069 4077 4079
refl 4070
law 4081
subst 4073 4069 4018 4080 4082
+ 4066 1
+ 1187 1675
= 4084 4085
+ 1197 5
+ 4087 1
+ 1197 8
= 4088 4089
all 4090
spec 23 69 505
spec 4091 70 4092
spec 4086 17 4093
subst 4068 4070 4019 4083 4094
= 4063 2914
refl 4061
law 4097
subst 4096 68 71 505 4098
subst 4064 4065 4019 4095 4099
mulS 17 8
law 4101
subst 4060 4061 4019 4100 4102
= 4055 980
addS 5 1
law 4105
refl 4017
law 4107
subst 4104 3124 9 4106 4108
subst 4056 4057 4019 4103 4109
intro 4110
gen 4111
mp 4022 4054 4112
gen 4113
gen 4114
mp 75 4016 4115
intro 4116
* 5 178
* 178 5
= 4118 4119
imp 65 4120
all 4121
* 1 0
= 4123 48
ind 65
= 4024 1
subst 1833 48 0 1831 1835
mul0 1
law 4128
subst 4126 0 48 4127 4129
mp 4124 4125 4130
* 17 6
= 4132 1
+ 59 5
+ 69 17
= 4135 1
+ 64 5
* 6 17
= 1 4138
spec 62 1 505
spec 61 5 4140
refl 4119
law 4142
subst 4139 4119 4137 4141 4143
= 4135 42
refl 4134
law 4146
subst 4145 59 64 505 4147
subst 4136 4137 4119 4144 4148
mulS 5 1
law 4150
subst 4133 4134 4119 4149 4151
intro 4152
gen 4153
mp 4122 4131 4154
gen 4155
mp 67 4117 4156
intro 4157
* 6 178
+ 4118 178
= 4159 4160
imp 61 4161
all 4162
* 178 0
+ 4123 0
= 4164 4165
ind 61
* 6 0
= 4168 1
+ 4024 0
= 1 4170
add0 4123
law 4172
refl 4165
law 4174
subst 4171 4165 4123 4173 4175
= 1 4024
refl 4123
law 4178
subst 4177 4123 0 4129 4179
subst 1066 4123 4165 4176 4180
mul0 178
law 4182
subst 4169 0 4165 4181 4183
mp 4166 4167 4184
* 153 6
= 4186 1
+ 58 6
* 153 5
+ 4189 153
= 4190 1
+ 60 6
+ 69 5
+ 4193 153
= 4194 1
+ 60 5
s 4196
+ 4193 17
s 4198
= 4199 1
+ 4134 1
s 4201
+ 4135 5
s 4203
= 4204 1
+ 4134 178
+ 4135 6
= 4207 3126
= 1 4132
refl 4118
law 4210
subst 4209 4118 4134 4151 4211
refl 4206
law 4213
subst 4208 4134 4118 4212 4214
= 1 4207
addS 4134 1
law 4217
subst 4216 4206 4202 4218 4214
subst 4205 4206 4160 4215 4219
= 4199 178
+ 4193 1
+ 4033 5
= 4222 4223
+ 1187 5
+ 4225 1
+ 1188 5
= 4226 4227
all 4228
spec 29 59 505
spec 4229 1 4230
spec 4224 5 4231
refl 4197
law 4233
subst 4221 4196 4201 4232 4234
subst 4200 4202 4160 4220 4235
addS 60 5
law 4237
subst 4195 4197 4160 4236 4238
= 4190 3130
refl 4188
law 4241
subst 4240 58 60 505 4242
subst 4191 4192 4160 4239 4243
mulS 6 1
law 4245
subst 4187 4188 4160 4244 4246
intro 4247
gen 4248
mp 4163 4185 4249
gen 4250
mp 63 4158 4251
intro 4252
* 51 178
= 4254 178
imp 56 4255
all 4256
* 51 0
= 4258 0
ind 56
mul0 51
law 4261
mp 4259 4260 4262
* 51 6
= 4264 1
+ 55 51
+ 591 51
= 4267 1
+ 55 0
s 4269
+ 591 0
s 4271
= 4272 1
subst 2019 55 1 505 2022
= 4272 178
add0 55
law 4276
refl 4270
law 4278
subst 4275 4269 55 4277 4279
subst 4273 1988 178 4274 4280
addS 55 0
law 4282
subst 4268 4270 178 4281 4283
mulS 51 1
law 4285
subst 4265 4266 178 4284 4286
intro 4287
gen 4288
mp 4257 4263 4289
mp 57 4253 4290
intro 4291
= 1782 1
+ 4123 1
+ 4024 5
= 4295 1
= 4295 13
refl 4294
law 4298
subst 4297 4123 0 4129 4299
subst 4296 2 1 3963 4300
mulS 1 0
law 4302
subst 4293 4294 1 4301 4303
gen 4304
mp 54 4292 4305
intro 4306
* 0 178
= 4308 0
imp 49 4309
all 4310
= 201 0
ind 49
mp 4312 4313 2861
* 0 6
= 4315 1
+ 48 0
+ 1832 0
= 4318 1
add0 48
law 4320
subst 4319 48 0 505 4321
mulS 0 1
law 4323
subst 4316 4317 0 4322 4324
intro 4325
gen 4326
mp 4311 4314 4327
mp 50 4307 4328
intro 4329
= 107 25
= 106 17
imp 4331 4332
= 122 8
= 121 5
imp 4334 4335
all 4336
spec 40 17 505
spec 4337 5 4338
spec 4333 1 4339
= 129 1
= 3238 1
spec 14 5 1999
subst 4342 13 8 4343 505
subst 4341 42 8 4344 3281
mp 36 4340 4345
intro 4346
gen 4347
gen 4348
gen 4349
mp 47 4330 4350
intro 4351
+ 17 178
= 4353 3124
imp 4354 37
imp 38 4355
all 4356
= 2005 535
imp 4358 98
ind 38
subst 3943 535 1 2009 505
subst 1132 2005 1 4361 3147
intro 4362
mp 4359 4360 4363
= 3233 9
inj 25 8
law 4366
+ 106 6
= 4368 1
subst 4369 3124 9 4106 505
= 1 4368
addS 17 1
law 4372
refl 4353
law 4374
subst 4371 4353 3233 4373 4375
subst 3236 4353 9 4370 4376
mp 4365 4367 4377
mp 36 505 4378
intro 4379
intro 4380
gen 4381
mp 4357 4364 4382
gen 4383
gen 4384
mp 41 4352 4385
intro 4386
+ 106 18
= 4388 1
+ 3976 5
= 4390 1
+ 3758 1
+ 17 106
+ 4393 1
+ 17 107
= 4394 4395
spec 3736 17 3737
spec 4396 1 4397
= 4390 13
spec 3249 5 3250
refl 19
law 4401
subst 4399 18 3758 4400 4402
subst 4391 4392 31 4398 4403
= 1 4390
+ 3976 1
+ 106 25
= 4406 4407
= 3866 3779
all 4409
spec 23 17 505
spec 4410 5 4411
spec 4408 1 4412
subst 4405 19 20 4413 4402
subst 4389 19 31 4404 4414
gen 4415
gen 4416
gen 4417
mp 35 4387 4418
intro 4419
+ 17 13
+ 129 17
= 1 4422
spec 4410 1 4411
spec 3735 5 4424
refl 26
law 4426
subst 4423 26 4421 4425 4427
= 4388 107
refl 20
law 4430
subst 4429 8 13 3158 4431
subst 4389 4421 26 4428 4432
subst 4391 20 26 4433 4413
gen 4434
gen 4435
gen 4436
mp 30 4420 4437
intro 4438
+ 18 178
+ 17 3124
= 4440 4441
imp 21 4442
all 4443
+ 8 0
+ 5 535
= 4445 4446
ind 21
+ 18 0
= 4449 1
= 18 25
= 1 2005
refl 535
law 4453
subst 4452 535 1 2009 4454
refl 8
law 4456
subst 4451 1 535 4455 4457
add0 8
law 4459
subst 4450 8 4446 4458 4460
mp 4447 4448 4461
+ 3976 6
= 4463 1
s 19
s 4390
= 4466 1
s 20
s 4388
= 4469 1
+ 17 9
+ 106 4058
= 4472 107
= 1 3138
subst 4474 3124 9 4106 3206
refl 4471
law 4476
subst 4473 9 3124 4475 4477
= 1 4472
addS 17 8
law 4480
subst 4479 4471 4468 4481 4477
subst 4470 4471 4441 4478 4482
= 4466 178
refl 4465
law 4485
subst 4484 19 20 505 4486
subst 4467 4468 4441 4483 4487
addS 18 1
law 4489
subst 4464 4465 4441 4488 4490
intro 4491
gen 4492
mp 4444 4462 4493
gen 4494
gen 4495
mp 24 4439 4496
intro 4497
+ 178 5
= 3124 4499
imp 14 4500
all 4501
= 535 2
ind 14
+ 0 5
= 1 4505
refl 2
law 4507
subst 4506 2 1 3963 4508
subst 3941 1 2 4509 2009
mp 4503 4504 4510
= 4058 1
s 13
+ 6 17
= 1 4514
spec 11 1 505
spec 10 5 4516
refl 4499
law 4518
subst 4515 4499 4513 4517 4519
= 4058 178
refl 9
law 4522
subst 4521 8 13 505 4523
subst 4512 4513 4499 4520 4524
subst 3139 9 4499 4525 4106
intro 4526
gen 4527
mp 4502 4511 4528
gen 4529
mp 16 4498 4530
intro 4531
+ 6 178
s 3124
= 4533 4534
imp 10 4535
all 4536
+ 178 0
= 4538 2004
ind 10
+ 6 0
= 4541 1
subst 3077 1 535 4455 3100
add0 178
law 4544
subst 4542 178 2004 4543 4545
mp 4539 4540 4546
+ 153 6
= 4548 1
s 7
s 3140
= 4551 1
s 9
s 4058
= 4554 178
refl 4553
law 4556
subst 4555 9 3124 4475 4557
= 4551 178
refl 4550
law 4560
subst 4559 7 9 505 4561
subst 4552 4553 4534 4558 4562
addS 6 1
law 4564
subst 4549 4550 4534 4563 4565
intro 4566
gen 4567
mp 4537 4547 4568
gen 4569
mp 12 4532 4570
intro 4571
+ 0 178
= 4573 178
imp 3 4574
all 4575
= 2856 0
ind 3
mp 4577 4578 2858
+ 0 6
= 4580 1
s 2
s 4505
= 4583 178
refl 4582
law 4585
subst 4584 2 1 505 4586
addS 0 1
law 4588
subst 4581 4582 178 4587 4589
intro 4590
gen 4591
mp 4576 4579 4592
mp 4 4572 4593"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3 bodyOk))))
theorem exportedNegative :
    ((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 * n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0)))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ 0)))) ∧ (∀ n0 : Nat, ((∃ n1 : Nat, ((n0 * n1) = (Nat.succ (Nat.succ 0)))) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Peanlib.Checked.nat_prime_two

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace Peanlib.Checked.nat_prime_two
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

end Peanlib.Checked.nat_prime_two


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


namespace Peanlib.Checked.scope_ipp_ordcompl_bound
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n1
z
s 1
= 0 2
bot
imp 3 4
s 2
v n0
+ 6 7
= 8 0
imp 9 4
all 10
imp 11 4
* 0 7
v n2
= 13 14
imp 15 4
all 16
imp 17 4
= 7 2
imp 19 4
= 7 0
imp 20 21
imp 18 22
all 23
imp 24 4
imp 12 25
imp 26 4
v n4
= 8 28
imp 29 4
all 30
imp 31 4
v n5
= 13 33
imp 34 4
all 35
imp 36 4
= 7 28
imp 20 38
imp 37 39
all 40
imp 41 4
imp 32 42
imp 43 4
+ 33 7
= 45 2
imp 46 4
all 47
imp 48 4
v n3
= 50 1
imp 49 51
= 33 1
imp 53 51
* 2 0
s 55
= 8 56
imp 57 4
all 58
imp 59 4
* 7 56
+ 61 2
= 14 62
imp 63 4
all 64
imp 65 4
imp 66 4
imp 60 67
imp 68 4
s 14
+ 70 7
v n9
= 71 72
imp 73 4
all 74
imp 75 4
s 0
+ 77 7
* 70 50
s 79
= 78 80
imp 81 4
all 82
imp 83 4
* 7 80
+ 85 0
= 28 86
imp 87 4
all 88
imp 89 4
imp 90 4
imp 84 91
imp 92 4
v n10
* 0 94
s 95
+ 96 7
s 70
* 98 50
s 99
= 97 100
imp 101 4
all 102
imp 103 4
* 7 100
+ 105 95
= 28 106
imp 107 4
all 108
imp 109 4
imp 110 4
imp 104 111
imp 112 4
imp 93 113
imp 76 114
all 115
all 116
s 50
+ 118 7
v n7
s 120
* 121 0
s 122
= 119 123
imp 124 4
all 125
imp 126 4
* 7 123
+ 128 50
= 14 129
imp 130 4
all 131
imp 132 4
imp 133 4
imp 127 134
imp 135 4
imp 136 4
imp 117 137
imp 138 4
imp 139 4
imp 69 140
imp 141 4
imp 142 4
all 143
imp 144 4
imp 145 4
all 146
imp 147 4
* 7 0
v n6
= 149 150
imp 151 4
imp 148 152
imp 153 4
imp 154 4
all 155
imp 156 4
= 8 33
imp 158 4
all 159
imp 160 4
imp 53 4
* 33 7
= 163 0
imp 164 4
all 165
imp 166 4
imp 167 4
imp 162 168
imp 161 169
imp 170 4
imp 157 171
imp 172 4
imp 173 4
imp 54 174
imp 175 4
imp 176 4
imp 52 177
imp 178 4
imp 179 4
all 180
imp 181 4
imp 44 182
imp 44 4
= 14 1
imp 184 185
imp 186 4
imp 183 187
imp 188 4
= 71 120
imp 190 4
all 191
imp 192 4
v n8
* 0 194
s 195
+ 196 7
= 197 100
imp 198 4
all 199
imp 200 4
+ 105 195
= 28 202
imp 203 4
all 204
imp 205 4
imp 206 4
imp 201 207
imp 208 4
imp 93 209
imp 193 210
all 211
all 212
s 28
+ 214 7
s 33
* 216 0
s 217
= 215 218
imp 219 4
all 220
imp 221 4
* 7 218
+ 223 28
= 14 224
imp 225 4
all 226
imp 227 4
imp 228 4
imp 222 229
imp 230 4
imp 231 4
imp 213 232
imp 233 4
imp 234 4
imp 69 235
imp 236 4
imp 237 4
all 238
imp 239 4
imp 240 4
all 241
imp 242 4
= 0 1
= 7 1
imp 244 245
+ 2 7
= 247 14
imp 248 4
all 249
imp 250 4
= 78 50
imp 252 4
all 253
imp 254 4
* 14 0
+ 256 7
= 257 33
imp 258 4
imp 255 259
imp 260 4
imp 261 4
all 262
imp 263 4
imp 251 264
imp 265 4
imp 246 266
imp 267 4
imp 268 19
imp 243 269
imp 189 270
all 271
all 272
all 273
+ 0 7
= 275 14
imp 276 4
all 277
imp 278 4
imp 274 279
imp 27 280
imp 5 281
all 282
all 283"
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
= 55 5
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
+ 224 1
* 51 5
s 226
= 225 227
imp 228 89
all 229
imp 230 89
* 1 227
+ 232 51
= 17 233
imp 234 89
all 235
imp 236 89
imp 237 89
imp 231 238
imp 239 89
= 174 0
imp 241 89
all 242
imp 243 89
* 173 117
s 245
= 7 246
imp 247 89
all 248
imp 249 89
* 1 246
+ 251 5
= 132 252
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
v n5
* 5 260
s 261
+ 262 1
s 173
* 264 117
s 265
= 263 266
imp 267 89
all 268
imp 269 89
* 1 266
+ 271 261
= 132 272
imp 273 89
all 274
imp 275 89
imp 276 89
imp 270 277
imp 278 89
imp 259 279
imp 244 280
all 281
all 282
imp 240 89
imp 283 284
imp 285 89
imp 286 89
imp 240 287
imp 288 89
imp 289 89
all 290
imp 291 89
imp 292 89
all 293
imp 294 89
all 295
s 132
+ 297 1
= 298 117
imp 299 89
all 300
imp 301 89
+ 51 1
= 303 17
imp 304 89
all 305
imp 306 89
s 151
+ 308 1
= 309 153
imp 310 89
all 311
imp 312 89
imp 113 313
imp 307 314
imp 302 315
all 316
all 317
all 318
all 319
= 7 17
imp 321 89
all 322
imp 323 89
imp 205 324
all 325
all 326
= 303 6
imp 328 89
all 329
imp 330 89
all 331
= 303 5
imp 333 89
all 334
imp 335 89
= 303 69
imp 337 89
all 338
imp 339 89
imp 336 340
imp 307 341
all 342
all 343
* 117 1
= 345 17
imp 346 89
all 347
imp 348 89
= 345 69
imp 350 89
all 351
imp 352 89
imp 349 353
all 354
all 355
all 356
= 25 69
imp 358 89
all 359
imp 360 89
imp 336 361
all 362
all 363
= 8 117
imp 365 89
all 366
imp 367 89
= 59 17
imp 369 89
all 370
imp 371 89
imp 368 372
imp 336 373
all 374
imp 126 89
imp 375 376
imp 377 89
imp 378 89
imp 336 379
imp 380 89
imp 381 89
all 382
imp 383 89
all 384
all 385
s 117
= 7 387
imp 388 89
all 389
imp 390 89
* 387 1
+ 392 5
= 393 17
imp 394 89
all 395
imp 396 89
imp 397 89
imp 391 398
imp 399 89
imp 400 89
all 401
imp 402 89
all 403
all 404
* 246 1
+ 406 5
= 407 132
imp 408 89
all 409
imp 410 89
imp 411 89
imp 250 412
imp 413 89
imp 414 259
all 415
all 416
all 417
all 418
imp 259 89
all 420
imp 421 89
all 422
all 423
all 424
imp 336 202
all 426
* 5 5
* 5 428
s 429
= 58 430
imp 431 89
all 432
imp 433 89
imp 336 434
all 435
* 117 17
* 437 59
* 153 70
= 438 439
all 440
all 441
all 442
all 443
= 303 132
imp 445 89
all 446
imp 447 89
= 8 132
imp 449 89
all 450
imp 451 89
= 59 260
imp 453 89
all 454
imp 455 89
imp 452 456
imp 336 457
all 458
= 25 117
imp 460 89
all 461
imp 462 89
* 173 260
s 464
* 465 5
* 387 260
s 467
* 468 1
s 469
= 466 470
imp 471 89
all 472
imp 473 89
imp 474 89
all 475
imp 476 89
imp 324 477
imp 463 478
imp 459 479
imp 448 480
all 481
all 482
all 483
all 484
s 70
* 5 486
+ 487 1
* 17 488
s 489
s 69
* 491 486
= 490 492
all 493
all 494
all 495
= 59 117
imp 497 89
all 498
imp 499 89
imp 209 500
imp 336 501
all 502
= 7 117
imp 504 89
all 505
imp 506 89
* 6 132
s 508
* 509 1
* 387 132
s 511
* 512 17
s 513
= 510 514
imp 515 89
all 516
imp 517 89
imp 507 518
all 519
imp 520 89
all 521
imp 522 89
imp 503 523
imp 307 524
all 525
all 526
s 392
+ 437 5
* 528 529
+ 17 530
* 1 529
+ 532 17
* 533 387
+ 534 5
= 531 535
all 536
all 537
all 538
all 539
= 174 512
imp 541 89
all 542
imp 543 89
* 1 512
+ 545 17
= 260 546
imp 547 89
all 548
imp 549 89
imp 550 89
imp 544 551
imp 552 89
* 512 1
= 554 5
imp 555 89
all 556
imp 557 89
+ 260 5
= 559 546
imp 560 89
all 561
imp 562 89
imp 563 89
imp 544 564
imp 565 89
imp 558 566
imp 553 567
all 568
all 569
all 570
all 571
all 572
= 303 117
imp 574 89
all 575
imp 576 89
= 59 132
imp 578 89
all 579
imp 580 89
imp 368 581
imp 336 582
all 583
= 5 546
imp 585 89
all 586
imp 587 89
imp 588 89
imp 544 589
imp 590 89
= 174 260
imp 592 89
all 593
imp 594 89
v n6
* 173 596
s 597
= 7 598
imp 599 89
all 600
imp 601 89
v n7
* 1 598
+ 604 5
= 603 605
imp 606 89
all 607
imp 608 89
imp 609 89
imp 602 610
imp 611 89
= 117 605
imp 613 89
all 614
imp 615 89
imp 616 89
imp 602 617
imp 618 89
imp 612 619
imp 595 620
all 621
all 622
imp 623 89
imp 591 624
imp 625 89
imp 626 89
all 627
imp 628 89
imp 368 629
imp 584 630
imp 577 631
all 632
all 633
all 634
all 635
imp 259 452
all 637
all 638
all 639
all 640
s 260
= 298 642
imp 643 89
all 644
imp 645 89
* 297 5
+ 647 117
= 648 260
* 297 1
+ 650 17
= 651 260
imp 652 209
imp 649 653
imp 646 654
all 655
all 656
all 657
all 658
all 659
all 660
= 174 387
imp 662 89
all 663
imp 664 89
+ 392 17
= 666 132
imp 667 89
all 668
imp 669 89
imp 670 89
imp 665 671
imp 672 89
= 393 132
imp 674 89
all 675
imp 676 89
imp 677 89
imp 391 678
imp 679 89
imp 680 109
imp 673 681
all 682
all 683
all 684
all 685
imp 259 414
all 687
all 688
all 689
all 690
= 7 512
imp 692 89
all 693
imp 694 89
+ 545 5
= 260 696
imp 697 89
all 698
imp 699 89
imp 700 89
imp 695 701
imp 702 89
imp 703 109
imp 553 704
all 705
all 706
all 707
all 708
all 709
= 133 5
imp 711 89
all 712
imp 713 89
* 173 132
s 715
= 7 716
imp 717 89
all 718
imp 719 89
* 1 716
+ 721 5
= 117 722
imp 723 89
all 724
imp 725 89
imp 726 89
imp 720 727
imp 728 89
imp 612 729
imp 595 730
all 731
all 732
imp 733 89
all 734
imp 735 89
imp 714 736
imp 375 737
imp 336 738
all 739
all 740
all 741
all 742
+ 387 1
s 647
= 744 745
imp 746 89
all 747
imp 748 89
* 1 745
+ 750 117
= 17 751
imp 752 89
all 753
imp 754 89
imp 755 89
imp 749 756
imp 757 89
= 174 596
imp 759 89
all 760
imp 761 89
* 173 603
s 763
= 7 764
imp 765 89
all 766
imp 767 89
v n8
* 1 764
+ 770 5
= 769 771
imp 772 89
all 773
imp 774 89
imp 775 89
imp 768 776
imp 777 89
imp 778 259
imp 762 779
all 780
all 781
imp 782 89
imp 758 783
imp 784 89
imp 785 89
all 786
imp 787 89
imp 788 89
all 789
imp 790 89
all 791
all 792
all 793
all 794
* 173 769
s 796
= 7 797
imp 798 89
all 799
imp 800 89
v n9
* 1 797
+ 803 5
= 802 804
imp 805 89
all 806
imp 807 89
imp 808 89
imp 801 809
imp 810 89
imp 811 612
imp 595 812
all 813
all 814
= 174 117
imp 816 89
all 817
imp 818 89
= 260 722
imp 820 89
all 821
imp 822 89
imp 823 89
imp 720 824
imp 825 89
imp 826 612
imp 819 827
imp 815 828
all 829
all 830
all 831
all 832
all 833
all 834
all 835
* 5 603
s 837
+ 838 1
= 839 266
imp 840 89
all 841
imp 842 89
+ 271 837
= 132 844
imp 845 89
all 846
imp 847 89
imp 848 89
imp 843 849
imp 850 89
imp 259 851
imp 762 852
all 853
all 854
imp 758 89
imp 855 856
imp 857 89
imp 858 89
imp 240 859
imp 860 89
imp 861 89
all 862
imp 863 89
imp 864 89
all 865
imp 866 89
s 596
= 174 868
imp 869 89
all 870
imp 871 89
imp 872 852
all 873
all 874
* 117 260
s 876
+ 877 1
s 297
* 879 5
s 880
= 878 881
imp 882 89
all 883
imp 884 89
* 1 881
+ 886 876
= 17 887
imp 888 89
all 889
imp 890 89
imp 891 89
imp 885 892
imp 893 89
imp 894 89
imp 875 895
imp 896 89
imp 897 89
imp 240 898
imp 899 89
imp 900 89
all 901
imp 902 89
imp 903 89
all 904
imp 905 89
imp 867 906
all 907
all 908
all 909
= 133 51
imp 911 89
all 912
imp 913 89
= 5 0
imp 914 915
= 17 0
imp 917 915
= 174 603
imp 919 89
all 920
imp 921 89
* 5 802
s 923
+ 924 1
= 925 266
imp 926 89
all 927
imp 928 89
+ 271 923
= 132 930
imp 931 89
all 932
imp 933 89
imp 934 89
imp 929 935
imp 936 89
imp 259 937
imp 922 938
all 939
all 940
* 642 5
s 942
= 744 943
imp 944 89
all 945
imp 946 89
* 1 943
+ 948 117
= 17 949
imp 950 89
all 951
imp 952 89
imp 953 89
imp 947 954
imp 955 89
imp 956 89
imp 941 957
imp 958 89
imp 959 89
imp 240 960
imp 961 89
imp 962 89
all 963
imp 964 89
imp 965 89
all 966
imp 967 89
= 64 117
imp 969 89
imp 968 970
imp 971 89
imp 972 89
all 973
imp 974 89
= 225 132
imp 976 89
all 977
imp 978 89
imp 917 89
* 132 1
= 981 5
imp 982 89
all 983
imp 984 89
imp 985 89
imp 980 986
imp 979 987
imp 988 89
imp 975 989
imp 990 89
imp 991 89
imp 918 992
imp 993 89
imp 994 89
imp 916 995
imp 996 89
imp 997 89
all 998
imp 999 89
imp 1000 89
all 1001
imp 1002 89
all 1003
all 1004
= 225 17
imp 1006 89
all 1007
imp 1008 89
= 1 51
imp 1010 89
= 1 17
imp 1011 1012
imp 500 1013
all 1014
imp 1015 89
imp 1009 1016
imp 1017 89
= 118 51
imp 1019 89
all 1020
imp 1021 89
imp 1022 915
= 117 0
imp 1024 915
* 5 769
s 1026
+ 1027 1
= 1028 266
imp 1029 89
all 1030
imp 1031 89
+ 271 1026
= 132 1033
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
imp 1032 1038
imp 1039 89
imp 259 1040
imp 922 1041
all 1042
all 1043
imp 1044 957
imp 1045 89
imp 1046 89
imp 240 1047
imp 1048 89
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
= 64 132
imp 1056 89
imp 1055 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
= 225 117
imp 1063 89
all 1064
imp 1065 89
imp 1024 89
= 345 5
imp 1068 89
all 1069
imp 1070 89
imp 1071 89
imp 1067 1072
imp 1066 1073
imp 1074 89
imp 1062 1075
imp 1076 89
imp 1077 89
imp 1025 1078
imp 1079 89
imp 1080 89
imp 1023 1081
imp 1082 89
imp 1083 89
all 1084
imp 1085 89
imp 1018 1086
imp 1018 89
imp 1088 196
imp 1089 89
imp 1087 1090
imp 1091 89
imp 1092 89
all 1093
imp 1094 89
all 1095
all 1096
imp 867 89
all 1098
imp 1099 89
all 1100
all 1101
+ 69 1
= 1103 117
imp 1104 89
imp 507 1105
imp 1106 89
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
all 1111
imp 1112 89
imp 336 1113
all 1114
all 1115
= 7 132
imp 1117 89
all 1118
imp 1119 89
+ 437 1
= 1121 132
imp 1122 89
imp 1120 1123
imp 1124 89
imp 1125 89
all 1126
imp 1127 89
imp 577 1128
imp 1129 89
imp 918 1130
imp 1131 89
imp 1107 1132
all 1133
all 1134
all 1135
all 1136
imp 915 196
imp 307 1110
imp 1139 89
imp 1138 1140
imp 1141 89
imp 1142 89
all 1143
imp 1144 89
all 1145
all 1146
= 744 881
imp 1148 89
all 1149
imp 1150 89
+ 886 117
= 17 1152
imp 1153 89
all 1154
imp 1155 89
imp 1156 89
imp 1151 1157
imp 1158 89
imp 1159 89
imp 875 1160
imp 1161 89
imp 1162 89
imp 240 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
* 1 117
= 5 1172
imp 1173 89
imp 1055 1174
imp 1175 89
imp 1176 89
all 1177
imp 1178 89
imp 1171 1179
all 1180
all 1181
all 1182
* 5 596
s 1184
+ 1185 1
= 1186 266
imp 1187 89
all 1188
imp 1189 89
+ 271 1184
= 132 1191
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
imp 1190 1196
imp 1197 89
imp 259 1198
imp 244 1199
all 1200
all 1201
= 744 227
imp 1203 89
all 1204
imp 1205 89
+ 232 117
= 17 1207
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
imp 1206 1212
imp 1213 89
imp 1214 89
imp 1202 1215
imp 1216 89
imp 1217 89
imp 240 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
all 1224
imp 1225 89
imp 1226 1010
all 1227
all 1228
= 298 943
imp 1230 89
all 1231
imp 1232 89
+ 948 132
= 17 1234
imp 1235 89
all 1236
imp 1237 89
imp 1238 89
imp 1233 1239
imp 1240 89
imp 1241 89
imp 1044 1242
imp 1243 89
imp 1244 89
imp 240 1245
imp 1246 89
imp 1247 89
all 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
imp 1055 109
imp 1253 1254
all 1255
all 1256
all 1257
all 1258
= 174 51
imp 1260 89
all 1261
imp 1262 89
imp 1263 280
all 1264
all 1265
* 224 5
s 1267
= 744 1268
imp 1269 89
all 1270
imp 1271 89
* 1 1268
+ 1273 117
= 17 1274
imp 1275 89
all 1276
imp 1277 89
imp 1278 89
imp 1272 1279
imp 1280 89
imp 1281 89
imp 1266 1282
imp 1283 89
imp 1284 89
imp 240 1285
imp 1286 89
imp 1287 89
all 1288
imp 1289 89
imp 1290 89
all 1291
imp 1292 89
all 1293
= 1121 5
imp 1295 89
all 1296
imp 1297 89
imp 867 1298
all 1299
all 1300
imp 1011 1301
all 1302
= 1 117
imp 1011 1304
imp 581 1305
all 1306
imp 1307 89
imp 1066 1308
imp 1309 89
imp 126 205
imp 1311 89
imp 867 1312
imp 307 1313
imp 1310 1314
all 1315
all 1316
all 1317
+ 260 1
= 1319 51
imp 1320 89
all 1321
imp 1322 89
imp 1323 917
imp 1024 917
= 174 769
imp 1326 89
all 1327
imp 1328 89
v n10
* 5 1330
s 1331
+ 1332 1
= 1333 266
imp 1334 89
all 1335
imp 1336 89
+ 271 1331
= 132 1338
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
imp 1337 1343
imp 1344 89
imp 259 1345
imp 1329 1346
all 1347
all 1348
* 868 5
s 1350
= 744 1351
imp 1352 89
all 1353
imp 1354 89
* 1 1351
+ 1356 117
= 17 1357
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
imp 1355 1362
imp 1363 89
imp 1364 89
imp 1349 1365
imp 1366 89
imp 1367 89
imp 240 1368
imp 1369 89
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
all 1374
imp 1375 89
* 1 17
= 1377 132
imp 1378 89
imp 1376 1379
imp 1380 89
imp 1381 89
all 1382
imp 1383 89
= 225 260
imp 1385 89
all 1386
imp 1387 89
* 260 1
= 1389 17
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
imp 1067 1394
imp 1388 1395
imp 1396 89
imp 1384 1397
imp 1398 89
imp 1399 89
imp 1325 1400
imp 1401 89
imp 1402 89
imp 1324 1403
imp 1404 89
imp 968 969
imp 1405 1406
all 1407
all 1408
all 1409
all 1410
all 1411
imp 914 917
= 132 0
imp 1414 917
imp 1329 938
all 1416
all 1417
imp 1418 1365
imp 1419 89
imp 1420 89
imp 240 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
all 1427
imp 1428 89
= 64 260
imp 1430 89
imp 1429 1431
imp 1432 89
imp 1433 89
all 1434
imp 1435 89
imp 1414 89
imp 1437 986
imp 979 1438
imp 1439 89
imp 1436 1440
imp 1441 89
imp 1442 89
imp 1415 1443
imp 1444 89
imp 1445 89
imp 1413 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
imp 1310 1451
imp 1310 89
imp 1453 915
imp 1454 89
imp 1452 1455
imp 1456 89
imp 867 581
imp 1457 1458
all 1459
all 1460
all 1461
all 1462
= 744 260
imp 1464 89
all 1465
imp 1466 89
* 132 117
+ 1468 17
= 1469 260
imp 1470 89
imp 1467 1471
imp 1472 89
= 7 260
imp 1474 89
all 1475
imp 1476 89
* 132 5
+ 1478 1
= 1479 260
imp 1480 89
imp 1477 1481
imp 1482 89
= 117 5
= 17 1
imp 1485 89
imp 1484 1486
imp 1487 89
imp 1483 1488
imp 1473 1489
all 1490
all 1491
all 1492
all 1493
all 1494
all 1495
imp 917 196
+ 153 1
= 1498 132
imp 1499 89
imp 1120 1500
imp 1501 89
imp 1502 89
all 1503
imp 1504 89
imp 577 1505
imp 1506 89
imp 1497 1507
imp 1508 89
imp 1509 109
imp 1132 1510
all 1511
all 1512
all 1513
all 1514
imp 867 336
all 1516
all 1517
imp 336 1518
all 1519
imp 1457 1516
all 1521
all 1522
all 1523
all 1524
= 1 132
imp 1011 1526
imp 456 1527
all 1528
imp 1529 89
imp 979 1530
imp 1531 89
imp 1323 1024
= 260 0
imp 1534 1024
= 174 802
imp 1536 89
all 1537
imp 1538 89
imp 1539 1346
all 1540
all 1541
s 603
* 1543 5
s 1544
= 744 1545
imp 1546 89
all 1547
imp 1548 89
* 1 1545
+ 1550 117
= 17 1551
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
imp 1549 1556
imp 1557 89
imp 1558 89
imp 1542 1559
imp 1560 89
imp 1561 89
imp 240 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
= 64 596
imp 1571 89
imp 1570 1572
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
imp 1534 89
= 1389 5
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
imp 1578 1583
imp 1388 1584
imp 1585 89
imp 1577 1586
imp 1587 89
imp 1588 89
imp 1535 1589
imp 1590 89
imp 1591 89
imp 1533 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
imp 1532 1597
imp 1532 89
imp 1599 917
imp 1600 89
imp 1598 1601
imp 1602 89
= 1103 260
imp 1604 89
imp 507 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
imp 307 1610
imp 1611 89
imp 1138 1612
imp 1613 89
imp 1614 578
imp 1253 1615
imp 1603 1616
all 1617
all 1618
all 1619
all 1620
all 1621
imp 1414 915
imp 1055 1431
imp 1624 89
imp 1625 89
all 1626
imp 1627 89
imp 1437 1072
imp 1066 1629
imp 1630 89
imp 1628 1631
imp 1632 89
imp 1633 89
imp 1623 1634
imp 1635 89
imp 1636 89
imp 1023 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 1018 1642
imp 1643 1090
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
hyp
spec 1096 5 1649
spec 1648 1 1650
imp 762 1041
all 1652
all 1653
imp 1654 856
imp 1655 89
imp 1656 89
imp 240 1657
imp 1658 89
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
all 1663
imp 1664 89
imp 1665 89
all 1666
imp 1667 89
spec 1101 5 1649
spec 1668 1 1669
= 118 132
imp 1671 89
all 1672
imp 1673 89
imp 1614 89
all 1675
= 1103 596
imp 1677 89
imp 507 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 307 1683
imp 1684 89
imp 1138 1685
imp 1686 89
imp 1687 89
all 1688
imp 1689 89
spec 1146 117 1649
spec 1690 1 1691
= 133 260
imp 1693 89
all 1694
imp 1695 89
= 118 260
imp 1697 89
all 1698
imp 1699 89
imp 1700 89
imp 1696 1701
+ 1543 1
= 1703 943
imp 1704 89
all 1705
imp 1706 89
+ 948 603
= 17 1708
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
imp 1707 1713
imp 1714 89
imp 1715 89
imp 1044 1716
imp 1717 89
imp 1718 89
imp 240 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
= 59 596
imp 1728 89
all 1729
imp 1730 89
= 1 260
imp 1011 1732
imp 1731 1733
all 1734
imp 1735 89
imp 1388 1736
imp 1737 89
= 1319 5
imp 1739 89
all 1740
imp 1741 89
imp 714 89
imp 1742 1743
imp 1744 89
imp 1429 1745
imp 448 1746
imp 1738 1747
= 225 596
imp 1749 89
all 1750
imp 1751 89
= 59 603
imp 1753 89
all 1754
imp 1755 89
= 1 596
imp 1011 1757
imp 1756 1758
all 1759
imp 1760 89
imp 1752 1761
imp 1762 89
imp 762 1346
all 1764
all 1765
imp 1766 856
imp 1767 89
imp 1768 89
imp 240 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
all 1775
imp 1776 89
+ 596 1
= 1778 5
imp 1779 89
all 1780
imp 1781 89
imp 1782 205
imp 1783 89
imp 1777 1784
imp 307 1785
imp 1763 1786
all 1787
spec 1317 117 1649
spec 1788 17 1789
spec 1748 132 1790
mp 1532 1791 1649
= 0 17
imp 1793 89
= 2 117
imp 1795 89
all 1796
imp 1797 89
= 0 1
imp 1799 89
imp 1800 336
imp 102 1801
spec 215 0 1649
spec 1802 17 1803
spec 102 17 1649
mp 1798 1804 1805
= 132 51
imp 244 1041
all 1808
all 1809
= 1703 227
imp 1811 89
all 1812
imp 1813 89
+ 232 603
= 17 1815
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
imp 1814 1820
imp 1821 89
imp 1822 89
imp 1810 1823
imp 1824 89
imp 1825 89
imp 240 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 244 938
all 1835
all 1836
imp 1837 1215
imp 1838 89
imp 1839 89
imp 240 1840
imp 1841 89
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
imp 1848 1010
spec 1228 117 1649
spec 1849 132 1850
imp 595 938
all 1852
all 1853
s 769
+ 1855 1
* 387 5
s 1857
= 1856 1858
imp 1859 89
all 1860
imp 1861 89
* 1 1858
+ 1863 769
= 17 1864
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
imp 1862 1869
imp 1870 89
imp 1871 89
imp 1854 1872
imp 1873 89
imp 1874 89
imp 240 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
imp 1880 89
all 1881
imp 1882 89
= 1778 51
imp 1884 89
all 1885
imp 1886 89
imp 1887 1414
= 596 0
imp 1889 1414
= 174 1330
imp 1891 89
all 1892
imp 1893 89
v n11
* 5 1895
s 1896
+ 1897 1
= 1898 266
imp 1899 89
all 1900
imp 1901 89
+ 271 1896
= 132 1903
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
imp 1902 1908
imp 1909 89
imp 259 1910
imp 1894 1911
all 1912
all 1913
* 1855 5
s 1915
= 744 1916
imp 1917 89
all 1918
imp 1919 89
* 1 1916
+ 1921 117
= 17 1922
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
imp 1920 1927
imp 1928 89
imp 1929 89
imp 1914 1930
imp 1931 89
imp 1932 89
imp 240 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
= 64 603
imp 1942 89
imp 1941 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1889 89
* 596 1
= 1950 5
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
imp 1949 1955
imp 1752 1956
imp 1957 89
imp 1948 1958
imp 1959 89
imp 1960 89
imp 1890 1961
imp 1962 89
imp 1963 89
imp 1888 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1738 1969
imp 1738 89
imp 1971 1024
imp 1972 89
imp 1970 1973
imp 1974 89
+ 642 1
= 1976 1351
imp 1977 89
all 1978
imp 1979 89
+ 1356 260
= 17 1981
imp 1982 89
all 1983
imp 1984 89
imp 1985 89
imp 1980 1986
imp 1987 89
imp 1988 89
imp 1418 1989
imp 1990 89
imp 1991 89
imp 240 1992
imp 1993 89
imp 1994 89
all 1995
imp 1996 89
imp 1997 89
all 1998
imp 1999 89
= 1498 596
imp 2001 89
imp 1120 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 577 2007
imp 2008 89
imp 1497 2009
imp 2010 89
= 70 260
imp 2011 2012
imp 2000 2013
imp 1975 2014
+ 603 1
= 2016 51
imp 2017 89
all 2018
imp 2019 89
imp 2020 1534
= 603 0
imp 2022 1534
= 174 1895
imp 2024 89
all 2025
imp 2026 89
v n12
* 5 2028
s 2029
+ 2030 1
= 2031 266
imp 2032 89
all 2033
imp 2034 89
+ 271 2029
= 132 2036
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
imp 2035 2041
imp 2042 89
imp 259 2043
imp 2027 2044
all 2045
all 2046
s 802
* 2048 5
s 2049
= 744 2050
imp 2051 89
all 2052
imp 2053 89
* 1 2050
+ 2055 117
= 17 2056
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
imp 2054 2061
imp 2062 89
imp 2063 89
imp 2047 2064
imp 2065 89
imp 2066 89
imp 240 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
= 64 769
imp 2076 89
imp 2075 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
= 225 603
imp 2083 89
all 2084
imp 2085 89
imp 2022 89
* 603 1
= 2088 5
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
imp 2087 2093
imp 2086 2094
imp 2095 89
imp 2082 2096
imp 2097 89
imp 2098 89
imp 2023 2099
imp 2100 89
imp 2101 89
imp 2021 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
imp 1763 2107
imp 1763 89
imp 2109 1414
imp 2110 89
imp 2108 2111
imp 2112 89
= 298 1545
imp 2114 89
all 2115
imp 2116 89
+ 1550 132
= 17 2118
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
imp 2117 2123
imp 2124 89
imp 2125 89
imp 1542 2126
imp 2127 89
imp 2128 89
imp 240 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
= 1103 603
imp 2138 89
imp 507 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
imp 307 2144
imp 2145 89
imp 1138 2146
imp 2147 89
imp 2148 1728
imp 2137 2149
imp 2113 2150
all 2151
= 59 769
imp 2153 89
all 2154
imp 2155 89
= 1 603
imp 1011 2157
imp 2156 2158
all 2159
imp 2160 89
imp 2086 2161
imp 2162 89
+ 769 1
= 2164 51
imp 2165 89
all 2166
imp 2167 89
imp 2168 1024
= 769 0
imp 2170 1024
v n13
* 5 2172
s 2173
+ 2174 1
= 2175 266
imp 2176 89
all 2177
imp 2178 89
+ 271 2173
= 132 2180
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
imp 2179 2185
imp 2186 89
imp 259 2187
imp 1539 2188
all 2189
all 2190
imp 2191 1559
imp 2192 89
imp 2193 89
imp 240 2194
imp 2195 89
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
all 2200
imp 2201 89
= 64 802
imp 2203 89
imp 2202 2204
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
= 225 769
imp 2210 89
all 2211
imp 2212 89
imp 2170 89
* 769 1
= 2215 5
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
imp 2214 2220
imp 2213 2221
imp 2222 89
imp 2209 2223
imp 2224 89
imp 2225 89
imp 2171 2226
imp 2227 89
imp 2228 89
imp 2169 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 2163 2234
imp 2163 89
imp 2236 917
imp 2237 89
imp 2235 2238
imp 2239 89
imp 922 1911
all 2241
all 2242
imp 2243 1242
imp 2244 89
imp 2245 89
imp 240 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
= 1103 769
imp 2255 89
imp 507 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 307 2261
imp 2262 89
imp 1138 2263
imp 2264 89
imp 2265 1753
imp 2254 2266
imp 2240 2267
all 2268
all 2269
= 802 0
imp 2271 1024
= 64 1330
imp 2273 89
imp 1570 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 2271 89
imp 2280 1583
imp 1388 2281
imp 2282 89
imp 2279 2283
imp 2284 89
imp 2285 89
imp 2272 2286
imp 2287 89
imp 2288 89
imp 1533 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
imp 1532 2294
imp 2295 1601
imp 2296 89
= 1103 802
imp 2298 89
imp 507 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
imp 307 2304
imp 2305 89
imp 1138 2306
imp 2307 89
imp 2308 2153
imp 1253 2309
imp 2297 2310
all 2311
all 2312
all 2313
spec 1621 132 1649
spec 2314 117 2315
spec 2270 17 2316
spec 2152 5 2317
spec 2015 1 2318
mp 1603 2319 1649
mp 1253 2320 1649
mp 1614 2321 1649
= 17 70
= 1 5
refl 1
law 2325
subst 2324 1 51 1649 2326
* 17 51
= 1 2328
* 5 51
spec 53 5 1649
refl 2330
law 2332
subst 2329 2330 5 2331 2333
subst 2323 51 1 2327 2334
subst 1485 59 132 2322 2335
subst 1429 5 132 2336 1649
subst 1883 17 0 1649 2337
mp 1834 1851 2338
mp 1807 1649 2339
intro 2340
refl 0
law 2342
subst 196 0 17 1649 2343
mp 917 2341 2344
intro 2345
mp 1794 1806 2346
mp 577 1792 2347
mp 1727 2348 2337
mp 1696 1649 1649
intro 2350
intro 2351
mp 1702 2349 2352
intro 2353
dne 2354
intro 2355
imp 2011 1010
imp 2000 2357
imp 1975 2358
imp 2148 1010
imp 2137 2360
imp 2113 2361
all 2362
imp 2265 1010
imp 2254 2364
imp 2240 2365
all 2366
all 2367
spec 2368 17 1649
spec 2363 5 2369
spec 2359 1 2370
mp 1603 2371 1649
mp 1253 2372 1649
mp 1614 2373 1649
mp 1010 2356 2374
mp 1696 1649 2375
intro 2376
gen 2377
mp 1676 1692 2378
intro 2379
dne 2380
mp 1674 1649 2381
intro 2382
gen 2383
mp 1099 1670 2384
intro 2385
dne 2386
mp 463 1649 2387
intro 2388
gen 2389
mp 1094 1651 2390
intro 2391
dne 2392
intro 2393
intro 2394
intro 2395
gen 2396
gen 2397
intro 2398
imp 2012 89
all 2400
imp 1429 1731
imp 1975 2402
imp 2020 917
imp 2022 917
imp 1329 2044
all 2406
all 2407
imp 2408 1365
imp 2409 89
imp 2410 89
imp 240 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
imp 2419 2077
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 2424 2096
imp 2425 89
imp 2426 89
imp 2405 2427
imp 2428 89
imp 2429 89
imp 2404 2430
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
imp 1763 2435
imp 2109 915
imp 2437 89
imp 2436 2438
imp 2439 89
imp 1777 1756
imp 2440 2441
all 2442
imp 2170 917
imp 1429 2204
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 2214 986
imp 979 2450
imp 2451 89
imp 2449 2452
imp 2453 89
imp 2454 89
imp 2444 2455
imp 2456 89
imp 2457 89
imp 1413 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 1310 2463
imp 2464 1455
imp 2465 89
imp 867 2156
imp 2466 2467
all 2468
all 2469
spec 1462 132 1649
spec 2470 117 2471
spec 2443 17 2472
spec 2403 5 2473
mp 1603 2474 1649
mp 1253 2475 1649
= 69 260
= 345 596
= 1121 596
imp 2479 89
imp 1120 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 577 2485
imp 2486 89
imp 918 2487
imp 2488 89
+ 1468 1
= 2490 603
imp 2491 89
imp 1477 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 448 2497
imp 2498 89
imp 1325 2499
imp 2500 89
imp 1024 196
= 1479 603
imp 2503 89
imp 1477 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
imp 448 2509
imp 2510 89
imp 2502 2511
imp 2512 89
imp 2513 1485
imp 2501 2514
= 303 260
imp 2516 89
all 2517
imp 2518 89
= 7 596
imp 2520 89
all 2521
imp 2522 89
* 260 17
+ 2524 1
= 2525 769
imp 2526 89
imp 2523 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
imp 2519 2532
imp 2533 89
imp 1623 2534
imp 2535 89
imp 1414 196
* 260 5
+ 2538 1
= 2539 769
imp 2540 89
imp 2523 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 2519 2546
imp 2547 89
imp 2537 2548
imp 2549 89
imp 2550 109
imp 2536 2551
all 2552
= 1121 802
imp 2554 89
imp 1120 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
imp 577 2560
imp 2561 89
imp 918 2562
imp 2563 89
= 1498 802
imp 2565 89
imp 1120 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
imp 577 2571
imp 2572 89
imp 1497 2573
imp 2574 89
imp 2575 109
imp 2564 2576
all 2577
all 2578
spec 1514 260 1649
spec 2579 17 2580
spec 2553 5 2581
spec 2515 1 2582
mp 2489 2583 1649
+ 70 0
= 2585 260
imp 2586 89
imp 577 2587
imp 2588 89
= 152 603
imp 2590 89
imp 1477 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 448 2596
imp 2597 89
imp 1025 2598
imp 2599 89
imp 2004 2600
imp 2506 2536
all 2602
imp 2258 2564
all 2604
all 2605
spec 1136 260 1649
spec 2606 17 2607
spec 2603 1 2608
spec 2601 0 2609
imp 1570 336
imp 2113 2611
imp 2168 917
imp 1329 2188
all 2614
all 2615
imp 2616 1365
imp 2617 89
imp 2618 89
imp 240 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
all 2625
imp 2626 89
imp 2627 2204
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 2632 2223
imp 2633 89
imp 2634 89
imp 2444 2635
imp 2636 89
imp 2637 89
imp 2613 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
imp 2163 2643
imp 2236 915
imp 2645 89
imp 2644 2646
imp 2647 89
imp 762 1911
all 2649
all 2650
imp 2651 856
imp 2652 89
imp 2653 89
imp 240 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
imp 2662 336
imp 2648 2663
all 2664
imp 2271 917
imp 1429 2274
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
imp 2280 986
imp 979 2672
imp 2673 89
imp 2671 2674
imp 2675 89
imp 2676 89
imp 2666 2677
imp 2678 89
imp 2679 89
imp 1413 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 1310 2685
imp 2686 1455
imp 2687 89
imp 2688 1516
all 2689
all 2690
spec 1524 260 1649
spec 2691 132 2692
spec 2665 117 2693
spec 2612 17 2694
mp 1975 2695 1649
mp 2000 2696 1649
mp 577 1649 2697
+ 153 0
= 2699 1
= 1 153
= 345 1172
spec 66 17 1649
spec 2702 1 2703
refl 70
law 2705
subst 2701 70 1377 2704 2706
+ 1377 0
add0 1377
law 2709
+ 1 0
= 2699 2711
refl 2585
law 2713
subst 2712 70 1377 2704 2714
subst 2700 2708 1377 2710 2715
subst 2700 1377 70 2707 2716
subst 2700 70 260 1649 2717
mp 2586 2698 2718
intro 2719
mp 2589 2610 2720
mp 2011 2584 2721
refl 5
law 2723
subst 1012 5 1 2722 2724
subst 2478 1 5 2725 1649
mp 2477 1649 2726
intro 2727
gen 2728
mp 2401 2476 2729
intro 2730
dne 2731
intro 2732
intro 2733
intro 2734
gen 2735
gen 2736
gen 2737
gen 2738
gen 2739
mp 1622 2399 2740
intro 2741
imp 244 852
all 2743
all 2744
imp 2745 1215
imp 2746 89
imp 2747 89
imp 240 2748
imp 2749 89
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 1810 1215
imp 2757 89
imp 2758 89
imp 240 2759
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
imp 2767 1010
spec 1228 17 1649
spec 2768 1 2769
imp 595 1041
all 2771
all 2772
= 298 1858
imp 2774 89
all 2775
imp 2776 89
+ 1863 132
= 17 2778
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
imp 2777 2783
imp 2784 89
imp 2785 89
imp 2773 2786
imp 2787 89
imp 2788 89
imp 240 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
mp 1454 1649 1649
intro 2798
intro 2799
mp 1456 1649 2800
intro 2801
dne 2802
mp 1453 2803 1649
subst 2797 5 0 2804 1649
mp 2756 2770 2805
subst 2324 1 51 2806 2326
spec 331 0 1649
subst 336 51 1 2807 2808
mp 336 1649 2809
intro 2810
imp 1055 336
imp 762 938
all 2813
all 2814
imp 2815 856
imp 2816 89
imp 2817 89
imp 240 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
imp 2826 336
all 2827
spec 1519 17 1649
= 303 224
imp 2830 89
all 2831
imp 2832 89
= 225 5
imp 2834 89
all 2835
imp 2836 89
imp 2837 336
imp 2833 2838
imp 113 336
imp 307 2840
all 2841
spec 130 51 1649
spec 2842 224 2843
spec 2839 17 2844
spec 107 51 1649
mp 2833 2845 2846
mp 1066 1649 1649
intro 2848
intro 2849
mp 1309 1649 2850
intro 2851
dne 2852
mp 1066 2847 2853
mp 577 2829 2854
spec 2828 5 2855
spec 2812 1 2856
mp 867 2857 1649
mp 336 1649 2858
intro 2859
mp 1453 2811 2860
intro 2861
dne 2862
intro 2863
intro 2864
gen 2865
gen 2866
gen 2867
gen 2868
mp 1525 2742 2869
intro 2870
imp 1171 336
all 2872
imp 1517 2873
all 2874
imp 1226 336
all 2876
ind 1517
imp 2756 1010
spec 1228 5 1649
spec 2879 1 2880
mp 1226 2881 1649
subst 2324 1 51 2882 2326
spec 97 51 1649
subst 336 51 1 2883 2884
intro 2885
gen 2886
mp 2877 2878 2887
= 174 1543
imp 2889 89
all 2890
imp 2891 89
imp 2892 1041
all 2893
all 2894
s 642
* 2896 5
s 2897
= 744 2898
imp 2899 89
all 2900
imp 2901 89
* 1 2898
+ 2903 117
= 17 2904
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
imp 2902 2909
imp 2910 89
imp 2911 89
imp 2895 2912
imp 2913 89
imp 2914 89
imp 240 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
* 1 132
= 5 2924
imp 2925 89
imp 1429 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2923 2931
imp 872 938
all 2933
all 2934
imp 2935 1160
imp 2936 89
imp 2937 89
imp 240 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 922 1346
all 2947
all 2948
imp 2949 957
imp 2950 89
imp 2951 89
imp 240 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
* 1 260
= 5 2961
imp 2962 89
imp 2960 2963
imp 2964 89
imp 2965 89
all 2966
imp 2967 89
imp 2946 2968
all 2969
spec 1182 17 1649
spec 2970 5 2971
spec 2932 1 2972
mp 1171 2973 1649
mp 1173 1649 1649
intro 2975
intro 2976
mp 1175 1649 2977
intro 2978
dne 2979
subst 1012 5 1172 2980 2724
spec 343 1 1649
spec 342 117 2982
imp 1429 336
spec 2984 1 1649
mp 1055 1649 1649
intro 2986
intro 2987
mp 1175 1649 2988
intro 2989
dne 2990
mp 1055 2985 2991
mp 336 2983 2992
mp 448 2993 1649
subst 336 1172 5 2981 2994
mp 307 1649 2995
intro 2996
gen 2997
mp 1178 2974 2998
intro 2999
dne 3000
intro 3001
gen 3002
intro 3003
gen 3004
mp 2875 2888 3005
intro 3006
gen 3007
mp 1520 2871 3008
intro 3009
mp 1129 1649 1649
intro 3011
intro 3012
mp 1131 1649 3013
intro 3014
dne 3015
mp 917 1649 2344
intro 3017
mp 1794 1806 3018
mp 577 3016 3019
= 152 260
imp 3021 89
imp 1477 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 448 3027
imp 3028 89
imp 1025 3029
mp 3028 1649 1649
intro 3031
intro 3032
mp 3030 1649 3033
intro 3034
dne 3035
= 0 117
imp 3037 89
= 2 132
imp 3039 89
all 3040
imp 3041 89
spec 1802 117 1803
spec 102 117 1649
mp 3042 3043 3044
subst 196 0 117 1649 2343
mp 1024 1649 3046
intro 3047
mp 3038 3045 3048
mp 448 3036 3049
= 117 17
imp 3051 192
+ 1468 5
= 3053 260
imp 3054 89
imp 595 3055
imp 3056 89
= 744 596
imp 3058 89
all 3059
imp 3060 89
* 260 132
+ 3062 17
= 3063 596
imp 3064 89
imp 3061 3065
imp 3066 89
* 260 117
+ 3068 1
= 3069 596
imp 3070 89
imp 2523 3071
imp 3072 89
= 132 117
imp 3074 1486
imp 3075 89
imp 3073 3076
imp 3067 3077
= 298 603
imp 3079 89
all 3080
imp 3081 89
* 596 260
+ 3083 117
= 3084 603
imp 3085 89
imp 3082 3086
imp 3087 89
= 7 603
imp 3089 89
all 3090
imp 3091 89
* 596 5
+ 3093 1
= 3094 603
imp 3095 89
imp 3092 3096
imp 3097 89
= 260 5
= 117 1
imp 3100 89
imp 3099 3101
imp 3102 89
imp 3098 3103
imp 3088 3104
all 3105
= 744 769
imp 3107 89
all 3108
imp 3109 89
* 603 596
+ 3111 17
= 3112 769
imp 3113 89
imp 3110 3114
imp 3115 89
= 7 769
imp 3117 89
all 3118
imp 3119 89
* 603 5
+ 3121 1
= 3122 769
imp 3123 89
imp 3120 3124
imp 3125 89
= 596 5
imp 3127 1486
imp 3128 89
imp 3126 3129
imp 3116 3130
all 3131
all 3132
= 744 802
imp 3134 89
all 3135
imp 3136 89
* 769 117
+ 3138 17
= 3139 802
imp 3140 89
imp 3137 3141
imp 3142 89
= 7 802
imp 3144 89
all 3145
imp 3146 89
* 769 5
+ 3148 1
= 3149 802
imp 3150 89
imp 3147 3151
imp 3152 89
imp 3153 1488
imp 3143 3154
all 3155
all 3156
all 3157
= 1469 1330
imp 3159 89
imp 1467 3160
imp 3161 89
= 1479 1330
imp 3163 89
imp 1477 3164
imp 3165 89
imp 3166 1488
imp 3162 3167
all 3168
all 3169
all 3170
all 3171
spec 1495 260 1649
spec 3172 132 3173
spec 3158 117 3174
spec 3133 5 3175
spec 3106 17 3176
spec 3078 1 3177
mp 3057 3178 1649
mp 3024 3179 1649
mp 3051 1649 1649
intro 3181
intro 3182
mp 3052 3180 3183
intro 3184
dne 3185
intro 3186
mp 3021 1649 1649
intro 3188
intro 3189
mp 3023 1649 3190
intro 3191
dne 3192
mp 3021 3187 3193
intro 3194
mp 1477 1649 1649
intro 3196
intro 3197
mp 3023 1649 3198
intro 3199
dne 3200
mp 1477 3195 3201
intro 3202
mp 3024 3203 1649
mp 3051 1649 3204
intro 3205
gen 3206
mp 3026 3050 3207
intro 3208
dne 3209
intro 3210
mp 1122 1649 1649
intro 3212
intro 3213
mp 1124 1649 3214
intro 3215
dne 3216
mp 1122 3211 3217
intro 3218
mp 1120 1649 1649
intro 3220
intro 3221
mp 1124 1649 3222
intro 3223
dne 3224
mp 1120 3219 3225
intro 3226
mp 1125 3227 1649
mp 37 1649 3228
intro 3229
gen 3230
mp 1127 3020 3231
intro 3232
dne 3233
mp 109 1649 3234
intro 3235
mp 1497 1649 1649
intro 3237
intro 3238
mp 1508 1649 3239
intro 3240
dne 3241
mp 917 3242 1649
subst 2324 1 0 3243 2326
mp 918 1649 1649
intro 3245
intro 3246
mp 1131 1649 3247
intro 3248
dne 3249
mp 917 3250 1649
subst 1485 0 1 3244 3251
mp 109 1649 3252
intro 3253
mp 980 3236 3254
intro 3255
dne 3256
intro 3257
intro 3258
gen 3259
gen 3260
gen 3261
gen 3262
mp 1515 3010 3263
intro 3264
= 260 198
imp 3266 89
all 3267
spec 426 132 1649
= 303 387
imp 3270 89
all 3271
imp 3272 89
= 303 297
imp 3274 89
all 3275
imp 3276 89
= 298 5
imp 3278 89
all 3279
imp 3280 89
imp 3281 336
imp 3277 3282
spec 2842 173 2843
spec 3283 132 3284
imp 102 331
spec 180 0 1649
spec 3286 17 3287
mp 1798 3288 1805
mp 3273 3285 3289
mp 1467 1649 1649
intro 3291
intro 3292
mp 1472 1649 3293
intro 3294
dne 3295
mp 1467 3290 3296
mp 2519 3269 3297
= 132 17
imp 1484 89
imp 3299 3300
imp 3301 89
= 298 6
imp 3303 89
all 3304
imp 3305 89
* 198 132
+ 3307 117
= 3308 596
imp 3309 89
imp 3306 3310
imp 3311 89
* 198 17
+ 3313 5
= 3314 596
imp 3315 89
imp 178 3316
imp 3317 89
= 1319 117
imp 3319 89
all 3320
imp 3321 89
= 8 596
imp 3323 89
all 3324
imp 3325 89
= 260 1
imp 3326 3327
imp 1782 3328
spec 219 132 1649
spec 3329 17 3330
= 744 173
imp 3332 89
all 3333
imp 3334 89
* 6 117
+ 3336 17
= 3337 603
+ 58 132
= 3339 603
imp 3340 452
imp 3338 3341
imp 3335 3342
= 298 387
imp 3344 89
all 3345
imp 3346 89
* 173 5
+ 3348 117
= 3349 769
* 173 1
+ 3351 260
= 3352 769
imp 3353 209
imp 3350 3354
imp 3347 3355
all 3356
= 1976 297
imp 3358 89
all 3359
imp 3360 89
+ 1857 132
= 3362 802
= 666 802
imp 3364 209
imp 3363 3365
imp 3361 3366
all 3367
all 3368
= 648 1330
= 651 1330
imp 3371 209
imp 3370 3372
imp 646 3373
all 3374
all 3375
all 3376
= 648 1895
= 651 1895
imp 3379 209
imp 3378 3380
imp 646 3381
all 3382
all 3383
all 3384
all 3385
spec 660 596 1649
spec 3386 1 3387
spec 3377 5 3388
spec 3369 117 3389
spec 3357 17 3390
spec 3343 132 3391
mp 178 3392 1649
mp 3315 3393 1649
mp 3309 3394 1649
mp 3322 3331 3395
= 1976 173
imp 3397 89
all 3398
imp 3399 89
* 6 260
+ 3401 132
= 3402 603
+ 58 17
= 3404 603
imp 3405 3326
imp 3403 3406
imp 3400 3407
+ 868 1
= 3409 387
imp 3410 89
all 3411
imp 3412 89
+ 3348 260
= 3414 769
+ 3351 117
= 3416 769
imp 3417 209
imp 3415 3418
imp 3413 3419
all 3420
= 1703 297
imp 3422 89
all 3423
imp 3424 89
+ 1857 596
= 3426 802
imp 3427 3365
imp 3425 3428
all 3429
all 3430
spec 3377 117 3388
spec 3431 5 3432
spec 3421 132 3433
spec 3408 17 3434
mp 3306 3435 1649
mp 3309 3436 1649
mp 3315 3437 1649
mp 1700 3396 3438
mp 3299 1649 3439
+ 3307 5
= 3308 3441
+ 1 132
= 3443 42
imp 3444 3299
+ 1 260
= 3446 13
imp 3447 3099
all 3448
spec 46 117 1649
spec 3449 5 3450
spec 3445 3307 3451
= 3402 1
= 603 1
= 3337 3404
refl 132
law 3456
subst 1732 132 17 3439 3457
refl 3314
law 3459
subst 3455 17 132 3458 3460
= 1 3337
subst 3462 3314 596 1649 3460
subst 3454 3314 3441 3461 3463
subst 3453 596 3441 3464 1649
mp 3442 3452 3465
mp 1484 3440 3466
intro 3467
intro 3468
mp 3315 1649 1649
intro 3470
intro 3471
mp 3317 1649 3472
intro 3473
dne 3474
mp 3315 3469 3475
intro 3476
mp 178 1649 1649
intro 3478
intro 3479
mp 3317 1649 3480
intro 3481
dne 3482
mp 178 3477 3483
intro 3484
= 744 5
imp 3486 89
all 3487
imp 3488 89
+ 1172 17
= 3490 603
imp 3491 89
imp 3489 3492
imp 3493 89
subst 3494 260 198 1649 1649
mp 3318 3485 3495
intro 3496
mp 3309 1649 1649
intro 3498
intro 3499
mp 3311 1649 3500
intro 3501
dne 3502
mp 3309 3497 3503
intro 3504
mp 3306 1649 1649
intro 3506
intro 3507
mp 3311 1649 3508
intro 3509
dne 3510
mp 3306 3505 3511
intro 3512
= 1976 5
imp 3514 89
all 3515
imp 3516 89
+ 2961 132
= 3518 603
imp 3519 89
imp 3517 3520
imp 3521 89
subst 3522 260 198 1649 1649
mp 3312 3513 3523
mp 3302 1649 3524
intro 3525
gen 3526
mp 3268 3298 3527
intro 3528
dne 3529
intro 3530
intro 3531
gen 3532
gen 3533
gen 3534
gen 3535
gen 3536
gen 3537
mp 1496 3265 3538
intro 3539
spec 92 117 1649
subst 456 51 1 2807 3541
mp 581 1649 3542
intro 3543
mp 1452 1649 1649
intro 3545
intro 3546
mp 1456 1649 3547
intro 3548
dne 3549
mp 1310 3550 1649
imp 2401 89
spec 2400 1 1649
= 1377 596
imp 3554 89
imp 1570 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
imp 1578 1394
imp 1388 3561
imp 3562 89
imp 3560 3563
imp 3564 89
imp 3565 89
imp 1535 3566
imp 3567 89
imp 3568 89
imp 1533 3569
imp 3570 89
imp 1429 1430
imp 3571 3572
= 1377 603
imp 3574 89
imp 1941 3575
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
= 1950 17
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
imp 1949 3585
imp 1752 3586
imp 3587 89
imp 3580 3588
imp 3589 89
imp 3590 89
imp 1890 3591
imp 3592 89
imp 3593 89
imp 1888 3594
imp 3595 89
imp 1570 1571
imp 3596 3597
all 3598
= 1377 769
imp 3600 89
imp 2419 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
= 2088 17
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
imp 2087 3611
imp 2086 3612
imp 3613 89
imp 3606 3614
imp 3615 89
imp 3616 89
imp 2405 3617
imp 3618 89
imp 3619 89
imp 2404 3620
imp 3621 89
imp 2243 957
imp 3623 89
imp 3624 89
imp 240 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
imp 3633 1942
imp 3622 3634
all 3635
all 3636
imp 2627 1379
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
= 2215 17
imp 3643 89
all 3644
imp 3645 89
imp 3646 89
imp 1067 3647
imp 2213 3648
imp 3649 89
imp 3642 3650
imp 3651 89
imp 3652 89
imp 1325 3653
imp 3654 89
imp 3655 89
imp 2613 3656
imp 3657 89
imp 922 2044
all 3659
all 3660
imp 3661 957
imp 3662 89
imp 3663 89
imp 240 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
imp 3672 969
imp 3658 3673
all 3674
all 3675
all 3676
spec 1411 117 1649
spec 3677 132 3678
spec 3637 17 3679
spec 3599 1 3680
spec 3573 5 3681
mp 1448 3682 1649
mp 1253 3683 1649
mp 578 3553 3684
intro 3685
mp 3552 1649 3686
intro 3687
gen 3688
mp 1450 3551 3689
intro 3690
dne 3691
mp 581 1649 3692
intro 3693
mp 1453 3544 3694
intro 3695
dne 3696
intro 3697
intro 3698
gen 3699
gen 3700
gen 3701
gen 3702
mp 1463 3540 3703
intro 3704
* 5 17
= 3706 132
= 1172 260
= 298 1351
imp 3709 89
all 3710
imp 3711 89
+ 1356 132
= 17 3713
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
imp 3712 3718
imp 3719 89
imp 3720 89
imp 1349 3721
imp 3722 89
imp 3723 89
imp 240 3724
imp 3725 89
imp 3726 89
all 3727
imp 3728 89
imp 3729 89
all 3730
imp 3731 89
imp 1539 1911
all 3733
all 3734
imp 3735 2126
imp 3736 89
imp 3737 89
imp 240 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 3735 1559
imp 3747 89
imp 3748 89
imp 240 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 3757 109
imp 3746 3758
imp 1894 2044
all 3760
all 3761
= 298 1916
imp 3763 89
all 3764
imp 3765 89
+ 1921 132
= 17 3767
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
imp 3766 3772
imp 3773 89
imp 3774 89
imp 3762 3775
imp 3776 89
imp 3777 89
imp 240 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 3762 1930
imp 3787 89
imp 3788 89
imp 240 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3797 109
imp 3786 3798
all 3799
imp 922 2188
all 3801
all 3802
imp 3803 1242
imp 3804 89
imp 3805 89
imp 240 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
imp 3803 957
imp 3815 89
imp 3816 89
imp 240 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 3825 109
imp 3814 3826
all 3827
all 3828
spec 1258 260 1649
spec 3829 117 3830
spec 3800 1 3831
spec 3759 5 3832
mp 1376 3833 1649
mp 3732 3834 1649
subst 3708 1 5 3835 1649
intro 3836
mp 1378 1649 1649
intro 3838
intro 3839
mp 1380 1649 3840
intro 3841
dne 3842
mp 1378 3837 3843
intro 3844
mp 1376 1649 1649
intro 3846
intro 3847
mp 1380 1649 3848
intro 3849
dne 3850
mp 1376 3845 3851
intro 3852
mp 1381 3853 1649
mp 3707 1649 3854
intro 3855
gen 3856
mp 1383 1649 3857
intro 3858
dne 3859
intro 3860
mp 1396 1649 1649
intro 3862
intro 3863
mp 1398 1649 3864
intro 3865
dne 3866
mp 1396 3861 3867
intro 3868
mp 1384 1649 1649
intro 3870
intro 3871
mp 1398 1649 3872
intro 3873
dne 3874
mp 1384 3869 3875
intro 3876
mp 1399 1649 1649
intro 3878
intro 3879
mp 1401 1649 3880
intro 3881
dne 3882
mp 1399 3877 3883
intro 3884
mp 1325 1649 1649
intro 3886
intro 3887
mp 1401 1649 3888
intro 3889
dne 3890
mp 1325 3885 3891
intro 3892
mp 1402 1649 1649
intro 3894
intro 3895
mp 1404 1649 3896
intro 3897
dne 3898
mp 1402 3893 3899
intro 3900
mp 1324 1649 1649
intro 3902
intro 3903
mp 1404 1649 3904
intro 3905
dne 3906
mp 1324 3901 3907
intro 3908
mp 1405 3909 1649
intro 3910
intro 3911
gen 3912
gen 3913
gen 3914
gen 3915
gen 3916
mp 1412 3705 3917
intro 3918
= 118 437
imp 3920 89
all 3921
imp 3922 89
= 133 1468
imp 3924 89
all 3925
imp 3926 89
= 2490 5
imp 3928 89
all 3929
imp 3930 89
imp 3931 714
imp 3927 3932
= 1319 17
imp 3934 89
all 3935
imp 3936 89
imp 113 1742
imp 3937 3938
all 3939
spec 130 17 1649
spec 3940 69 3941
spec 3933 1 3942
* 117 51
+ 3944 1
= 3945 437
imp 3946 89
all 3947
imp 3948 89
= 118 3944
imp 3950 89
all 3951
imp 3952 89
* 132 51
= 133 3954
imp 3955 89
all 3956
imp 3957 89
+ 3954 1
= 3959 5
imp 3960 89
all 3961
imp 3962 89
imp 3963 714
imp 3958 3964
spec 3940 2328 3941
spec 3965 69 3966
= 17 2328
imp 3100 714
spec 115 17 1649
spec 3969 2328 3970
= 1 3944
spec 53 17 1649
refl 2328
law 3974
subst 3972 2328 17 3973 3975
mp 3968 3971 3976
mp 3953 3967 3977
= 1121 437
imp 3979 89
all 3980
imp 3981 89
= 3959 1468
imp 3983 89
all 3984
imp 3985 89
imp 3931 3963
imp 3986 3987
* 260 51
+ 3989 1
= 3990 17
imp 3991 89
all 3992
imp 3993 89
= 3990 5
imp 3995 89
all 3996
imp 3997 89
imp 113 3998
imp 3994 3999
all 4000
spec 130 2328 1649
spec 4001 69 4002
spec 3988 69 4003
= 118 117
imp 4005 89
all 4006
imp 4007 89
= 133 132
imp 4009 89
all 4010
imp 4011 89
= 3959 1478
imp 4013 89
all 4014
imp 4015 89
imp 336 4016
imp 4012 4017
= 1319 260
imp 4019 89
all 4020
imp 4021 89
= 2525 2538
imp 4023 89
all 4024
imp 4025 89
imp 113 4026
imp 4022 4027
all 4028
= 1778 117
imp 4030 89
all 4031
imp 4032 89
* 596 17
+ 4034 1
= 4035 153
imp 4036 89
all 4037
imp 4038 89
imp 113 4039
imp 4033 4040
all 4041
all 4042
spec 162 17 1649
spec 4043 17 4044
spec 4029 51 4045
spec 4018 5 4046
spec 97 17 1649
mp 4008 4047 4048
mp 307 4049 1649
mp 3949 4004 4050
= 69 69
= 437 1
imp 4053 3931
spec 115 69 1649
spec 4054 69 4055
refl 69
law 4057
mp 4052 4056 4058
mp 3982 4051 4059
mp 3949 3978 4060
mp 3923 3943 4061
imp 1055 3931
= 2525 5
imp 4064 89
all 4065
imp 4066 89
imp 2826 4067
all 4068
= 17 51
imp 4070 89
spec 1302 17 1649
= 51 17
= 51 1
imp 4074 89
imp 2837 4075
spec 194 51 1649
spec 4076 17 4077
mp 1066 4078 2853
refl 17
law 4080
subst 1304 17 51 1649 4081
mp 4073 4079 4082
intro 4083
mp 4071 4072 4084
spec 4069 5 4085
spec 4063 1 4086
mp 867 4087 1649
mp 1298 4062 4088
mp 126 1649 4089
= 25 437
imp 4091 89
all 4092
imp 4093 89
= 118 1468
imp 4095 89
all 4096
imp 4097 89
imp 3931 126
imp 4098 4099
= 133 17
imp 4101 89
all 4102
imp 4103 89
imp 113 714
imp 4104 4105
all 4106
spec 130 5 1649
spec 4107 69 4108
spec 4100 1 4109
* 51 17
+ 4111 1
= 4112 437
imp 4113 89
all 4114
imp 4115 89
= 25 4111
imp 4117 89
all 4118
imp 4119 89
* 51 117
= 118 4121
imp 4122 89
all 4123
imp 4124 89
+ 4121 1
= 4126 5
imp 4127 89
all 4128
imp 4129 89
imp 4130 126
imp 4125 4131
spec 4107 226 4108
spec 4132 69 4133
= 5 226
imp 1485 126
spec 115 5 1649
spec 4136 226 4137
= 1 4111
spec 56 5 1649
refl 226
law 4141
subst 4139 226 5 4140 4142
mp 4135 4138 4143
mp 4120 4134 4144
= 4126 1468
imp 4146 89
all 4147
imp 4148 89
imp 3931 4130
imp 4149 4150
* 51 132
+ 4152 1
= 4153 17
imp 4154 89
all 4155
imp 4156 89
= 4153 5
imp 4158 89
all 4159
imp 4160 89
imp 113 4161
imp 4157 4162
all 4163
spec 130 226 1649
spec 4164 69 4165
spec 4151 69 4166
= 25 17
imp 4168 89
all 4169
imp 4170 89
= 4126 1478
imp 4172 89
all 4173
imp 4174 89
imp 126 4175
imp 448 4176
= 4112 2538
imp 4178 89
all 4179
imp 4180 89
imp 113 4181
imp 2519 4182
all 4183
= 4112 153
imp 4185 89
all 4186
imp 4187 89
imp 113 4188
imp 577 4189
all 4190
all 4191
spec 162 51 1649
spec 4192 17 4193
spec 4184 5 4194
spec 4177 5 4195
mp 577 4196 2854
spec 97 5 1649
mp 4171 4197 4198
mp 4116 4167 4199
mp 3982 4200 4059
mp 4116 4145 4201
mp 4094 4110 4202
mp 1298 4203 4088
mp 113 4090 4204
intro 4205
intro 4206
intro 4207
intro 4208
gen 4209
gen 4210
gen 4211
mp 1318 3919 4212
intro 4213
* 117 173
+ 4215 1
= 4216 5
imp 4217 89
all 4218
imp 4219 89
imp 1171 4220
all 4221
imp 1300 4222
all 4223
* 17 0
+ 4225 1
= 4226 5
imp 4227 89
all 4228
imp 4229 89
imp 1226 4230
all 4231
ind 1300
= 4226 0
imp 4234 89
all 4235
imp 4236 89
* 117 0
+ 4238 1
= 4239 0
imp 4240 89
all 4241
imp 4242 89
= 4239 5
imp 4244 89
all 4245
imp 4246 89
imp 102 4247
imp 4243 4248
* 132 0
+ 4250 1
= 4251 17
imp 4252 89
all 4253
imp 4254 89
= 4251 5
imp 4256 89
all 4257
imp 4258 89
imp 113 4259
imp 4255 4260
all 4261
* 5 0
spec 130 4263 1649
spec 4262 0 4264
spec 4249 1 4265
= 4263 0
= 4225 1
imp 4268 4247
spec 115 4263 1649
spec 4269 0 4270
mul0 5
law 4272
mp 4267 4271 4273
mp 4237 4266 4274
= 2 17
imp 4276 89
all 4277
imp 4278 89
imp 113 102
imp 4279 4280
all 4281
spec 130 0 1649
spec 4282 1 4283
spec 4281 1 4284
spec 102 1 1649
mp 102 4285 4286
= 1 1
spec 115 1 1649
spec 114 1 4289
mp 4288 4290 2326
mp 97 4287 4291
mp 102 4275 4292
intro 4293
gen 4294
mp 4232 4233 4295
imp 915 89
* 132 387
+ 4298 1
= 4299 17
imp 4300 89
all 4301
imp 4302 89
+ 1468 132
+ 4304 1
= 4305 17
imp 4306 89
all 4307
imp 4308 89
= 4299 4304
imp 4310 89
all 4311
imp 4312 89
* 260 297
+ 4314 1
+ 3062 260
= 4315 4316
imp 4317 89
all 4318
imp 4319 89
+ 4316 1
= 4321 5
imp 4322 89
all 4323
imp 4324 89
= 4315 5
imp 4326 89
all 4327
imp 4328 89
imp 4325 4329
imp 4320 4330
* 596 642
+ 4332 1
= 4333 17
imp 4334 89
all 4335
imp 4336 89
= 4333 5
imp 4338 89
all 4339
imp 4340 89
imp 113 4341
imp 4337 4342
all 4343
+ 437 117
spec 130 4215 1649
spec 4344 4345 4346
spec 4331 5 4347
= 4215 4345
= 4298 1
imp 4350 4329
spec 115 4215 1649
spec 4351 4345 4352
* 17 117
+ 4354 117
= 1 4304
= 4304 3443
= 981 2924
spec 66 117 1649
spec 4358 17 4359
refl 4345
law 4361
subst 4357 437 4354 4360 4362
subst 4356 4345 4355 4363 4362
+ 51 17
* 117 4365
+ 51 117
* 132 4367
= 4368 1
+ 117 4354
= 133 3443
spec 15 117 1649
spec 4371 4354 4372
+ 3944 437
+ 3954 1468
= 4375 1
+ 117 437
+ 132 1468
= 4378 133
refl 4377
law 4380
subst 4379 437 4354 4360 4381
+ 1 1468
= 4375 4383
spec 53 117 1649
refl 4374
law 4386
subst 4384 3944 117 4385 4387
subst 4376 4377 4370 4382 4388
* 132 303
+ 3954 981
= 4390 4391
* 260 8
+ 2538 1389
= 4393 4394
all 4395
spec 74 117 1649
spec 4396 51 4397
spec 4392 17 4398
subst 4369 4374 4370 4389 4399
subst 4369 4370 4355 4373 4400
= 4298 981
= 387 1
+ 17 51
+ 1 117
= 118 4405
spec 15 17 1649
spec 4406 51 4407
+ 117 51
= 1 4409
= 4409 1
+ 17 0
s 4412
+ 117 0
s 4414
= 4415 198
add0 17
law 4417
refl 4413
law 4419
subst 4416 4412 17 4418 4420
addS 17 0
law 4422
subst 4411 4413 173 4421 4423
refl 4404
law 4425
subst 4410 4404 173 4424 4426
subst 4403 4404 4365 4408 4427
refl 4215
law 4429
subst 4402 173 4365 4428 4430
subst 4350 4366 4355 4401 4431
subst 4350 4355 4345 4364 4432
mp 4349 4353 4433
mp 4313 4348 4434
* 5 132
+ 4436 1
= 4437 17
imp 4438 89
all 4439
imp 4440 89
= 4305 4436
imp 4442 89
all 4443
imp 4444 89
* 17 260
= 4321 4446
imp 4447 89
all 4448
imp 4449 89
+ 4446 1
= 4451 5
imp 4452 89
all 4453
imp 4454 89
imp 4455 4325
imp 4450 4456
+ 3083 596
+ 4458 1
= 4459 17
imp 4460 89
all 4461
imp 4462 89
= 4459 5
imp 4464 89
all 4465
imp 4466 89
imp 113 4467
imp 4463 4468
all 4469
spec 130 4345 1649
spec 4470 1172 4471
spec 4457 5 4472
+ 5 5
+ 4474 1
= 4475 4436
imp 4476 89
all 4477
imp 4478 89
= 4305 4474
imp 4480 89
all 4481
imp 4482 89
+ 17 17
= 4321 4484
imp 4485 89
all 4486
imp 4487 89
+ 4484 1
= 4489 5
imp 4490 89
all 4491
imp 4492 89
imp 4493 4325
imp 4488 4494
+ 1 1
spec 4470 4496 4471
spec 4495 1172 4497
+ 3062 1
= 4499 17
imp 4500 89
all 4501
imp 4502 89
= 4321 18
imp 4504 89
all 4505
imp 4506 89
imp 1742 4507
imp 4503 4508
+ 3083 1
= 4510 117
imp 4511 89
all 4512
imp 4513 89
+ 3083 17
+ 4515 1
= 4516 140
imp 4517 89
all 4518
imp 4519 89
imp 113 4520
imp 4514 4521
all 4522
+ 3111 1
= 4524 117
imp 4525 89
all 4526
imp 4527 89
+ 3112 1
= 4529 140
imp 4530 89
all 4531
imp 4532 89
imp 113 4533
imp 4528 4534
all 4535
all 4536
spec 149 437 1649
spec 4537 1 4538
spec 4523 117 4539
spec 4509 1 4540
= 4499 5
imp 4542 89
all 4543
imp 4544 89
imp 1429 4545
spec 4546 1 1649
mp 1055 4547 1649
mp 3931 4541 4548
= 1319 3062
imp 4550 89
all 4551
imp 4552 89
imp 4545 1742
imp 4553 4554
= 1778 17
imp 4556 89
all 4557
imp 4558 89
imp 113 1782
imp 4559 4560
all 4561
spec 130 117 1649
spec 4562 437 4563
spec 4555 1 4564
= 1319 3989
imp 4566 89
all 4567
imp 4568 89
imp 3998 1742
imp 4569 4570
spec 4562 3944 4563
spec 4571 437 4572
= 117 3944
= 132 1
imp 4575 1742
spec 115 117 1649
spec 4576 3944 4577
= 1 3954
refl 3944
law 4580
subst 4579 3944 117 4385 4581
mp 4574 4578 4582
mp 3958 4573 4583
= 2490 1468
imp 4585 89
all 4586
imp 4587 89
= 3990 3062
imp 4589 89
all 4590
imp 4591 89
imp 4545 3998
imp 4592 4593
* 596 51
+ 4595 1
= 4596 17
imp 4597 89
all 4598
imp 4599 89
= 4596 5
imp 4601 89
all 4602
imp 4603 89
imp 113 4604
imp 4600 4605
all 4606
spec 130 3944 1649
spec 4607 437 4608
spec 4594 437 4609
= 3990 2538
imp 4611 89
all 4612
imp 4613 89
imp 336 4614
imp 4022 4615
= 1778 596
imp 4617 89
all 4618
imp 4619 89
= 4035 3093
imp 4621 89
all 4622
imp 4623 89
imp 113 4624
imp 4620 4625
all 4626
= 2016 117
imp 4628 89
all 4629
imp 4630 89
* 603 17
+ 4632 1
= 4633 153
imp 4634 89
all 4635
imp 4636 89
imp 113 4637
imp 4631 4638
all 4639
all 4640
spec 162 117 1649
spec 4641 117 4642
spec 4627 51 4643
spec 4616 17 4644
spec 97 117 1649
mp 4012 4645 4646
mp 577 4647 3019
mp 3986 4610 4648
= 437 437
= 1468 1
imp 4651 4545
spec 115 437 1649
spec 4652 437 4653
refl 437
law 4655
mp 4650 4654 4656
mp 4588 4649 4657
mp 3986 4584 4658
mp 3927 4565 4659
mp 3931 4660 4548
mp 714 4549 4661
mp 4483 4498 4662
* 5 224
+ 4664 1
= 4665 4436
imp 4666 89
all 4667
imp 4668 89
= 4475 4664
imp 4670 89
all 4671
imp 4672 89
* 17 224
= 4489 4674
imp 4675 89
all 4676
imp 4677 89
+ 4674 1
= 4679 5
imp 4680 89
all 4681
imp 4682 89
imp 4683 4493
imp 4678 4684
+ 117 117
+ 4686 1
= 4687 17
imp 4688 89
all 4689
imp 4690 89
= 4687 5
imp 4692 89
all 4693
imp 4694 89
imp 113 4695
imp 4691 4696
all 4697
* 1 224
spec 130 4496 1649
spec 4698 4699 4700
spec 4685 1172 4701
= 4496 4699
= 4474 1
imp 4704 4493
spec 115 4496 1649
spec 4705 4699 4706
= 1 4664
= 4664 1
+ 51 51
* 1 4710
* 5 4710
= 4712 1
+ 52 52
+ 2330 2330
= 4715 1
+ 1 52
+ 5 2330
= 4718 8
spec 53 1 1649
refl 4717
law 4721
subst 4719 52 1 4720 4722
+ 1 2330
= 4715 4724
refl 4714
law 4726
subst 4725 52 1 4720 4727
subst 4716 4717 4496 4723 4728
* 5 303
+ 2330 59
= 4730 4731
spec 74 1 1649
spec 73 51 4733
spec 4732 51 4734
subst 4713 4714 4496 4729 4735
= 4664 59
= 1 4710
= 4710 1
+ 51 0
s 4740
= 4741 198
add0 51
law 4743
refl 4741
law 4745
subst 4742 4740 51 4744 4746
addS 51 0
law 4748
subst 4739 4741 224 4747 4749
refl 4710
law 4751
subst 4738 4710 224 4750 4752
refl 4699
law 4754
subst 4737 224 4710 4753 4755
subst 4709 4711 4496 4736 4756
subst 4708 4699 4496 4757 4755
mp 4703 4707 4758
mp 4673 4702 4759
= 4437 4436
imp 4761 89
all 4762
imp 4763 89
= 4679 4446
imp 4765 89
all 4766
imp 4767 89
imp 4455 4683
imp 4768 4769
* 117 224
+ 4771 1
= 4772 17
imp 4773 89
all 4774
imp 4775 89
= 4772 5
imp 4777 89
all 4778
imp 4779 89
imp 113 4780
imp 4776 4781
all 4782
spec 130 4699 1649
spec 4783 1172 4784
spec 4770 1172 4785
= 4679 69
imp 4787 89
all 4788
imp 4789 89
imp 2837 4790
imp 4171 4791
= 1121 153
imp 4793 89
all 4794
imp 4795 89
imp 113 4796
imp 4008 4797
all 4798
spec 162 1 1649
spec 161 1 4800
spec 4799 224 4801
spec 4792 117 4802
spec 97 1 1649
mp 97 4803 4804
= 51 117
imp 4806 89
imp 4075 2837
imp 336 4808
spec 215 51 1649
spec 4809 117 4810
mp 448 4811 3049
= 117 51
refl 51
law 4814
subst 1010 51 117 1649 4815
mp 4813 1649 4816
intro 4817
mp 4807 4812 4818
mp 979 4805 4819
mp 4669 4786 4820
= 1172 1172
= 4436 1
imp 4823 4455
spec 115 1172 1649
spec 4824 1172 4825
refl 1172
law 4827
mp 4822 4826 4828
mp 4764 4821 4829
mp 4669 4760 4830
mp 4479 4663 4831
mp 4445 4473 4832
= 1172 5
spec 4824 5 4825
subst 1012 5 1172 1649 2724
mp 4834 4835 4836
mp 4441 4833 4837
mp 4309 4435 4838
intro 4839
mp 1173 4840 2980
intro 4841
mp 1055 4842 2991
intro 4843
mp 1176 4844 1649
mp 4303 1649 4845
intro 4846
gen 4847
mp 1178 2974 4848
intro 4849
dne 4850
mp 4220 1649 4851
intro 4852
* 132 6
+ 4854 1
= 4855 17
imp 4856 89
all 4857
imp 4858 89
subst 1012 5 0 1649 2724
= 2328 1
= 3944 1
imp 4862 3963
spec 115 2328 1649
spec 4863 1 4864
imp 1263 852
all 4866
all 4867
= 1976 1268
imp 4869 89
all 4870
imp 4871 89
+ 1273 260
= 17 4873
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
imp 4872 4878
imp 4879 89
imp 4880 89
imp 4868 4881
imp 4882 89
imp 4883 89
imp 240 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
all 4890
imp 4891 89
imp 4868 1282
imp 4893 89
imp 4894 89
imp 240 4895
imp 4896 89
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
imp 1263 1041
all 4904
all 4905
= 298 1268
imp 4907 89
all 4908
imp 4909 89
+ 1273 132
= 17 4911
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
imp 4910 4916
imp 4917 89
imp 4918 89
imp 4906 4919
imp 4920 89
imp 4921 89
imp 240 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
imp 4906 1282
imp 4931 89
imp 4932 89
imp 240 4933
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 4941 109
imp 4930 4942
imp 1263 938
all 4944
all 4945
imp 4946 4919
imp 4947 89
imp 4948 89
imp 240 4949
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 4946 1282
imp 4958 89
imp 4959 89
imp 240 4960
imp 4961 89
imp 4962 89
all 4963
imp 4964 89
imp 4965 89
all 4966
imp 4967 89
imp 4968 109
imp 4957 4969
all 4970
imp 2949 1242
imp 4972 89
imp 4973 89
imp 240 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
imp 2960 109
imp 4982 4983
all 4984
all 4985
spec 1258 17 1649
spec 4986 51 4987
spec 4971 1 4988
spec 4943 17 4989
= 198 51
subst 4991 0 5 4860 4815
subst 2797 6 51 4992 1649
mp 4903 4990 4993
spec 1293 17 1649
mp 4892 4994 4995
subst 2324 1 17 4996 2326
subst 4862 17 1 4997 3973
mp 4861 4865 4998
subst 4859 0 5 4860 4999
mp 4220 1649 5000
intro 5001
mp 4297 4853 5002
intro 5003
dne 5004
mp 4220 1649 5005
intro 5006
* 5 387
+ 5008 1
= 5009 17
imp 5010 89
all 5011
imp 5012 89
subst 1304 17 0 1649 4081
* 0 173
+ 5015 1
= 5016 0
imp 5017 89
all 5018
imp 5019 89
* 0 387
+ 5021 1
= 5022 0
imp 5023 89
all 5024
imp 5025 89
= 5022 5
imp 5027 89
all 5028
imp 5029 89
imp 102 5030
imp 5026 5031
* 0 297
+ 5033 1
= 5034 17
imp 5035 89
all 5036
imp 5037 89
= 5034 5
imp 5039 89
all 5040
imp 5041 89
imp 113 5042
imp 5038 5043
all 5044
* 0 6
spec 130 5046 1649
spec 5045 0 5047
spec 5032 1 5048
= 5046 0
= 5015 1
imp 5051 5030
spec 115 5046 1649
spec 5052 0 5053
+ 51 5
* 0 5055
spec 49 5055 1649
= 5015 48
= 173 1
+ 5 51
= 25 42
spec 15 5 1649
spec 5061 51 5062
= 1 4404
= 4404 1
+ 5 0
s 5066
= 4413 198
add0 5
law 5069
refl 5067
law 5071
subst 5068 5066 5 5070 5072
addS 5 0
law 5074
subst 5065 5067 6 5073 5075
refl 5060
law 5077
subst 5064 5060 6 5076 5078
subst 5059 5060 5055 5063 5079
refl 5046
law 5081
subst 5058 6 5055 5080 5082
subst 5051 5056 0 5057 5083
mp 5050 5054 5084
mp 5020 5049 5085
mp 102 5086 4292
subst 5013 0 17 5014 5087
mp 4220 1649 5088
intro 5089
mp 980 5007 5090
intro 5091
dne 5092
intro 5093
gen 5094
intro 5095
gen 5096
mp 4224 4296 5097
intro 5098
gen 5099
mp 1303 4214 5100
intro 5101
imp 1263 1199
all 5103
all 5104
imp 5105 1282
imp 5106 89
imp 5107 89
imp 240 5108
imp 5109 89
imp 5110 89
all 5111
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
spec 56 1 1649
* 117 132
s 5118
+ 5119 1
= 5120 1268
imp 5121 89
all 5122
imp 5123 89
+ 1273 5118
= 17 5125
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
imp 5124 5130
imp 5131 89
imp 5132 89
imp 5105 5133
imp 5134 89
imp 5135 89
imp 240 5136
imp 5137 89
imp 5138 89
all 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
imp 1226 5144
spec 909 1 1649
spec 908 0 5146
spec 5145 51 5147
spec 295 1 1649
mp 295 5148 5149
subst 5116 55 1 5117 5150
gen 5151
mp 1294 5102 5152
intro 5153
= 298 2898
imp 5155 89
all 5156
imp 5157 89
+ 2903 132
= 17 5159
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
imp 5158 5164
imp 5165 89
imp 5166 89
imp 2895 5167
imp 5168 89
imp 5169 89
imp 240 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
imp 2923 109
imp 5178 5179
all 5180
all 5181
imp 1257 5182
all 5183
= 298 227
imp 5185 89
all 5186
imp 5187 89
+ 232 132
= 17 5189
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
imp 5188 5194
imp 5195 89
imp 5196 89
imp 2745 5197
imp 5198 89
imp 5199 89
imp 240 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
imp 2756 109
imp 5208 5209
all 5210
all 5211
ind 1257
mp 2756 2770 1649
subst 2324 1 51 5214 2326
spec 2768 5 2769
mp 5208 5216 1649
subst 1485 51 1 5215 5217
intro 5218
intro 5219
gen 5220
gen 5221
mp 5212 5213 5222
= 17 2924
imp 5224 89
imp 1429 5225
imp 5226 89
imp 5227 89
all 5228
= 174 1855
imp 5230 89
all 5231
imp 5232 89
imp 5233 938
all 5234
all 5235
s 868
* 5237 5
s 5238
= 744 5239
imp 5240 89
all 5241
imp 5242 89
* 1 5239
+ 5244 117
= 17 5245
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
imp 5243 5250
imp 5251 89
imp 5252 89
imp 5236 5253
imp 5254 89
imp 5255 89
imp 240 5256
imp 5257 89
imp 5258 89
all 5259
imp 5260 89
imp 5261 89
all 5262
imp 5263 89
imp 1570 2963
imp 5265 89
imp 5266 89
all 5267
imp 5268 89
imp 5264 5269
imp 872 1346
all 5271
all 5272
imp 5273 1160
imp 5274 89
imp 5275 89
imp 240 5276
imp 5277 89
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
* 1 596
= 5 5285
imp 5286 89
imp 3633 5287
imp 5288 89
imp 5289 89
all 5290
imp 5291 89
imp 5284 5292
all 5293
spec 1182 117 1649
spec 5294 17 5295
spec 5270 5 5296
mp 5178 5297 1649
= 17 2961
imp 5299 89
imp 1570 5300
imp 5301 89
imp 5302 89
all 5303
= 298 5239
imp 5305 89
all 5306
imp 5307 89
+ 5244 132
= 17 5309
imp 5310 89
all 5311
imp 5312 89
imp 5313 89
imp 5308 5314
imp 5315 89
imp 5316 89
imp 5236 5317
imp 5318 89
imp 5319 89
imp 240 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
= 174 2048
imp 5329 89
all 5330
imp 5331 89
imp 5332 1346
all 5333
all 5334
s 1543
* 5336 5
s 5337
= 744 5338
imp 5339 89
all 5340
imp 5341 89
* 1 5338
+ 5343 117
= 17 5344
imp 5345 89
all 5346
imp 5347 89
imp 5348 89
imp 5342 5349
imp 5350 89
imp 5351 89
imp 5335 5352
imp 5353 89
imp 5354 89
imp 240 5355
imp 5356 89
imp 5357 89
all 5358
imp 5359 89
imp 5360 89
all 5361
imp 5362 89
imp 1941 5287
imp 5364 89
imp 5365 89
all 5366
imp 5367 89
imp 5363 5368
imp 872 1911
all 5370
all 5371
imp 5372 1160
imp 5373 89
imp 5374 89
imp 240 5375
imp 5376 89
imp 5377 89
all 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
* 1 603
= 5 5384
imp 5385 89
imp 3672 5386
imp 5387 89
imp 5388 89
all 5389
imp 5390 89
imp 5383 5391
all 5392
spec 1182 132 1649
spec 5393 117 5394
spec 5369 5 5395
mp 5328 5396 1649
* 17 596
= 5398 1
mp 5299 1649 1649
intro 5400
intro 5401
mp 5301 1649 5402
intro 5403
dne 5404
subst 1304 17 2961 5405 4081
= 5398 5285
= 1976 1916
imp 5408 89
all 5409
imp 5410 89
+ 1921 260
= 17 5412
imp 5413 89
all 5414
imp 5415 89
imp 5416 89
imp 5411 5417
imp 5418 89
imp 5419 89
imp 1914 5420
imp 5421 89
imp 5422 89
imp 240 5423
imp 5424 89
imp 5425 89
all 5426
imp 5427 89
imp 5428 89
all 5429
imp 5430 89
imp 1941 1485
imp 5431 5432
= 298 2050
imp 5434 89
all 5435
imp 5436 89
+ 2055 132
= 17 5438
imp 5439 89
all 5440
imp 5441 89
imp 5442 89
imp 5437 5443
imp 5444 89
imp 5445 89
imp 2047 5446
imp 5447 89
imp 5448 89
imp 240 5449
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
imp 5454 89
all 5455
imp 5456 89
imp 2075 109
imp 5457 5458
all 5459
spec 5460 5 1649
spec 5433 1 5461
= 117 261
imp 5463 89
imp 2137 5464
mp 2137 1649 1649
intro 5466
intro 5467
mp 5465 1649 5468
intro 5469
dne 5470
mp 2137 5462 5471
mp 1570 1649 1649
intro 5473
intro 5474
mp 5301 1649 5475
intro 5476
dne 5477
mp 1570 5472 5478
refl 261
law 5480
subst 5407 5 1 5479 5481
subst 5399 2961 17 5406 5482
mp 5463 1649 1649
intro 5484
intro 5485
mp 5465 1649 5486
intro 5487
dne 5488
subst 4575 261 17 5483 5489
mp 3051 1649 5490
intro 5491
gen 5492
mp 5304 5397 5493
intro 5494
dne 5495
mp 37 1649 5496
intro 5497
gen 5498
mp 5229 5298 5499
intro 5500
dne 5501
intro 5502
intro 5503
gen 5504
gen 5505
intro 5506
gen 5507
mp 5184 5223 5508
gen 5509
mp 1259 5154 5510
intro 5511
= 5 51
s 4111
= 298 5514
imp 5515 89
all 5516
imp 5517 89
* 1 5514
+ 5519 132
= 117 5520
imp 5521 89
all 5522
imp 5523 89
imp 5524 89
imp 5518 5525
imp 5526 89
= 7 5514
imp 5528 89
all 5529
imp 5530 89
+ 5519 5
= 117 5532
imp 5533 89
all 5534
imp 5535 89
imp 5536 89
imp 5531 5537
imp 5538 89
imp 5539 3100
imp 5527 5540
s 4121
= 174 5542
imp 5543 89
all 5544
imp 5545 89
* 1 5542
+ 5547 17
= 132 5548
imp 5549 89
all 5550
imp 5551 89
imp 5552 89
imp 5546 5553
imp 5554 89
= 7 5542
imp 5556 89
all 5557
imp 5558 89
+ 5547 5
= 132 5560
imp 5561 89
all 5562
imp 5563 89
imp 5564 89
imp 5559 5565
imp 5566 89
imp 5567 109
imp 5555 5568
all 5569
= 596 546
imp 5571 89
all 5572
imp 5573 89
imp 5574 89
imp 544 5575
imp 5576 89
= 596 696
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
imp 695 5582
imp 5583 89
imp 5584 109
imp 5577 5585
all 5586
all 5587
all 5588
spec 709 5 1649
spec 5589 1 5590
spec 707 0 5591
spec 5570 17 5592
spec 5541 51 5593
mp 1214 5594 1649
mp 240 5595 1649
intro 5596
mp 1214 1649 1649
intro 5598
intro 5599
mp 1216 1649 5600
intro 5601
dne 5602
mp 1214 5597 5603
intro 5604
mp 1202 1649 1649
intro 5606
intro 5607
mp 1216 1649 5608
intro 5609
dne 5610
mp 1202 5605 5611
intro 5612
mp 1217 1649 1649
intro 5614
intro 5615
mp 1219 1649 5616
intro 5617
dne 5618
mp 1217 5613 5619
intro 5620
mp 240 1649 1649
intro 5622
intro 5623
mp 1219 1649 5624
intro 5625
dne 5626
mp 240 5621 5627
intro 5628
mp 1220 5629 1649
mp 4070 1649 5630
intro 5631
gen 5632
mp 1222 1649 5633
intro 5634
dne 5635
mp 5513 1649 5636
intro 5637
gen 5638
mp 1225 1649 5639
intro 5640
dne 5641
intro 5642
gen 5643
gen 5644
mp 1229 5512 5645
intro 5646
imp 5229 89
= 117 2961
imp 5649 89
imp 1570 5650
imp 5651 89
imp 5652 89
all 5653
imp 5654 89
* 642 17
s 5656
= 7 5657
imp 5658 89
all 5659
imp 5660 89
* 1 5657
+ 5662 5
= 117 5663
imp 5664 89
all 5665
imp 5666 89
imp 5667 89
imp 5661 5668
imp 5669 89
imp 5670 89
all 5671
= 260 252
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
imp 250 5677
imp 5678 89
imp 5679 89
all 5680
imp 5681 89
all 5682
spec 424 5 1649
spec 5683 1 5684
spec 422 117 5685
= 132 5285
imp 5687 89
imp 1941 5688
imp 5689 89
imp 5690 89
all 5691
imp 5692 89
spec 5691 1 1649
= 132 233
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
imp 231 5699
imp 5700 89
= 596 252
imp 5702 89
all 5703
imp 5704 89
imp 5705 89
imp 250 5706
imp 5707 89
= 596 930
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
imp 929 5713
imp 5714 89
imp 5708 5715
imp 1329 5716
all 5717
all 5718
= 174 1351
imp 5720 89
all 5721
imp 5722 89
+ 1356 17
= 132 5724
imp 5725 89
all 5726
imp 5727 89
imp 5728 89
imp 5723 5729
imp 5730 89
imp 5731 89
imp 5719 5732
imp 5733 89
imp 5734 89
imp 5701 5735
imp 5736 89
imp 5737 89
all 5738
imp 5739 89
spec 1568 17 1649
= 225 5514
imp 5742 89
all 5743
imp 5744 89
+ 5519 51
= 117 5746
imp 5747 89
all 5748
imp 5749 89
imp 5750 89
imp 5745 5751
imp 5752 89
* 264 132
s 5754
= 1028 5755
imp 5756 89
all 5757
imp 5758 89
* 1 5755
+ 5760 1026
= 260 5761
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
imp 5759 5766
imp 5767 89
imp 826 5768
imp 922 5769
all 5770
all 5771
imp 5772 5671
imp 5773 89
imp 5774 89
imp 5753 5775
imp 5776 89
spec 5738 5 1649
mp 5753 1649 1649
= 744 1855
imp 5780 89
all 5781
imp 5782 89
= 7 468
imp 5784 89
all 5785
imp 5786 89
* 1 468
+ 5788 5
= 596 5789
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
imp 5787 5794
imp 5795 89
s 387
* 5797 260
s 5798
= 925 5799
imp 5800 89
all 5801
imp 5802 89
* 1 5799
+ 5804 923
= 596 5805
imp 5806 89
all 5807
imp 5808 89
imp 5809 89
imp 5803 5810
imp 5811 89
imp 5796 5812
imp 5783 5813
* 264 596
s 5815
= 1333 5816
imp 5817 89
all 5818
imp 5819 89
* 1 5816
+ 5821 1331
= 603 5822
imp 5823 89
all 5824
imp 5825 89
imp 5826 89
imp 5820 5827
imp 5828 89
imp 612 5829
imp 5332 5830
all 5831
spec 5832 5 1649
spec 5814 1 5833
= 2016 1543
imp 5835 89
all 5836
imp 5837 89
= 2164 5
imp 5839 89
all 5840
imp 5841 89
imp 5842 3489
imp 3110 5843
= 298 17
imp 5845 89
all 5846
imp 5847 89
imp 113 3281
imp 5848 5849
all 5850
spec 130 6 1649
spec 5851 596 5852
spec 5844 868 5853
mp 922 5854 1649
spec 107 596 1649
mp 5838 5855 5856
mp 2892 5834 5857
mp 826 5858 1649
intro 5859
intro 5860
gen 5861
gen 5862
mp 5772 1649 5863
mp 5670 5864 1649
intro 5865
mp 5774 5779 5866
intro 5867
mp 5777 5778 5868
intro 5869
mp 5740 5741 5870
intro 5871
mp 1570 1649 5872
* 2896 17
s 5874
= 1186 5875
imp 5876 89
all 5877
imp 5878 89
* 1 5875
+ 5880 1184
= 117 5881
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
imp 5879 5886
imp 5887 89
= 298 5875
imp 5889 89
all 5890
imp 5891 89
+ 5880 132
= 117 5893
imp 5894 89
all 5895
imp 5896 89
imp 5897 89
imp 5892 5898
imp 5899 89
* 5237 117
s 5901
= 1976 5902
imp 5903 89
all 5904
imp 5905 89
* 1 5902
+ 5907 260
= 132 5908
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
imp 5906 5913
imp 5914 89
= 7 5902
imp 5916 89
all 5917
imp 5918 89
+ 5907 5
= 132 5920
imp 5921 89
all 5922
imp 5923 89
imp 5924 89
imp 5919 5925
imp 5926 89
imp 5927 4575
imp 5915 5928
* 5336 132
s 5930
= 174 5931
imp 5932 89
all 5933
imp 5934 89
* 1 5931
+ 5936 17
= 260 5937
imp 5938 89
all 5939
imp 5940 89
imp 5941 89
imp 5935 5942
imp 5943 89
= 7 5931
imp 5945 89
all 5946
imp 5947 89
+ 5936 5
= 260 5949
imp 5950 89
all 5951
imp 5952 89
imp 5953 89
imp 5948 5954
imp 5955 89
imp 5956 109
imp 5944 5957
all 5958
= 174 468
imp 5960 89
all 5961
imp 5962 89
+ 5788 17
= 596 5964
imp 5965 89
all 5966
imp 5967 89
imp 5968 89
imp 5963 5969
imp 5970 89
imp 5796 109
imp 5971 5972
all 5973
all 5974
= 603 546
imp 5976 89
all 5977
imp 5978 89
imp 5979 89
imp 544 5980
imp 5981 89
= 603 696
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
imp 695 5987
imp 5988 89
imp 5989 109
imp 5982 5990
all 5991
all 5992
all 5993
spec 709 17 1649
spec 5994 5 5995
spec 5975 297 5996
spec 5959 117 5997
spec 5929 2961 5998
mp 5900 5999 1649
= 1976 642
imp 6001 89
all 6002
imp 6003 89
= 3409 868
imp 6005 89
all 6006
imp 6007 89
* 868 117
s 6009
= 7 6010
imp 6011 89
all 6012
imp 6013 89
* 1 6010
+ 6015 5
= 132 6016
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
imp 6014 6021
imp 6022 89
= 839 5902
imp 6024 89
all 6025
imp 6026 89
+ 5907 837
= 132 6028
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
imp 6027 6033
imp 6034 89
imp 6023 6035
imp 6008 6036
imp 2892 5769
all 6038
spec 6039 132 1649
spec 6037 1 6040
spec 97 297 1649
mp 6004 6041 6042
mp 5670 6043 1649
mp 5888 6000 6044
mp 5649 5873 6045
intro 6046
mp 5652 5694 6047
intro 6048
mp 5693 1649 6049
intro 6050
gen 6051
mp 5672 5686 6052
intro 6053
dne 6054
intro 6055
mp 1159 1649 1649
intro 6057
intro 6058
mp 1161 1649 6059
intro 6060
dne 6061
mp 1159 6056 6062
intro 6063
mp 875 1649 1649
intro 6065
intro 6066
mp 1161 1649 6067
intro 6068
dne 6069
mp 875 6064 6070
intro 6071
mp 1162 1649 1649
intro 6073
intro 6074
mp 1164 1649 6075
intro 6076
dne 6077
mp 1162 6072 6078
intro 6079
mp 1164 1649 5624
intro 6081
dne 6082
mp 240 6080 6083
intro 6084
mp 1165 6085 1649
mp 5655 1649 6086
intro 6087
gen 6088
mp 1167 1649 6089
intro 6090
dne 6091
mp 5648 1649 6092
intro 6093
gen 6094
mp 1170 1649 6095
intro 6096
dne 6097
intro 6098
gen 6099
gen 6100
gen 6101
mp 1183 5647 6102
intro 6103
= 1103 132
imp 6105 89
imp 507 6106
imp 6107 89
imp 6108 89
all 6109
imp 6110 89
imp 6111 89
all 6112
imp 6113 89
imp 336 6114
spec 1115 5 1649
spec 6115 1 6116
spec 1802 1 1803
mp 102 6118 4286
subst 196 0 1 1649 2343
mp 196 1649 6120
intro 6121
mp 1800 6119 6122
mp 336 6117 6123
imp 1509 89
all 6125
imp 6126 89
imp 1483 89
all 6128
imp 6129 89
imp 448 6130
imp 6131 89
imp 2502 6132
imp 6133 89
imp 6134 89
all 6135
imp 6136 89
spec 6135 5 1649
= 2490 260
imp 6139 89
imp 1477 6140
imp 6141 89
imp 6142 89
all 6143
imp 6144 89
imp 448 6145
imp 6146 89
imp 1325 6147
imp 6148 89
imp 1125 6149
= 2525 596
imp 6151 89
imp 2523 6152
imp 6153 89
imp 6154 89
all 6155
imp 6156 89
imp 2519 6157
imp 6158 89
imp 1623 6159
imp 6160 89
imp 1483 6161
all 6162
= 1121 603
imp 6164 89
imp 1120 6165
imp 6166 89
imp 6167 89
all 6168
imp 6169 89
imp 577 6170
imp 6171 89
imp 918 6172
imp 6173 89
imp 1680 6174
all 6175
all 6176
spec 1136 117 1649
spec 6177 17 6178
spec 6163 5 6179
spec 6150 1 6180
mp 1107 6181 1649
mp 1132 6138 6182
intro 6183
mp 6137 1649 6184
intro 6185
gen 6186
mp 1109 1649 6187
intro 6188
dne 6189
mp 6127 1649 6190
intro 6191
gen 6192
mp 1112 6124 6193
intro 6194
dne 6195
mp 1145 1649 6196
intro 6197
= 0 0
imp 196 6199
+ 4263 1
= 6201 17
imp 6202 89
imp 324 6203
imp 6204 89
imp 6205 89
all 6206
imp 6207 89
imp 336 6208
imp 6209 89
imp 6200 6210
imp 6211 89
spec 1143 0 1649
intro 2343
mp 6200 1649 6214
imp 336 1800
spec 194 0 1649
spec 6216 1 6217
mp 336 6218 1649
subst 2324 1 0 1649 2326
mp 1799 6219 6220
intro 6221
dne 6222
intro 6223
mp 6209 6215 6224
intro 6225
mp 6212 6213 6226
intro 6227
mp 1145 1649 6228
intro 6229
mp 197 6198 6230
intro 6231
dne 6232
gen 6233
gen 6234
mp 1147 6104 6235
intro 6236
spec 6216 17 6217
= 303 173
imp 6239 89
all 6240
imp 6241 89
imp 191 336
imp 6242 6243
spec 2842 198 2843
spec 6244 17 6245
spec 3286 1 3287
mp 102 6247 4286
mp 331 6246 6248
mp 507 1649 1649
intro 6250
intro 6251
mp 1106 1649 6252
intro 6253
dne 6254
mp 507 6249 6255
mp 577 6238 6256
mp 1793 6257 5014
intro 6258
dne 6259
intro 6260
mp 918 1649 6261
spec 1126 1 1649
mp 1107 6263 1649
intro 6264
intro 6265
mp 1129 6262 6266
intro 6267
intro 6268
gen 6269
gen 6270
gen 6271
gen 6272
mp 1137 6237 6273
intro 6274
spec 426 1 1649
mp 336 6276 1649
imp 1505 89
all 6278
imp 6279 89
imp 1610 89
all 6281
imp 6282 89
subst 1012 5 198 1649 2724
= 7 173
imp 6285 89
all 6286
imp 6287 89
+ 3351 5
= 6289 132
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
imp 6288 6294
imp 6295 89
imp 6296 89
all 6297
spec 404 1 1649
spec 403 17 6299
= 7 297
imp 6301 89
all 6302
imp 6303 89
+ 1857 1
= 6305 260
imp 6306 89
imp 6304 6307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
= 7 642
imp 6316 89
all 6317
imp 6318 89
+ 647 1
= 6320 596
imp 6321 89
imp 6319 6322
imp 6323 89
imp 6324 89
all 6325
imp 6326 89
imp 6327 89
all 6328
imp 6329 89
spec 6328 1 1649
imp 665 6291
imp 6332 89
spec 6310 5 1649
mp 665 1649 1649
mp 6290 6335 1649
intro 6336
mp 6333 6334 6337
intro 6338
mp 6312 6331 6339
intro 6340
mp 6330 1649 6341
intro 6342
gen 6343
mp 6292 1649 6344
intro 6345
dne 6346
intro 6347
mp 6293 1649 1649
intro 6349
intro 6350
mp 6295 1649 6351
intro 6352
dne 6353
mp 6293 6348 6354
intro 6355
mp 6288 1649 1649
intro 6357
intro 6358
mp 6295 1649 6359
intro 6360
dne 6361
mp 6288 6356 6362
intro 6363
mp 6296 6364 1649
mp 6315 1649 6365
intro 6366
gen 6367
mp 6298 6300 6368
intro 6369
dne 6370
subst 6283 198 5 6284 6371
mp 6280 1649 6372
intro 6373
gen 6374
mp 201 6277 6375
intro 6376
dne 6377
intro 6378
gen 6379
gen 6380
mp 1116 6275 6381
intro 6382
imp 1171 89
all 6384
imp 6385 89
imp 1100 6386
all 6387
imp 1226 89
all 6389
imp 6390 89
ind 1100
spec 6389 51 1649
mp 295 6393 5149
intro 6394
mp 6391 6392 6395
imp 2923 89
all 6397
imp 6398 89
spec 6397 1377 1649
* 117 596
s 6401
+ 6402 1
= 6403 2898
imp 6404 89
all 6405
imp 6406 89
+ 2903 6401
= 17 6408
imp 6409 89
all 6410
imp 6411 89
imp 6412 89
imp 6407 6413
imp 6414 89
imp 6415 89
imp 2895 6416
imp 6417 89
imp 6418 89
imp 240 6419
imp 6420 89
imp 6421 89
all 6422
imp 6423 89
imp 6424 89
all 6425
imp 6426 89
imp 1055 6427
* 117 603
s 6429
+ 6430 1
= 6431 881
imp 6432 89
all 6433
imp 6434 89
+ 886 6429
= 17 6436
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
imp 6435 6441
imp 6442 89
imp 6443 89
imp 2935 6444
imp 6445 89
imp 6446 89
imp 240 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
all 6453
imp 6454 89
imp 2826 6455
all 6456
spec 909 17 1649
spec 6457 5 6458
spec 6428 1 6459
mp 867 6460 1649
mp 906 6400 6461
intro 6462
mp 6399 1649 6463
intro 6464
gen 6465
mp 1099 1649 6466
intro 6467
dne 6468
intro 6469
gen 6470
mp 6388 6396 6471
gen 6472
mp 1102 6383 6473
intro 6474
imp 1011 2324
imp 372 6476
all 6477
imp 6478 89
imp 2837 6479
imp 6480 89
imp 6481 89
= 25 51
imp 6483 89
all 6484
imp 6485 89
imp 6486 6199
imp 917 6199
imp 2756 970
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
= 70 5
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
imp 980 6498
imp 1009 6499
imp 6500 89
imp 6493 6501
imp 6502 89
imp 6503 89
imp 6488 6504
imp 6505 89
imp 6506 89
imp 6487 6507
imp 6508 89
imp 6509 89
all 6510
imp 6511 89
imp 6481 6512
imp 6482 6199
imp 6514 89
imp 6513 6515
imp 6516 89
spec 1093 0 1649
mp 6481 1649 1649
intro 6519
dne 6520
intro 6521
mp 6513 1649 6522
mp 6514 6523 6214
intro 6524
mp 6517 6518 6525
intro 6526
mp 1095 1649 6527
intro 6528
imp 1086 89
all 6530
spec 1004 1 1649
spec 1003 5 6532
imp 968 1431
imp 6534 89
imp 6535 89
all 6536
imp 6537 89
imp 6538 1440
imp 6539 89
imp 6540 89
imp 1623 6541
imp 6542 89
imp 6543 89
imp 916 6544
imp 6545 89
imp 6546 89
all 6547
imp 6548 89
imp 1310 6549
imp 1453 196
imp 6551 89
imp 6550 6552
imp 6553 89
imp 6554 89
all 6555
imp 6556 89
spec 6555 1 1649
intro 1649
mp 1087 1649 6559
mp 1018 1649 1649
intro 6561
dne 6562
intro 6563
mp 1089 6560 6564
intro 6565
mp 1092 6558 6566
intro 6567
mp 6557 1649 6568
intro 6569
gen 6570
mp 6531 6533 6571
intro 6572
dne 6573
mp 1095 1649 6574
intro 6575
mp 6482 6529 6576
intro 6577
dne 6578
gen 6579
gen 6580
mp 1097 6475 6581
intro 6582
imp 1323 915
imp 2960 970
imp 6585 89
imp 6586 89
all 6587
imp 6588 89
imp 980 1583
imp 1388 6590
imp 6591 89
imp 6589 6592
imp 6593 89
imp 6594 89
imp 918 6595
imp 6596 89
imp 6597 89
imp 6584 6598
imp 6599 89
imp 6600 89
all 6601
imp 6602 89
imp 6603 89
all 6604
imp 6605 89
spec 1004 5 1649
spec 6606 1 6607
imp 2960 1057
imp 6609 89
imp 6610 89
all 6611
imp 6612 89
imp 1067 1583
imp 1388 6614
imp 6615 89
imp 6613 6616
imp 6617 89
imp 6618 89
imp 1025 6619
imp 6620 89
imp 6621 89
imp 6584 6622
imp 6623 89
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
imp 1887 915
imp 3633 1431
imp 6632 89
imp 6633 89
all 6634
imp 6635 89
imp 1437 1955
imp 1752 6637
imp 6638 89
imp 6636 6639
imp 6640 89
imp 6641 89
imp 1623 6642
imp 6643 89
imp 6644 89
imp 6631 6645
imp 6646 89
imp 6647 89
all 6648
imp 6649 89
imp 6650 89
all 6651
imp 6652 89
imp 1376 1057
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
imp 6658 6616
imp 6659 89
imp 6660 89
imp 1325 6661
imp 6662 89
imp 6663 89
imp 1324 6664
imp 6665 89
imp 6666 89
all 6667
imp 6668 89
spec 6651 5 1649
spec 6667 1 1649
mp 997 6671 1649
intro 6672
mp 6669 6670 6673
intro 6674
mp 6653 1649 6675
intro 6676
gen 6677
mp 999 1649 6678
intro 6679
dne 6680
mp 6630 1649 6681
intro 6682
gen 6683
mp 1002 6608 6684
intro 6685
dne 6686
gen 6687
gen 6688
mp 1005 6583 6689
intro 6690
imp 324 6606
all 6692
all 6693
= 7 6
imp 6695 89
all 6696
imp 6697 89
imp 6288 6606
imp 3633 970
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
imp 980 1955
imp 1752 6705
imp 6706 89
imp 6704 6707
imp 6708 89
imp 6709 89
imp 918 6710
imp 6711 89
imp 6712 89
imp 6631 6713
imp 6714 89
imp 6715 89
all 6716
imp 6717 89
imp 6718 89
all 6719
imp 6720 89
imp 324 6721
all 6722
spec 6723 198 1649
spec 6699 1 6724
spec 97 198 1649
mp 6698 6725 6726
gen 6727
intro 6728
all 6699
imp 6693 6730
all 6731
= 7 0
imp 6733 89
all 6734
imp 6735 89
imp 6736 1003
all 6737
ind 6693
spec 186 1 1649
imp 102 191
imp 244 6741
= 744 17
imp 6743 89
all 6744
imp 6745 89
imp 113 3489
imp 6746 6747
all 6748
spec 130 198 1649
spec 6749 0 6750
spec 6742 1 6751
mp 6736 6752 1649
mp 102 6753 4286
mp 185 6740 6754
intro 6755
dne 6756
intro 6757
gen 6758
mp 6738 6739 6759
imp 1022 89
imp 914 6199
imp 915 6199
= 64 17
imp 6764 89
imp 1848 6765
imp 6766 89
imp 6767 89
all 6768
imp 6769 89
imp 4297 986
imp 979 6771
imp 6772 89
imp 6770 6773
imp 6774 89
imp 6775 89
imp 6763 6776
imp 6777 89
imp 6778 89
imp 6762 6779
imp 6780 89
imp 6781 89
all 6782
imp 6783 89
spec 6604 0 1649
imp 1022 6199
= 64 5
imp 6787 89
imp 2767 6788
imp 6789 89
imp 6790 89
all 6791
imp 6792 89
imp 197 1072
imp 1066 6794
imp 6795 89
imp 6793 6796
imp 6797 89
imp 6798 89
imp 6200 6799
imp 6800 89
imp 6801 89
imp 6786 6802
imp 6803 89
spec 6782 1 1649
mp 6786 1649 6214
imp 2745 284
imp 6807 89
imp 6808 89
imp 240 6809
imp 6810 89
imp 6811 89
all 6812
imp 6813 89
imp 6814 89
all 6815
imp 6816 89
imp 56 89
imp 6817 6818
imp 6819 89
spec 6791 51 1649
spec 295 17 1649
mp 6817 1649 6822
mp 56 6823 5117
intro 6824
mp 6820 6821 6825
intro 6826
mp 6793 1649 6827
intro 6559
mp 6795 6828 6829
intro 6830
mp 6798 6215 6831
intro 6832
mp 6801 6806 6833
intro 6834
mp 6804 6805 6835
intro 6836
mp 6784 6785 6837
intro 6838
mp 6606 1649 6839
intro 6840
imp 3633 1057
imp 6842 89
imp 6843 89
all 6844
imp 6845 89
imp 1067 1955
imp 1752 6847
imp 6848 89
imp 6846 6849
imp 6850 89
imp 6851 89
imp 1025 6852
imp 6853 89
imp 6854 89
imp 6631 6855
imp 6856 89
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
all 6861
imp 6862 89
imp 2020 915
imp 3672 970
imp 6865 89
imp 6866 89
all 6867
imp 6868 89
imp 980 2093
imp 2086 6870
imp 6871 89
imp 6869 6872
imp 6873 89
imp 6874 89
imp 918 6875
imp 6876 89
imp 6877 89
imp 6864 6878
imp 6879 89
imp 6880 89
all 6881
imp 6882 89
imp 6883 89
all 6884
imp 6885 89
imp 507 6886
spec 6887 1 1649
+ 227 1
= 6889 17
imp 6890 89
all 6891
imp 6892 89
= 7 227
imp 6894 89
all 6895
imp 6896 89
= 174 5514
imp 6898 89
all 6899
imp 6900 89
+ 5514 1
= 6902 5
imp 6903 89
all 6904
imp 6905 89
imp 6906 191
imp 6901 6907
s 55
spec 6749 6909 6750
spec 6908 5 6910
= 198 6909
= 6 1
imp 6913 191
spec 115 198 1649
spec 6914 6909 6915
= 1 227
= 227 1
+ 1 51
spec 15 1 1649
spec 14 51 6920
= 1 5060
= 5060 1
s 2711
= 5067 198
add0 1
law 6926
refl 6924
law 6928
subst 6925 2711 1 6927 6929
addS 1 0
law 6931
subst 6923 6924 198 6930 6932
refl 6919
law 6934
subst 6922 6919 198 6933 6935
= 227 198
refl 6909
law 6938
subst 6937 55 1 5117 6939
subst 6918 198 6919 6936 6940
subst 6918 6919 303 6921 6941
subst 6917 6909 303 6942 6939
subst 6913 6919 303 6921 6936
subst 6913 303 6909 6943 6944
mp 6912 6916 6945
mp 6897 6911 6946
= 1479 17
imp 6948 89
all 6949
imp 6950 89
= 6889 1478
imp 6952 89
all 6953
imp 6954 89
= 6902 2524
imp 6956 89
all 6957
imp 6958 89
imp 4067 6906
imp 6959 6960
+ 5542 1
= 6962 17
imp 6963 89
all 6964
imp 6965 89
= 6962 5
imp 6967 89
all 6968
imp 6969 89
imp 113 6970
imp 6966 6971
all 6972
spec 130 6909 1649
spec 6973 345 6974
spec 6961 5 6975
= 6902 2538
imp 6977 89
all 6978
imp 6979 89
imp 113 6980
imp 307 6981
imp 1388 6982
= 6902 3093
imp 6984 89
all 6985
imp 6986 89
imp 113 6987
imp 307 6988
imp 1752 6989
all 6990
= 6902 153
imp 6992 89
all 6993
imp 6994 89
imp 113 6995
imp 307 6996
imp 1066 6997
all 6998
all 6999
spec 319 51 1649
spec 7000 117 7001
spec 6991 1 7002
spec 6983 1 7003
imp 914 89
imp 1742 89
imp 7006 1477
spec 326 117 1649
spec 7007 51 7008
mp 7005 7009 1649
mp 979 7004 7010
= 981 0
mul0 117
law 7013
subst 7012 0 1 6220 7014
= 1 1478
refl 345
law 7017
subst 7016 345 5 1649 7018
subst 1485 345 0 7015 7019
mp 915 1649 7020
intro 7021
mp 196 7022 6120
intro 7023
mp 1800 6119 7024
mp 336 7011 7025
mp 97 7026 4804
mp 6955 6976 7027
= 1478 1
imp 7029 4067
spec 115 345 1649
spec 7030 5 7031
mp 1068 7032 1649
mp 6951 7028 7033
mp 6893 6947 7034
mp 324 6888 7035
imp 3672 1431
imp 7037 89
imp 7038 89
all 7039
imp 7040 89
imp 1437 2093
imp 2086 7042
imp 7043 89
imp 7041 7044
imp 7045 89
imp 7046 89
imp 1623 7047
imp 7048 89
imp 7049 89
imp 6864 7050
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
imp 7055 89
all 7056
imp 7057 89
imp 2168 915
imp 1534 915
imp 3825 1572
imp 7061 89
imp 7062 89
all 7063
imp 7064 89
imp 1578 2220
imp 2213 7066
imp 7067 89
imp 7065 7068
imp 7069 89
imp 7070 89
imp 7060 7071
imp 7072 89
imp 7073 89
imp 7059 7074
imp 7075 89
imp 7076 89
all 7077
imp 7078 89
imp 7079 89
all 7080
imp 7081 89
+ 802 1
= 7083 51
imp 7084 89
all 7085
imp 7086 89
imp 7087 915
imp 1889 915
v n14
* 5 7090
s 7091
+ 7092 1
= 7093 266
imp 7094 89
all 7095
imp 7096 89
+ 271 7091
= 132 7098
imp 7099 89
all 7100
imp 7101 89
imp 7102 89
imp 7097 7103
imp 7104 89
imp 259 7105
imp 922 7106
all 7107
all 7108
imp 7109 957
imp 7110 89
imp 7111 89
imp 240 7112
imp 7113 89
imp 7114 89
all 7115
imp 7116 89
imp 7117 89
all 7118
imp 7119 89
imp 7120 1943
imp 7121 89
imp 7122 89
all 7123
imp 7124 89
= 225 802
imp 7126 89
all 7127
imp 7128 89
* 802 1
= 7130 5
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
imp 1949 7135
imp 7129 7136
imp 7137 89
imp 7125 7138
imp 7139 89
imp 7140 89
imp 7089 7141
imp 7142 89
imp 7143 89
imp 7088 7144
imp 7145 89
imp 7146 89
all 7147
imp 7148 89
imp 7149 89
all 7150
imp 7151 89
= 387 0
imp 2168 7153
imp 1534 7153
imp 5332 2188
all 7156
all 7157
imp 7158 5352
imp 7159 89
imp 7160 89
imp 240 7161
imp 7162 89
imp 7163 89
all 7164
imp 7165 89
imp 7166 89
all 7167
imp 7168 89
imp 7169 1572
imp 7170 89
imp 7171 89
all 7172
imp 7173 89
imp 7174 7068
imp 7175 89
imp 7176 89
imp 7155 7177
imp 7178 89
imp 7179 89
imp 7154 7180
imp 7181 89
imp 7182 89
all 7183
imp 7184 89
spec 7150 173 1649
= 173 0
imp 2020 7187
imp 1414 7187
imp 5233 2044
all 7190
all 7191
imp 7192 5253
imp 7193 89
imp 7194 89
imp 240 7195
imp 7196 89
imp 7197 89
all 7198
imp 7199 89
imp 7200 89
all 7201
imp 7202 89
= 1377 260
imp 7204 89
imp 7203 7205
imp 7206 89
imp 7207 89
all 7208
imp 7209 89
imp 1437 3611
imp 2086 7211
imp 7212 89
imp 7210 7213
imp 7214 89
imp 7215 89
imp 7189 7216
imp 7217 89
imp 7218 89
imp 7188 7219
imp 7220 89
spec 7183 5 1649
mp 2020 1649 1649
intro 7223
dne 7224
intro 7225
mp 7188 1649 7226
mp 1414 1649 1649
intro 7228
dne 7229
intro 7230
mp 7189 1649 7231
imp 2892 1911
all 7233
all 7234
* 117 802
s 7236
+ 7237 1
= 7238 2898
imp 7239 89
all 7240
imp 7241 89
+ 2903 7236
= 17 7243
imp 7244 89
all 7245
imp 7246 89
imp 7247 89
imp 7242 7248
imp 7249 89
imp 7250 89
imp 7235 7251
imp 7252 89
imp 7253 89
imp 240 7254
imp 7255 89
imp 7256 89
all 7257
imp 7258 89
imp 7259 89
all 7260
imp 7261 89
* 5285 5
= 7263 132
imp 7264 89
imp 7262 7265
imp 7266 89
spec 7208 5285 1649
* 117 1330
s 7269
+ 7270 1
= 7271 5239
imp 7272 89
all 7273
imp 7274 89
+ 5244 7269
= 17 7276
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
imp 7275 7281
imp 7282 89
imp 7283 89
imp 7192 7284
imp 7285 89
imp 7286 89
imp 240 7287
imp 7288 89
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
all 7293
imp 7294 89
imp 2419 7295
imp 762 2188
all 7297
all 7298
imp 7299 856
imp 7300 89
imp 7301 89
imp 240 7302
imp 7303 89
imp 7304 89
all 7305
imp 7306 89
imp 7307 89
all 7308
imp 7309 89
imp 872 2188
all 7311
all 7312
* 117 1895
s 7314
+ 7315 1
= 7316 881
imp 7317 89
all 7318
imp 7319 89
+ 886 7314
= 17 7321
imp 7322 89
all 7323
imp 7324 89
imp 7325 89
imp 7320 7326
imp 7327 89
imp 7328 89
imp 7313 7329
imp 7330 89
imp 7331 89
imp 240 7332
imp 7333 89
imp 7334 89
all 7335
imp 7336 89
imp 7337 89
all 7338
imp 7339 89
imp 7310 7340
all 7341
spec 909 596 1649
spec 7342 17 7343
spec 7296 1 7344
mp 3633 7345 1649
mp 7262 1649 7346
* 837 17
= 7348 1
* 596 64
* 603 3706
= 7351 1
* 596 117
= 7351 2088
refl 7350
law 7355
subst 7354 64 117 1649 7356
subst 7352 7353 132 1649 7357
* 1 1184
= 1 7351
* 1 3093
* 5 4632
= 7362 59
= 2088 5384
spec 66 596 1649
spec 7364 5 7365
refl 7361
law 7367
subst 7363 3093 1184 7366 7368
* 837 1
* 5 2088
= 7370 7371
spec 86 1 1649
spec 85 596 7373
spec 7372 5 7374
* 1950 5
* 3121 17
= 7377 1377
spec 7364 1 7365
refl 7376
law 7380
subst 7378 1950 5285 7379 7381
= 1 7377
* 3121 1
* 603 59
= 7384 7385
* 3148 1
* 769 59
= 7387 7388
all 7389
spec 86 596 1649
spec 7390 1 7391
spec 7386 5 7392
subst 7383 7376 7350 7393 7381
subst 7352 7376 7263 7382 7394
subst 7352 7263 7361 7375 7395
subst 7352 7361 7359 7369 7396
subst 7360 7350 7359 7397 7356
subst 7349 7361 7359 7369 7375
subst 7349 7359 7350 7398 7399
subst 7349 7350 132 7358 7400
mp 7264 7347 7401
intro 7402
mp 7267 7268 7403
intro 7404
mp 7210 1649 7405
mp 2086 1649 1649
= 2088 0
refl 117
law 7409
subst 1526 117 0 1649 7410
mul0 596
law 7412
subst 7408 0 117 7411 7413
* 603 132
= 1 7415
refl 7353
law 7417
subst 7416 7353 132 1649 7418
subst 3327 7353 0 7414 7419
mp 1414 1649 7420
intro 7421
mp 1067 7407 7422
intro 7423
intro 7424
mp 7212 7406 7425
intro 7426
mp 7215 7232 7427
intro 7428
mp 7218 7227 7429
intro 7430
mp 7221 7222 7431
intro 7432
mp 7185 7186 7433
intro 7434
intro 7435
mp 969 1649 1649
intro 7437
intro 7438
mp 6700 1649 7439
intro 7440
dne 7441
mp 969 7436 7442
intro 7443
mp 3633 1649 1649
intro 7445
intro 7446
mp 6700 1649 7447
intro 7448
dne 7449
mp 3633 7444 7450
intro 7451
mp 6701 7452 1649
mp 7152 1649 7453
intro 7454
gen 7455
mp 6703 1649 7456
intro 7457
dne 7458
intro 7459
mp 6706 1649 1649
intro 7461
intro 7462
mp 6708 1649 7463
intro 7464
dne 7465
mp 6706 7460 7466
intro 7467
mp 6704 1649 1649
intro 7469
intro 7470
mp 6708 1649 7471
intro 7472
dne 7473
mp 6704 7468 7474
intro 7475
mp 6709 1649 1649
intro 7477
intro 7478
mp 6711 1649 7479
intro 7480
dne 7481
mp 6709 7476 7482
intro 7483
mp 6711 1649 3247
intro 7485
dne 7486
mp 918 7484 7487
intro 7488
mp 6712 1649 1649
intro 7490
intro 7491
mp 6714 1649 7492
intro 7493
dne 7494
mp 6712 7489 7495
intro 7496
mp 6631 1649 1649
intro 7498
intro 7499
mp 6714 1649 7500
intro 7501
dne 7502
mp 6631 7497 7503
intro 7504
mp 6715 7505 1649
mp 7082 1649 7506
intro 7507
gen 7508
mp 6717 1649 7509
intro 7510
dne 7511
mp 7058 1649 7512
intro 7513
gen 7514
mp 6720 7036 7515
intro 7516
dne 7517
mp 6863 1649 7518
intro 7519
gen 7520
mp 1070 1649 7521
intro 7522
dne 7523
mp 6606 1649 7524
intro 7525
mp 1072 6841 7526
intro 7527
dne 7528
mp 6606 1649 7529
intro 7530
mp 196 1649 1649
intro 7532
dne 7533
intro 7534
intro 7535
mp 6795 6828 7536
intro 7537
mp 6798 6215 7538
intro 7539
mp 6801 6806 7540
intro 7541
mp 6804 6805 7542
intro 7543
mp 6784 6785 7544
intro 7545
mp 6606 1649 7546
intro 7547
mp 197 7531 7548
intro 7549
dne 7550
mp 6606 1649 7551
intro 7552
= 225 51
imp 7554 89
all 7555
imp 7556 89
spec 186 51 1649
imp 714 2837
imp 979 7559
imp 113 2837
imp 1009 7561
all 7562
spec 130 224 1649
spec 7563 17 7564
spec 7560 51 7565
mp 1066 7566 1649
mp 1022 7567 1649
mp 7557 7558 7568
intro 7569
dne 7570
intro 7571
intro 7572
mp 6795 6828 7573
intro 7574
mp 6798 6215 7575
intro 7576
mp 6801 6806 7577
intro 7578
mp 6804 6805 7579
intro 7580
mp 6784 6785 7581
intro 7582
mp 6606 1649 7583
intro 7584
mp 6761 7553 7585
intro 7586
dne 7587
intro 7588
imp 1120 6886
spec 7590 1 1649
imp 126 191
imp 819 7592
spec 6749 5 6750
spec 7593 17 7594
mp 324 7595 1649
= 744 6
imp 7597 89
all 7598
imp 7599 89
imp 7600 126
spec 222 5 1649
spec 7601 17 7602
mp 665 7603 1649
mp 463 7596 7604
mp 507 7591 7605
intro 7606
gen 7607
mp 6723 7589 7608
intro 7609
gen 7610
intro 7611
gen 7612
mp 6732 6760 7613
mp 6694 6729 7614
gen 7615
mp 1005 6691 7616
intro 7617
* 132 596
s 7619
+ 7620 1
= 7621 2898
imp 7622 89
all 7623
imp 7624 89
+ 2903 7619
= 17 7626
imp 7627 89
all 7628
imp 7629 89
imp 7630 89
imp 7625 7631
imp 7632 89
imp 7633 89
imp 2895 7634
imp 7635 89
imp 7636 89
imp 240 7637
imp 7638 89
imp 7639 89
all 7640
imp 7641 89
imp 7642 89
all 7643
imp 7644 89
* 260 603
s 7646
+ 7647 1
= 7648 5239
imp 7649 89
all 7650
imp 7651 89
+ 5244 7646
= 17 7653
imp 7654 89
all 7655
imp 7656 89
imp 7657 89
imp 7652 7658
imp 7659 89
imp 7660 89
imp 5236 7661
imp 7662 89
imp 7663 89
imp 240 7664
imp 7665 89
imp 7666 89
all 7667
imp 7668 89
imp 7669 89
all 7670
imp 7671 89
= 7 465
imp 7673 89
all 7674
imp 7675 89
* 1 465
+ 7677 5
= 596 7678
imp 7679 89
all 7680
imp 7681 89
imp 7682 89
imp 7676 7683
imp 7684 89
imp 7685 259
imp 5233 7686
all 7687
all 7688
imp 7689 89
imp 7660 7690
imp 7691 89
imp 7692 89
all 7693
imp 7694 89
imp 7695 89
all 7696
imp 612 259
imp 5332 7698
all 7699
all 7700
imp 7701 89
imp 5351 7702
imp 7703 89
imp 7704 89
all 7705
imp 7706 89
imp 7707 89
all 7708
imp 7709 89
* 17 132
= 802 771
imp 7712 89
all 7713
imp 7714 89
imp 7715 89
imp 768 7716
imp 7717 89
imp 7718 259
imp 762 7719
all 7720
all 7721
imp 7722 89
imp 758 7723
imp 7724 89
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
all 7729
imp 7730 89
all 7731
all 7732
spec 794 5 1649
spec 7733 1 7734
spec 792 387 7735
spec 7710 7711 7736
* 596 769
s 7738
+ 7739 1
= 7740 5338
imp 7741 89
all 7742
imp 7743 89
+ 5343 7738
= 17 7745
imp 7746 89
all 7747
imp 7748 89
imp 7749 89
imp 7744 7750
imp 7751 89
imp 7752 89
imp 5335 7753
imp 7754 89
imp 7755 89
imp 240 7756
imp 7757 89
imp 7758 89
all 7759
imp 7760 89
imp 7761 89
all 7762
imp 7763 89
s 1330
= 174 7765
imp 7766 89
all 7767
imp 7768 89
imp 7769 1911
all 7770
all 7771
* 603 802
s 7773
+ 7774 1
s 1855
* 7776 5
s 7777
= 7775 7778
imp 7779 89
all 7780
imp 7781 89
* 1 7778
+ 7783 7773
= 17 7784
imp 7785 89
all 7786
imp 7787 89
imp 7788 89
imp 7782 7789
imp 7790 89
imp 7791 89
imp 7772 7792
imp 7793 89
imp 7794 89
imp 240 7795
imp 7796 89
imp 7797 89
all 7798
imp 7799 89
imp 7800 89
all 7801
imp 7802 89
= 117 233
imp 7804 89
all 7805
imp 7806 89
imp 7807 89
imp 231 7808
imp 7809 89
= 260 1338
imp 7811 89
all 7812
imp 7813 89
imp 7814 89
imp 1337 7815
imp 7816 89
imp 5679 7817
imp 5332 7818
all 7819
all 7820
= 117 7745
imp 7822 89
all 7823
imp 7824 89
imp 7825 89
imp 7744 7826
imp 7827 89
imp 7828 89
imp 7821 7829
imp 7830 89
imp 7831 89
imp 7810 7832
imp 7833 89
imp 7834 89
all 7835
imp 7836 89
spec 7801 5 1649
spec 7835 1 1649
= 225 5542
imp 7840 89
all 7841
imp 7842 89
+ 5547 51
= 132 7844
imp 7845 89
all 7846
imp 7847 89
imp 7848 89
imp 7843 7849
imp 7850 89
= 303 868
imp 7852 89
all 7853
imp 7854 89
= 303 1543
imp 7856 89
all 7857
imp 7858 89
s 4152
= 7 7860
imp 7861 89
all 7862
imp 7863 89
* 1 7860
+ 7865 5
= 260 7866
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
imp 7864 7871
imp 7872 89
imp 7873 5539
imp 7859 7874
spec 7688 0 1649
spec 7875 51 7876
spec 331 260 1649
mp 7855 7877 7878
mp 7851 7879 1649
mp 240 1649 7880
= 5 603
imp 7882 89
* 264 260
s 7884
= 925 7885
imp 7886 89
all 7887
imp 7888 89
* 1 7885
+ 7890 923
= 596 7891
imp 7892 89
all 7893
imp 7894 89
imp 7895 89
imp 7889 7896
imp 7897 89
+ 264 1
= 7899 1855
imp 7900 89
all 7901
imp 7902 89
+ 5797 1
= 7904 2048
imp 7905 89
all 7906
imp 7907 89
* 5797 596
s 7909
= 7 7910
imp 7911 89
all 7912
imp 7913 89
* 1 7910
+ 7915 5
= 603 7916
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
imp 7914 7921
imp 7922 89
* 5797 132
s 7924
= 7 7925
imp 7926 89
all 7927
imp 7928 89
* 1 7925
+ 7930 5
= 260 7931
imp 7932 89
all 7933
imp 7934 89
imp 7935 89
imp 7929 7936
imp 7937 89
imp 7923 7938
imp 7908 7939
* 1 769
imp 778 7685
imp 7769 7942
all 7943
spec 7944 6 1649
spec 7940 7941 7945
= 7904 6
imp 7947 89
all 7948
imp 7949 89
imp 3489 7950
spec 180 6 1649
spec 7951 603 7952
mp 1329 7953 1649
mp 7903 7946 7954
* 387 596
s 7956
= 7 7957
imp 7958 89
all 7959
imp 7960 89
* 1 7957
+ 7962 5
= 603 7963
imp 7964 89
all 7965
imp 7966 89
imp 7967 89
imp 7961 7968
imp 7969 89
= 1333 7910
imp 7971 89
all 7972
imp 7973 89
+ 7915 1331
= 603 7975
imp 7976 89
all 7977
imp 7978 89
imp 7979 89
imp 7974 7980
imp 7981 89
imp 7970 7982
imp 3137 7983
* 264 603
s 7985
= 1898 7986
imp 7987 89
all 7988
imp 7989 89
* 1 7986
+ 7991 1896
= 769 7992
imp 7993 89
all 7994
imp 7995 89
imp 7996 89
imp 7990 7997
imp 7998 89
imp 778 7999
imp 1894 8000
all 8001
spec 8002 5 1649
spec 7984 1 8003
mp 1329 8004 1649
all 7944
s 1895
= 174 8007
imp 8008 89
all 8009
imp 8010 89
imp 8011 812
all 8012
all 8013
= 744 2048
imp 8015 89
all 8016
imp 8017 89
imp 703 7970
imp 8018 8019
imp 8014 8020
s 2028
= 174 8022
imp 8023 89
all 8024
imp 8025 89
* 173 802
s 8027
= 7 8028
imp 8029 89
all 8030
imp 8031 89
* 1 8028
+ 8033 5
= 1330 8034
imp 8035 89
all 8036
imp 8037 89
imp 8038 89
imp 8032 8039
imp 8040 89
imp 8041 778
imp 8026 8042
all 8043
all 8044
imp 7685 778
imp 7769 8046
imp 8045 8047
all 8048
* 173 1330
s 8050
= 7 8051
imp 8052 89
all 8053
imp 8054 89
* 1 8051
+ 8056 5
= 1895 8057
imp 8058 89
all 8059
imp 8060 89
imp 8061 89
imp 8055 8062
imp 8063 89
imp 8064 811
imp 595 8065
all 8066
all 8067
imp 612 811
imp 819 8069
imp 8068 8070
all 8071
all 8072
* 173 1895
s 8074
= 7 8075
imp 8076 89
all 8077
imp 8078 89
* 1 8075
+ 8080 5
= 2028 8081
imp 8082 89
all 8083
imp 8084 89
imp 8085 89
imp 8079 8086
imp 8087 89
= 1330 605
imp 8089 89
all 8090
imp 8091 89
imp 8092 89
imp 602 8093
imp 8094 89
imp 8088 8095
imp 595 8096
all 8097
all 8098
= 769 722
imp 8100 89
all 8101
imp 8102 89
imp 8103 89
imp 720 8104
imp 8105 89
imp 8106 8041
imp 819 8107
imp 8099 8108
all 8109
all 8110
all 8111
* 173 2028
s 8113
= 7 8114
imp 8115 89
all 8116
imp 8117 89
* 1 8114
+ 8119 5
= 2172 8120
imp 8121 89
all 8122
imp 8123 89
imp 8124 89
imp 8118 8125
imp 8126 89
imp 8127 612
imp 595 8128
all 8129
all 8130
imp 826 8064
imp 819 8132
imp 8131 8133
all 8134
all 8135
all 8136
all 8137
= 7090 804
imp 8139 89
all 8140
imp 8141 89
imp 8142 89
imp 801 8143
imp 8144 89
imp 8145 612
imp 595 8146
all 8147
all 8148
= 2028 605
imp 8150 89
all 8151
imp 8152 89
imp 8153 89
imp 602 8154
imp 8155 89
imp 826 8156
imp 819 8157
imp 8149 8158
all 8159
all 8160
all 8161
all 8162
all 8163
spec 835 260 1649
spec 8164 132 8165
spec 8138 117 8166
spec 8112 17 8167
spec 8073 1543 8168
spec 8049 5 8169
spec 8021 1 8170
mp 8006 8171 1649
mp 5233 8172 1649
mp 259 8173 1649
mp 7685 8005 8174
mp 7898 7955 8175
intro 8176
= 25 769
imp 8178 89
all 8179
imp 8180 89
imp 1486 3489
imp 126 8182
spec 215 5 1649
spec 8183 603 8184
spec 7601 603 7602
mp 5233 8186 1649
mp 8181 8185 8187
mp 7883 8188 1649
mp 1329 8177 8189
mp 937 1649 8190
intro 8191
* 17 1330
s 8193
+ 8194 1
s 6
* 8196 132
s 8197
= 8195 8198
imp 8199 89
all 8200
imp 8201 89
* 1 8198
+ 8203 8193
= 260 8204
imp 8205 89
all 8206
imp 8207 89
imp 8208 89
imp 8202 8209
imp 8210 89
subst 1012 5 603 1649 2724
s 2048
* 8213 132
s 8214
= 1333 8215
imp 8216 89
all 8217
imp 8218 89
* 1 8215
+ 8220 1331
= 260 8221
imp 8222 89
all 8223
imp 8224 89
imp 8225 89
imp 8219 8226
imp 8227 89
* 1855 117
s 8229
= 7 8230
imp 8231 89
all 8232
imp 8233 89
* 1 8230
+ 8235 5
= 132 8236
imp 8237 89
all 8238
imp 8239 89
imp 8240 89
imp 8234 8241
imp 8242 89
= 1703 8230
imp 8244 89
all 8245
imp 8246 89
+ 8235 603
= 132 8248
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
imp 8247 8253
imp 8254 89
* 2048 132
s 8256
= 1856 8257
imp 8258 89
all 8259
imp 8260 89
* 1 8257
+ 8262 769
= 260 8263
imp 8264 89
all 8265
imp 8266 89
imp 8267 89
imp 8261 8268
imp 8269 89
= 7 8257
imp 8271 89
all 8272
imp 8273 89
+ 8262 5
= 260 8275
imp 8276 89
all 8277
imp 8278 89
imp 8279 89
imp 8274 8280
imp 8281 89
imp 8282 3454
imp 8270 8283
* 7765 260
s 8285
= 174 8286
imp 8287 89
all 8288
imp 8289 89
* 1 8286
+ 8291 17
= 596 8292
imp 8293 89
all 8294
imp 8295 89
imp 8296 89
imp 8290 8297
imp 8298 89
= 7 8286
imp 8300 89
all 8301
imp 8302 89
+ 8291 5
= 596 8304
imp 8305 89
all 8306
imp 8307 89
imp 8308 89
imp 8303 8309
imp 8310 89
imp 8311 109
imp 8299 8312
all 8313
= 174 7957
imp 8315 89
all 8316
imp 8317 89
+ 7962 17
= 603 8319
imp 8320 89
all 8321
imp 8322 89
imp 8323 89
imp 8318 8324
imp 8325 89
imp 7970 109
imp 8326 8327
all 8328
all 8329
= 769 546
imp 8331 89
all 8332
imp 8333 89
imp 8334 89
imp 544 8335
imp 8336 89
= 769 696
imp 8338 89
all 8339
imp 8340 89
imp 8341 89
imp 695 8342
imp 8343 89
imp 8344 109
imp 8337 8345
all 8346
all 8347
all 8348
spec 709 117 1649
spec 8349 17 8350
spec 8330 603 8351
spec 8314 596 8352
spec 8284 1 8353
* 1855 260
s 8355
= 1703 8356
imp 8357 89
all 8358
imp 8359 89
* 1 8356
+ 8361 603
= 596 8362
imp 8363 89
all 8364
imp 8365 89
imp 8366 89
imp 8360 8367
imp 8368 89
= 1856 1855
imp 8370 89
all 8371
imp 8372 89
+ 2048 1
= 8374 2048
imp 8375 89
all 8376
imp 8377 89
* 2048 596
s 8379
= 7 8380
imp 8381 89
all 8382
imp 8383 89
* 1 8380
+ 8385 5
= 603 8386
imp 8387 89
all 8388
imp 8389 89
imp 8390 89
imp 8384 8391
imp 8392 89
imp 8393 8282
imp 8378 8394
spec 7944 603 1649
spec 8395 596 8396
spec 97 1543 1649
mp 8373 8397 8398
mp 8369 8399 1649
mp 8255 8354 8400
= 174 509
imp 8402 89
all 8403
imp 8404 89
* 1 509
+ 8406 17
= 260 8407
imp 8408 89
all 8409
imp 8410 89
imp 8411 89
imp 8405 8412
imp 8413 89
subst 8414 5 603 1649 1649
mp 8243 8401 8415
subst 8228 596 1 8416 1649
subst 8211 603 5 8212 8417
mp 937 1649 8418
intro 8419
mp 7883 8192 8420
intro 8421
dne 8422
intro 8423
intro 8424
gen 8425
gen 8426
mp 5236 1649 8427
mp 7660 8428 1649
intro 8429
mp 7663 7881 8430
intro 8431
mp 7666 7839 8432
intro 8433
mp 7837 7838 8434
intro 8435
intro 8436
mp 7689 1649 1649
intro 8438
intro 8439
mp 7691 1649 8440
intro 8441
dne 8442
mp 7689 8437 8443
intro 8444
mp 7660 1649 1649
intro 8446
intro 8447
mp 7691 1649 8448
intro 8449
dne 8450
mp 7660 8445 8451
intro 8452
mp 7692 8453 1649
mp 7803 1649 8454
intro 8455
gen 8456
mp 7694 1649 8457
intro 8458
dne 8459
mp 7764 1649 8460
intro 8461
gen 8462
mp 7697 7737 8463
intro 8464
dne 8465
intro 8466
mp 758 1649 1649
intro 8468
intro 8469
mp 857 1649 8470
intro 8471
dne 8472
mp 758 8467 8473
intro 8474
mp 855 1649 1649
intro 8476
intro 8477
mp 857 1649 8478
intro 8479
dne 8480
mp 855 8475 8481
intro 8482
mp 858 1649 1649
intro 8484
intro 8485
mp 860 1649 8486
intro 8487
dne 8488
mp 858 8483 8489
intro 8490
mp 860 1649 5624
intro 8492
dne 8493
mp 240 8491 8494
intro 8495
mp 861 8496 1649
mp 7672 1649 8497
intro 8498
gen 8499
mp 863 1649 8500
intro 8501
dne 8502
mp 7645 1649 8503
intro 8504
gen 8505
mp 866 1649 8506
intro 8507
dne 8508
intro 8509
gen 8510
gen 8511
gen 8512
mp 910 7618 8513
intro 8514
* 387 603
s 8516
= 7 8517
imp 8518 89
all 8519
imp 8520 89
* 1 8517
+ 8522 5
= 769 8523
imp 8524 89
all 8525
imp 8526 89
imp 8527 89
imp 8521 8528
imp 8529 89
imp 8530 89
all 8531
imp 811 89
all 8533
imp 8534 89
= 1330 252
imp 8536 89
all 8537
imp 8538 89
imp 8539 89
imp 250 8540
imp 8541 89
imp 8542 89
all 8543
imp 8544 89
all 8545
spec 424 596 1649
spec 8546 260 8547
spec 8535 5 8548
= 174 8517
imp 8550 89
all 8551
imp 8552 89
+ 8522 17
= 769 8554
imp 8555 89
all 8556
imp 8557 89
imp 8558 89
imp 8553 8559
imp 8560 89
* 297 769
s 8562
= 7 8563
imp 8564 89
all 8565
imp 8566 89
* 1 8563
+ 8568 5
= 802 8569
imp 8570 89
all 8571
imp 8572 89
imp 8573 89
imp 8567 8574
imp 8575 89
* 297 596
s 8577
= 174 8578
imp 8579 89
all 8580
imp 8581 89
* 1 8578
+ 8583 17
= 603 8584
imp 8585 89
all 8586
imp 8587 89
imp 8588 89
imp 8582 8589
imp 8590 89
= 7 8578
imp 8592 89
all 8593
imp 8594 89
+ 8583 5
= 603 8596
imp 8597 89
all 8598
imp 8599 89
imp 8600 89
imp 8595 8601
imp 8602 89
imp 8603 109
imp 8591 8604
* 642 603
s 8606
= 174 8607
imp 8608 89
all 8609
imp 8610 89
* 1 8607
+ 8612 17
= 769 8613
imp 8614 89
all 8615
imp 8616 89
imp 8617 89
imp 8611 8618
imp 8619 89
= 7 8607
imp 8621 89
all 8622
imp 8623 89
+ 8612 5
= 769 8625
imp 8626 89
all 8627
imp 8628 89
imp 8629 89
imp 8624 8630
imp 8631 89
imp 8632 109
imp 8620 8633
all 8634
* 387 769
s 8636
= 174 8637
imp 8638 89
all 8639
imp 8640 89
* 1 8637
+ 8642 17
= 802 8643
imp 8644 89
all 8645
imp 8646 89
imp 8647 89
imp 8641 8648
imp 8649 89
= 7 8637
imp 8651 89
all 8652
imp 8653 89
+ 8642 5
= 802 8655
imp 8656 89
all 8657
imp 8658 89
imp 8659 89
imp 8654 8660
imp 8661 89
imp 8662 109
imp 8650 8663
all 8664
all 8665
= 1330 546
imp 8667 89
all 8668
imp 8669 89
imp 8670 89
imp 544 8671
imp 8672 89
= 1330 696
imp 8674 89
all 8675
imp 8676 89
imp 8677 89
imp 695 8678
imp 8679 89
imp 8680 109
imp 8673 8681
all 8682
all 8683
all 8684
spec 709 260 1649
spec 8685 132 8686
spec 8666 17 8687
spec 8635 1 8688
spec 8605 5 8689
= 744 132
imp 8691 89
all 8692
imp 8693 89
= 298 260
imp 8695 89
all 8696
imp 8697 89
imp 8576 8603
imp 8698 8699
imp 762 8042
all 8701
spec 8702 17 1649
spec 8700 1 8703
mp 8694 8704 1649
mp 8530 8705 1649
mp 5796 8690 8706
mp 5971 8707 1649
subst 8576 1 5 8708 1649
mp 8561 1649 8709
intro 8710
gen 8711
mp 8532 8549 8712
intro 8713
dne 8714
intro 8715
intro 8716
intro 8717
gen 8718
gen 8719
gen 8720
gen 8721
gen 8722
gen 8723
gen 8724
mp 836 8515 8725
intro 8726
imp 452 372
imp 336 8728
all 8729
+ 260 17
+ 8731 1
= 8732 5
imp 8733 89
all 8734
imp 8735 89
imp 8736 89
imp 8730 8737
imp 8738 89
imp 8739 89
imp 336 8740
imp 8741 89
imp 8742 89
all 8743
+ 596 117
+ 8745 1
= 8746 5
imp 8747 89
all 8748
imp 8749 89
imp 8750 89
imp 375 8751
imp 8752 89
imp 8753 89
imp 336 8754
imp 8755 89
imp 8756 89
all 8757
imp 8758 89
spec 385 118 1649
spec 8759 5 8760
imp 811 259
imp 922 8762
all 8763
all 8764
imp 8765 89
imp 1241 8766
imp 8767 89
imp 8768 89
all 8769
imp 8770 89
imp 8771 89
all 8772
imp 8773 89
imp 778 729
imp 762 8775
all 8776
all 8777
imp 8778 89
all 8779
= 8 260
imp 8781 89
all 8782
imp 8783 89
imp 8784 372
imp 336 8785
all 8786
imp 811 729
imp 922 8788
all 8789
all 8790
imp 8791 89
all 8792
imp 8793 89
imp 1782 8794
imp 8787 8795
imp 336 8796
= 2016 5
imp 8798 89
all 8799
imp 8800 89
imp 8041 729
imp 595 8802
all 8803
all 8804
imp 8805 89
all 8806
imp 8807 89
imp 8801 8808
imp 375 8809
imp 336 8810
all 8811
= 1895 605
imp 8813 89
all 8814
imp 8815 89
imp 8816 89
imp 602 8817
imp 8818 89
imp 8819 729
imp 595 8820
all 8821
all 8822
imp 8823 89
all 8824
imp 8825 89
imp 5842 8826
imp 375 8827
imp 336 8828
all 8829
all 8830
spec 742 132 1649
spec 8831 117 8832
spec 8812 17 8833
spec 8797 1 8834
mp 336 8835 1649
mp 8730 8836 1649
= 1319 8731
imp 8838 89
all 8839
imp 8840 89
= 1778 8745
imp 8842 89
all 8843
imp 8844 89
imp 8750 1782
imp 8845 8846
= 2016 17
imp 8848 89
all 8849
imp 8850 89
imp 113 8801
imp 8851 8852
all 8853
+ 132 5
spec 130 132 1649
spec 8854 8855 8856
spec 8847 1 8857
= 8855 8855
spec 8839 5 1649
refl 8855
law 8861
mp 8859 8860 8862
intro 8863
mp 8841 8858 8864
mp 8736 8865 1649
mp 1742 8837 8866
imp 8041 259
imp 1329 8868
all 8869
all 8870
imp 8871 89
imp 1988 8872
imp 8873 89
imp 8874 89
all 8875
imp 8876 89
imp 8877 89
all 8878
imp 8879 89
* 642 117
s 8881
= 298 8882
imp 8883 89
all 8884
imp 8885 89
* 1 8882
+ 8887 132
= 5 8888
imp 8889 89
all 8890
imp 8891 89
imp 8892 89
imp 8886 8893
imp 8894 89
= 132 7678
imp 8896 89
all 8897
imp 8898 89
imp 8899 89
imp 7676 8900
imp 8901 89
= 117 7678
imp 8903 89
all 8904
imp 8905 89
imp 8906 89
imp 7676 8907
imp 8908 89
imp 8902 8909
imp 922 8910
all 8911
all 8912
imp 8913 89
imp 8895 8914
imp 8915 89
imp 8916 89
all 8917
imp 8784 500
imp 336 8919
all 8920
imp 3326 581
imp 336 8922
all 8923
* 868 132
s 8925
= 174 8926
imp 8927 89
all 8928
imp 8929 89
* 1 8926
+ 8931 17
= 5 8932
imp 8933 89
all 8934
imp 8935 89
imp 8936 89
imp 8930 8937
imp 8938 89
= 260 605
imp 8940 89
all 8941
imp 8942 89
imp 8943 89
imp 602 8944
imp 8945 89
imp 8946 619
imp 1329 8947
all 8948
all 8949
imp 8950 89
imp 8939 8951
imp 8952 89
imp 8953 89
all 8954
imp 8955 89
imp 368 8956
imp 8924 8957
imp 577 8958
imp 368 456
imp 336 8960
all 8961
= 5 5964
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
imp 5963 8967
imp 8968 89
= 596 771
imp 8970 89
all 8971
imp 8972 89
imp 8973 89
imp 768 8974
imp 8975 89
= 117 771
imp 8977 89
all 8978
imp 8979 89
imp 8980 89
imp 768 8981
imp 8982 89
imp 8976 8983
imp 595 8984
all 8985
all 8986
imp 8987 89
imp 8969 8988
imp 8989 89
imp 8990 89
all 8991
imp 8992 89
imp 452 8993
imp 8962 8994
imp 448 8995
all 8996
spec 635 1 1649
spec 634 5 8998
spec 8997 117 8999
spec 8959 17 9000
mp 307 9001 1649
mp 8921 9002 1649
= 8746 17
imp 9004 89
all 9005
imp 9006 89
= 118 8745
imp 9008 89
all 9009
imp 9010 89
+ 603 132
= 133 9012
imp 9013 89
all 9014
imp 9015 89
+ 9012 1
= 9017 5
imp 9018 89
all 9019
imp 9020 89
imp 9021 714
imp 9016 9022
spec 3940 8731 3941
spec 9023 5 9024
+ 17 260
= 9026 8731
spec 9009 260 1649
spec 4406 260 4407
mp 9027 9028 9029
intro 9030
mp 9011 9025 9031
mp 9007 9032 1649
mp 122 9003 9033
= 3409 1545
imp 9035 89
all 9036
imp 9037 89
+ 1550 596
= 17 9039
imp 9040 89
all 9041
imp 9042 89
imp 9043 89
imp 9038 9044
imp 9045 89
imp 8064 259
imp 1539 9047
all 9048
all 9049
imp 9050 89
imp 9046 9051
imp 9052 89
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
all 9057
imp 9058 89
spec 9057 1 1649
imp 811 8909
imp 922 9061
all 9062
all 9063
imp 9064 89
imp 8895 9065
imp 9066 89
spec 8875 17 1649
mp 8895 1649 1649
= 260 7963
imp 9070 89
all 9071
imp 9072 89
imp 9073 89
imp 7961 9074
imp 9075 89
= 132 7963
imp 9077 89
all 9078
imp 9079 89
imp 9080 89
imp 7961 9081
imp 9082 89
imp 9076 9083
imp 3110 9084
= 260 771
imp 9086 89
all 9087
imp 9088 89
imp 9089 89
imp 768 9090
imp 9091 89
imp 8976 9092
imp 1539 9093
all 9094
spec 9095 5 1649
spec 9085 1 9096
mp 922 9097 1649
* 387 802
s 9099
= 7 9100
imp 9101 89
all 9102
imp 9103 89
* 1 9100
+ 9105 5
= 1330 9106
imp 9107 89
all 9108
imp 9109 89
imp 9110 89
imp 9104 9111
imp 9112 89
imp 9113 9076
imp 3110 9114
imp 8064 8976
imp 1539 9116
all 9117
spec 9118 5 1649
spec 9115 1 9119
mp 922 9120 1649
mp 811 9121 1649
mp 8902 9098 9122
intro 9123
intro 9124
gen 9125
gen 9126
mp 9064 9069 9127
intro 9128
mp 9067 9068 9129
intro 9130
mp 8877 9060 9131
intro 9132
intro 9133
mp 8913 1649 1649
intro 9135
intro 9136
mp 8915 1649 9137
intro 9138
dne 9139
mp 8913 9134 9140
intro 9141
intro 9069
intro 9143
mp 8915 1649 9144
intro 9145
dne 9146
mp 8895 9142 9147
intro 9148
mp 8916 9149 1649
mp 9059 1649 9150
intro 9151
gen 9152
mp 8918 9034 9153
intro 9154
dne 9155
mp 8880 1649 9156
intro 9157
gen 9158
mp 8780 8867 9159
intro 9160
dne 9161
intro 9162
mp 8736 1649 1649
intro 9164
intro 9165
mp 8738 1649 9166
intro 9167
dne 9168
mp 8736 9163 9169
intro 9170
mp 8730 1649 1649
intro 9172
intro 9173
mp 8738 1649 9174
intro 9175
dne 9176
mp 8730 9171 9177
intro 9178
mp 8739 1649 1649
intro 9180
intro 9181
mp 8741 1649 9182
intro 9183
dne 9184
mp 8739 9179 9185
intro 9186
mp 336 1649 1649
intro 9188
intro 9189
mp 8741 1649 9190
intro 9191
dne 9192
mp 336 9187 9193
intro 9194
mp 8742 9195 1649
mp 8774 1649 9196
intro 9197
gen 9198
mp 8744 8761 9199
intro 9200
dne 9201
gen 9202
gen 9203
gen 9204
gen 9205
mp 795 8727 9206
intro 9207
= 174 132
imp 9209 89
all 9210
imp 9211 89
imp 778 8909
imp 9212 9213
all 9214
all 9215
imp 9216 89
all 9217
imp 9218 89
imp 368 9219
all 9220
spec 9220 5 1649
mp 4171 9222 4198
intro 9223
= 174 297
imp 9225 89
all 9226
imp 9227 89
imp 9228 9213
all 9229
all 9230
imp 9231 89
all 9232
imp 9233 89
imp 507 9234
imp 9220 9235
all 9236
imp 244 730
all 9238
all 9239
imp 9240 89
all 9241
imp 9242 89
imp 4279 9243
ind 9220
= 0 252
imp 9246 89
all 9247
imp 9248 89
imp 9249 89
imp 250 9250
imp 9251 89
imp 7685 9252
imp 244 9253
all 9254
all 9255
spec 9241 0 1649
= 174 17
imp 9258 89
all 9259
imp 9260 89
spec 186 5 1649
= 744 0
imp 9263 89
all 9264
imp 9265 89
imp 102 3489
imp 9266 9267
spec 5851 0 5852
spec 9268 5 9269
mp 244 9270 1649
spec 102 5 1649
mp 4279 9271 9272
mp 9261 9262 9273
intro 9274
dne 9275
intro 9276
intro 9277
gen 9278
gen 9279
mp 9256 9257 9280
intro 9281
intro 9282
mp 9244 9245 9283
mp 368 1649 1649
= 174 642
imp 9286 89
all 9287
imp 9288 89
imp 811 619
imp 9289 9290
all 9291
all 9292
imp 9293 89
all 9294
imp 9295 89
imp 7970 89
all 9297
imp 778 89
all 9299
imp 9300 89
= 802 252
imp 9302 89
all 9303
imp 9304 89
imp 9305 89
imp 250 9306
imp 9307 89
imp 9308 89
all 9309
imp 9310 89
all 9311
spec 424 260 1649
spec 9312 132 9313
spec 9301 5 9314
imp 8041 8983
imp 872 9316
all 9317
all 9318
imp 9319 89
all 9320
imp 9321 89
* 297 260
s 9323
= 174 9324
imp 9325 89
all 9326
imp 9327 89
* 1 9324
+ 9329 17
= 5 9330
imp 9331 89
all 9332
imp 9333 89
imp 9334 89
imp 9328 9335
imp 9336 89
imp 9092 8983
imp 762 9338
all 9339
all 9340
imp 9341 89
imp 9337 9342
imp 9343 89
imp 9344 89
all 9345
imp 8784 1731
imp 336 9347
all 9348
* 642 596
s 9350
= 174 9351
imp 9352 89
all 9353
imp 9354 89
* 1 9351
+ 9356 17
= 5 9357
imp 9358 89
all 9359
imp 9360 89
imp 9361 89
imp 9355 9362
imp 9363 89
= 596 804
imp 9365 89
all 9366
imp 9367 89
imp 9368 89
imp 801 9369
imp 9370 89
= 117 804
imp 9372 89
all 9373
imp 9374 89
imp 9375 89
imp 801 9376
imp 9377 89
imp 9371 9378
imp 922 9379
all 9380
all 9381
imp 9382 89
imp 9364 9383
imp 9384 89
imp 9385 89
all 9386
imp 9387 89
imp 8784 9388
imp 9349 9389
imp 2519 9390
= 303 596
imp 9392 89
all 9393
imp 9394 89
imp 368 1756
imp 336 9396
all 9397
= 5 8554
imp 9399 89
all 9400
imp 9401 89
imp 9402 89
imp 8553 9403
imp 9404 89
= 603 8034
imp 9406 89
all 9407
imp 9408 89
imp 9409 89
imp 8032 9410
imp 9411 89
= 117 8034
imp 9413 89
all 9414
imp 9415 89
imp 9416 89
imp 8032 9417
imp 9418 89
imp 9412 9419
imp 595 9420
all 9421
all 9422
imp 9423 89
imp 9405 9424
imp 9425 89
imp 9426 89
all 9427
imp 9428 89
imp 3326 9429
imp 9398 9430
imp 9395 9431
all 9432
= 769 605
imp 9434 89
all 9435
imp 9436 89
imp 9437 89
imp 602 9438
imp 9439 89
imp 9440 619
imp 595 9441
all 9442
all 9443
imp 9444 89
imp 591 9445
imp 9446 89
imp 9447 89
all 9448
imp 9449 89
imp 368 9450
imp 584 9451
imp 577 9452
all 9453
all 9454
spec 635 5 1649
spec 9455 117 9456
spec 9433 17 9457
spec 9391 1 9458
mp 448 9459 1649
= 8 603
imp 9461 89
all 9462
imp 9463 89
imp 9464 1731
imp 336 9465
spec 9466 1 1649
mp 336 9467 1649
= 133 596
imp 9469 89
all 9470
imp 9471 89
= 25 260
imp 9473 89
all 9474
imp 9475 89
imp 1742 113
imp 9476 9477
spec 130 1 1649
spec 129 117 9479
spec 9478 260 9480
mp 452 9481 1649
mp 9472 9482 1649
mp 3326 9468 9483
intro 9484
intro 9485
gen 9486
mp 459 9460 9487
= 2016 132
imp 9489 89
all 9490
imp 9491 89
imp 5842 113
imp 8181 9493
spec 129 596 9479
spec 9494 117 9495
* 297 603
s 9497
= 7 9498
imp 9499 89
all 9500
imp 9501 89
* 1 9498
+ 9503 5
= 769 9504
imp 9505 89
all 9506
imp 9507 89
imp 9508 89
imp 9502 9509
imp 9510 89
= 8 769
imp 9512 89
all 9513
imp 9514 89
imp 9511 9515
= 8 802
imp 9517 89
all 9518
imp 9519 89
imp 811 9520
all 9521
= 8 1330
imp 9523 89
all 9524
imp 9525 89
imp 8542 9526
all 9527
all 9528
spec 640 596 1649
spec 9529 260 9530
spec 9522 17 9531
spec 9516 1 9532
mp 7970 9533 1649
mp 9464 9496 9534
mp 9492 9535 1649
mp 452 9488 9536
imp 8064 9378
imp 2892 9538
all 9539
all 9540
imp 9541 89
all 9542
imp 9543 89
spec 9542 1 1649
= 5 260
imp 9546 89
= 744 603
imp 9548 89
all 9549
imp 9550 89
= 596 8655
imp 9552 89
all 9553
imp 9554 89
imp 9555 89
imp 8654 9556
imp 9557 89
= 132 8655
imp 9559 89
all 9560
imp 9561 89
imp 9562 89
imp 8654 9563
imp 9564 89
imp 9558 9565
imp 9551 9566
= 260 8034
imp 9568 89
all 9569
imp 9570 89
imp 9571 89
imp 8032 9572
imp 9573 89
imp 9412 9574
imp 1329 9575
all 9576
spec 9577 5 1649
spec 9567 1 9578
mp 762 9579 1649
* 387 1330
s 9581
= 7 9582
imp 9583 89
all 9584
imp 9585 89
* 1 9582
+ 9587 5
= 1895 9588
imp 9589 89
all 9590
imp 9591 89
imp 9592 89
imp 9586 9593
imp 9594 89
imp 9595 9558
imp 9551 9596
imp 8088 9412
imp 1329 9598
all 9599
spec 9600 5 1649
spec 9597 1 9601
mp 762 9602 1649
mp 8041 9603 1649
mp 9092 9580 9604
intro 9605
= 25 596
imp 9607 89
all 9608
imp 9609 89
spec 8183 260 8184
spec 7601 260 7602
mp 872 9612 1649
mp 9610 9611 9613
mp 9547 9614 1649
mp 762 9606 9615
mp 8983 1649 9616
intro 9617
* 6 769
s 9619
= 174 9620
imp 9621 89
all 9622
imp 9623 89
* 1 9620
+ 9625 17
= 132 9626
imp 9627 89
all 9628
imp 9629 89
imp 9630 89
imp 9624 9631
imp 9632 89
subst 1012 5 260 1649 2724
* 868 802
s 9635
= 7 9636
imp 9637 89
all 9638
imp 9639 89
* 1 9636
+ 9641 5
= 1330 9642
imp 9643 89
all 9644
imp 9645 89
imp 9646 89
imp 9640 9647
imp 9648 89
* 1543 769
s 9650
= 7 9651
imp 9652 89
all 9653
imp 9654 89
* 1 9651
+ 9656 5
= 132 9657
imp 9658 89
all 9659
imp 9660 89
imp 9661 89
imp 9655 9662
imp 9663 89
= 298 9636
imp 9665 89
all 9666
imp 9667 89
+ 9641 132
= 1330 9669
imp 9670 89
all 9671
imp 9672 89
imp 9673 89
imp 9668 9674
imp 9675 89
* 1543 1330
s 9677
= 1976 9678
imp 9679 89
all 9680
imp 9681 89
* 1 9678
+ 9683 260
= 1895 9684
imp 9685 89
all 9686
imp 9687 89
imp 9688 89
imp 9682 9689
imp 9690 89
= 7 9678
imp 9692 89
all 9693
imp 9694 89
+ 9683 5
= 1895 9696
imp 9697 89
all 9698
imp 9699 89
imp 9700 89
imp 9695 9701
imp 9702 89
imp 9703 4575
imp 9691 9704
* 1855 1895
s 9706
= 174 9707
imp 9708 89
all 9709
imp 9710 89
* 1 9707
+ 9712 17
= 2028 9713
imp 9714 89
all 9715
imp 9716 89
imp 9717 89
imp 9711 9718
imp 9719 89
= 7 9707
imp 9721 89
all 9722
imp 9723 89
+ 9712 5
= 2028 9725
imp 9726 89
all 9727
imp 9728 89
imp 9729 89
imp 9724 9730
imp 9731 89
imp 9732 109
imp 9720 9733
all 9734
* 387 2028
s 9736
= 174 9737
imp 9738 89
all 9739
imp 9740 89
* 1 9737
+ 9742 17
= 2172 9743
imp 9744 89
all 9745
imp 9746 89
imp 9747 89
imp 9741 9748
imp 9749 89
= 7 9737
imp 9751 89
all 9752
imp 9753 89
+ 9742 5
= 2172 9755
imp 9756 89
all 9757
imp 9758 89
imp 9759 89
imp 9754 9760
imp 9761 89
imp 9762 109
imp 9750 9763
all 9764
all 9765
= 7090 546
imp 9767 89
all 9768
imp 9769 89
imp 9770 89
imp 544 9771
imp 9772 89
= 7090 696
imp 9774 89
all 9775
imp 9776 89
imp 9777 89
imp 695 9778
imp 9779 89
imp 9780 109
imp 9773 9781
all 9782
all 9783
all 9784
spec 709 802 1649
spec 9785 769 9786
spec 9766 260 9787
spec 9735 117 9788
spec 9705 1 9789
mp 9676 9790 1649
mp 9649 9791 1649
subst 9664 117 1 9792 1649
intro 9793
* 6 1330
s 9795
= 174 9796
imp 9797 89
all 9798
imp 9799 89
* 1 9796
+ 9801 17
= 1895 9802
imp 9803 89
all 9804
imp 9805 89
imp 9806 89
imp 9800 9807
imp 9808 89
refl 260
law 9810
subst 1757 260 5 9634 9811
subst 9809 5 260 9812 1649
mp 9649 9794 9813
subst 9633 260 5 9634 9814
mp 8983 1649 9815
intro 9816
mp 9547 9618 9817
intro 9818
dne 9819
intro 9820
intro 9821
gen 9822
gen 9823
mp 9319 9545 9824
intro 9825
intro 9826
mp 9341 1649 1649
intro 9828
intro 9829
mp 9343 1649 9830
intro 9831
dne 9832
mp 9341 9827 9833
intro 9834
mp 9337 1649 1649
intro 9836
intro 9837
mp 9343 1649 9838
intro 9839
dne 9840
mp 9337 9835 9841
intro 9842
mp 9344 9843 1649
mp 9544 1649 9844
intro 9845
gen 9846
mp 9346 9537 9847
intro 9848
dne 9849
mp 9322 1649 9850
intro 9851
gen 9852
mp 9298 9315 9853
intro 9854
dne 9855
mp 9296 1649 9856
intro 9857
gen 9858
mp 9218 9285 9859
intro 9860
dne 9861
intro 9862
= 25 173
imp 9864 89
all 9865
imp 9866 89
imp 191 113
imp 9867 9868
spec 129 198 9479
spec 9869 17 9870
spec 107 1 1649
mp 107 9871 9872
mp 507 9873 1649
mp 368 9863 9874
intro 9875
intro 9876
gen 9877
mp 9237 9284 9878
mp 9221 9224 9879
intro 9880
intro 9881
intro 9882
gen 9883
gen 9884
gen 9885
gen 9886
mp 743 9208 9887
intro 9888
+ 554 5
= 9890 260
imp 9891 89
all 9892
imp 9893 89
imp 9894 89
imp 695 9895
imp 9896 89
+ 554 17
= 9898 260
imp 9899 89
all 9900
imp 9901 89
imp 9902 89
imp 544 9903
imp 9904 89
= 744 9324
imp 9906 89
all 9907
imp 9908 89
* 9324 1
+ 9910 117
= 9911 596
imp 9912 89
all 9913
imp 9914 89
imp 9915 89
imp 9909 9916
imp 9917 89
= 7 9324
imp 9919 89
all 9920
imp 9921 89
+ 9910 5
= 9923 596
imp 9924 89
all 9925
imp 9926 89
imp 9927 89
imp 9922 9928
imp 9929 89
imp 9930 1485
imp 9918 9931
* 9351 1
+ 9933 17
= 9934 603
imp 9935 89
all 9936
imp 9937 89
imp 9938 89
imp 9355 9939
imp 9940 89
= 7 9351
imp 9942 89
all 9943
imp 9944 89
+ 9933 5
= 9946 603
imp 9947 89
all 9948
imp 9949 89
imp 9950 89
imp 9945 9951
imp 9952 89
imp 9953 109
imp 9941 9954
all 9955
= 666 769
imp 9957 89
all 9958
imp 9959 89
imp 9960 89
imp 665 9961
imp 9962 89
= 393 769
imp 9964 89
all 9965
imp 9966 89
imp 9967 89
imp 391 9968
imp 9969 89
imp 9970 109
imp 9963 9971
all 9972
all 9973
spec 685 132 1649
spec 9974 245 9975
spec 9956 5 9976
spec 9932 1 9977
+ 9329 5
= 596 9979
imp 9980 89
all 9981
imp 9982 89
imp 9983 89
imp 9922 9984
imp 9985 89
imp 9986 9930
* 598 1
+ 9988 5
= 9989 603
imp 9990 89
all 9991
imp 9992 89
imp 9993 89
imp 602 9994
imp 9995 89
imp 612 9996
all 9997
= 769 252
imp 9999 89
all 10000
imp 10001 89
imp 10002 89
imp 250 10003
imp 10004 89
= 407 769
imp 10006 89
all 10007
imp 10008 89
imp 10009 89
imp 250 10010
imp 10011 89
imp 10005 10012
all 10013
all 10014
spec 690 132 1649
spec 10015 117 10016
spec 9998 17 10017
spec 9987 5 10018
mp 553 10019 1649
mp 9905 9978 10020
spec 9987 1 10018
mp 703 10022 1649
mp 9897 10021 10023
intro 10024
intro 10025
gen 10026
gen 10027
gen 10028
gen 10029
gen 10030
mp 710 9889 10031
intro 10032
mp 250 1649 1649
intro 10034
intro 10035
mp 258 1649 10036
intro 10037
dne 10038
mp 250 1649 10039
mp 256 1649 1649
intro 10041
intro 10042
mp 258 1649 10043
intro 10044
dne 10045
spec 9900 1 1649
* 512 5
+ 10048 17
= 10049 1
subst 1732 132 252 1649 3457
= 10049 42
= 554 545
spec 66 246 1649
spec 10053 1 10054
refl 407
law 10056
subst 10052 406 251 10055 10057
subst 10050 252 132 10051 10058
mp 408 10047 10059
intro 10060
mp 9902 1649 10061
intro 10062
gen 10063
mp 255 10046 10064
intro 10065
dne 10066
mp 411 10040 10067
intro 10068
intro 10069
gen 10070
gen 10071
gen 10072
gen 10073
mp 691 10033 10074
intro 10075
imp 652 89
all 10077
+ 647 17
= 648 10079
= 3443 4405
imp 10081 3074
spec 3449 17 3450
spec 10082 647 10083
+ 5656 132
= 10085 1
= 596 1
* 642 1
+ 10088 117
+ 5656 117
= 10089 10090
imp 368 1485
imp 126 10092
spec 219 5 1649
spec 10093 1 10094
= 744 642
imp 10096 89
all 10097
imp 10098 89
= 298 868
imp 10100 89
all 10101
imp 10102 89
+ 942 117
= 10104 596
+ 10088 132
= 10106 596
imp 10107 209
imp 10105 10108
imp 10103 10109
= 1976 1543
imp 10111 89
all 10112
imp 10113 89
+ 1350 132
= 10115 603
* 868 1
+ 10117 260
= 10118 603
imp 10119 209
imp 10116 10120
imp 10114 10121
all 10122
= 3409 1855
imp 10124 89
all 10125
imp 10126 89
+ 1544 260
= 10128 769
* 1543 1
+ 10130 17
= 10131 769
imp 10132 209
imp 10129 10133
imp 10127 10134
all 10135
all 10136
= 298 2048
imp 10138 89
all 10139
imp 10140 89
+ 1915 117
= 10142 802
* 1855 1
+ 10144 17
= 10145 802
imp 10146 209
imp 10143 10147
imp 10141 10148
all 10149
all 10150
all 10151
all 3377
spec 660 260 1649
spec 10153 132 10154
spec 10152 17 10155
spec 10137 117 10156
spec 10123 1 10157
spec 10110 5 10158
mp 10099 10159 1649
mp 652 10160 1649
mp 649 10161 1649
mp 113 10095 10162
= 1976 868
imp 10164 89
all 10165
imp 10166 89
= 10085 596
= 10089 596
imp 10169 368
imp 10168 10170
imp 10167 10171
= 3409 1543
imp 10173 89
all 10174
imp 10175 89
+ 1350 260
= 10177 603
+ 10117 132
= 10179 603
imp 10180 209
imp 10178 10181
imp 10176 10182
all 10183
= 1703 1855
imp 10185 89
all 10186
imp 10187 89
+ 1544 596
= 10189 769
imp 10190 10133
imp 10188 10191
all 10192
all 10193
spec 10152 117 10155
spec 10194 17 10195
spec 10184 5 10196
spec 10172 1 10197
mp 646 10198 1649
mp 649 10199 1649
mp 652 10200 1649
mp 209 10163 10201
subst 1012 5 1 10202 2724
subst 2324 1 5 10203 2326
refl 10079
law 10205
subst 10091 5 1 10204 10206
= 1 10104
refl 651
law 10209
subst 10208 651 260 1649 10210
subst 10087 651 10079 10207 10211
subst 10086 260 10079 10212 1649
mp 10080 10084 10213
mp 3051 1649 10214
intro 10215
gen 10216
mp 10078 1649 10217
intro 10218
dne 10219
mp 37 1649 10220
intro 10221
gen 10222
mp 669 1649 10223
intro 10224
dne 10225
intro 10226
mp 677 1649 1649
intro 10228
intro 10229
mp 679 1649 10230
intro 10231
dne 10232
mp 677 10227 10233
intro 10234
mp 391 1649 1649
intro 10236
intro 10237
mp 679 1649 10238
intro 10239
dne 10240
mp 391 10235 10241
intro 10242
mp 680 10243 1649
intro 10244
mp 670 1649 1649
intro 10246
intro 10247
mp 672 1649 10248
intro 10249
dne 10250
mp 670 10245 10251
intro 10252
intro 6335
intro 10254
mp 672 1649 10255
intro 10256
dne 10257
mp 665 10253 10258
intro 10259
mp 673 10260 1649
intro 10261
intro 10262
gen 10263
gen 10264
gen 10265
gen 10266
mp 686 10076 10267
intro 10268
s 10085
+ 10270 1
= 10271 10085
imp 10272 89
all 10273
imp 10274 89
spec 186 648 1649
+ 10104 1
= 10277 10085
imp 10278 89
all 10279
imp 10280 89
= 10271 10104
imp 10282 89
all 10283
imp 10284 89
+ 6009 260
s 10286
+ 10287 1
* 868 17
+ 10289 132
= 10288 10290
imp 10291 89
all 10292
imp 10293 89
+ 10290 1
= 10295 5
imp 10296 89
all 10297
imp 10298 89
= 10288 5
imp 10300 89
all 10301
imp 10302 89
imp 10299 10303
imp 10294 10304
* 1543 132
+ 10306 596
s 10307
+ 10308 1
= 10309 17
imp 10310 89
all 10311
imp 10312 89
= 10309 5
imp 10314 89
all 10315
imp 10316 89
imp 113 10317
imp 10313 10318
all 10319
s 648
spec 130 10321 1649
spec 10320 651 10322
spec 10305 648 10323
+ 5656 642
+ 10325 1
= 10326 10104
imp 10327 89
all 10328
imp 10329 89
= 10271 10325
imp 10331 89
all 10332
imp 10333 89
+ 6009 868
= 10288 10335
imp 10336 89
all 10337
imp 10338 89
+ 10335 1
= 10340 5
imp 10341 89
all 10342
imp 10343 89
imp 10344 10303
imp 10339 10345
+ 647 297
spec 10320 10347 10322
spec 10346 651 10348
+ 5656 297
+ 10350 1
= 10351 10325
imp 10352 89
all 10353
imp 10354 89
= 10271 10350
imp 10356 89
all 10357
imp 10358 89
+ 6009 642
= 10288 10360
imp 10361 89
all 10362
imp 10363 89
+ 10360 1
= 10365 5
imp 10366 89
all 10367
imp 10368 89
imp 10369 10303
imp 10364 10370
+ 647 387
spec 10320 10372 10322
spec 10371 10347 10373
= 10321 10372
= 10270 1
imp 10376 10303
spec 115 10321 1649
spec 10377 10372 10378
= 1 10350
addS 647 117
law 10381
refl 10372
law 10383
subst 10380 10372 10321 10382 10384
mp 10375 10379 10385
mp 10359 10374 10386
+ 5656 1
= 10388 5656
imp 10389 89
all 10390
imp 10391 89
+ 6009 1
= 10393 6009
imp 10394 89
all 10395
imp 10396 89
+ 6009 5
= 10365 10398
imp 10399 89
all 10400
imp 10401 89
imp 3517 10402
imp 10397 10403
+ 10306 1
= 10405 10306
imp 10406 89
all 10407
imp 10408 89
+ 10306 17
+ 10410 1
+ 10306 5
= 10411 10412
imp 10413 89
all 10414
imp 10415 89
imp 113 10416
imp 10409 10417
all 10418
+ 8355 1
= 10420 117
imp 10421 89
all 10422
imp 10423 89
+ 8355 17
+ 10425 1
= 10426 140
imp 10427 89
all 10428
imp 10429 89
imp 113 10430
imp 10424 10431
all 10432
all 10433
spec 149 647 1649
spec 10434 647 10435
spec 10419 387 10436
spec 10404 297 10437
spec 97 647 1649
mp 10392 10438 10439
mp 646 10440 1649
mp 10355 10387 10441
mp 10334 10349 10442
+ 942 1
= 10444 10104
imp 10445 89
all 10446
imp 10447 89
= 10326 942
imp 10449 89
all 10450
imp 10451 89
= 10340 10289
imp 10453 89
all 10454
imp 10455 89
+ 10289 1
= 10457 5
imp 10458 89
all 10459
imp 10460 89
imp 10461 10344
imp 10456 10462
+ 10306 1543
+ 10464 1
= 10465 17
imp 10466 89
all 10467
imp 10468 89
= 10465 5
imp 10470 89
all 10471
imp 10472 89
imp 113 10473
imp 10469 10474
all 10475
spec 130 10347 1649
spec 10476 650 10477
spec 10463 651 10478
* 642 173
+ 10480 1
= 10481 942
imp 10482 89
all 10483
imp 10484 89
= 10326 10480
imp 10486 89
all 10487
imp 10488 89
* 868 387
= 10340 10490
imp 10491 89
all 10492
imp 10493 89
+ 10490 1
= 10495 5
imp 10496 89
all 10497
imp 10498 89
imp 10499 10344
imp 10494 10500
* 297 6
spec 10476 10502 10477
spec 10501 650 10503
= 10347 10502
= 10325 1
imp 10506 10344
spec 115 10347 1649
spec 10507 10502 10508
= 1 10480
mulS 297 5
law 10511
refl 10502
law 10513
subst 10510 10502 10347 10512 10514
mp 10505 10509 10515
mp 10489 10504 10516
= 10495 1350
imp 10518 89
all 10519
imp 10520 89
imp 3489 10521
imp 6008 10522
= 1703 1543
imp 10524 89
all 10525
imp 10526 89
* 1543 17
+ 10528 1
= 10529 1544
imp 10530 89
all 10531
imp 10532 89
imp 113 10533
imp 10527 10534
all 10535
= 1856 117
imp 10537 89
all 10538
imp 10539 89
* 1855 17
+ 10541 1
= 10542 153
imp 10543 89
all 10544
imp 10545 89
imp 113 10546
imp 10540 10547
all 10548
all 10549
spec 162 297 1649
spec 10550 297 10551
spec 10536 6 10552
spec 10523 1 10553
mp 6004 10554 6042
mp 191 10555 1649
mp 10485 10517 10556
mp 10452 10479 10557
= 651 651
spec 10446 17 1649
mp 10559 10560 10210
intro 10561
mp 10448 10558 10562
mp 10330 10443 10563
mp 10285 10324 10564
= 651 648
= 10104 1
imp 10567 10299
spec 115 651 1649
spec 10568 648 10569
= 1 10085
refl 648
law 10572
subst 10571 648 260 1649 10573
subst 10567 260 648 10574 1649
mp 10566 10570 10575
mp 10281 10565 10576
mp 10275 10276 10577
intro 10578
imp 209 89
spec 326 1 1649
spec 325 5 10581
mp 10580 10582 1649
mp 191 10579 10583
intro 10584
dne 10585
intro 10586
intro 10587
intro 10588
gen 10589
gen 10590
gen 10591
gen 10592
gen 10593
gen 10594
mp 661 10269 10595
intro 10596
+ 5 251
= 10598 132
spec 9474 251 1649
* 5 512
+ 17 10601
= 10602 1
spec 5061 251 5062
subst 10603 252 132 10051 10604
mp 10599 10600 10605
intro 10606
mp 9476 1649 10607
intro 10608
gen 10609
mp 255 10046 10610
intro 10611
dne 10612
intro 10613
gen 10614
gen 10615
gen 10616
gen 10617
mp 641 10597 10618
intro 10619
s 3401
* 10621 1
* 9324 17
s 10623
= 10622 10624
imp 10625 89
all 10626
imp 10627 89
imp 1120 10628
all 10629
imp 10630 89
all 10631
imp 209 456
imp 336 10633
all 10634
* 6 596
s 10636
* 10637 1
* 7957 17
s 10639
= 10638 10640
imp 10641 89
all 10642
imp 10643 89
imp 507 10644
all 10645
imp 10646 89
all 10647
imp 10648 89
imp 10635 10649
imp 448 10650
spec 526 17 1649
spec 10651 5 10652
mp 577 10653 1649
mp 584 10654 1649
+ 9329 117
= 5 10656
imp 10657 89
all 10658
imp 10659 89
imp 10660 89
imp 9909 10661
imp 10662 89
imp 778 8983
imp 762 10664
all 10665
all 10666
imp 10667 89
imp 10663 10668
imp 10669 89
imp 10670 89
all 10671
imp 10672 89
s 10048
* 511 260
+ 10675 17
* 10674 10676
+ 260 10677
= 10678 546
imp 10679 89
all 10680
imp 10681 89
imp 10682 89
imp 544 10683
imp 10684 89
* 9351 117
s 10686
* 9350 603
+ 10688 132
* 10687 10689
+ 603 10690
= 10691 605
imp 10692 89
all 10693
imp 10694 89
imp 10695 89
imp 602 10696
imp 10697 89
imp 612 10698
imp 595 10699
all 10700
all 10701
imp 10702 89
imp 10685 10703
imp 10704 89
s 406
* 245 132
+ 10707 5
* 10706 10708
+ 132 10709
spec 10671 10710 1649
= 25 511
imp 10712 89
all 10713
imp 10714 89
imp 126 7600
spec 180 5 1649
spec 10716 245 10717
= 133 511
imp 10719 89
all 10720
imp 10721 89
= 25 132
imp 10723 89
all 10724
imp 10725 89
imp 1742 126
imp 1700 10727
spec 4107 117 4108
spec 10728 245 10729
mp 10726 10730 1649
= 4153 511
imp 10732 89
all 10733
imp 10734 89
= 133 4152
imp 10736 89
all 10737
imp 10738 89
* 51 260
= 1319 10740
imp 10741 89
all 10742
imp 10743 89
+ 10740 1
= 10745 5
imp 10746 89
all 10747
imp 10748 89
imp 10749 1742
imp 10744 10750
spec 4562 4121 4563
spec 10751 245 10752
= 117 4121
spec 4576 4121 4577
= 1 4152
spec 56 117 1649
refl 4121
law 10758
subst 10756 4121 117 10757 10759
mp 10754 10755 10760
mp 10739 10753 10761
= 10745 647
imp 10763 89
all 10764
imp 10765 89
imp 1742 10766
imp 3277 10767
= 303 642
imp 10769 89
all 10770
imp 10771 89
= 4112 942
imp 10773 89
all 10774
imp 10775 89
imp 113 10776
imp 10772 10777
all 10778
spec 4192 173 4193
spec 10779 117 10780
spec 10768 117 10781
spec 331 17 1649
mp 3273 10782 10783
mp 4012 10784 4646
mp 10735 10762 10785
mp 10722 10731 10786
mp 10715 10718 10787
mp 544 1649 10788
* 1 10708
+ 10790 132
* 10791 246
+ 10792 5
= 10710 10793
spec 10680 10791 1649
s 554
* 10796 10676
+ 260 10797
* 1 10676
+ 10799 260
* 10800 512
+ 10801 17
= 10798 10802
s 9910
* 9323 596
+ 10805 5
* 10804 10806
+ 596 10807
* 1 10806
+ 10809 596
* 10810 9324
+ 10811 5
= 10808 10812
all 10813
s 9933
* 9350 17
+ 10816 5
* 10815 10817
+ 17 10818
* 1 10817
+ 10820 17
* 10821 9351
+ 10822 5
= 10819 10823
all 10824
all 10825
spec 539 245 1649
spec 10826 132 10827
spec 10814 5 10828
spec 10803 1 10829
mp 10794 10795 10830
intro 10831
mp 10682 10789 10832
intro 10833
mp 10685 1649 10834
= 9988 10690
imp 10836 89
all 10837
imp 10838 89
* 8517 1
= 10840 5
imp 10841 89
all 10842
imp 10843 89
+ 769 5
= 10845 8554
imp 10846 89
all 10847
imp 10848 89
imp 10849 89
imp 8553 10850
imp 10851 89
imp 10844 10852
imp 8561 10853
+ 10805 117
* 10624 10855
= 174 8563
imp 10857 89
all 10858
imp 10859 89
+ 8568 17
= 802 10861
imp 10862 89
all 10863
imp 10864 89
imp 10865 89
imp 10860 10866
imp 10867 89
* 8563 1
= 10869 5
imp 10870 89
all 10871
imp 10872 89
+ 802 5
= 10874 10861
imp 10875 89
all 10876
imp 10877 89
imp 10878 89
imp 10860 10879
imp 10880 89
imp 10873 10881
imp 10868 10882
all 10883
= 174 9100
imp 10885 89
all 10886
imp 10887 89
+ 9105 17
= 1330 10889
imp 10890 89
all 10891
imp 10892 89
imp 10893 89
imp 10888 10894
imp 10895 89
* 9100 1
= 10897 5
imp 10898 89
all 10899
imp 10900 89
+ 1330 5
= 10902 10889
imp 10903 89
all 10904
imp 10905 89
imp 10906 89
imp 10888 10907
imp 10908 89
imp 10901 10909
imp 10896 10910
all 10911
all 10912
= 1895 546
imp 10914 89
all 10915
imp 10916 89
imp 10917 89
imp 544 10918
imp 10919 89
+ 1895 5
= 10921 546
imp 10922 89
all 10923
imp 10924 89
imp 10925 89
imp 544 10926
imp 10927 89
imp 558 10928
imp 10920 10929
all 10930
all 10931
all 10932
spec 572 596 1649
spec 10933 260 10934
spec 10913 5 10935
spec 10884 1 10936
spec 10854 10856 10937
mp 612 10938 1649
= 9988 10687
imp 10940 89
all 10941
imp 10942 89
* 868 603
s 10944
* 10945 132
s 10946
= 10840 10947
imp 10948 89
all 10949
imp 10950 89
* 10947 5
= 10840 10952
imp 10953 89
all 10954
imp 10955 89
imp 10951 10956
= 10869 17
imp 10958 89
all 10959
imp 10960 89
= 10869 69
imp 10962 89
all 10963
imp 10964 89
imp 10961 10965
all 10966
spec 356 10621 1649
spec 10967 10624 10968
spec 10957 10855 10969
* 6 603
s 10971
* 10972 1
= 10973 10947
imp 10974 89
all 10975
imp 10976 89
imp 2523 10977
spec 10978 5 1649
mp 595 10979 1649
mp 10943 10970 10980
mp 10839 10939 10981
intro 10982
intro 10983
gen 10984
gen 10985
mp 10702 10835 10986
intro 10987
mp 10705 10711 10988
intro 10989
mp 10673 1649 10990
intro 10991
gen 10992
mp 10632 10655 10993
intro 10994
dne 10995
intro 10996
intro 10997
intro 10998
gen 10999
gen 11000
gen 11001
gen 11002
mp 636 10620 11003
intro 11004
mp 544 1649 1649
intro 11006
intro 11007
mp 552 1649 11008
intro 11009
dne 11010
mp 544 1649 11011
mp 550 1649 1649
intro 11013
intro 11014
mp 552 1649 11015
intro 11016
dne 11017
+ 596 17
= 11019 10656
imp 11020 89
all 11021
imp 11022 89
= 9910 17
imp 11024 89
all 11025
+ 603 117
+ 9356 132
= 11027 11028
imp 11029 89
all 11030
imp 11031 89
* 8 9324
+ 11033 117
= 11019 11034
spec 11030 8 1649
* 18 9351
+ 11037 132
= 4405 11038
* 5 9324
+ 11040 117
refl 596
law 11042
subst 2157 596 11041 1649 11043
* 17 9351
+ 11045 132
+ 11046 1
= 11047 11038
* 9351 5
= 1 11049
refl 9910
law 11051
subst 11050 9910 17 1649 11052
subst 1304 17 9910 11053 4081
+ 11046 11049
= 11055 1
* 132 260
* 1 11057
* 5 11057
+ 261 117
+ 11059 11060
+ 5 11061
+ 2961 11062
+ 11058 11063
+ 1 11064
= 1 11038
= 11038 1
+ 11059 261
+ 5 11068
+ 2961 11069
+ 11058 11070
+ 1 11071
+ 11072 117
* 260 596
* 5 11074
* 17 11074
+ 11076 5398
+ 17 11077
+ 1184 11078
+ 11075 11079
+ 5 11080
+ 11081 132
= 11082 1
+ 11071 117
+ 1 11084
+ 11080 132
+ 5 11086
= 11087 8
= 11086 1
+ 11070 117
+ 11058 11090
+ 11079 132
+ 11075 11092
+ 11075 1
= 11093 11094
= 11092 1
+ 11069 117
+ 2961 11097
+ 11078 132
+ 1184 11099
+ 1184 1
= 11100 11101
= 11099 1
+ 11068 117
+ 5 11104
+ 11077 132
+ 17 11106
= 11107 25
+ 11077 1
+ 5398 1
+ 11076 11110
= 11109 11111
* 596 603
* 117 11113
+ 11114 5
+ 11115 1
+ 11114 8
= 11116 11117
all 11118
spec 23 11059 1649
spec 11119 261 11120
spec 11112 117 11121
refl 11105
law 11123
subst 11108 11104 11061 11122 11124
+ 11078 1
+ 17 11109
= 11126 11127
+ 117 8
= 164 11129
all 11130
spec 23 5 1649
spec 11131 11068 11132
spec 11128 117 11133
subst 11103 11105 11062 11125 11134
refl 11098
law 11136
subst 11102 11097 11062 11135 11137
+ 11079 1
+ 1184 11126
= 11139 11140
* 17 603
+ 11142 5
+ 11143 1
+ 11142 8
= 11144 11145
all 11146
spec 23 2961 1649
spec 11147 11069 11148
spec 11141 117 11149
subst 11096 11098 11063 11138 11150
refl 11091
law 11152
subst 11095 11090 11063 11151 11153
+ 11080 1
+ 11075 11139
= 11155 11156
* 17 11113
+ 11158 5
+ 11159 1
+ 11158 8
= 11160 11161
all 11162
spec 23 11058 1649
spec 11163 11070 11164
spec 11157 117 11165
subst 11089 11091 11064 11154 11166
refl 11085
law 11168
subst 11088 11084 11064 11167 11169
+ 11081 1
+ 5 11155
= 11171 11172
spec 23 1 1649
spec 22 11071 11174
spec 11173 117 11175
subst 11083 11085 11065 11170 11176
= 11038 3443
= 11037 1
+ 11057 260
+ 51 11180
* 13 11181
+ 5 17
+ 11074 596
+ 51 11184
* 11183 11185
= 11186 1
+ 11058 2961
+ 1 11188
+ 11189 11069
+ 11075 1184
+ 5 11191
+ 11192 11078
= 11193 1
+ 11188 11069
+ 1 11195
+ 11191 11078
+ 5 11197
= 11198 8
+ 11191 1
+ 11075 11101
= 11200 11201
spec 11163 2961 11164
spec 11202 11069 11203
refl 11196
law 11205
subst 11199 11195 11071 11204 11206
+ 11192 1
+ 5 11200
= 11208 11209
spec 22 11188 11174
spec 11210 11069 11211
subst 11194 11196 11072 11207 11212
* 1 11181
* 5 11181
+ 11214 11215
* 5 11185
* 17 11185
+ 11217 11218
= 11219 1
+ 11189 11215
+ 11192 11218
= 11222 11208
= 11218 1
* 5 11180
+ 2330 11225
* 17 11184
+ 2328 11227
= 11228 1
+ 5 11225
+ 17 11227
= 11231 25
+ 11074 1
* 17 11233
+ 11076 70
= 11234 11235
* 117 8
+ 153 345
= 11237 11238
all 11239
spec 74 5 1649
spec 11240 11057 11241
spec 11236 260 11242
refl 11230
law 11244
subst 11232 11225 11068 11243 11245
+ 1 11227
= 11228 11247
refl 11226
law 11249
subst 11248 2330 5 2331 11250
subst 11229 11230 11069 11246 11251
* 17 303
+ 2328 70
= 11253 11254
spec 11240 51 11241
spec 11255 11180 11256
subst 11224 11226 11069 11252 11257
refl 11221
law 11259
subst 11223 11215 11069 11258 11260
+ 1 11218
= 11219 11262
= 11217 1
* 1 11180
+ 52 11265
* 5 11184
+ 2330 11267
= 11268 1
+ 1 11265
+ 5 11267
= 11271 8
* 5 11233
+ 11075 59
= 11273 11274
spec 73 11057 4733
spec 11275 260 11276
refl 11270
law 11278
subst 11272 11265 11188 11277 11279
+ 1 11267
= 11268 11281
refl 11266
law 11283
subst 11282 52 1 4720 11284
subst 11269 11270 11189 11280 11285
spec 4732 11180 4734
subst 11264 11266 11189 11286 11287
refl 11216
law 11289
subst 11263 11214 11189 11288 11290
subst 11220 11221 11190 11261 11291
* 11183 1
+ 59 70
= 11293 11294
spec 80 1 1649
spec 79 5 11296
spec 11295 11181 11297
subst 11187 11216 11190 11292 11298
subst 11187 11190 11072 11213 11299
* 13 9324
* 11183 9351
= 11302 11293
= 9351 1
+ 11180 51
+ 11184 51
= 11306 1
+ 51 260
+ 11057 11308
+ 11074 303
+ 51 11233
= 11310 11311
+ 11113 8
+ 11113 1
+ 5 11314
= 11313 11315
all 11316
spec 34 11057 1649
spec 11317 51 11318
spec 11312 260 11319
+ 260 51
+ 11057 11321
+ 596 51
+ 11074 11323
= 11324 11233
+ 1 596
= 1778 11326
spec 15 260 1649
spec 11327 51 11328
refl 11322
law 11330
subst 11325 11321 11308 11329 11331
+ 11184 1
+ 11074 1778
= 11333 11334
+ 11113 5
+ 11336 1
= 11337 11313
all 11338
spec 23 11057 1649
spec 11339 260 11340
spec 11335 51 11341
subst 11307 11322 11309 11332 11342
subst 11307 11309 11181 11320 11343
s 11180
= 1 11306
+ 11180 0
s 11347
+ 11184 0
s 11349
= 11350 198
add0 11180
law 11352
refl 11348
law 11354
subst 11351 11347 11180 11353 11355
addS 11180 0
law 11357
subst 11307 11348 11345 11356 11358
refl 11305
law 11360
subst 11346 11305 11345 11359 11361
= 9351 198
= 9350 1
+ 51 132
* 11365 260
* 11308 596
= 11367 1
+ 260 11057
spec 11327 11057 11328
+ 10740 11057
* 51 596
+ 11372 11074
+ 1 11074
= 11373 11374
spec 56 260 1649
refl 11371
law 11377
subst 11375 10740 260 11376 11378
* 11308 1
+ 55 1389
= 11380 11381
* 5055 1
+ 55 59
= 11383 11384
all 11385
spec 80 51 1649
spec 11386 132 11387
spec 11382 260 11388
subst 11368 11371 11369 11379 11389
subst 11368 11369 11180 11370 11390
= 9350 5285
= 642 1
+ 132 51
= 1319 3446
spec 15 132 1649
spec 11395 51 11396
= 1 11321
= 11321 1
+ 132 0
s 11400
+ 260 0
s 11402
= 11403 198
add0 132
law 11405
refl 11401
law 11407
subst 11404 11400 132 11406 11408
addS 132 0
law 11410
subst 11399 11401 297 11409 11411
refl 11394
law 11413
subst 11398 11394 297 11412 11414
subst 11393 11394 11365 11397 11415
refl 9323
law 11417
subst 11392 297 11365 11416 11418
subst 11364 11366 11180 11391 11419
refl 9324
law 11421
subst 11363 9323 11180 11420 11422
subst 11304 11345 11305 11362 11423
subst 11304 11305 11181 11344 11424
refl 11301
law 11426
subst 11303 9324 11181 11425 11427
= 11037 9356
spec 5061 1 5062
refl 11033
law 11431
subst 11429 8 13 11430 11432
subst 11179 11301 11182 11428 11433
subst 11179 11182 11072 11300 11434
refl 11034
law 11436
subst 11178 11033 11072 11435 11437
subst 11067 11073 11065 11177 11438
subst 11066 11034 11065 11439 11437
+ 11062 11189
+ 5398 132
+ 11076 11442
+ 17 11443
+ 11444 11192
= 11445 1
+ 2961 11061
+ 11058 11447
+ 1 11448
+ 5 11449
+ 1184 11443
+ 11075 11451
+ 5 11452
+ 17 11453
= 11454 1
+ 5 11448
+ 1 11456
+ 17 11452
+ 5 11458
= 11459 8
= 11458 1
+ 5 11447
+ 11058 11462
+ 17 11451
+ 11075 11464
= 11465 11094
+ 17 11101
+ 1184 25
= 11467 11468
+ 5 118
= 11129 11470
all 11471
spec 34 5 1649
spec 11472 2961 11473
spec 11469 11061 11474
refl 11463
law 11476
subst 11466 11462 11063 11475 11477
+ 17 11094
+ 11075 25
= 11479 11480
spec 11472 11058 11473
spec 11481 11447 11482
subst 11461 11463 11064 11478 11483
refl 11457
law 11485
subst 11460 11456 11064 11484 11486
spec 11472 1 11473
spec 32 11448 11488
subst 11455 11457 11065 11487 11489
+ 11061 11189
+ 5 11491
+ 11443 11192
+ 17 11493
= 11494 25
= 11493 1
+ 2961 11060
+ 11058 11497
+ 1 11498
+ 11059 11499
+ 1184 11442
+ 11075 11501
+ 5 11502
+ 11076 11503
= 11504 1
+ 11059 11498
+ 1 11506
+ 11076 11502
+ 5 11508
= 11509 8
= 11508 1
+ 11059 11497
+ 11058 11512
+ 11076 11501
+ 11075 11514
= 11515 11094
+ 11076 11101
+ 11076 1
+ 1184 11518
= 11517 11519
+ 11114 1
+ 5 11521
= 11117 11522
all 11523
spec 34 11059 1649
spec 11524 2961 11525
spec 11520 11060 11526
refl 11513
law 11528
subst 11516 11512 11447 11527 11529
+ 11076 11094
+ 11075 11518
= 11531 11532
spec 11524 11058 11525
spec 11533 11497 11534
subst 11511 11513 11448 11530 11535
refl 11507
law 11537
subst 11510 11506 11448 11536 11538
+ 11076 8
+ 5 11518
= 11540 11541
spec 11524 1 11525
spec 11542 11498 11543
subst 11505 11507 11449 11539 11544
+ 11060 11189
+ 11059 11546
+ 11442 11192
+ 11076 11548
= 11549 11518
= 11548 1
+ 2961 117
+ 11058 11552
+ 1 11553
+ 261 11554
+ 1184 132
+ 11075 11556
+ 5 11557
+ 5398 11558
= 11559 1
+ 261 11553
+ 1 11561
+ 5398 11557
+ 5 11563
= 11564 8
= 11563 1
+ 261 11552
+ 11058 11567
+ 5398 11556
+ 11075 11569
= 11570 11094
+ 5398 11101
+ 1184 11110
= 11572 11573
+ 6429 8
+ 6429 1
+ 5 11576
= 11575 11577
all 11578
spec 34 261 1649
spec 11579 2961 11580
spec 11574 117 11581
refl 11568
law 11583
subst 11571 11567 11497 11582 11584
+ 5398 11094
+ 11075 11110
= 11586 11587
spec 11579 11058 11580
spec 11588 11552 11589
subst 11566 11568 11498 11585 11590
refl 11562
law 11592
subst 11565 11561 11498 11591 11593
+ 5398 8
+ 5 11110
= 11595 11596
spec 11579 1 11580
spec 11597 11553 11598
subst 11560 11562 11499 11594 11599
+ 117 11189
+ 261 11601
+ 132 11192
+ 5398 11603
= 11604 11110
= 11603 1
+ 117 11188
+ 1 11607
+ 132 11191
+ 5 11609
= 11610 8
= 11609 1
+ 117 2961
+ 11058 11613
+ 132 1184
+ 11075 11615
= 11616 11094
spec 4371 2961 4372
refl 11614
law 11619
subst 11617 11613 11552 11618 11620
+ 132 11094
+ 11075 133
= 11622 11623
+ 260 8
+ 5 1319
= 11625 11626
all 11627
spec 34 117 1649
spec 11628 11058 11629
spec 11624 2961 11630
subst 11612 11614 11553 11621 11631
refl 11608
law 11633
subst 11611 11607 11553 11632 11634
+ 132 8
+ 5 133
= 11636 11637
spec 11628 1 11629
spec 11638 11188 11639
subst 11606 11608 11554 11635 11640
refl 11602
law 11642
subst 11605 11601 11554 11641 11643
+ 11442 1
+ 5398 133
= 11645 11646
+ 6429 5
+ 11648 1
= 11649 11575
all 11650
spec 23 261 1649
spec 11651 117 11652
spec 11647 11189 11653
subst 11551 11602 11555 11644 11654
subst 11551 11555 11499 11600 11655
refl 11547
law 11657
subst 11550 11546 11499 11656 11658
+ 11443 1
+ 11076 11645
= 11660 11661
spec 11119 11060 11120
spec 11662 11189 11663
subst 11496 11547 11500 11659 11664
subst 11496 11500 11449 11545 11665
refl 11492
law 11667
subst 11495 11491 11449 11666 11668
+ 11444 1
+ 17 11660
= 11670 11671
spec 11131 11061 11132
spec 11672 11189 11673
subst 11446 11492 11450 11669 11674
subst 11446 11450 11065 11490 11675
+ 11062 9910
+ 11444 11049
= 11678 11670
= 11049 1
* 11181 1
* 11185 5
= 11682 1
* 11180 1
+ 55 11684
* 11184 5
+ 226 11686
= 11687 1
+ 1 11684
+ 5 11686
= 11690 8
= 11686 1
* 11057 1
+ 11693 1389
* 11074 5
+ 11695 3093
= 11696 1
+ 11058 1389
+ 11075 3093
= 11699 11094
= 1950 5285
spec 66 260 1649
spec 11701 1 11702
refl 11698
law 11704
subst 11700 1389 2961 11703 11705
+ 1 3093
= 11696 11707
= 11695 1
* 132 2961
* 260 1184
= 11711 1
* 2924 260
* 261 1
* 5 1389
= 11714 11715
spec 85 132 7373
spec 11716 260 11717
* 981 260
* 2538 596
= 11720 5285
= 1389 2961
spec 66 132 1649
spec 11722 1 11723
refl 11719
law 11725
subst 11721 981 2924 11724 11726
= 1 11720
* 2538 1
* 260 59
= 11729 11730
* 3093 1
* 596 59
= 11732 11733
all 11734
spec 86 132 1649
spec 11735 1 11736
spec 11731 260 11737
subst 11728 11719 11710 11738 11726
subst 11712 11719 11713 11727 11739
subst 11712 11713 11058 11718 11740
* 132 1389
* 260 3093
= 11743 1389
refl 11742
law 11745
subst 11744 1389 2961 11703 11746
* 11074 1
* 260 1950
= 11748 11749
spec 11735 260 11736
spec 11750 1 11751
subst 11709 11742 11710 11747 11752
subst 11709 11710 11058 11741 11753
refl 11694
law 11755
subst 11708 11693 11058 11754 11756
subst 11697 11698 11188 11706 11757
* 11184 1
+ 11748 1950
= 11759 11760
* 11336 1
* 11113 1
+ 11763 59
= 11762 11764
all 11765
spec 80 11057 1649
spec 11766 260 11767
spec 11761 1 11768
subst 11692 11694 11188 11758 11769
refl 11689
law 11771
subst 11691 11684 11188 11770 11772
+ 1 11686
= 11687 11774
refl 11685
law 11776
subst 11775 55 1 5117 11777
subst 11688 11689 11189 11773 11778
* 11185 1
+ 55 11759
= 11780 11781
spec 11386 11180 11387
spec 11782 1 11783
subst 11683 11685 11189 11779 11784
= 11049 64
subst 11786 9324 11181 11425 11052
subst 11680 11681 11189 11785 11787
refl 11677
law 11789
subst 11679 9910 11189 11788 11790
+ 1 11049
= 11055 11792
= 11046 1
= 11046 3443
= 11045 1
= 11045 70
refl 11040
law 11798
subst 11797 9324 11181 11425 11799
subst 11796 11215 11069 11258 11800
refl 11041
law 11802
subst 11795 11040 11069 11801 11803
subst 11794 11097 11062 11135 11804
+ 11041 9910
refl 11806
law 11807
subst 11793 11041 11062 11805 11808
subst 11056 11677 11441 11791 11809
subst 11056 11441 11065 11676 11810
subst 11056 11065 11034 11440 11811
subst 11048 9910 17 11054 11812
subst 11039 11041 596 11044 11813
mp 11035 11036 11814
intro 11815
mp 11032 1649 11816
intro 11817
gen 11818
mp 11026 1649 11819
intro 11820
dne 11821
mp 11023 1649 11822
intro 11823
gen 11824
mp 549 11018 11825
intro 11826
dne 11827
mp 563 11012 11828
intro 11829
intro 11830
intro 11831
gen 11832
gen 11833
gen 11834
gen 11835
gen 11836
mp 573 11005 11837
intro 11838
* 745 1469
+ 117 11840
= 11841 1
* 5 117
* 1 11843
* 1 4354
* 117 117
* 17 11846
* 1 11847
+ 17 4354
+ 5 11849
+ 11848 11850
+ 11845 11851
+ 11844 11852
+ 64 11853
* 5 1469
+ 11855 117
* 11856 297
+ 11857 17
= 1 11858
= 11858 1
+ 11848 11849
+ 11845 11861
+ 11844 11862
+ 64 11863
+ 11864 5
* 5 7711
* 5 5118
* 132 132
* 117 11868
* 5 11869
+ 117 5118
+ 11870 11871
+ 11867 11872
+ 11866 11873
+ 3706 11874
+ 11875 17
= 11876 1
+ 11863 5
+ 64 11878
+ 11874 17
+ 3706 11880
+ 3706 1
= 11881 11882
= 11880 1
+ 11862 5
+ 11844 11885
+ 11873 17
+ 11866 11887
+ 11866 1
= 11888 11889
= 11887 1
+ 11861 5
+ 11845 11892
+ 11872 17
+ 11867 11894
+ 11867 1
= 11895 11896
= 11894 1
+ 11849 5
+ 11848 11899
+ 11871 17
+ 11870 11901
+ 11870 1
= 11902 11903
= 11901 1
+ 5 4354
+ 17 11906
+ 117 25
+ 17 118
= 11908 11909
all 11638
spec 34 17 1649
spec 11911 5 11912
spec 11910 4354 11913
+ 4354 5
+ 17 11915
+ 5118 17
+ 117 11917
= 11918 118
+ 5118 1
+ 1 5118
= 11920 11921
spec 15 4354 1649
spec 11922 5 11923
refl 11916
law 11925
subst 11919 11915 11906 11924 11926
+ 11871 1
+ 117 11920
= 11928 11929
+ 8855 1
= 11931 11636
all 11932
spec 23 17 1649
spec 11933 4354 11934
spec 11930 5 11935
subst 11905 11916 11907 11927 11936
subst 11905 11907 11850 11914 11937
refl 11900
law 11939
subst 11904 11899 11850 11938 11940
+ 11872 1
+ 11870 11928
= 11942 11943
* 260 260
* 132 11945
* 17 11946
+ 11947 5
+ 11948 1
+ 11947 8
= 11949 11950
all 11951
spec 23 11848 1649
spec 11952 11849 11953
spec 11944 5 11954
subst 11898 11900 11851 11941 11955
refl 11893
law 11957
subst 11897 11892 11851 11956 11958
+ 11873 1
+ 11867 11942
= 11960 11961
* 17 11057
+ 11963 5
+ 11964 1
+ 11963 8
= 11965 11966
all 11967
spec 23 11845 1649
spec 11968 11861 11969
spec 11962 5 11970
subst 11891 11893 11852 11959 11971
refl 11886
law 11973
subst 11890 11885 11852 11972 11974
+ 11874 1
+ 11866 11960
= 11976 11977
* 17 876
+ 11979 5
+ 11980 1
+ 11979 8
= 11981 11982
all 11983
spec 23 11844 1649
spec 11984 11862 11985
spec 11978 5 11986
subst 11884 11886 11853 11975 11987
refl 11879
law 11989
subst 11883 11878 11853 11988 11990
+ 11875 1
+ 3706 11976
= 11992 11993
+ 11915 1
+ 4354 8
= 11995 11996
all 11997
spec 23 64 1649
spec 11998 11863 11999
spec 11994 5 12000
subst 11877 11879 11854 11991 12001
= 11858 42
= 11857 1
+ 11845 17
+ 64 12005
* 12006 4367
+ 11867 117
+ 3706 12008
* 12009 11365
= 12010 1
+ 64 11844
+ 12012 11862
+ 3706 11866
+ 12014 1
+ 3706 11889
= 12015 12016
spec 11998 11844 11999
spec 12017 11862 12018
* 64 4367
* 12005 4367
+ 12020 12021
* 3706 11365
* 12008 11365
+ 12023 12024
= 12025 1
+ 12012 12021
+ 12014 12024
= 12028 12015
= 12024 1
+ 11845 11848
+ 12031 11849
+ 11867 11870
+ 12033 1
+ 11867 11903
= 12034 12035
spec 11968 11848 11969
spec 12036 11849 12037
* 11845 4367
* 17 4367
+ 12039 12040
* 11867 11365
* 117 11365
+ 12042 12043
= 12044 1
+ 12031 12040
+ 12033 12043
= 12047 12034
= 12043 1
+ 2328 4354
+ 3944 5118
= 12051 11921
refl 12050
law 12053
subst 12052 2328 17 3973 12054
* 117 303
+ 3944 345
= 12056 12057
* 132 8
+ 1478 981
= 12059 12060
all 12061
spec 74 17 1649
spec 12062 51 12063
spec 12058 117 12064
subst 12049 12050 11849 12055 12065
refl 12046
law 12067
subst 12048 12040 11849 12066 12068
+ 1 12043
= 12044 12070
= 12042 1
* 11845 51
* 11845 117
+ 12073 12074
* 11867 51
* 11867 132
+ 12076 12077
= 12078 1
+ 11845 12074
+ 11867 12077
= 12081 11896
= 12077 1
* 4354 117
* 1 12084
* 5118 132
* 5 12086
= 12087 59
* 5118 1
* 117 981
= 12089 12090
* 1478 1
* 132 59
= 12092 12093
all 12094
spec 86 17 1649
spec 12095 117 12096
spec 12091 117 12097
refl 12085
law 12099
subst 12088 12084 11847 12098 12100
* 11867 1
* 5 12089
= 12102 12103
spec 85 4354 7373
spec 12104 117 12105
subst 12083 12085 11848 12101 12106
refl 12080
law 12108
subst 12082 12074 11848 12107 12109
+ 1 12077
= 12078 12111
spec 53 11845 1649
refl 12075
law 12114
subst 12112 12073 11845 12113 12115
subst 12079 12080 12031 12110 12116
* 11867 303
+ 12076 12102
= 12118 12119
* 11963 8
* 11963 5
* 11963 1
+ 12122 12123
= 12121 12124
all 12125
spec 74 11845 1649
spec 12126 51 12127
spec 12120 117 12128
subst 12072 12075 12031 12117 12129
refl 12041
law 12131
subst 12071 12039 12031 12130 12132
subst 12045 12046 12032 12069 12133
* 12008 1
+ 12102 345
= 12135 12136
* 11964 1
+ 12123 59
= 12138 12139
all 12140
spec 80 11845 1649
spec 12141 17 12142
spec 12137 4367 12143
subst 12030 12041 12032 12134 12144
subst 12030 12032 11862 12038 12145
refl 12027
law 12147
subst 12029 12021 11862 12146 12148
+ 1 12024
= 12025 12150
= 12023 1
* 64 51
* 64 117
+ 12153 12154
* 3706 51
* 3706 132
+ 12156 12157
= 12158 1
+ 64 12154
+ 3706 12157
= 12161 11882
* 3706 1
* 5 70
= 12163 12164
spec 85 5 7373
spec 12165 117 12166
refl 12160
law 12168
subst 12162 12154 11844 12167 12169
+ 1 12157
= 12158 12171
spec 53 64 1649
refl 12155
law 12174
subst 12172 12153 64 12173 12175
subst 12159 12160 12012 12170 12176
* 3706 303
+ 12156 12163
= 12178 12179
* 4354 8
* 4354 5
* 4354 1
+ 12182 12183
= 12181 12184
all 12185
spec 74 64 1649
spec 12186 51 12187
spec 12180 117 12188
subst 12152 12155 12012 12177 12189
refl 12022
law 12191
subst 12151 12020 12012 12190 12192
subst 12026 12027 12013 12149 12193
* 12009 1
+ 12163 12135
= 12195 12196
* 11915 1
+ 12183 59
= 12198 12199
all 12200
spec 80 64 1649
spec 12201 12005 12202
spec 12197 4367 12203
subst 12011 12022 12013 12194 12204
subst 12011 12013 11864 12019 12205
* 12006 387
* 12009 297
= 12208 12195
= 297 1
spec 4371 51 4372
= 1 11394
= 11394 1
= 11401 198
add0 117
law 12215
refl 4415
law 12217
subst 12214 4414 117 12216 12218
addS 117 0
law 12220
subst 12213 4415 387 12219 12221
refl 4409
law 12223
subst 12212 4409 387 12222 12224
subst 12210 4409 4367 12211 12225
refl 12207
law 12227
subst 12209 387 4367 12226 12228
* 1 297
= 11857 12230
= 11856 1
+ 64 11845
+ 12233 17
+ 3706 11867
+ 12235 1
+ 3706 11896
= 12236 12237
spec 11998 11845 11999
spec 12238 17 12239
= 11856 4405
= 11855 1
* 1 11906
* 5 25
+ 3706 59
= 12244 12245
spec 73 5 4733
spec 12246 4354 12247
= 11855 59
= 1469 1
= 1469 42
refl 529
law 12252
subst 12251 437 4354 4360 12253
subst 12250 11915 11906 11924 12254
refl 532
law 12256
subst 12249 529 11906 12255 12257
subst 12242 12243 12233 12248 12258
refl 533
law 12260
subst 12241 532 12233 12259 12261
subst 12232 12234 12006 12240 12262
refl 534
law 12264
subst 12231 533 12006 12263 12265
subst 12004 12207 12007 12229 12266
subst 12004 12007 11864 12206 12267
refl 535
law 12269
subst 12003 534 11864 12268 12270
subst 11860 11865 11854 12002 12271
subst 11859 535 11854 12272 12270
+ 11848 11906
+ 11845 12274
+ 11844 12275
+ 64 12276
+ 17 12277
+ 17 5118
+ 11870 12279
+ 11867 12280
+ 11866 12281
+ 3706 12282
+ 117 12283
= 12284 1
+ 17 12276
+ 64 12286
+ 117 12282
+ 3706 12288
= 12289 11882
= 12288 1
+ 17 12275
+ 11844 12292
+ 117 12281
+ 11866 12294
= 12295 11889
= 12294 1
+ 17 12274
+ 11845 12298
+ 117 12280
+ 11867 12300
= 12301 11896
= 12300 1
+ 11848 11907
+ 117 12279
+ 11870 12305
= 12306 11903
refl 12304
law 12308
subst 12307 11907 11850 11914 12309
+ 117 11903
+ 11870 118
= 12311 12312
spec 11911 11848 11912
spec 12313 11906 12314
subst 12303 12304 11851 12310 12315
refl 12299
law 12317
subst 12302 12298 11851 12316 12318
+ 117 11896
+ 11867 118
= 12320 12321
spec 11911 11845 11912
spec 12322 12274 12323
subst 12297 12299 11852 12319 12324
refl 12293
law 12326
subst 12296 12292 11852 12325 12327
+ 117 11889
+ 11866 118
= 12329 12330
spec 11911 11844 11912
spec 12331 12275 12332
subst 12291 12293 11853 12328 12333
refl 12287
law 12335
subst 12290 12286 11853 12334 12336
+ 117 11882
+ 3706 118
= 12338 12339
spec 11911 64 11912
spec 12340 12276 12341
subst 12285 12287 11854 12337 12342
= 11841 118
= 11840 1
+ 1 1172
+ 51 12346
* 12347 11906
+ 5 4436
+ 51 12349
* 12350 12279
= 12351 1
+ 11844 12031
+ 64 12353
+ 11906 12354
+ 11866 12033
+ 3706 12356
+ 12279 12357
= 12358 1
+ 11848 4354
+ 11845 12360
+ 11844 12361
+ 64 12362
+ 5 12363
+ 11870 5118
+ 11867 12365
+ 11866 12366
+ 3706 12367
+ 17 12368
= 12369 1
+ 5 12362
+ 64 12371
+ 17 12367
+ 3706 12373
= 12374 11882
= 12373 1
+ 5 12361
+ 11844 12377
+ 17 12366
+ 11866 12379
= 12380 11889
= 12379 1
+ 5 12360
+ 11845 12383
+ 17 12365
+ 11867 12385
= 12386 11896
+ 17 11903
+ 11870 25
= 12388 12389
spec 11472 11848 11473
spec 12390 4354 12391
refl 12384
law 12393
subst 12387 12383 12274 12392 12394
+ 17 11896
+ 11867 25
= 12396 12397
spec 11472 11845 11473
spec 12398 12360 12399
subst 12382 12384 12275 12395 12400
refl 12378
law 12402
subst 12381 12377 12275 12401 12403
+ 17 11889
+ 11866 25
= 12405 12406
spec 11472 11844 11473
spec 12407 12361 12408
subst 12376 12378 12276 12404 12409
refl 12372
law 12411
subst 12375 12371 12276 12410 12412
+ 17 11882
+ 3706 25
= 12414 12415
spec 11472 64 11473
spec 12416 12362 12417
subst 12370 12372 12277 12413 12418
+ 4354 12354
+ 5 12420
+ 5118 12357
+ 17 12422
= 12423 25
= 12422 1
+ 4354 12353
+ 64 12426
+ 5118 12356
+ 3706 12428
= 12429 11882
= 12428 1
+ 4354 12031
+ 11844 12432
+ 5118 12033
+ 11866 12434
= 12435 11889
= 12434 1
+ 4354 11848
+ 11845 12438
+ 5118 11870
+ 11867 12440
= 12441 11896
spec 11922 11848 11923
refl 12439
law 12444
subst 12442 12438 12360 12443 12445
+ 5118 11896
+ 11867 11920
= 12447 12448
+ 11057 8
+ 11057 1
+ 5 12451
= 12450 12452
all 12453
spec 34 4354 1649
spec 12454 11845 12455
spec 12449 11848 12456
subst 12437 12439 12361 12446 12457
refl 12433
law 12459
subst 12436 12432 12361 12458 12460
+ 5118 11889
+ 11866 11920
= 12462 12463
spec 12454 11844 12455
spec 12464 12031 12465
subst 12431 12433 12362 12461 12466
refl 12427
law 12468
subst 12430 12426 12362 12467 12469
+ 5118 11882
+ 3706 11920
= 12471 12472
spec 12454 64 12455
spec 12473 12353 12474
subst 12425 12427 12363 12470 12475
refl 12421
law 12477
subst 12424 12420 12363 12476 12478
+ 12279 1
+ 17 11920
= 12480 12481
spec 11131 4354 11132
spec 12482 12354 12483
subst 12359 12421 12364 12479 12484
subst 12359 12364 12277 12419 12485
* 51 11906
* 12346 11906
+ 12487 12488
* 51 12279
* 12349 12279
+ 12490 12491
= 12492 1
+ 11906 12488
+ 12279 12491
= 12495 12480
= 12491 1
+ 11844 11848
+ 12233 12498
+ 11866 11870
+ 12235 12500
= 12501 1
+ 11845 12498
+ 64 12503
+ 11867 12500
+ 3706 12505
= 12506 11882
+ 11867 11889
+ 11866 11896
= 12508 12509
+ 11963 1
+ 5 12511
= 11966 12512
all 12513
spec 34 11845 1649
spec 12514 11844 12515
spec 12510 11848 12516
refl 12504
law 12518
subst 12507 12503 12353 12517 12519
spec 12238 12498 12239
subst 12502 12504 12354 12520 12521
* 1172 11906
+ 12243 12523
* 5 12279
* 4436 12279
+ 12525 12526
= 12527 1
+ 12233 12523
+ 12235 12526
= 12530 12236
= 12526 1
* 1172 5
* 1172 4354
+ 12533 12534
* 4436 17
* 4436 5118
+ 12536 12537
= 12538 1
+ 11844 12534
+ 11866 12537
= 12541 11889
= 12537 1
* 117 4354
* 1 12544
* 132 5118
* 5 12546
= 12547 59
= 12546 1
* 437 117
* 1468 132
= 12551 2924
refl 12550
law 12553
subst 12552 437 4354 4360 12554
= 1 12551
* 1468 1
* 132 345
= 12557 12558
all 11731
spec 86 117 1649
spec 12560 17 12561
spec 12559 117 12562
subst 12556 12550 12544 12563 12554
subst 12549 12550 12084 12555 12564
subst 12549 12084 11847 12098 12565
refl 12545
law 12567
subst 12548 12544 11847 12566 12568
* 4436 1
* 5 981
= 12570 12571
spec 85 117 7373
spec 12572 4354 12573
subst 12543 12545 11848 12569 12574
refl 12540
law 12576
subst 12542 12534 11848 12575 12577
+ 1 12537
= 12538 12579
= 12536 1
* 1 153
* 5 151
= 12583 59
spec 4358 5 4359
refl 12582
law 12586
subst 12584 153 11843 12585 12587
spec 12572 5 12573
subst 12581 12582 11844 12588 12589
refl 12535
law 12591
subst 12580 12533 11844 12590 12592
subst 12539 12540 12498 12578 12593
* 4436 25
+ 12536 12570
= 12595 12596
* 4446 8
* 4446 5
* 4446 1
+ 12599 12600
= 12598 12601
all 12602
spec 74 1172 1649
spec 12603 5 12604
spec 12597 4354 12605
subst 12532 12535 12498 12594 12606
refl 12529
law 12608
subst 12531 12523 12498 12607 12609
+ 1 12526
= 12527 12611
refl 12524
law 12613
subst 12612 12243 12233 12248 12614
subst 12528 12529 12499 12610 12615
* 12349 1
+ 59 12570
= 12617 12618
spec 79 1172 11296
spec 12619 11906 12620
subst 12497 12524 12499 12616 12621
subst 12497 12499 12354 12522 12622
refl 12494
law 12624
subst 12496 12488 12354 12623 12625
+ 1 12491
= 12492 12627
= 12490 1
* 51 4354
+ 226 12630
* 51 5118
+ 4111 12632
= 12633 1
+ 5 12630
+ 17 12632
= 12636 25
spec 56 4354 1649
refl 12635
law 12639
subst 12637 12630 4354 12638 12640
+ 1 12632
= 12633 12642
refl 12631
law 12644
subst 12643 226 5 4140 12645
subst 12634 12635 11906 12641 12646
* 51 25
+ 4111 55
= 12648 12649
* 51 8
+ 226 55
= 12651 12652
all 12653
spec 74 51 1649
spec 12654 5 12655
spec 12650 4354 12656
subst 12629 12631 11906 12647 12657
refl 12489
law 12659
subst 12628 12487 11906 12658 12660
subst 12493 12494 12355 12626 12661
* 12350 1
+ 55 12617
= 12663 12664
spec 11386 12346 11387
spec 12665 11906 12666
subst 12352 12489 12355 12662 12667
subst 12352 12355 12277 12486 12668
* 12347 529
* 12350 1469
= 12671 12663
refl 12670
law 12673
subst 12672 529 11906 12255 12674
* 1 1469
= 11840 12676
= 745 1
+ 12346 51
+ 12349 51
= 12680 1
+ 51 1172
+ 1 12682
+ 5 303
+ 51 8
= 12684 12685
spec 34 1 1649
spec 33 51 12687
spec 12686 1172 12688
+ 1172 51
+ 1 12690
+ 4436 51
+ 5 12692
= 12693 8
+ 1 4436
= 4437 12695
spec 15 1172 1649
spec 12696 51 12697
refl 12691
law 12699
subst 12694 12690 12682 12698 12700
+ 12349 1
+ 5 4437
= 12702 12703
spec 22 1172 11174
spec 12704 51 12705
subst 12681 12691 12683 12701 12706
subst 12681 12683 12347 12689 12707
s 12346
= 1 12680
+ 12346 0
s 12711
+ 12349 0
s 12713
= 12714 198
add0 12346
law 12716
refl 12712
law 12718
subst 12715 12711 12346 12717 12719
addS 12346 0
law 12721
subst 12681 12712 12709 12720 12722
refl 12679
law 12724
subst 12710 12679 12709 12723 12725
= 745 198
= 647 1
* 4367 1
* 11365 5
= 12730 1
+ 55 345
+ 226 1478
= 12733 1
+ 1 345
+ 5 1478
= 12736 8
spec 4358 1 4359
refl 12735
law 12739
subst 12737 345 1172 12738 12740
+ 1 1478
= 12733 12742
refl 12732
law 12744
subst 12743 55 1 5117 12745
subst 12734 12735 12346 12741 12746
* 11365 1
+ 55 981
= 12748 12749
spec 11386 117 11387
spec 12750 1 12751
subst 12731 12732 12346 12747 12752
= 647 64
refl 392
law 12755
subst 12754 387 4367 12226 12756
subst 12728 12729 12346 12753 12757
refl 528
law 12759
subst 12727 392 12346 12758 12760
subst 12678 12709 12679 12726 12761
subst 12678 12679 12347 12708 12762
refl 530
law 12764
subst 12677 528 12347 12763 12765
subst 12345 12670 12348 12675 12766
subst 12345 12348 12277 12669 12767
refl 531
law 12769
subst 12344 530 12277 12768 12770
subst 11842 12278 11854 12343 12771
subst 11842 11854 535 12273 12772
gen 12773
gen 12774
gen 12775
gen 12776
mp 540 11839 12777
intro 12778
imp 507 10628
all 12780
imp 12781 89
all 12782
imp 12783 89
imp 209 12784
all 12785
spec 12785 1 1649
mp 97 12787 4804
intro 12788
imp 391 10628
all 12790
imp 12791 89
all 12792
imp 12793 89
imp 324 12794
imp 12785 12795
all 12796
imp 6736 518
all 12798
imp 12799 89
all 12800
imp 12801 89
imp 102 12802
ind 12785
s 3336
* 12805 1
* 246 0
s 12807
= 12806 12808
imp 12809 89
all 12810
imp 12811 89
imp 6736 12812
all 12813
spec 12800 0 1649
mp 12814 12815 6759
intro 12816
intro 12817
mp 12803 12804 12818
spec 9869 5 9870
mp 107 12820 9872
mp 324 12821 1649
mp 209 1649 12822
* 9351 17
s 12824
= 10638 12825
imp 12826 89
all 12827
imp 12828 89
imp 6304 12829
all 12830
imp 12831 89
all 12832
imp 12833 89
* 468 5
= 12835 10804
imp 12836 89
all 12837
imp 12838 89
imp 12839 89
all 12840
* 598 5
= 12842 10815
imp 12843 89
all 12844
imp 12845 89
imp 12846 89
all 12847
imp 12848 89
imp 1120 12849
imp 4012 12850
imp 9349 12851
imp 2519 12852
imp 3326 1756
imp 336 12854
all 12855
* 764 5
s 10840
= 12857 12858
imp 12859 89
all 12860
imp 12861 89
imp 12862 89
all 12863
imp 12864 89
imp 324 12865
imp 9476 12866
imp 12856 12867
imp 9395 12868
all 12869
= 303 603
imp 12871 89
all 12872
imp 12873 89
imp 452 2156
imp 336 12875
all 12876
* 797 5
* 8637 1
s 12879
= 12878 12880
imp 12881 89
all 12882
imp 12883 89
imp 12884 89
all 12885
imp 12886 89
imp 324 12887
imp 463 12888
imp 12877 12889
imp 12874 12890
all 12891
all 12892
spec 484 117 1649
spec 12893 17 12894
spec 12870 17 12895
spec 12853 5 12896
mp 448 12897 1649
mp 459 12898 1649
mp 4008 12899 4048
mp 819 12900 1649
* 10945 17
s 12902
= 10973 12903
imp 12904 89
all 12905
imp 12906 89
imp 6319 12907
all 12908
imp 12909 89
all 12910
imp 12911 89
= 7 868
imp 12913 89
all 12914
imp 12915 89
* 9620 1
* 9651 17
s 12918
= 12917 12919
imp 12920 89
all 12921
imp 12922 89
imp 12916 12923
all 12924
imp 12925 89
all 12926
imp 12927 89
* 132 12903
+ 12929 17
* 10945 12930
s 12931
= 10973 12932
imp 12933 89
all 12934
imp 12935 89
imp 6319 12936
all 12937
* 17 10804
+ 12939 1
spec 12926 12940 1649
* 797 1
= 12942 5
imp 12943 89
all 12944
imp 12945 89
s 11049
* 10687 12947
* 117 12947
+ 12949 5
* 9351 12950
s 12951
= 1 12932
* 10945 1
s 12954
* 132 12955
+ 12956 1
* 10945 12957
s 12958
* 10947 12955
= 12959 12960
* 9651 1
s 12962
* 5 12963
+ 12964 1
* 9651 12965
s 12966
* 9651 5
s 12968
* 12969 12963
= 12967 12970
all 12971
spec 495 9351 1649
spec 12972 117 12973
spec 12961 5 12974
refl 12952
law 12976
subst 12953 12952 12948 12975 12977
imp 1526 89
* 10947 12903
= 10973 12980
imp 12981 89
all 12982
imp 12983 89
* 9651 260
s 12985
= 12942 12986
imp 12987 89
all 12988
imp 12989 89
* 12986 5
= 12942 12991
imp 12992 89
all 12993
imp 12994 89
imp 12990 12995
= 10897 17
imp 12997 89
all 12998
imp 12999 89
= 10897 69
imp 13001 89
all 13002
imp 13003 89
imp 13000 13004
all 13005
* 198 596
s 13007
spec 356 13008 1649
spec 13006 10687 13009
spec 12996 12947 13010
= 12917 12986
imp 13012 89
all 13013
imp 13014 89
imp 2523 13015
spec 13016 1 1649
spec 215 1 1649
spec 214 132 13018
spec 222 1 1649
spec 221 132 13020
mp 6319 13021 1649
mp 8784 13019 13022
mp 12979 13023 1649
mp 1477 13017 13024
mp 10977 13011 13025
mp 12984 1649 13026
intro 13027
* 9651 117
s 13029
* 12986 13030
= 12917 13031
imp 13032 89
all 13033
imp 13034 89
subst 2324 1 132 1649 2326
* 868 769
s 13037
* 13038 1
= 13039 5
imp 13040 89
all 13041
imp 13042 89
* 12947 10687
= 1 12980
* 10947 1
* 1 10947
= 13046 13047
spec 66 10687 1649
spec 13048 12947 13049
refl 12948
law 13051
subst 13045 12948 13044 13050 13052
* 8607 1
= 13054 12903
imp 13055 89
all 13056
imp 13057 89
= 13039 13030
imp 13059 89
all 13060
imp 13061 89
* 13030 5
= 13039 13063
imp 13064 89
all 13065
imp 13066 89
imp 13062 13067
* 1543 802
s 13069
* 13070 1
= 13071 17
imp 13072 89
all 13073
imp 13074 89
= 13071 69
imp 13076 89
all 13077
imp 13078 89
imp 13075 13079
all 13080
spec 356 8578 1649
spec 13081 12947 13082
spec 13068 10687 13083
* 8578 17
= 13085 12947
spec 13056 17 1649
mp 13086 13087 1649
intro 13088
mp 13058 13084 13089
subst 13043 13044 12948 13053 13090
subst 13035 132 1 13036 13091
mp 12984 1649 13092
intro 13093
mp 12979 13028 13094
intro 13095
dne 13096
subst 12946 12948 12952 12978 13097
intro 13098
gen 13099
mp 12938 12941 13100
intro 13101
mp 12928 1649 13102
intro 13103
gen 13104
mp 12838 1649 13105
intro 13106
dne 13107
mp 12912 1649 13108
intro 13109
gen 13110
mp 12841 12901 13111
intro 13112
dne 13113
mp 12834 1649 13114
intro 13115
gen 13116
mp 12783 12823 13117
intro 13118
dne 13119
intro 13120
intro 13121
gen 13122
mp 12797 12819 13123
mp 12786 12789 13124
intro 13125
intro 13126
gen 13127
gen 13128
mp 527 12779 13129
intro 13130
s 153
* 17 13132
+ 13133 5
* 117 13134
s 13135
= 13136 1
* 17 17
* 5 13138
* 1 13139
+ 1377 3706
+ 13140 13141
+ 51 13142
s 437
* 13144 13132
= 1 13145
= 13145 1
+ 51 3706
+ 51 1377
* 13148 13149
+ 51 4354
+ 51 11843
* 13151 13152
= 13153 1
+ 13140 3706
+ 13149 13155
* 5 11847
+ 13157 4354
+ 13152 13158
= 13159 1
+ 1377 13155
+ 51 13161
+ 11843 13158
+ 51 13163
= 13164 303
+ 13157 1
+ 11843 13166
+ 11843 1
+ 13157 13168
= 13167 13169
+ 7711 8
+ 7711 1
+ 5 13172
= 13171 13173
all 13174
spec 34 1377 1649
spec 13175 13140 13176
spec 13170 3706 13177
refl 13162
law 13179
subst 13165 13161 13142 13178 13180
+ 13152 1
+ 51 13168
= 13182 13183
+ 5055 1
= 13185 12685
all 13186
spec 23 51 1649
spec 13187 1377 13188
spec 13184 13155 13189
subst 13160 13162 13143 13181 13190
* 51 13149
* 3706 13149
+ 13192 13193
* 51 13152
* 4354 13152
+ 13195 13196
= 13197 1
+ 13149 13193
+ 13152 13196
= 13200 13182
= 13196 1
+ 3706 13140
+ 4354 1
+ 1 4354
= 13204 13205
spec 15 3706 1649
spec 13206 13140 13207
* 3706 1377
+ 12156 13209
* 4354 51
* 4354 11843
+ 13211 13212
= 13213 1
+ 3706 13209
+ 4354 13212
= 13216 13204
= 13212 1
* 1 13138
* 5 13219
* 5 11846
* 17 13221
= 13222 1
* 64 13138
spec 12165 13138 12166
* 59 13138
* 69 11846
* 1 11846
= 13227 13228
= 70 1377
spec 66 5 1649
spec 13230 1 13231
refl 13226
law 13233
subst 13229 59 64 13232 13234
= 1 13227
* 153 1
* 117 59
= 13237 13238
all 13239
spec 86 5 1649
spec 13240 1 13241
spec 84 13138 13242
subst 13236 13226 13220 13243 13234
subst 13223 13226 13224 13235 13244
subst 13223 13224 13140 13225 13245
* 17 1377
* 5 13247
* 117 11843
* 17 13249
= 13250 70
= 13249 1
* 1377 17
* 11843 1
* 5 345
= 13254 13255
spec 85 17 7373
spec 13256 17 13257
* 70 17
* 153 117
= 13260 1172
refl 13259
law 13262
subst 13261 70 1377 2704 13263
= 1 13260
spec 12095 1 12096
spec 13239 17 13266
subst 13265 13259 13247 13267 13263
subst 13252 13259 13253 13264 13268
subst 13252 13253 13219 13258 13269
refl 13248
law 13271
subst 13251 13247 13219 13270 13272
* 17 345
= 12183 13274
spec 13240 17 13241
spec 13275 1377 13276
subst 13218 13248 13220 13273 13277
subst 13218 13220 13140 13246 13278
refl 13215
law 13280
subst 13217 13209 13140 13279 13281
+ 1 13212
= 13213 13283
spec 53 3706 1649
refl 13210
law 13286
subst 13284 12156 3706 13285 13287
subst 13214 13215 13203 13282 13288
* 4354 303
+ 13211 12183
= 13290 13291
* 5118 8
* 5118 5
+ 13294 12089
= 13293 13295
all 13296
spec 74 3706 1649
spec 13297 51 13298
spec 13292 1377 13299
subst 13202 13210 13203 13289 13300
subst 13202 13203 13155 13208 13301
refl 13199
law 13303
subst 13201 13193 13155 13302 13304
+ 1 13196
= 13197 13306
= 13195 1
* 51 51
* 51 1377
+ 13309 13310
* 51 11843
+ 13309 13312
= 13313 1
+ 51 13310
+ 51 13312
= 13316 303
spec 56 1377 1649
refl 13315
law 13319
subst 13317 13310 1377 13318 13320
+ 1 13312
= 13313 13322
spec 56 51 1649
refl 13311
law 13325
subst 13323 13309 51 13324 13326
subst 13314 13315 13149 13321 13327
* 51 303
+ 13309 55
= 13329 13330
spec 12654 51 12655
spec 13331 1377 13332
subst 13308 13311 13149 13328 13333
refl 13194
law 13335
subst 13307 13192 13149 13334 13336
subst 13198 13199 13156 13305 13337
* 13151 1
+ 55 12183
= 13339 13340
spec 11386 3706 11387
spec 13341 13149 13342
subst 13154 13194 13156 13338 13343
subst 13154 13156 13143 13191 13344
* 13148 486
* 13151 13132
= 13347 13339
= 13132 1
+ 1377 51
+ 1 11843
= 13168 13351
spec 15 1377 1649
spec 13352 51 13353
s 1377
+ 11843 51
= 1 13356
= 13356 1
s 2708
+ 11843 0
s 13360
= 13361 198
refl 13359
law 13363
subst 13362 2708 1377 2710 13364
addS 1377 0
law 13366
subst 13358 13359 13355 13365 13367
refl 13350
law 13369
subst 13357 13350 13355 13368 13370
= 13132 198
refl 486
law 13373
subst 13372 70 1377 2704 13374
subst 13349 13355 13350 13371 13375
subst 13349 13350 13149 13354 13376
refl 13346
law 13378
subst 13348 486 13149 13377 13379
* 1 13132
= 13145 13381
= 13144 1
+ 3706 51
spec 13206 51 13207
s 3706
+ 4354 51
= 1 13387
= 13387 1
+ 3706 0
s 13390
+ 4354 0
s 13392
= 13393 198
add0 3706
law 13395
refl 13391
law 13397
subst 13394 13390 3706 13396 13398
addS 3706 0
law 13400
subst 13389 13391 13386 13399 13401
refl 13384
law 13403
subst 13388 13384 13386 13402 13404
= 13144 198
spec 2702 5 2703
refl 491
law 13408
subst 13406 69 3706 13407 13409
subst 13383 13386 13384 13405 13410
subst 13383 13384 13148 13385 13411
refl 492
law 13413
subst 13382 491 13148 13412 13414
subst 13147 13346 13150 13380 13415
subst 13147 13150 13143 13345 13416
subst 13146 492 13143 13417 13414
+ 13142 51
+ 11843 4354
+ 13157 13420
+ 13421 51
= 13422 1
+ 51 13141
+ 13140 13424
+ 13157 303
+ 51 13166
= 13426 13427
* 17 11869
+ 13429 8
+ 13429 1
+ 5 13431
= 13430 13432
all 13433
spec 34 13140 1649
spec 13434 51 13435
spec 13428 13141 13436
+ 13141 51
+ 13140 13438
+ 13420 51
+ 13157 13440
= 13441 13166
= 13440 1
+ 1377 13148
+ 11843 303
= 13445 13183
spec 13175 51 13176
spec 13446 3706 13447
+ 1377 13384
+ 11843 13387
= 13450 13168
refl 13449
law 13452
subst 13451 13384 13148 13385 13453
+ 13420 1
+ 11843 13204
= 13455 13456
+ 7711 5
+ 13458 1
= 13459 13171
all 13460
spec 23 1377 1649
spec 13461 3706 13462
spec 13457 51 13463
subst 13443 13449 13444 13454 13464
subst 13443 13444 13424 13448 13465
refl 13439
law 13467
subst 13442 13438 13424 13466 13468
+ 13421 1
+ 13157 13455
= 13470 13471
+ 13429 5
+ 13473 1
= 13474 13430
all 13475
spec 23 13140 1649
spec 13476 13141 13477
spec 13472 51 13478
subst 13423 13439 13425 13469 13479
subst 13423 13425 13143 13437 13480
s 13142
= 1 13422
+ 13142 0
s 13484
+ 13421 0
s 13486
= 13487 198
add0 13142
law 13489
refl 13485
law 13491
subst 13488 13484 13142 13490 13492
addS 13142 0
law 13494
subst 13423 13485 13482 13493 13495
refl 13419
law 13497
subst 13483 13419 13482 13496 13498
= 13136 198
= 13135 1
* 1 3706
+ 13502 5
+ 1 13503
* 17 13504
* 5 4354
+ 13506 17
+ 5 13507
* 117 13508
= 13509 1
* 17 13503
+ 70 13511
* 117 13507
+ 153 13513
= 13514 1
+ 1377 13511
+ 11843 13513
= 13517 13168
= 13513 1
* 17 13502
+ 13520 69
* 117 13506
+ 13522 437
= 13523 1
+ 13140 69
+ 13157 437
= 13526 13166
refl 13525
law 13528
subst 13527 69 3706 13407 13529
+ 1 437
= 13523 13531
= 13522 1
* 17 3706
* 1 13534
* 5 12544
= 13536 59
= 12544 1
* 3706 17
spec 13275 17 13276
* 69 17
= 12550 1172
refl 13541
law 13543
subst 13542 69 3706 13407 13544
= 1 12550
* 437 1
* 117 70
= 13547 13548
spec 12095 5 12096
spec 13549 17 13550
subst 13546 13541 13534 13551 13544
subst 13538 13541 13539 13545 13552
subst 13538 13539 13139 13540 13553
refl 13535
law 13555
subst 13537 13534 13139 13554 13556
* 1377 3706
spec 13256 3706 13257
* 70 3706
* 153 4354
= 13561 11845
refl 13560
law 13563
subst 13562 70 1377 2704 13564
= 1 13561
spec 13239 3706 13266
subst 13566 13560 13520 13567 13564
subst 13533 13560 13558 13565 13568
subst 13533 13558 13535 13559 13569
subst 13533 13535 13140 13557 13570
refl 13521
law 13572
subst 13532 13520 13140 13571 13573
subst 13524 13525 13155 13530 13574
+ 13506 1
* 117 13576
+ 13522 345
= 13577 13578
spec 12062 13502 12063
spec 13579 5 13580
subst 13519 13521 13155 13575 13581
refl 13516
law 13583
subst 13518 13511 13155 13582 13584
+ 1 13513
= 13514 13586
refl 13512
law 13588
subst 13587 70 1377 2704 13589
subst 13515 13516 13161 13585 13590
spec 12062 1 12063
spec 11239 13503 13592
subst 13510 13512 13161 13591 13593
subst 13510 13161 13142 13178 13594
= 13135 345
= 13134 1
+ 13503 1
+ 13507 5
= 13599 1
+ 13502 13
+ 13506 8
+ 5 13576
= 13602 13603
* 17 5118
+ 13605 8
+ 13605 1
+ 5 13607
= 13606 13608
all 13609
spec 34 13502 1649
spec 13610 1 13611
spec 13604 5 13612
+ 13502 8
+ 13506 18
= 13615 13576
refl 13614
law 13617
subst 13616 8 13 11430 13618
+ 13507 1
+ 13506 25
= 13620 13621
+ 13605 5
+ 13623 1
= 13624 13606
all 13625
spec 23 13502 1649
spec 13626 5 13627
spec 13622 1 13628
subst 13600 13614 13601 13619 13629
subst 13600 13601 13504 13613 13630
= 13134 13
= 13133 1
* 5 13149
* 17 13152
= 13635 1
+ 5 13502
spec 5061 13502 5062
* 5 1377
+ 2330 13639
* 17 11843
+ 2328 13641
= 13642 1
+ 5 13639
+ 17 13641
= 13645 25
= 13641 1
* 64 17
spec 12165 17 12166
* 59 17
* 69 117
= 13651 1172
refl 13650
law 13653
subst 13652 59 64 13232 13654
= 1 13651
spec 84 17 13242
subst 13656 13650 13639 13657 13654
subst 13647 13650 13648 13655 13658
subst 13647 13648 13502 13649 13659
refl 13644
law 13661
subst 13646 13639 13502 13660 13662
+ 1 13641
= 13642 13664
refl 13640
law 13666
subst 13665 2330 5 2331 13667
subst 13643 13644 13637 13663 13668
spec 11255 1377 11256
subst 13636 13640 13637 13669 13670
subst 13636 13637 13503 13638 13671
= 13133 70
refl 487
law 13674
subst 13673 486 13149 13377 13675
subst 13633 13634 13503 13672 13676
refl 488
law 13678
subst 13632 487 13503 13677 13679
subst 13597 13598 13504 13631 13680
refl 489
law 13682
subst 13596 488 13504 13681 13683
subst 13501 13505 13142 13595 13684
refl 490
law 13686
subst 13500 489 13142 13685 13687
subst 13137 13482 13419 13499 13688
subst 13137 13419 13143 13481 13689
subst 13137 13143 492 13418 13690
gen 13691
gen 13692
gen 13693
mp 496 13131 13694
intro 13695
* 7957 5
* 8578 1
s 13698
= 13697 13699
imp 13700 89
all 13701
imp 13702 89
imp 13703 89
all 13704
imp 13705 89
= 58 260
imp 13707 89
all 13708
spec 9348 198 1649
spec 331 1 1649
mp 331 13710 13711
imp 714 191
imp 9212 13713
spec 6749 17 6750
spec 13714 117 13715
+ 198 5
= 13717 17
spec 505 5 1649
+ 6 17
= 13720 1
+ 51 13
+ 173 5
= 1 13723
= 13723 1
+ 4365 5
= 13726 1
+ 51 18
= 13728 303
refl 12685
law 13730
subst 13729 8 13 11430 13731
+ 4365 1
+ 51 25
= 13733 13734
spec 13187 5 13188
spec 13735 1 13736
subst 13727 12685 13722 13732 13737
= 13723 13
refl 7
law 13740
subst 13739 6 5055 5080 13741
subst 13725 13185 13722 13738 13742
subst 13724 7 13722 13743 13741
+ 303 5
spec 13187 1 13188
spec 13186 5 13746
= 13720 42
refl 13717
law 13749
subst 13748 198 303 6944 13750
subst 13721 13745 13722 13747 13751
subst 13721 13722 7 13744 13752
subst 13721 7 17 1649 13753
mp 13718 13719 13754
intro 13755
mp 507 13716 13756
mp 1674 13757 1649
mp 1120 13712 13758
* 9498 5
s 13054
= 13760 13761
imp 13762 89
all 13763
imp 13764 89
imp 13765 89
all 13766
imp 13767 89
* 7957 1
* 7956 7956
* 7956 13770
s 13771
= 13769 13772
imp 13773 89
all 13774
= 303 7956
imp 13776 89
all 13777
imp 13778 89
spec 435 464 1649
= 303 647
imp 13781 89
all 13782
imp 13783 89
imp 336 13784
imp 3277 13785
spec 343 173 1649
spec 13786 260 13787
mp 3273 13788 10783
mp 9395 13789 1649
mp 13779 13780 13790
* 642 769
s 13792
* 13793 5
s 13039
= 13794 13795
imp 13796 89
all 13797
imp 13798 89
imp 13799 89
all 13800
imp 13801 89
* 297 17
* 297 9497
* 13803 13804
+ 13805 5
* 9498 13806
= 13807 13761
imp 13808 89
all 13809
imp 13810 89
* 387 7956
* 1857 13812
+ 13813 1
spec 13800 13814 1649
* 7957 13814
* 8578 13813
s 13817
= 13816 13818
spec 13809 13813 1649
= 13807 1
* 7957 13813
+ 13822 13769
* 9498 13805
+ 13824 13760
= 13825 1
+ 13822 13772
* 9497 9497
* 9497 13828
s 13829
+ 13824 13830
= 13831 1
* 597 13813
s 13833
+ 13822 13834
* 8516 13805
s 13836
+ 13824 13837
= 13838 1
+ 7957 597
* 13840 13813
s 13841
+ 9498 8516
* 13843 13805
s 13844
* 1 13805
s 13846
= 13845 13847
= 1 8607
= 8607 1
+ 387 173
* 13851 596
s 13852
+ 297 387
* 13854 603
s 13855
= 13856 1
+ 7956 597
s 13858
= 1 13843
+ 9498 1
+ 9497 1
s 13862
= 13861 13863
spec 11 7956 1649
spec 13864 597 13865
refl 13840
law 13867
subst 13860 13840 13859 13866 13868
= 13856 198
* 13854 1
+ 650 392
= 13871 13872
+ 642 5
* 13874 1
+ 10088 59
= 13875 13876
all 13877
spec 80 387 1649
spec 13878 173 13879
spec 13873 596 13880
refl 13853
law 13882
subst 13870 13852 13858 13881 13883
subst 13857 13859 13840 13869 13884
s 5384
= 8607 13886
+ 387 17
s 13888
= 1 13854
addS 387 17
law 13891
refl 13851
law 13893
subst 13890 13851 13889 13892 13894
= 642 198
+ 297 117
= 1 13897
refl 13888
law 13899
subst 13898 13888 132 1649 13900
refl 297
law 13902
subst 13896 132 13888 13901 13903
subst 11393 13889 13851 13895 13904
refl 8578
law 13906
subst 13887 297 13851 13905 13907
subst 13850 13853 13840 13885 13908
subst 13849 8578 13840 13909 13907
refl 13842
law 13911
subst 13848 13840 8578 13910 13912
+ 13822 13833
s 13914
+ 13824 13836
s 13916
= 13917 198
= 1 13844
* 13843 1
* 9498 1
* 8516 1
+ 13921 13922
= 13920 13923
+ 13793 5
* 13925 1
* 13793 1
+ 13927 59
= 13926 13928
all 13929
spec 80 7957 1649
spec 13930 597 13931
spec 13924 13813 13932
refl 13841
law 13934
subst 13919 13841 13914 13933 13935
refl 13915
law 13937
subst 13918 13914 13841 13936 13938
addS 13822 13833
law 13940
subst 13839 13915 13842 13939 13941
subst 13839 13842 13818 13913 13942
+ 13824 198
= 13831 13944
= 1 13836
= 13836 1
* 173 1857
* 596 13812
* 13948 13949
* 603 13804
* 1 13951
= 13952 13829
* 387 13803
= 1 13954
= 13954 1
* 387 3348
* 387 17
* 297 13958
= 13959 650
refl 13957
law 13961
subst 13960 3348 596 1649 13962
+ 13506 11843
+ 3706 13964
+ 5 13965
= 1 13959
= 13959 1
+ 5 3706
* 4367 13969
* 11365 11849
= 13971 1
+ 13969 13964
+ 11849 1
+ 17 13204
= 13974 13975
spec 11131 3706 11132
spec 13976 13964 13977
* 51 13969
* 117 13969
+ 13979 13980
* 51 11849
* 132 11849
+ 13982 13983
= 13984 1
+ 13969 13980
+ 11849 13983
= 13987 13974
= 13983 1
+ 11843 13506
+ 1 7711
= 13172 13991
spec 15 11843 1649
spec 13992 13506 13993
* 117 3706
+ 153 13995
* 132 4354
+ 151 13997
= 13998 1
+ 11843 13995
+ 7711 13997
= 14001 13172
= 13997 1
* 5 437
* 17 1468
= 14005 70
refl 14004
law 14007
subst 14006 437 4354 4360 14008
* 11843 17
* 7711 1
* 17 981
= 14011 14012
spec 13240 117 13241
spec 14013 17 14014
* 153 17
* 151 117
= 14017 1172
refl 14016
law 14019
subst 14018 153 11843 12585 14020
= 1 14017
* 151 1
* 132 70
= 14023 14024
spec 12560 5 12561
spec 14025 17 14026
subst 14022 14016 13995 14027 14020
subst 14003 14016 14010 14021 14028
subst 14003 14010 14004 14015 14029
subst 14003 14004 13506 14009 14030
refl 14000
law 14032
subst 14002 13995 13506 14031 14033
+ 1 13997
= 13998 14035
refl 13996
law 14037
subst 14036 153 11843 12585 14038
subst 13999 14000 13990 14034 14039
* 132 25
+ 151 981
= 14041 14042
spec 4396 5 4397
spec 14043 3706 14044
subst 13989 13996 13990 14040 14045
subst 13989 13990 13964 13994 14046
refl 13986
law 14048
subst 13988 13980 13964 14047 14049
+ 1 13983
= 13984 14051
= 13982 1
* 51 3706
+ 226 14054
+ 4111 12630
= 14056 1
+ 5 14054
+ 17 12630
= 14059 25
spec 56 3706 1649
refl 14058
law 14062
subst 14060 14054 3706 14061 14063
+ 1 12630
= 14056 14065
refl 14055
law 14067
subst 14066 226 5 4140 14068
subst 14057 14058 13969 14064 14069
spec 12650 3706 12656
subst 14053 14055 13969 14070 14071
refl 13981
law 14073
subst 14052 13979 13969 14072 14074
subst 13985 13986 13973 14050 14075
spec 12750 13969 12751
subst 13972 13981 13973 14076 14077
subst 13972 13973 13966 13978 14078
* 4367 3348
* 11365 13958
= 14081 12748
= 13958 1
* 4365 5
* 4367 17
= 14085 1
+ 226 69
+ 4111 437
= 14088 1
+ 5 69
+ 17 437
= 14091 25
refl 14090
law 14093
subst 14092 69 3706 13407 14094
= 14088 13531
refl 14087
law 14097
subst 14096 226 5 4140 14098
subst 14089 14090 13969 14095 14099
= 12729 12732
spec 11386 17 11387
spec 14101 5 14102
subst 14086 14087 13969 14100 14103
= 13958 1377
refl 3348
law 14106
subst 14105 173 4365 4428 14107
subst 14083 14084 13969 14104 14108
refl 14080
law 14110
subst 14082 3348 13969 14109 14111
* 1 13958
= 13959 14113
subst 14114 387 4367 12226 13962
subst 13968 14080 13970 14112 14115
subst 13968 13970 13966 14079 14116
subst 13967 13957 13966 14117 13962
+ 5 11843
* 4365 14119
+ 17 7711
* 4367 14121
= 14122 1
+ 3706 13506
+ 14119 14124
+ 4354 13605
+ 14121 14126
= 14127 1
+ 11843 14124
+ 5 14129
+ 7711 14126
+ 17 14131
= 14132 25
= 14131 1
+ 3706 13990
+ 7711 13605
+ 4354 14136
= 14137 13204
refl 14135
law 14139
subst 14138 13990 13964 13994 14140
+ 7711 13204
+ 4354 13172
= 14142 14143
+ 876 8
+ 876 1
+ 5 14146
= 14145 14147
all 14148
spec 34 11843 1649
spec 14149 3706 14150
spec 14144 13506 14151
subst 14134 14135 13965 14141 14152
refl 14130
law 14154
subst 14133 14129 13965 14153 14155
+ 14121 1
+ 17 13172
= 14157 14158
spec 11131 11843 11132
spec 14159 14124 14160
subst 14128 14130 13966 14156 14161
* 51 14119
* 17 14119
+ 14163 14164
* 51 14121
* 117 14121
+ 14166 14167
= 14168 1
+ 14119 14164
+ 14121 14167
= 14171 14157
= 14167 1
+ 69 13641
* 117 7711
+ 437 14175
= 14176 1
+ 3706 13641
+ 4354 14175
= 14179 13204
= 14175 1
* 3706 117
spec 13275 117 13276
* 437 132
= 14184 2924
refl 13651
law 14186
subst 14185 69 3706 13407 14187
= 1 14184
spec 13549 117 13550
subst 14189 13651 13641 14190 14187
subst 14181 13651 14182 14188 14191
subst 14181 14182 13506 14183 14192
refl 14178
law 14194
subst 14180 13641 13506 14193 14195
+ 1 14175
= 14176 14197
refl 14174
law 14199
subst 14198 69 3706 13407 14200
subst 14177 14178 14124 14196 14201
* 117 25
+ 437 345
= 14203 14204
spec 12062 5 12063
spec 14205 11843 14206
subst 14173 14174 14124 14202 14207
refl 14170
law 14209
subst 14172 14164 14124 14208 14210
+ 1 14167
= 14168 14212
= 14166 1
+ 226 13312
* 51 7711
+ 4111 14216
= 14217 1
+ 5 13312
+ 17 14216
= 14220 25
spec 56 11843 1649
refl 14219
law 14223
subst 14221 13312 11843 14222 14224
+ 1 14216
= 14217 14226
refl 14215
law 14228
subst 14227 226 5 4140 14229
subst 14218 14219 14119 14225 14230
spec 12650 11843 12656
subst 14214 14215 14119 14231 14232
refl 14165
law 14234
subst 14213 14163 14119 14233 14235
subst 14169 14170 14125 14211 14236
spec 14101 14119 14102
subst 14123 14165 14125 14237 14238
subst 14123 14125 13966 14162 14239
* 4365 1857
* 4367 13803
= 14242 12729
= 13803 1
* 4367 5
* 11365 17
= 14246 1
+ 226 153
+ 4111 151
= 14249 1
+ 5 153
+ 17 151
= 14252 25
refl 14251
law 14254
subst 14253 153 11843 12585 14255
+ 1 151
= 14249 14257
refl 14248
law 14259
subst 14258 226 5 4140 14260
subst 14250 14251 14119 14256 14261
spec 12750 5 12751
subst 14247 14248 14119 14262 14263
= 13803 1377
refl 1857
law 14266
subst 14265 387 4367 12226 14267
subst 14244 14245 14119 14264 14268
refl 14241
law 14270
subst 14243 1857 14119 14269 14271
* 1 13803
= 13954 14273
refl 13948
law 14275
subst 14274 173 4365 4428 14276
subst 13956 14241 14120 14272 14277
subst 13956 14120 13966 14240 14278
subst 13956 13966 13957 14118 14279
subst 13956 13957 7956 13963 14280
subst 13955 13948 7956 14281 14276
* 9497 1
= 14283 13829
= 1 13951
= 13951 1
* 596 387
* 14287 7956
* 603 297
* 14289 9497
* 1 9497
= 14290 14291
spec 7364 387 7365
refl 14288
law 14294
subst 14292 14287 7956 14293 14295
= 1 14290
* 14289 1
* 603 650
= 14298 14299
spec 7390 387 7391
spec 14300 7956 14301
subst 14297 14288 13949 14302 14295
subst 14286 14288 13770 14296 14303
refl 13949
law 14305
subst 14285 13949 13770 14304 14306
refl 13771
law 14308
subst 14284 13770 13949 14307 14309
subst 13953 7956 13948 14282 14310
* 13803 1
* 8516 14312
* 13954 2088
= 14313 14314
* 8562 59
* 647 2215
= 14316 14317
all 14318
* 5656 59
* 942 70
= 14320 14321
all 14322
all 14323
spec 443 173 1649
spec 14324 596 14325
spec 14319 1857 14326
spec 14315 13812 14327
subst 13947 13950 13771 14311 14328
refl 13833
law 14330
subst 13946 13833 13771 14329 14331
refl 13827
law 14333
subst 13945 13771 13833 14332 14334
subst 13832 13835 13818 13943 14335
+ 13824 1
= 13825 14337
refl 13823
law 14339
subst 14338 13769 13772 1649 14340
subst 13826 13827 13818 14336 14341
+ 13805 1
* 9498 14343
+ 13824 13921
= 14344 14345
* 13793 8
+ 13794 13927
= 14347 14348
all 14349
spec 74 7957 1649
spec 14350 13813 14351
spec 14346 1 14352
subst 13821 13823 13818 14342 14353
mp 13819 13820 14354
intro 14355
mp 13811 13815 14356
intro 14357
mp 13802 1649 14358
intro 14359
gen 14360
mp 13775 13791 14361
intro 14362
dne 14363
mp 13768 1649 14364
intro 14365
gen 14366
mp 13709 13759 14367
intro 14368
dne 14369
mp 13706 1649 14370
intro 14371
gen 14372
mp 323 1649 14373
intro 14374
dne 14375
intro 14376
intro 14377
intro 14378
intro 14379
gen 14380
gen 14381
gen 14382
gen 14383
mp 485 13696 14384
intro 14385
* 1468 69
= 14387 1
* 117 83
* 117 69
* 132 14390
= 14391 1
* 117 12164
* 151 153
= 1 14394
spec 14025 70 14026
refl 439
law 14397
subst 14395 439 14393 14396 14398
= 14391 981
= 14390 1
* 17 153
= 1 14402
= 14402 1
= 14402 70
refl 12164
law 14406
subst 14405 70 1377 2704 14407
subst 14404 13639 13502 13660 14408
subst 14403 12164 13502 14409 14407
* 17 64
= 13995 1
* 1 69
= 14004 59
refl 14413
law 14415
subst 14414 69 3706 13407 14416
* 1377 5
spec 13256 5 13257
* 70 5
= 14016 1377
refl 14420
law 14422
subst 14421 70 1377 2704 14423
= 1 14016
spec 13239 5 13266
subst 14425 14420 14411 14426 14423
subst 14412 14420 14418 14424 14427
subst 14412 14418 14413 14419 14428
subst 14412 14413 13502 14417 14429
= 14390 345
refl 83
law 14432
subst 14431 59 64 13232 14433
subst 14401 14411 13502 14430 14434
subst 14401 13502 12164 14410 14435
refl 14389
law 14437
subst 14400 83 12164 14436 14438
subst 14392 14393 439 14399 14439
spec 12559 59 12562
subst 14388 14389 439 14440 14441
gen 14442
gen 14443
gen 14444
gen 14445
mp 444 14386 14446
intro 14447
* 17 13138
s 14449
= 3351 14450
imp 14451 89
all 14452
imp 14453 89
s 59
* 6 14455
= 14456 430
spec 14452 14455 1649
s 64
* 198 14459
* 1 1
* 1 14461
s 14462
= 14460 14463
* 6 5
s 14465
* 8196 14466
= 14467 1
+ 14461 14462
+ 14461 14469
+ 14461 14470
+ 1 14471
+ 1 14472
+ 1 14473
+ 51 14474
+ 51 14475
* 198 198
* 198 14477
s 14478
* 6 6
* 6 14480
s 14481
= 1 14482
= 14482 1
+ 14475 51
+ 428 429
+ 428 14486
+ 428 14487
+ 5 14488
+ 5 14489
+ 5 14490
+ 51 14491
+ 14492 51
= 14493 1
+ 14474 51
+ 51 14495
+ 14491 51
+ 51 14497
= 14498 303
= 14497 1
+ 51 14473
+ 1 14501
spec 12686 14473 12688
+ 14473 51
+ 1 14504
+ 14490 51
+ 5 14506
= 14507 8
= 14506 1
+ 51 14472
+ 1 14510
spec 12686 14472 12688
+ 14472 51
+ 1 14513
+ 14489 51
+ 5 14515
= 14516 8
= 14515 1
+ 51 14471
+ 1 14519
spec 12686 14471 12688
+ 14471 51
+ 1 14522
+ 14488 51
+ 5 14524
= 14525 8
= 14524 1
+ 51 14470
+ 14461 14528
+ 428 303
+ 428 1
+ 51 14531
= 14530 14532
+ 13138 8
+ 13138 1
+ 5 14535
= 14534 14536
all 14537
spec 34 14461 1649
spec 14538 51 14539
spec 14533 14470 14540
+ 14470 51
+ 14461 14542
+ 14487 51
+ 428 14544
= 14545 14531
= 14544 1
+ 51 14469
+ 14461 14548
spec 14533 14469 14540
+ 14469 51
+ 14461 14551
+ 14486 51
+ 428 14553
= 14554 14531
= 14553 1
+ 51 14462
+ 14461 14557
spec 14533 14462 14540
+ 14462 51
+ 14461 14560
+ 429 51
+ 428 14562
= 14563 14531
+ 429 1
+ 1 429
= 14565 14566
spec 15 14462 1649
spec 14567 51 14568
refl 14561
law 14570
subst 14564 14560 14557 14569 14571
+ 14486 1
+ 428 14565
= 14573 14574
+ 13138 5
+ 14576 1
= 14577 14534
all 14578
spec 23 14461 1649
spec 14579 14462 14580
spec 14575 51 14581
subst 14556 14561 14558 14572 14582
subst 14556 14558 14548 14559 14583
refl 14552
law 14585
subst 14555 14551 14548 14584 14586
+ 14487 1
+ 428 14573
= 14588 14589
spec 14579 14469 14580
spec 14590 51 14591
subst 14547 14552 14549 14587 14592
subst 14547 14549 14528 14550 14593
refl 14543
law 14595
subst 14546 14542 14528 14594 14596
+ 14488 1
+ 428 14588
= 14598 14599
spec 14579 14470 14580
spec 14600 51 14601
subst 14527 14543 14529 14597 14602
subst 14527 14529 14519 14541 14603
refl 14523
law 14605
subst 14526 14522 14519 14604 14606
+ 14489 1
+ 5 14598
= 14608 14609
spec 22 14471 11174
spec 14610 51 14611
subst 14518 14523 14520 14607 14612
subst 14518 14520 14510 14521 14613
refl 14514
law 14615
subst 14517 14513 14510 14614 14616
+ 14490 1
+ 5 14608
= 14618 14619
spec 22 14472 11174
spec 14620 51 14621
subst 14509 14514 14511 14617 14622
subst 14509 14511 14501 14512 14623
refl 14505
law 14625
subst 14508 14504 14501 14624 14626
+ 14491 1
+ 5 14618
= 14628 14629
spec 22 14473 11174
spec 14630 51 14631
subst 14500 14505 14502 14627 14632
subst 14500 14502 14475 14503 14633
refl 14496
law 14635
subst 14499 14495 14475 14634 14636
+ 14492 1
+ 51 14628
= 14638 14639
spec 13187 14474 13188
spec 14640 51 14641
subst 14494 14496 14476 14637 14642
s 14475
= 1 14493
+ 14475 0
s 14646
+ 14492 0
s 14648
= 14649 198
add0 14475
law 14651
refl 14647
law 14653
subst 14650 14646 14475 14652 14654
addS 14475 0
law 14656
subst 14494 14647 14644 14655 14657
refl 14485
law 14659
subst 14645 14485 14644 14658 14660
= 14482 198
= 14481 1
+ 1 14461
+ 1 14664
+ 51 14665
* 303 14666
+ 5 428
+ 5 14668
+ 51 14669
* 5055 14670
= 14671 1
+ 1 14470
+ 14666 14673
+ 5 14487
+ 14670 14675
= 14676 1
+ 14665 14673
+ 51 14678
+ 14669 14675
+ 51 14680
= 14681 303
= 14680 1
+ 14664 14673
+ 1 14684
+ 14668 14675
+ 5 14686
= 14687 8
= 14686 1
+ 14461 14673
+ 1 14690
+ 428 14675
+ 5 14692
= 14693 8
+ 428 8
+ 5 14531
= 14695 14696
spec 14538 1 14539
spec 14697 14470 14698
refl 14691
law 14700
subst 14694 14690 14472 14699 14701
+ 14668 1
= 14703 14696
spec 22 14461 11174
spec 14704 14673 14705
subst 14689 14691 14473 14702 14706
refl 14685
law 14708
subst 14688 14684 14473 14707 14709
+ 14669 1
+ 5 14703
= 14711 14712
spec 22 14664 11174
spec 14713 14673 14714
subst 14683 14685 14474 14710 14715
refl 14679
law 14717
subst 14682 14678 14474 14716 14718
+ 14670 1
+ 51 14711
= 14720 14721
spec 13187 14665 13188
spec 14722 14673 14723
subst 14677 14679 14475 14719 14724
* 51 14666
* 1 14666
+ 14726 14727
* 51 14670
* 5 14670
+ 14729 14730
= 14731 1
+ 14666 14727
+ 14670 14730
= 14734 14720
= 14730 1
* 1 14665
+ 52 14737
* 5 14669
+ 2330 14739
= 14740 1
+ 1 14737
+ 5 14739
= 14743 8
= 14739 1
* 1 14664
+ 14461 14746
* 5 14668
+ 428 14748
= 14749 14531
* 5 8
+ 428 59
= 14751 14752
spec 73 1 4733
spec 14753 14461 14754
refl 14747
law 14756
subst 14750 14746 14469 14755 14757
spec 14753 14664 14754
subst 14745 14747 14470 14758 14759
refl 14742
law 14761
subst 14744 14737 14470 14760 14762
+ 1 14739
= 14740 14764
refl 14738
law 14766
subst 14765 52 1 4720 14767
subst 14741 14742 14673 14763 14768
spec 4732 14665 4734
subst 14736 14738 14673 14769 14770
refl 14733
law 14772
subst 14735 14727 14673 14771 14773
+ 1 14730
= 14731 14775
= 14729 1
* 51 14665
+ 13309 14778
* 51 14669
+ 13309 14780
= 14781 1
+ 51 14778
+ 51 14780
= 14784 303
= 14780 1
* 51 14664
+ 55 14787
* 51 14668
+ 226 14789
= 14790 1
+ 1 14787
+ 5 14789
= 14793 8
= 14789 1
* 51 14461
+ 55 14796
* 51 428
+ 226 14798
= 14799 1
+ 1 14796
+ 5 14798
= 14802 8
spec 56 14461 1649
refl 14801
law 14805
subst 14803 14796 14461 14804 14806
+ 1 14798
= 14799 14808
refl 14797
law 14810
subst 14809 55 1 5117 14811
subst 14800 14801 14664 14807 14812
spec 12654 1 12655
spec 12653 14461 14814
subst 14795 14797 14664 14813 14815
refl 14792
law 14817
subst 14794 14787 14664 14816 14818
+ 1 14789
= 14790 14820
refl 14788
law 14822
subst 14821 55 1 5117 14823
subst 14791 14792 14665 14819 14824
spec 12653 14664 14814
subst 14786 14788 14665 14825 14826
refl 14783
law 14828
subst 14785 14778 14665 14827 14829
+ 1 14780
= 14781 14831
refl 14779
law 14833
subst 14832 13309 51 13324 14834
subst 14782 14783 14666 14830 14835
spec 13331 14665 13332
subst 14777 14779 14666 14836 14837
refl 14728
law 14839
subst 14776 14726 14666 14838 14840
subst 14732 14733 14674 14774 14841
spec 11386 1 11387
spec 11385 14666 14843
subst 14672 14728 14674 14842 14844
subst 14672 14674 14475 14725 14845
* 303 14477
* 5055 14480
= 14848 11383
= 14480 1
* 303 303
* 5055 5055
= 14852 1
+ 303 14664
spec 13186 14664 13746
* 1 303
+ 13329 14856
* 51 5055
* 5 5055
+ 14858 14859
= 14860 1
+ 303 14856
+ 5055 14859
= 14863 13185
= 14859 1
+ 52 14461
+ 2330 428
+ 1 428
= 14867 14868
refl 14866
law 14870
subst 14869 52 1 4720 14871
spec 4732 1 4734
subst 14865 14866 14664 14872 14873
refl 14862
law 14875
subst 14864 14856 14664 14874 14876
+ 1 14859
= 14860 14878
= 14858 1
+ 13309 226
= 14881 1
+ 51 55
+ 51 226
= 14884 303
refl 14883
law 14886
subst 14885 55 1 5117 14887
+ 1 226
= 14881 14889
refl 13330
law 14891
subst 14890 13309 51 13324 14892
subst 14882 14883 303 14888 14893
spec 13331 1 13332
subst 14880 13330 303 14894 14895
refl 14857
law 14897
subst 14879 13329 303 14896 14898
subst 14861 14862 14854 14877 14899
spec 11385 303 14843
subst 14853 14857 14854 14900 14901
subst 14853 14854 14666 14855 14902
* 303 198
* 5055 6
= 14905 11383
refl 14904
law 14907
subst 14906 198 303 6944 14908
* 1 6
= 14480 14910
refl 14477
law 14912
subst 14911 198 303 6944 14913
subst 14850 14904 14851 14909 14914
subst 14850 14851 14666 14903 14915
refl 14847
law 14917
subst 14849 14477 14666 14916 14918
* 1 14480
= 14481 14920
refl 14478
law 14922
subst 14921 198 303 6944 14923
subst 14663 14847 14667 14919 14924
subst 14663 14667 14475 14846 14925
refl 14479
law 14927
subst 14662 14478 14475 14926 14928
subst 14484 14644 14485 14661 14929
subst 14484 14485 14476 14643 14930
subst 14483 14479 14476 14931 14928
+ 51 303
+ 51 14664
* 14933 14934
+ 51 5055
+ 51 14668
* 14936 14937
= 14938 1
+ 1 14673
+ 51 14940
+ 14934 14941
+ 5 14675
+ 51 14943
+ 14937 14944
= 14945 1
+ 14664 14941
+ 51 14947
+ 14668 14944
+ 51 14949
= 14950 303
= 14949 1
+ 14461 14941
+ 1 14953
+ 428 14944
+ 5 14955
= 14956 8
= 14955 1
+ 14461 14940
+ 51 14959
+ 428 14943
+ 51 14961
= 14962 303
= 14961 1
spec 14697 14673 14698
subst 14964 14691 14473 14702 14965
refl 14960
law 14967
subst 14963 14959 14473 14966 14968
spec 14533 14940 14540
subst 14958 14960 14501 14969 14970
refl 14954
law 14972
subst 14957 14953 14501 14971 14973
spec 14704 14941 14705
subst 14952 14954 14502 14974 14975
subst 14952 14502 14475 14503 14976
refl 14948
law 14978
subst 14951 14947 14475 14977 14979
+ 14937 1
+ 51 14703
= 14981 14982
spec 13187 14664 13188
spec 14983 14941 14984
subst 14946 14948 14476 14980 14985
* 51 14934
* 303 14934
+ 14987 14988
* 51 14937
* 5055 14937
+ 14990 14991
= 14992 1
+ 14934 14988
+ 14937 14991
= 14995 14981
= 14991 1
+ 1 14469
+ 14934 14998
+ 5 14486
+ 14937 15000
= 15001 1
+ 14664 14998
+ 51 15003
+ 14668 15000
+ 51 15005
= 15006 303
= 15005 1
+ 14461 14998
+ 1 15009
+ 428 15000
+ 5 15011
= 15012 8
spec 14697 14469 14698
refl 15010
law 15015
subst 15013 15009 14673 15014 15016
spec 14704 14998 14705
subst 15008 15010 14940 15017 15018
refl 15004
law 15020
subst 15007 15003 14940 15019 15021
spec 14983 14998 14984
subst 15002 15004 14941 15022 15023
* 1 14934
+ 14987 15025
* 5 14937
+ 14990 15027
= 15028 1
+ 14934 15025
+ 14937 15027
= 15031 14981
= 15027 1
+ 52 14746
+ 2330 14748
= 15035 1
+ 1 14746
+ 5 14748
= 15038 8
refl 15037
law 15040
subst 15039 14746 14469 14755 15041
+ 1 14748
= 15035 15043
refl 15034
law 15045
subst 15044 52 1 4720 15046
subst 15036 15037 14998 15042 15047
spec 4732 14664 4734
subst 15033 15034 14998 15048 15049
refl 15030
law 15051
subst 15032 15025 14998 15050 15052
+ 1 15027
= 15028 15054
= 14990 1
+ 13309 14787
+ 13309 14789
= 15058 1
+ 51 14787
+ 51 14789
= 15061 303
refl 15060
law 15063
subst 15062 14787 14664 14816 15064
= 15058 14820
refl 15057
law 15067
subst 15066 13309 51 13324 15068
subst 15059 15060 14934 15065 15069
spec 13331 14664 13332
subst 15056 15057 14934 15070 15071
refl 15026
law 15073
subst 15055 14987 14934 15072 15074
subst 15029 15030 14999 15053 15075
spec 11385 14934 14843
subst 14997 15026 14999 15076 15077
subst 14997 14999 14941 15024 15078
refl 14994
law 15080
subst 14996 14988 14941 15079 15081
+ 1 14991
= 14992 15083
refl 14989
law 15085
subst 15084 14987 14934 15072 15086
subst 14993 14994 14942 15082 15087
* 14936 1
+ 55 11383
= 15089 15090
spec 11386 303 11387
spec 15091 14934 15092
subst 14939 14989 14942 15088 15093
subst 14939 14942 14476 14986 15094
* 198 1
s 15096
* 14933 15097
* 14936 14466
= 15099 15089
= 14466 1
+ 14664 51
+ 14668 51
= 15103 1
+ 51 14461
+ 1 15105
spec 12686 14461 12688
+ 14461 51
+ 1 15108
+ 428 51
+ 5 15110
= 15111 8
= 14531 14868
spec 15 14461 1649
spec 15113 51 15114
refl 15109
law 15116
subst 15112 15108 15105 15115 15117
spec 14704 51 14705
subst 15104 15109 15106 15118 15119
subst 15104 15106 14934 15107 15120
s 14664
= 1 15103
+ 14664 0
s 15124
+ 14668 0
s 15126
= 15127 198
add0 14664
law 15129
refl 15125
law 15131
subst 15128 15124 14664 15130 15132
addS 14664 0
law 15134
subst 15104 15125 15122 15133 15135
refl 15102
law 15137
subst 15123 15102 15122 15136 15138
= 14466 198
= 14465 1
* 303 1
* 5055 5
= 15143 1
+ 55 14461
+ 226 428
= 15146 14868
refl 15145
law 15148
subst 15147 55 1 5117 15149
spec 11385 1 14843
subst 15144 15145 14664 15150 15151
= 14465 64
refl 15096
law 15154
subst 15153 198 303 6944 15155
subst 15141 15142 14664 15152 15156
refl 15097
law 15158
subst 15140 15096 14664 15157 15159
subst 15101 15122 15102 15139 15160
subst 15101 15102 14934 15121 15161
refl 15098
law 15163
subst 15100 15097 14934 15162 15164
* 1 14466
= 14467 15166
s 198
= 8196 1
+ 303 51
+ 5055 51
= 15171 1
+ 51 6919
+ 51 5060
= 15174 303
refl 15173
law 15176
subst 15175 6919 303 6921 15177
spec 13186 51 13746
subst 15172 15173 14933 15178 15179
s 303
= 1 15171
+ 303 0
s 15183
+ 5055 0
s 15185
= 15186 198
add0 303
law 15188
refl 15184
law 15190
subst 15187 15183 303 15189 15191
addS 303 0
law 15193
subst 15172 15184 15181 15192 15194
refl 15170
law 15196
subst 15182 15170 15181 15195 15197
= 8196 198
refl 15168
law 15200
subst 15199 198 303 6944 15201
subst 15169 15181 15170 15198 15202
subst 15169 15170 14933 15180 15203
* 15168 15097
refl 15205
law 15206
subst 15167 15168 14933 15204 15207
subst 14468 15098 14935 15165 15208
subst 14468 14935 14476 15095 15209
subst 14468 14476 14479 14932 15210
subst 14464 198 5 6284 15211
mp 14457 14458 15212
intro 15213
mp 14454 1649 15214
intro 15215
gen 15216
mp 201 6277 15217
intro 15218
dne 15219
intro 15220
gen 15221
mp 436 14448 15222
intro 15223
spec 203 1 1649
mp 197 15225 6222
intro 15226
gen 15227
mp 427 15224 15228
intro 15229
imp 414 89
all 15231
= 9890 17
imp 15233 89
all 15234
imp 15235 89
imp 15236 89
imp 695 15237
imp 15238 89
imp 15239 89
all 15240
imp 15241 89
* 198 5
spec 404 15243 1649
spec 15242 17 15244
imp 703 89
all 15246
imp 15247 89
spec 15246 1 1649
imp 9897 703
* 465 1
+ 15251 5
= 15252 596
imp 15253 89
all 15254
imp 15255 89
imp 15256 89
imp 7676 15257
imp 15258 89
imp 15259 7685
all 15260
= 407 603
imp 15262 89
all 15263
imp 15264 89
imp 15265 89
imp 250 15266
imp 15267 89
= 603 252
imp 15269 89
all 15270
imp 15271 89
imp 15272 89
imp 250 15273
imp 15274 89
imp 15268 15275
all 15276
all 15277
spec 418 117 1649
spec 15278 17 15279
spec 15261 5 15280
spec 15250 1 15281
mp 414 15282 1649
mp 259 15249 15283
intro 15284
mp 15248 1649 15285
intro 15286
gen 15287
mp 15232 15245 15288
intro 15289
dne 15290
gen 15291
gen 15292
gen 15293
mp 425 15230 15294
intro 15295
mp 413 1649 10036
intro 15297
dne 15298
mp 250 1649 15299
mp 411 1649 1649
intro 15301
intro 15302
mp 413 1649 15303
intro 15304
dne 15305
spec 548 1 1649
= 1 10049
subst 15308 407 132 1649 10057
subst 3327 407 252 10058 15309
mp 253 15307 15310
intro 15311
mp 550 1649 15312
intro 15313
gen 15314
mp 410 15306 15315
intro 15316
dne 15317
mp 256 15300 15318
intro 15319
intro 15320
gen 15321
gen 15322
gen 15323
gen 15324
mp 419 15296 15325
intro 15326
= 393 173
imp 15328 89
all 15329
imp 15330 89
imp 15331 89
imp 391 15332
imp 15333 89
imp 15334 89
all 15335
imp 15336 89
imp 403 15337
all 15338
= 6289 0
imp 15340 89
all 15341
imp 15342 89
imp 15343 89
imp 6288 15344
imp 15345 89
imp 15346 89
all 15347
imp 15348 89
ind 403
+ 58 0
= 15351 0
imp 15352 89
all 15353
imp 15354 89
imp 15355 89
imp 331 15356
imp 15357 89
spec 15347 0 1649
mp 331 1649 13711
* 198 0
+ 15361 0
= 15362 0
spec 15353 0 1649
* 6 0
+ 15365 0
= 15366 1
mul0 198
law 15368
add0 15361
law 15370
subst 15367 15361 0 15369 15371
mp 15363 15364 15372
intro 15373
mp 15355 15360 15374
intro 15375
mp 15358 15359 15376
intro 15377
mp 15349 15350 15378
+ 650 5
= 15380 387
imp 15381 89
all 15382
imp 15383 89
imp 15384 89
imp 6304 15385
imp 15386 89
imp 15387 89
all 15388
imp 15389 89
mp 397 1649 1649
intro 15391
intro 15392
mp 399 1649 15393
intro 15394
dne 15395
+ 10088 5
= 15397 297
imp 15398 89
all 15399
imp 15400 89
imp 15401 89
imp 6319 15402
imp 15403 89
imp 15404 89
all 15405
imp 15406 89
= 6 387
imp 15408 89
= 7899 297
imp 15410 89
all 15411
imp 15412 89
+ 650 173
= 15414 387
imp 15415 89
all 15416
imp 15417 89
imp 15418 89
imp 15413 15419
imp 15420 89
spec 15405 6 1649
imp 5059 89
= 7904 5
imp 15424 89
all 15425
imp 15426 89
imp 15423 15427
imp 3489 15428
spec 215 6 1649
spec 15429 387 15430
mp 9228 15431 1649
mp 15409 15432 1649
mp 15413 1649 15433
+ 392 6
= 15435 173
spec 15416 1 1649
+ 647 173
= 15438 1
s 393
s 10079
= 15441 198
refl 15440
law 15443
subst 15442 393 17 1649 15444
addS 392 5
law 15446
subst 15439 15440 173 15445 15447
mp 15436 15437 15448
intro 15449
mp 15418 15434 15450
intro 15451
mp 15421 15422 15452
intro 15453
mp 15407 1649 15454
intro 15455
+ 650 0
= 15457 387
imp 15458 89
all 15459
imp 15460 89
imp 15461 89
imp 3277 15462
imp 15463 89
spec 15405 0 1649
spec 331 117 1649
mp 3277 1649 15466
* 387 198
+ 15468 0
= 15469 173
spec 15459 198 1649
+ 10502 0
= 15472 1
+ 392 387
= 10347 1
+ 64 1
+ 64 173
= 15476 15477
= 1 297
= 1 173
refl 6
law 15481
subst 15480 6 387 1649 15482
refl 387
law 15484
subst 15479 387 6 15483 15485
+ 58 6
refl 15487
law 15488
subst 15478 6 387 15486 15489
subst 15475 15435 173 15448 15490
mulS 387 1
law 15492
add0 15468
law 15494
subst 15473 15468 15474 15493 15495
subst 15473 15474 173 15491 15496
mp 15470 15471 15497
intro 15498
mp 15461 15467 15499
intro 15500
mp 15464 15465 15501
intro 15502
mp 15407 1649 15503
intro 15504
mp 15409 15456 15505
intro 15506
dne 15507
mp 15407 1649 15508
intro 15509
gen 15510
mp 396 15396 15511
intro 15512
dne 15513
intro 15514
mp 399 1649 10238
intro 15516
dne 15517
mp 391 15515 15518
mp 15390 1649 15519
intro 15520
gen 15521
mp 402 1649 15522
intro 15523
dne 15524
intro 15525
gen 15526
mp 15339 15379 15527
gen 15528
mp 405 15327 15529
intro 15530
= 8 387
imp 15532 89
all 15533
imp 15534 89
imp 15535 372
imp 336 15536
all 15537
imp 15538 376
imp 15539 89
imp 15540 89
imp 336 15541
imp 15542 89
imp 15543 89
all 15544
imp 15545 89
imp 384 15546
all 15547
= 8 0
imp 15549 89
all 15550
imp 15551 89
imp 15552 372
imp 336 15553
all 15554
imp 15555 205
imp 15556 89
imp 15557 89
imp 336 15558
imp 15559 89
imp 15560 89
all 15561
imp 15562 89
ind 384
= 59 173
imp 15565 89
all 15566
imp 15567 89
imp 15552 15568
imp 336 15569
all 15570
imp 107 89
imp 15571 15572
imp 15573 89
imp 15574 89
imp 331 15575
imp 15576 89
spec 15561 198 1649
= 303 0
imp 15579 89
all 15580
imp 15581 89
spec 186 0 1649
spec 2842 1 2843
spec 2841 0 15584
mp 336 15585 1649
mp 15552 15586 1649
mp 15582 15583 15587
intro 15588
dne 15589
intro 15590
intro 15591
gen 15592
mp 15571 1649 15593
mp 107 15594 9872
intro 15595
mp 15574 15360 15596
intro 15597
mp 15577 15578 15598
intro 15599
mp 15563 15564 15600
= 8 297
imp 15602 89
all 15603
imp 15604 89
imp 15605 372
imp 336 15606
all 15607
imp 15608 1743
imp 15609 89
imp 15610 89
imp 336 15611
imp 15612 89
imp 15613 89
all 15614
imp 15615 89
* 5 173
= 303 15617
imp 15618 89
all 15619
imp 15620 89
* 17 387
= 59 15622
imp 15623 89
all 15624
imp 15625 89
imp 15535 15626
imp 336 15627
all 15628
= 118 15617
imp 15630 89
all 15631
imp 15632 89
imp 15633 89
imp 15629 15634
imp 15635 89
imp 15636 89
imp 15621 15637
imp 15638 89
spec 15614 14910 1649
spec 342 6 2982
mp 336 15641 1649
spec 331 5 1649
mp 6242 15642 15643
mp 15621 1649 15644
imp 15480 89
= 70 117
imp 15647 89
all 15648
imp 15649 89
= 70 153
imp 15651 89
all 15652
imp 15653 89
imp 15650 15654
spec 356 1 1649
spec 355 5 15656
spec 15655 173 15657
imp 452 500
imp 336 15659
spec 15660 1 1649
mp 336 15661 1649
spec 221 17 13020
spec 214 173 13018
mp 15535 15664 1649
mp 15646 15665 1649
mp 391 15663 15666
mp 368 15662 15667
mp 372 15658 15668
mp 15626 1649 15669
intro 15670
= 64 15617
spec 15624 5 1649
= 1377 15622
subst 2324 1 173 1649 2326
* 1 387
= 392 15676
spec 66 173 1649
spec 15677 5 15678
subst 15674 173 1 15675 15679
mp 15672 15673 15680
intro 15681
mp 15626 1649 15682
intro 15683
mp 15646 15671 15684
intro 15685
dne 15686
intro 15687
intro 15688
gen 15689
mp 15629 1649 15690
= 8 15617
imp 15692 89
all 15693
imp 15694 89
spec 3940 1 3941
spec 4106 14910 15696
mp 126 15697 1649
spec 363 1 1649
spec 362 6 15699
mp 6242 15700 15643
mp 15695 15698 15701
mp 15633 15691 15702
intro 15703
mp 15636 15645 15704
intro 15705
mp 15639 15640 15706
intro 15707
intro 15708
mp 126 1649 1649
intro 15710
intro 15711
mp 377 1649 15712
intro 15713
dne 15714
mp 126 15709 15715
intro 15716
mp 375 1649 1649
intro 15718
intro 15719
mp 377 1649 15720
intro 15721
dne 15722
mp 375 15717 15723
intro 15724
mp 378 1649 1649
intro 15726
intro 15727
mp 380 1649 15728
intro 15729
dne 15730
mp 378 15725 15731
intro 15732
mp 380 1649 9190
intro 15734
dne 15735
mp 336 15733 15736
intro 15737
mp 381 15738 1649
mp 15616 1649 15739
intro 15740
gen 15741
mp 383 1649 15742
intro 15743
dne 15744
intro 15745
gen 15746
mp 15548 15601 15747
gen 15748
mp 386 15531 15749
intro 15750
+ 2328 1
= 15752 69
imp 15753 89
all 15754
imp 15755 89
= 25 2328
imp 15757 89
all 15758
imp 15759 89
= 3945 5
imp 15761 89
all 15762
imp 15763 89
imp 15764 126
imp 3953 15765
spec 4107 2330 4108
spec 15766 59 15767
= 5 2330
spec 4136 2330 4137
mp 15769 15770 2334
mp 15760 15768 15771
= 3945 153
imp 15773 89
all 15774
imp 15775 89
imp 336 15776
imp 4008 15777
= 152 1478
imp 15779 89
all 15780
imp 15781 89
imp 113 15782
imp 4012 15783
all 15784
= 2525 153
imp 15786 89
all 15787
imp 15788 89
imp 113 15789
imp 3322 15790
all 15791
all 15792
spec 162 5 1649
spec 15793 5 15794
spec 15785 51 15795
spec 15778 1 15796
mp 4171 15797 4198
mp 336 15798 1649
mp 15756 15772 15799
intro 15800
gen 15801
gen 15802
mp 364 15751 15803
intro 15804
= 981 437
imp 15806 89
all 15807
imp 15808 89
* 117 64
= 15810 69
spec 15807 64 1649
* 132 3706
= 15813 1
* 345 5
* 1478 17
= 15816 1377
refl 15815
law 15818
subst 15817 345 17 1649 15819
= 1 15816
spec 12560 1 12561
spec 12094 5 15822
subst 15821 15815 15810 15823 15819
subst 15814 15815 69 15820 15824
mp 15811 15812 15825
intro 15826
mp 15809 1649 15827
intro 15828
gen 15829
mp 348 1649 15830
intro 15831
dne 15832
intro 15833
gen 15834
gen 15835
gen 15836
mp 357 15805 15837
intro 15838
+ 13309 1
= 15840 69
imp 15841 89
all 15842
imp 15843 89
= 303 13309
imp 15845 89
all 15846
imp 15847 89
= 15840 5
imp 15849 89
all 15850
imp 15851 89
imp 15852 336
imp 15848 15853
spec 2842 13309 2843
spec 15854 59 15855
= 51 13309
imp 4074 336
spec 115 51 1649
spec 15858 13309 15859
= 1 13309
refl 13309
law 15862
subst 15861 13309 51 13324 15863
mp 15857 15860 15864
mp 15848 15856 15865
= 15840 153
imp 15867 89
all 15868
imp 15869 89
imp 336 15870
imp 577 15871
= 4112 1478
imp 15873 89
all 15874
imp 15875 89
imp 113 15876
imp 448 15877
all 15878
spec 4192 5 4193
spec 15879 51 15880
spec 15872 1 15881
mp 307 15882 1649
mp 336 15883 1649
mp 15844 15866 15884
intro 15885
intro 15886
gen 15887
gen 15888
mp 344 15839 15889
intro 15890
gen 6248
mp 332 15891 15892
intro 15893
imp 2324 89
spec 214 5 13018
imp 376 368
spec 211 5 1649
spec 15897 1 15898
mp 205 15899 1649
mp 209 15896 15900
spec 4136 1 4137
subst 2324 1 5 1649 2326
mp 109 15902 15903
mp 113 1649 15904
intro 15905
mp 15895 15901 15906
intro 15907
gen 15908
gen 15909
mp 327 15894 15910
intro 15911
+ 13803 1
= 15913 153
imp 15914 89
all 15915
imp 15916 89
= 309 13803
imp 15918 89
all 15919
imp 15920 89
s 3068
+ 15922 1
= 15923 8881
imp 15924 89
all 15925
imp 15926 89
+ 8881 1
= 15928 5
imp 15929 89
all 15930
imp 15931 89
= 15923 5
imp 15933 89
all 15934
imp 15935 89
imp 15932 15936
imp 15927 15937
* 596 132
s 15939
+ 15940 1
= 15941 17
imp 15942 89
all 15943
imp 15944 89
= 15941 5
imp 15946 89
all 15947
imp 15948 89
imp 113 15949
imp 15945 15950
all 15951
spec 130 13132 1649
spec 15952 1857 15953
spec 15938 70 15954
+ 151 51
+ 15956 1
= 15957 13803
imp 15958 89
all 15959
imp 15960 89
= 309 15956
imp 15962 89
all 15963
imp 15964 89
+ 3068 51
= 15923 15966
imp 15967 89
all 15968
imp 15969 89
+ 15966 1
= 15971 5
imp 15972 89
all 15973
imp 15974 89
imp 15975 15936
imp 15970 15976
+ 153 51
spec 15952 15978 15953
spec 15977 1857 15979
= 13132 15978
= 308 1
imp 15982 15936
spec 115 13132 1649
spec 15983 15978 15984
= 1 15956
= 15956 1
spec 13992 51 13993
= 15956 6919
refl 15978
law 15990
subst 15989 153 11843 12585 15991
subst 15987 13356 13152 15988 15992
subst 15986 15978 13152 15993 15991
s 11843
+ 7711 51
= 1 15996
= 15996 1
+ 7711 0
s 15999
= 16000 198
add0 11843
law 16002
refl 13361
law 16004
subst 16001 13360 11843 16003 16005
addS 11843 0
law 16007
subst 15998 13361 15995 16006 16008
refl 13356
law 16010
subst 15997 13356 15995 16009 16011
= 308 198
refl 13132
law 16014
subst 16013 153 11843 12585 16015
subst 15982 15995 13356 16012 16016
subst 15982 13356 13152 15988 16017
subst 15982 13152 15978 15994 16018
mp 15981 15985 16019
mp 15965 15980 16020
+ 151 17
+ 16022 1
= 16023 13803
imp 16024 89
all 16025
imp 16026 89
= 15957 16022
imp 16028 89
all 16029
imp 16030 89
+ 3068 117
= 15971 16032
imp 16033 89
all 16034
imp 16035 89
+ 16032 1
= 16037 5
imp 16038 89
all 16039
imp 16040 89
imp 16041 15975
imp 16036 16042
+ 15939 51
+ 16044 1
= 16045 17
imp 16046 89
all 16047
imp 16048 89
= 16045 5
imp 16050 89
all 16051
imp 16052 89
imp 113 16053
imp 16049 16054
all 16055
+ 153 5
spec 130 15978 1649
spec 16056 16057 16058
spec 16043 1857 16059
= 152 151
imp 16061 89
all 16062
imp 16063 89
= 3069 3068
imp 16065 89
all 16066
imp 16067 89
+ 3068 5
= 15971 16069
imp 16070 89
all 16071
imp 16072 89
imp 336 16073
imp 16068 16074
+ 15939 1
= 16076 15939
imp 16077 89
all 16078
imp 16079 89
+ 15939 17
+ 16081 1
+ 15939 5
= 16082 16083
imp 16084 89
all 16085
imp 16086 89
imp 113 16087
imp 16080 16088
all 16089
* 603 260
+ 16091 1
= 16092 117
imp 16093 89
all 16094
imp 16095 89
+ 16091 17
+ 16097 1
= 16098 140
imp 16099 89
all 16100
imp 16101 89
imp 113 16102
imp 16096 16103
all 16104
all 16105
spec 149 153 1649
spec 16106 153 16107
spec 16090 51 16108
spec 16075 5 16109
spec 97 153 1649
mp 16064 16110 16111
mp 307 16112 1649
mp 16031 16060 16113
= 16057 1857
= 16022 1
imp 16116 16041
spec 115 16057 1649
spec 16117 1857 16118
= 1 13803
subst 16120 1857 14119 14269 14267
+ 11843 5
spec 13992 5 13993
= 16022 42
refl 16057
law 16125
subst 16124 153 11843 12585 16126
subst 16116 16122 14119 16123 16127
subst 16116 14119 1857 16121 16128
mp 16115 16119 16129
mp 16027 16114 16130
mp 15961 16021 16131
mp 15921 15955 16132
= 1976 132
imp 16134 89
all 16135
imp 16136 89
= 15928 1478
imp 16138 89
all 16139
imp 16140 89
imp 126 16141
imp 16137 16142
= 3409 260
imp 16144 89
all 16145
imp 16146 89
= 10457 2538
imp 16148 89
all 16149
imp 16150 89
imp 113 16151
imp 16147 16152
all 16153
= 1703 117
imp 16155 89
all 16156
imp 16157 89
= 10529 153
imp 16159 89
all 16160
imp 16161 89
imp 113 16162
imp 16158 16163
all 16164
all 16165
spec 162 387 1649
spec 16166 17 16167
spec 16154 5 16168
spec 16143 1 16169
mp 302 16170 1649
mp 113 16171 1649
mp 15917 16133 16172
intro 16173
intro 16174
intro 16175
gen 16176
gen 16177
gen 16178
gen 16179
mp 320 15912 16180
intro 16181
= 51 233
imp 16183 89
all 16184
imp 16185 89
imp 16186 89
imp 231 16187
imp 16188 89
= 51 252
imp 16190 89
all 16191
imp 16192 89
imp 16193 89
imp 250 16194
imp 16195 89
s 4436
+ 16197 1
= 16198 266
imp 16199 89
all 16200
imp 16201 89
+ 271 4436
= 51 16203
imp 16204 89
all 16205
imp 16206 89
imp 16207 89
imp 16202 16208
imp 16209 89
imp 16196 16210
imp 244 16211
all 16212
all 16213
imp 16189 89
imp 16214 16215
imp 16216 89
imp 16217 89
imp 16189 16218
imp 16219 89
imp 16220 89
all 16221
imp 16222 89
spec 293 51 1649
s 13309
= 225 16225
imp 16226 89
all 16227
imp 16228 89
* 1 16225
+ 16230 51
= 51 16231
imp 16232 89
all 16233
imp 16234 89
imp 16235 89
imp 16229 16236
imp 16237 89
* 173 51
s 16239
= 7 16240
imp 16241 89
all 16242
imp 16243 89
* 1 16240
+ 16245 5
= 51 16246
imp 16247 89
all 16248
imp 16249 89
imp 16250 89
imp 16244 16251
imp 16252 89
+ 15995 1
* 264 51
s 16255
= 16254 16256
imp 16257 89
all 16258
imp 16259 89
* 1 16256
+ 16261 11843
= 51 16262
imp 16263 89
all 16264
imp 16265 89
imp 16266 89
imp 16260 16267
imp 16268 89
imp 16253 16269
imp 244 16270
all 16271
all 16272
imp 16238 89
imp 16273 16274
imp 16275 89
imp 16276 89
imp 16238 16277
imp 16278 89
spec 16221 51 1649
+ 224 0
= 16281 16225
spec 16227 0 1649
= 16281 1
= 1 16225
= 16225 1
= 16225 198
refl 16225
law 16288
subst 16287 13309 51 13324 16289
subst 16286 224 4710 4753 16290
subst 16285 16225 4710 16291 16289
+ 4710 0
add0 4710
law 16294
= 16281 2711
refl 16281
law 16297
subst 16296 224 4710 4753 16298
subst 16284 16293 4710 16295 16299
subst 16284 4710 16225 16292 16300
mp 16282 16283 16301
intro 16302
mp 16229 1649 16303
* 0 16225
+ 16305 51
= 51 16306
spec 16233 0 1649
= 1 16306
= 16306 1
+ 0 51
spec 3 51 1649
= 16306 6919
= 16305 1
* 0 4710
spec 49 4710 1649
= 16305 48
refl 16305
law 16318
subst 16317 16225 4710 16291 16319
subst 16314 16315 0 16316 16320
refl 16306
law 16322
subst 16313 16305 0 16321 16323
subst 16310 16311 51 16312 16324
subst 16309 16306 51 16325 16323
mp 16307 16308 16326
intro 16327
mp 16235 16304 16328
intro 16329
mp 16238 1649 16330
mp 16273 1649 9280
mp 16238 16332 16330
intro 16333
mp 16276 16331 16334
intro 16335
mp 16279 16280 16336
intro 16337
mp 16223 16224 16338
intro 16339
gen 16340
mp 296 16182 16341
intro 16342
+ 4404 1
= 16344 5060
imp 16345 89
all 16346
imp 16347 89
= 11931 18
imp 16349 89
all 16350
imp 16351 89
imp 16352 4104
all 16353
spec 171 5 1649
spec 16354 1 16355
spec 169 51 16356
= 174 5060
imp 16358 89
all 16359
imp 16360 89
= 16344 173
imp 16362 89
all 16363
imp 16364 89
+ 4409 1
= 16366 387
imp 16367 89
all 16368
imp 16369 89
= 16366 5
imp 16371 89
all 16372
imp 16373 89
imp 3489 16374
imp 16370 16375
+ 11394 1
= 16377 17
imp 16378 89
all 16379
imp 16380 89
= 16377 5
imp 16382 89
all 16383
imp 16384 89
imp 113 16385
imp 16381 16386
all 16387
spec 130 5060 1649
spec 16388 6 16389
spec 16376 6919 16390
= 5060 6
imp 5065 16374
spec 115 5060 1649
spec 16393 6 16394
subst 15480 6 5055 5080 15482
subst 5065 5055 6 16396 5063
mp 16392 16395 16397
mp 16365 16391 16398
= 7 5060
imp 16400 89
all 16401
imp 16402 89
imp 191 3489
imp 3335 16404
spec 5851 198 5852
spec 16405 6919 16406
mp 178 16407 1649
= 198 6919
spec 6914 6919 6915
subst 6922 6919 303 6921 6935
subst 6913 303 6919 16411 6944
mp 16409 16410 16412
mp 16403 16408 16413
mp 16361 16399 16414
mp 16348 16357 16415
intro 16416
gen 16417
gen 16418
mp 223 16343 16419
intro 16420
spec 5851 1 5852
spec 6748 5 16422
spec 8183 1 8184
mp 113 16424 1649
mp 192 16425 1649
mp 191 16423 16426
mp 209 16427 1649
mp 9261 9262 16428
intro 16429
dne 16430
intro 16431
intro 16432
gen 16433
gen 16434
mp 220 16421 16435
intro 16436
mp 197 15225 1649
spec 300 1 1649
+ 297 5
= 16440 1
= 1 138
refl 140
law 16443
subst 16442 140 17 1649 16444
subst 1304 17 140 16445 4081
= 16440 133
+ 51 4405
+ 117 198
+ 132 6
= 1 16450
= 16450 1
+ 117 303
+ 132 5055
= 16454 1
+ 51 118
+ 51 8855
= 16457 303
spec 4371 1 4372
refl 16456
law 16460
subst 16458 118 4405 16459 16461
+ 132 303
+ 51 133
= 16463 16464
spec 11628 51 11629
spec 16465 1 16466
subst 16455 16456 16448 16462 16467
= 16450 133
refl 16449
law 16470
subst 16469 198 303 6944 16471
subst 16452 16453 16448 16468 16472
subst 16451 16449 16448 16473 16471
+ 4367 1
+ 11365 5
= 16476 1
+ 11365 1
= 16478 16464
spec 13187 117 13188
spec 16479 1 16480
subst 16477 16456 16448 16462 16481
= 16440 13
refl 744
law 16484
subst 16483 387 4367 12226 16485
subst 16441 16475 16448 16482 16486
subst 16441 16448 16449 16474 16487
subst 16447 198 5 6284 16488
subst 16441 140 17 16446 16489
mp 6743 16439 16490
intro 16491
mp 302 1649 16492
intro 16493
gen 16494
mp 201 16438 16495
intro 16496
dne 16497
mp 6746 1649 16498
intro 16499
= 117 118
= 1 4414
refl 4412
law 16503
subst 16502 4412 17 4418 16504
subst 16501 0 1 6220 16505
subst 3100 25 5 1649 16506
mp 37 1649 16507
intro 16508
dne 16509
mp 6746 1649 16510
intro 16511
mp 197 16500 16512
intro 16513
dne 16514
mp 6746 1649 16515
intro 16516
gen 16517
mp 112 1649 16518
intro 16519
dne 16520
intro 16521
intro 16522
gen 16523
gen 16524
mp 216 16437 16525
intro 16526
imp 191 89
= 8 173
imp 16529 89
all 16530
imp 16531 89
imp 16528 16532
all 16533
imp 211 16534
all 16535
imp 102 89
imp 16537 15552
all 16538
ind 211
mp 102 1649 4286
intro 16541
dne 16542
intro 16543
gen 16544
mp 16539 16540 16545
= 25 387
imp 16547 89
all 16548
imp 16549 89
spec 180 1 1649
spec 179 17 16551
imp 1743 452
spec 16553 1 1649
imp 714 3306
spec 180 17 1649
spec 16555 1 16556
mp 126 16557 1649
subst 3281 198 5 6284 16558
mp 6746 1649 16559
intro 16560
mp 376 16554 16561
mp 368 16552 16562
subst 15605 198 5 6284 16563
mp 16550 1649 16564
intro 16565
gen 16566
mp 201 16438 16567
intro 16568
dne 16569
mp 16532 1649 16570
intro 16571
spec 102 6 1649
subst 15535 0 1 6220 16573
mp 16532 1649 16574
intro 16575
mp 197 16572 16576
intro 16577
dne 16578
intro 16579
gen 16580
intro 16581
gen 16582
mp 16536 16546 16583
mp 212 16527 16584
intro 16585
= 198 0
imp 16587 89
= 6 198
imp 16589 89
all 16590
imp 16591 89
imp 16588 16592
imp 203 16593
all 16594
imp 6199 89
= 0 198
imp 16597 89
all 16598
imp 16599 89
imp 16596 16600
ind 203
mp 6199 1649 2343
intro 16603
dne 16604
intro 16605
mp 16601 16602 16606
= 198 198
spec 16590 1 1649
refl 198
law 16610
mp 16608 16609 16611
intro 16612
intro 16613
intro 16614
gen 16615
mp 16595 16607 16616
mp 204 16586 16617
intro 16618
mp 191 16423 1649
spec 114 5 4289
subst 1012 5 1 1649 2724
mp 2324 16621 16622
mp 209 16620 16623
mp 9261 9262 16624
intro 16625
intro 16626
gen 16627
gen 16628
mp 195 16619 16629
intro 16630
nz 1
law 16632
+ 5 198
= 16634 5066
+ 1 6
= 16636 2711
= 6 0
imp 16637 16638
+ 1 173
= 16640 13
= 173 5
imp 16641 16642
all 16643
spec 46 198 1649
spec 16644 0 16645
spec 16639 5 16646
+ 17 6
= 16648 1
= 1 4412
refl 5066
law 16651
subst 16650 5066 5 5070 16652
subst 13725 5 5066 16653 1649
+ 17 5055
= 16655 1
+ 17 303
= 16657 13734
spec 11472 51 11473
spec 16658 1 16659
subst 16656 12685 13722 13732 16660
= 16648 25
refl 16634
law 16663
subst 16662 198 303 6944 16664
subst 16649 12684 13722 16661 16665
subst 16649 13722 7 13744 16666
subst 16649 7 5066 16654 16667
mp 16635 16647 16668
mp 16587 16633 16669
mp 89 1649 16670
intro 16671
gen 16672
mp 184 1649 16673
intro 16674
dne 16675
intro 16676
gen 16677
mp 187 16631 16678
intro 16679
spec 3333 1 1649
+ 387 5
= 16682 198
= 1 140
refl 25
law 16685
subst 16684 25 5 1649 16686
subst 1012 5 25 16687 2724
= 16682 1
+ 51 42
s 25
s 140
= 1 16692
= 16692 1
+ 42 51
+ 5 117
+ 16696 51
= 16697 1
+ 1 4365
spec 12686 17 12688
+ 1 4404
+ 5 4409
= 16702 8
refl 16701
law 16704
subst 16703 4404 4365 4408 16705
+ 16696 1
= 16707 11470
spec 22 17 11174
spec 16708 51 16709
subst 16698 16701 16699 16706 16710
subst 16698 16699 16690 16700 16711
s 42
= 1 16697
+ 42 0
s 16715
+ 16696 0
s 16717
= 16718 198
add0 42
law 16720
refl 16716
law 16722
subst 16719 16715 42 16721 16723
addS 42 0
law 16725
subst 16698 16716 16713 16724 16726
refl 16695
law 16728
subst 16714 16695 16713 16727 16729
= 16692 198
spec 4406 1 4407
refl 16691
law 16733
subst 16731 25 42 16732 16734
subst 16694 16713 16695 16730 16735
subst 16694 16695 16690 16712 16736
subst 16693 16691 16690 16737 16734
+ 4367 5
= 16739 1
+ 51 140
= 16741 303
refl 13734
law 16743
subst 16742 25 42 16732 16744
= 16475 16456
spec 13187 17 13188
spec 16746 1 16747
subst 16740 13734 16690 16745 16748
= 16682 13
refl 174
law 16751
subst 16750 173 4365 4428 16752
subst 16689 13733 16690 16749 16753
subst 16689 16690 16691 16738 16754
subst 16683 25 5 16688 16755
mp 175 16681 16756
intro 16757
mp 3335 1649 16758
intro 16759
gen 16760
mp 112 1649 16761
intro 16762
dne 16763
intro 16764
gen 16765
gen 16766
mp 181 16680 16767
intro 16768
spec 135 1 1649
+ 118 5
= 16771 18
= 11931 118
= 8855 117
imp 16773 16774
= 8732 8
= 8731 5
imp 16776 16777
all 16778
spec 40 118 1649
spec 16779 17 16780
spec 16775 5 16781
+ 8855 17
= 16783 1
+ 1 16696
+ 138 5
= 1 16786
= 16786 1
+ 17 132
+ 16789 5
= 16790 1
+ 5 4405
spec 32 117 11488
+ 17 8855
= 16794 25
refl 11470
law 16796
subst 16795 118 4405 16459 16797
+ 16789 1
+ 17 133
= 16799 16800
spec 11131 117 11132
spec 16801 1 16802
subst 16791 11470 16792 16798 16803
subst 16791 16792 16785 16793 16804
= 16786 13
spec 4371 5 4372
refl 164
law 16808
subst 16806 140 16696 16807 16809
subst 16788 16707 16785 16805 16810
subst 16787 164 16785 16811 16809
+ 4405 5
+ 5 132
+ 16814 17
= 16815 1
+ 1 140
+ 5 138
= 16818 8
refl 16817
law 16820
subst 16819 140 16696 16807 16821
+ 16814 1
= 16823 11637
spec 22 117 11174
spec 16824 5 16825
subst 16816 16817 16785 16822 16826
= 16783 42
refl 16771
law 16829
subst 16828 118 4405 16459 16830
subst 16784 16813 16785 16827 16831
subst 16784 16785 164 16812 16832
subst 16784 164 18 1649 16833
mp 16772 16782 16834
mp 119 16770 16835
intro 16836
mp 137 1649 16837
intro 16838
gen 16839
mp 167 1649 16840
intro 16841
dne 16842
intro 16843
gen 16844
gen 16845
gen 16846
mp 172 16769 16847
intro 16848
= 3069 151
imp 16850 89
all 16851
imp 16852 89
= 16076 3068
imp 16854 89
all 16855
imp 16856 89
+ 11843 981
+ 3068 16858
= 16859 151
spec 16855 16858 1649
+ 7711 64
+ 15939 16862
= 16863 1172
= 1 11019
refl 559
law 16866
subst 16865 559 132 1649 16867
subst 1732 132 559 16868 3457
* 11019 5
+ 7711 16870
+ 15939 16871
* 11019 1
= 16872 16873
= 1 8855
refl 118
law 16876
subst 16875 118 17 1649 16877
subst 1304 17 118 16878 4081
= 16872 1
+ 11843 876
+ 2961 16881
+ 64 16882
* 559 118
* 11019 8855
= 1 16885
= 16885 1
+ 5 260
* 16888 4405
+ 17 596
* 16890 16814
= 16891 1
+ 64 11843
+ 2961 876
+ 16893 16894
+ 3706 7711
+ 1184 7619
+ 16896 16897
= 16898 1
+ 11843 16894
+ 64 16900
+ 7711 16897
+ 3706 16902
= 16903 11882
+ 7711 11101
+ 1184 13172
= 16905 16906
spec 14149 2961 14150
spec 16907 876 16908
refl 16901
law 16910
subst 16904 16900 16882 16909 16911
+ 16896 1
+ 3706 13172
= 16913 16914
spec 11998 11843 11999
spec 16915 16894 16916
subst 16899 16901 16883 16912 16917
* 5 4405
* 260 4405
+ 16919 16920
* 17 16814
* 596 16814
+ 16922 16923
= 16924 1
+ 16893 16920
+ 16896 16923
= 16927 16913
= 16923 1
+ 1389 3068
+ 3093 15939
= 16931 1
+ 2961 3068
+ 1184 15939
= 16934 11101
spec 11701 117 11702
refl 16933
law 16937
subst 16935 3068 876 16936 16938
+ 1 15939
= 16931 16940
refl 16930
law 16942
subst 16941 1389 2961 11703 16943
subst 16932 16933 16894 16939 16944
* 596 8
+ 3093 1950
= 16946 16947
* 603 8
+ 3121 2088
= 16949 16950
all 16951
spec 74 260 1649
spec 16952 1 16953
spec 16948 117 16954
subst 16929 16930 16894 16945 16955
refl 16926
law 16957
subst 16928 16920 16894 16956 16958
+ 1 16923
= 16924 16960
= 16922 1
+ 59 11843
+ 69 7711
= 16964 13991
refl 16963
law 16966
subst 16965 59 64 13232 16967
spec 11240 1 11241
spec 72 117 16969
subst 16962 16963 16893 16968 16970
refl 16921
law 16972
subst 16961 16919 16893 16971 16973
subst 16925 16926 16895 16959 16974
* 16890 1
+ 70 1950
= 16976 16977
* 140 1
+ 345 59
= 16979 16980
all 16981
spec 80 5 1649
spec 16982 260 16983
spec 16978 4405 16984
subst 16892 16921 16895 16975 16985
subst 16892 16895 16883 16918 16986
* 16888 118
* 16890 8855
= 16989 16976
refl 16988
law 16991
subst 16990 118 4405 16459 16992
* 1 8855
= 16885 16994
spec 11327 5 11328
refl 16884
law 16997
subst 16995 559 16888 16996 16998
subst 16887 16988 16889 16993 16999
subst 16887 16889 16883 16987 17000
subst 16886 16884 16883 17001 16998
+ 2961 11843
+ 64 17003
+ 876 17004
+ 1184 7711
+ 3706 17006
+ 7619 17007
= 17008 1
+ 876 17003
+ 64 17010
+ 7619 17006
+ 3706 17012
= 17013 11882
= 17012 1
+ 876 11843
+ 2961 17016
+ 7619 7711
+ 1184 17018
= 17019 11101
+ 7619 1
+ 1 7619
= 17021 17022
spec 15 876 1649
spec 17023 11843 17024
refl 17017
law 17026
subst 17020 17016 16881 17025 17027
+ 7619 11101
+ 1184 17021
= 17029 17030
+ 7646 8
+ 7646 1
+ 5 17033
= 17032 17034
all 17035
spec 34 876 1649
spec 17036 2961 17037
spec 17031 11843 17038
subst 17015 17017 16882 17028 17039
refl 17011
law 17041
subst 17014 17010 16882 17040 17042
+ 7619 11882
+ 3706 17021
= 17044 17045
spec 17036 64 17037
spec 17046 17003 17047
subst 17009 17011 16883 17043 17048
* 559 1
+ 11843 17050
+ 876 17051
+ 7619 16871
= 17053 17021
= 16871 1
+ 64 2961
+ 11843 17056
+ 3706 1184
+ 7711 17058
= 17059 1
+ 11843 2961
+ 64 17061
+ 7711 1184
+ 3706 17063
= 17064 11882
spec 13992 2961 13993
refl 17062
law 17067
subst 17065 17061 17003 17066 17068
+ 7711 11882
= 17070 16914
spec 14149 64 14150
spec 17071 2961 17072
subst 17060 17062 17004 17069 17073
= 16871 13172
= 16870 1
* 16888 1
* 16890 5
= 17078 1
+ 59 1389
+ 69 3093
= 17081 1
+ 64 1389
+ 3706 3093
= 17084 11882
refl 17083
law 17086
subst 17085 1389 2961 11703 17087
= 17081 11707
refl 17080
law 17090
subst 17089 59 64 13232 17091
subst 17082 17083 17056 17088 17092
spec 16978 1 16984
subst 17079 17080 17056 17093 17094
= 16870 64
refl 17050
law 17097
subst 17096 559 16888 16996 17098
subst 17076 17077 17056 17095 17099
refl 17051
law 17101
subst 17075 17050 17056 17100 17102
subst 17055 17057 17004 17074 17103
refl 17052
law 17105
subst 17054 17051 17004 17104 17106
+ 1 16871
= 16872 17108
+ 3068 17051
refl 17110
law 17111
subst 17109 3068 876 16936 17112
subst 16880 17052 17005 17107 17113
subst 16880 17005 16883 17049 17114
subst 16880 16883 16884 17002 17115
subst 16874 118 17 16879 17116
subst 16864 559 132 16869 17117
mp 16860 16861 17118
intro 17119
mp 16857 1649 17120
intro 17121
gen 17122
mp 121 1649 17123
intro 17124
dne 17125
mp 16853 1649 17126
intro 17127
gen 17128
mp 136 1649 17129
intro 17130
dne 17131
intro 17132
intro 17133
gen 17134
gen 17135
gen 17136
gen 17137
mp 163 16849 17138
intro 17139
+ 260 117
+ 17141 1
= 17142 138
imp 17143 89
all 17144
imp 17145 89
+ 596 132
+ 17147 1
= 17148 17141
imp 17149 89
all 17150
imp 17151 89
+ 17141 8
= 17153 138
spec 17150 8 1649
+ 17147 18
= 17156 4405
+ 11019 1
= 17156 17158
= 17156 1
+ 117 260
+ 5 17161
+ 1 17162
+ 559 118
+ 11019 8855
= 1 17165
= 17165 1
+ 16888 4405
+ 16890 16814
= 17169 1
+ 1 17161
+ 5 17171
spec 32 17161 11488
+ 260 4405
+ 5 17174
+ 596 16814
+ 17 17176
= 17177 25
= 17176 1
+ 1 17141
+ 5 17147
= 17181 8
spec 11327 117 11328
refl 17180
law 17184
subst 17182 17141 17161 17183 17185
+ 596 8
+ 5 1778
= 17187 17188
+ 603 8
+ 5 2016
= 17190 17191
all 17192
spec 34 260 1649
spec 17193 1 17194
spec 17189 117 17195
subst 17179 17180 17171 17186 17196
refl 17175
law 17198
subst 17178 17174 17171 17197 17199
+ 16890 1
+ 17 1778
= 17201 17202
spec 11131 260 11132
spec 17203 4405 17204
subst 17170 17175 17172 17200 17205
subst 17170 17172 17163 17173 17206
+ 16888 118
+ 16890 8855
= 17209 17201
refl 17208
law 17211
subst 17210 118 4405 16459 17212
+ 1 8855
= 17165 17214
refl 17164
law 17216
subst 17215 559 16888 16996 17217
subst 17167 17208 17168 17213 17218
subst 17167 17168 17163 17207 17219
subst 17166 17164 17163 17220 17217
+ 17161 13
+ 132 596
+ 17223 11183
= 17224 1
+ 1 16888
+ 117 17226
+ 5 16890
+ 132 17228
= 17229 1
+ 117 16888
+ 1 17231
+ 132 16890
+ 5 17233
= 17234 8
+ 132 25
= 17236 16800
spec 11628 5 11629
spec 17237 260 17238
refl 17232
law 17240
subst 17235 17231 17162 17239 17241
spec 11638 16888 11639
subst 17230 17232 17163 17242 17243
+ 260 13
+ 117 17245
+ 596 11183
+ 132 17247
= 17248 133
= 17247 1
+ 1 559
+ 5 11019
= 17252 8
refl 17251
law 17254
subst 17253 559 16888 16996 17255
spec 17189 5 17195
subst 17250 17251 17226 17256 17257
refl 17246
law 17259
subst 17249 17245 17226 17258 17260
+ 17223 1
+ 132 1778
= 17262 17263
+ 559 1
= 17265 11625
all 17266
spec 23 117 1649
spec 17267 260 17268
spec 17264 13 17269
subst 17225 17246 17227 17261 17270
subst 17225 17227 17163 17244 17271
+ 17161 8
+ 17223 18
= 17274 17262
refl 17273
law 17276
subst 17275 8 13 11430 17277
+ 1 18
= 17156 17279
refl 17153
law 17281
subst 17280 17141 17161 17183 17282
subst 17160 17273 17222 17278 17283
subst 17160 17222 17163 17272 17284
subst 17160 17163 17164 17221 17285
subst 17159 118 17 16879 17286
subst 17157 559 132 16869 17287
mp 17154 17155 17288
intro 17289
mp 17152 1649 17290
intro 17291
gen 17292
mp 121 1649 17293
intro 17294
dne 17295
mp 17146 1649 17296
intro 17297
gen 17298
mp 136 1649 17299
intro 17300
dne 17301
intro 17302
intro 17303
gen 17304
gen 17305
gen 17306
gen 17307
mp 150 17140 17308
intro 17309
= 11636 17
spec 3320 8 1649
+ 260 18
= 17313 1
= 17313 13
= 1 8731
subst 17316 8855 117 1649 8862
subst 1526 117 8855 17317 7410
+ 1 16814
+ 8731 5
= 1 17320
= 17320 1
+ 9026 5
= 17323 1
+ 5 3443
spec 32 132 11488
+ 17 559
= 17327 25
spec 11395 1 11396
refl 11637
law 17330
subst 17328 133 3443 17329 17331
+ 9026 1
+ 17 1319
= 17333 17334
spec 11131 132 11132
spec 17335 1 17336
subst 17324 11637 17325 17332 17337
subst 17324 17325 17319 17326 17338
= 17320 13
spec 11395 5 11396
refl 11931
law 17342
subst 17340 8855 16814 17341 17343
subst 17322 16823 17319 17339 17344
subst 17321 11931 17319 17345 17343
+ 132 13
+ 260 11183
= 17348 1
+ 5 8731
= 17350 8
refl 17214
law 17352
subst 17351 8855 16814 17341 17353
all 17189
spec 34 132 1649
spec 17355 1 17356
spec 11627 5 17357
subst 17349 17214 17319 17354 17358
= 17313 1319
refl 11636
law 17361
subst 17360 8 13 11430 17362
subst 17314 17347 17319 17359 17363
subst 17314 17319 11931 17346 17364
subst 17315 8855 117 17318 17365
subst 17314 118 17 16879 17366
mp 17311 17312 17367
intro 17368
mp 3322 1649 17369
intro 17370
gen 17371
mp 121 1649 17372
intro 17373
dne 17374
mp 4104 1649 17375
intro 17376
gen 17377
mp 121 1649 17378
intro 17379
dne 17380
intro 17381
intro 17382
gen 17383
gen 17384
gen 17385
mp 131 17310 17386
intro 17387
= 5066 1
spec 111 0 1649
= 4412 1
subst 17391 5 1 1649 5070
mp 17389 17390 17392
intro 17393
intro 17394
gen 17395
gen 17396
mp 116 17388 17397
intro 17398
= 6919 198
spec 105 51 1649
= 1 6
subst 17402 198 303 6944 16611
subst 6923 303 198 17403 6921
mp 17400 17401 17404
intro 17405
gen 17406
mp 108 17399 17407
intro 17408
spec 100 1 1649
spec 3 1 1649
mp 3 17410 17411
intro 17412
gen 17413
mp 103 17409 17414
intro 17415
= 2711 1
spec 95 0 1649
mp 17417 17418 6927
intro 17419
gen 17420
mp 98 17416 17421
intro 17422
spec 90 1 1649
mp 56 17424 5117
intro 17425
gen 17426
mp 93 17423 17427
intro 17428
* 69 198
* 5 198
* 17 17431
= 17430 17432
imp 84 17433
all 17434
* 59 0
* 1 0
* 5 17437
= 17436 17438
ind 84
* 69 0
= 17441 1
= 4225 70
= 1 4263
mul0 1
law 17445
refl 17437
law 17447
subst 17444 17437 0 17446 17448
refl 4263
law 17450
subst 17443 0 17437 17449 17451
= 1 4225
subst 17453 4263 0 4273 17451
subst 1799 4263 17438 17452 17454
mul0 59
law 17456
subst 17442 0 17438 17455 17457
mp 17439 17440 17458
* 437 6
= 17460 1
+ 82 69
* 437 5
+ 17463 437
= 17464 1
+ 83 69
+ 14390 437
= 17467 1
+ 59 5
* 17 17469
+ 69 17
* 117 17471
= 17472 345
* 17 6
= 1 17474
mulS 5 1
law 17476
refl 17431
law 17478
subst 17475 17431 17469 17477 17479
refl 17470
law 17481
subst 17473 17469 17431 17480 17482
= 1 17472
* 117 1103
+ 14390 345
= 17485 17486
spec 12062 59 12063
spec 17487 5 17488
subst 17484 17470 17466 17489 17482
subst 17468 17470 17432 17483 17490
= 17464 13531
refl 17462
law 17493
subst 17492 82 83 1649 17494
subst 17465 17466 17432 17491 17495
mulS 69 1
law 17497
subst 17461 17462 17432 17496 17498
intro 17499
gen 17500
mp 17435 17459 17501
gen 17502
gen 17503
mp 87 17429 17504
intro 17505
+ 117 17
* 17507 5
= 17508 1
* 1 18
* 5 17507
= 17511 1
+ 1377 64
+ 11843 3706
= 17514 1
+ 70 64
+ 153 3706
= 17517 1498
spec 66 1 1649
spec 65 5 17519
refl 17516
law 17521
subst 17518 64 59 17520 17522
+ 1 3706
= 17514 17524
spec 65 17 17519
refl 17513
law 17527
subst 17525 1377 70 17526 17528
subst 17515 17516 77 17523 17529
* 5 118
+ 11843 59
= 17531 17532
spec 73 17 4733
spec 17533 5 17534
subst 17512 17513 77 17530 17535
* 17507 1
* 1 17507
= 17537 17538
spec 66 18 1649
spec 17539 1 17540
subst 17509 17510 77 17536 17541
gen 17542
gen 17543
gen 17544
mp 81 17506 17545
intro 17546
* 17 16634
* 17 198
+ 69 17549
= 17548 17550
imp 72 17551
all 17552
* 5 2711
+ 59 4263
= 17554 17555
ind 72
* 17 5066
= 17558 1
= 69 1
+ 59 0
+ 69 0
= 17562 1103
refl 17561
law 17564
subst 17563 0 4263 17454 17565
= 1 17562
add0 59
law 17568
subst 17567 17561 59 17569 17565
subst 17560 17561 17555 17566 17570
= 17558 70
refl 17554
law 17573
subst 17572 2711 1 6927 17574
subst 17559 59 17555 17571 17575
mp 17556 17557 17576
* 117 16648
= 17578 1
* 17 9
s 18
* 117 17581
= 17582 1
+ 68 17
* 117 18
+ 17585 117
= 17586 1
+ 71 17
+ 437 153
+ 17589 117
= 17590 1
+ 70 17
+ 69 17592
+ 153 117
+ 437 17594
= 17595 1121
* 117 6
= 1 17597
mulS 17 1
law 17599
refl 17549
law 17601
subst 17598 17549 17592 17600 17602
refl 17593
law 17604
subst 17596 17592 17549 17603 17605
+ 17589 1
+ 437 1498
= 17607 17608
+ 3053 1
+ 1468 8
= 17610 17611
all 17612
spec 23 69 1649
spec 17613 70 17614
spec 17609 17 17615
subst 17591 17593 17550 17606 17616
= 17586 4405
refl 17584
law 17619
subst 17618 68 71 1649 17620
subst 17587 17588 17550 17617 17621
mulS 17 8
law 17623
subst 17583 17584 17550 17622 17624
= 17578 345
addS 5 1
law 17627
refl 17548
law 17629
subst 17626 16634 9 17628 17630
subst 17579 17580 17550 17625 17631
intro 17632
gen 17633
mp 17553 17577 17634
gen 17635
gen 17636
mp 75 17547 17637
intro 17638
= 17431 15243
imp 65 17640
all 17641
= 17437 48
ind 65
= 4263 1
* 0 5
= 1 17646
spec 49 1 1649
refl 48
law 17649
subst 17647 48 0 17648 17650
subst 17645 0 48 17651 17446
mp 17643 17644 17652
= 17474 1
= 17471 1
+ 64 5
* 6 17
= 1 17657
spec 62 1 1649
spec 61 5 17659
refl 15243
law 17661
subst 17658 15243 17656 17660 17662
= 17471 42
refl 17469
law 17665
subst 17664 59 64 1649 17666
subst 17655 17656 15243 17663 17667
subst 17654 17469 15243 17668 17477
intro 17669
gen 17670
mp 17642 17653 17671
gen 17672
mp 67 17639 17673
intro 17674
* 6 198
+ 17431 198
= 17676 17677
imp 61 17678
all 17679
+ 17437 0
= 15361 17681
ind 61
= 15365 1
+ 4263 0
= 1 17685
add0 17437
law 17687
refl 17681
law 17689
subst 17686 17681 17437 17688 17690
subst 1799 17437 17681 17691 17449
subst 17684 0 17681 17692 15369
mp 17682 17683 17693
* 173 6
= 17695 1
+ 3348 173
= 17697 1
+ 60 6
+ 69 5
+ 17700 173
= 17701 1
+ 60 5
s 17703
+ 17700 17
s 17705
= 17706 1
+ 17469 1
s 17708
+ 17471 5
s 17710
= 17711 1
+ 17469 198
+ 17471 6
= 17714 16636
refl 17713
law 17716
subst 17715 17469 17431 17480 17717
= 1 17714
addS 17469 1
law 17720
subst 17719 17713 17709 17721 17717
subst 17712 17713 17677 17718 17722
= 17706 198
+ 17700 1
+ 1103 5
= 17725 17726
+ 529 1
+ 1121 5
= 17728 17729
all 17730
spec 29 59 1649
spec 17731 1 17732
spec 17727 5 17733
refl 17704
law 17735
subst 17724 17703 17708 17734 17736
subst 17707 17709 17677 17723 17737
addS 60 5
law 17739
subst 17702 17704 17677 17738 17740
= 17697 16640
subst 17742 58 60 1649 15489
subst 17698 17699 17677 17741 17743
mulS 6 1
law 17745
subst 17696 15487 17677 17744 17746
intro 17747
gen 17748
mp 17680 17694 17749
gen 17750
mp 63 17675 17751
intro 17752
* 51 198
= 17754 198
imp 56 17755
all 17756
* 51 0
= 17758 0
ind 56
mul0 51
law 17761
mp 17759 17760 17762
* 51 6
= 17764 1
+ 55 51
+ 226 51
= 17767 1
+ 55 0
s 17769
+ 226 0
s 17771
= 17772 1
subst 6937 55 1 1649 6939
= 17772 198
add0 55
law 17776
refl 17770
law 17778
subst 17775 17769 55 17777 17779
subst 17773 6909 198 17774 17780
addS 55 0
law 17782
subst 17768 17770 198 17781 17783
mulS 51 1
law 17785
subst 17765 17766 198 17784 17786
intro 17787
gen 17788
mp 17757 17763 17789
mp 57 17753 17790
intro 17791
= 2330 1
+ 17437 1
+ 4263 5
= 17795 1
= 17795 13
refl 17794
law 17798
subst 17797 17437 0 17446 17799
subst 17796 2 1 17411 17800
mulS 1 0
law 17802
subst 17793 17794 1 17801 17803
gen 17804
mp 54 17792 17805
intro 17806
* 0 198
= 17808 0
imp 49 17809
all 17810
* 0 0
= 17812 0
ind 49
mul0 0
law 17815
mp 17813 17814 17816
= 5046 1
+ 48 0
+ 17646 0
= 17820 1
add0 48
law 17822
subst 17821 48 0 1649 17823
mulS 0 1
law 17825
subst 17818 17819 0 17824 17826
intro 17827
gen 17828
mp 17811 17817 17829
mp 50 17807 17830
intro 17831
= 118 25
imp 17833 3051
= 133 8
= 132 5
imp 17835 17836
all 17837
spec 40 17 1649
spec 17838 5 17839
spec 17834 1 17840
= 140 1
= 16696 1
spec 14 5 6920
subst 17843 13 8 17844 1649
subst 17842 42 8 17845 16732
mp 36 17841 17846
intro 17847
gen 17848
gen 17849
gen 17850
mp 47 17832 17851
intro 17852
+ 17 198
= 17854 16634
imp 17855 37
imp 38 17856
all 17857
= 5066 2711
imp 17859 109
ind 38
subst 17391 2711 1 6927 1649
subst 1485 5066 1 17862 16653
intro 17863
mp 17860 17861 17864
= 16691 9
inj 25 8
law 17867
+ 117 6
= 17869 1
subst 17870 16634 9 17628 1649
= 1 17869
addS 17 1
law 17873
refl 17854
law 17875
subst 17872 17854 16691 17874 17876
subst 16694 17854 9 17871 17877
mp 17866 17868 17878
mp 36 1649 17879
intro 17880
intro 17881
gen 17882
mp 17858 17865 17883
gen 17884
gen 17885
mp 41 17853 17886
intro 17887
+ 117 18
= 17889 1
+ 17507 5
= 17891 1
+ 11183 1
+ 17 117
+ 17894 1
= 17895 11909
spec 11131 17 11132
spec 17896 1 17897
= 17891 13
spec 4406 5 4407
refl 19
law 17901
subst 17899 18 11183 17900 17902
subst 17892 17893 31 17898 17903
= 1 17891
+ 17507 1
= 17906 11908
spec 11933 5 11934
spec 17907 1 17908
subst 17905 19 20 17909 17902
subst 17890 19 31 17904 17910
gen 17911
gen 17912
gen 17913
mp 35 17888 17914
intro 17915
+ 17 13
+ 140 17
= 1 17918
spec 11933 1 11934
spec 11130 5 17920
refl 26
law 17922
subst 17919 26 17917 17921 17923
= 17889 118
refl 20
law 17926
subst 17925 8 13 11430 17927
subst 17890 17917 26 17924 17928
subst 17892 20 26 17929 17909
gen 17930
gen 17931
gen 17932
mp 30 17916 17933
intro 17934
+ 18 198
+ 17 16634
= 17936 17937
imp 21 17938
all 17939
+ 8 0
+ 5 2711
= 17941 17942
ind 21
+ 18 0
= 17945 1
= 18 25
= 1 5066
refl 2711
law 17949
subst 17948 2711 1 6927 17950
refl 8
law 17952
subst 17947 1 2711 17951 17953
add0 8
law 17955
subst 17946 8 17942 17954 17956
mp 17943 17944 17957
+ 17507 6
= 17959 1
s 19
s 17891
= 17962 1
s 20
s 17889
= 17965 1
+ 17 9
+ 117 17581
= 17968 118
= 1 16648
subst 17970 16634 9 17628 16664
refl 17967
law 17972
subst 17969 9 16634 17971 17973
= 1 17968
addS 17 8
law 17976
subst 17975 17967 17964 17977 17973
subst 17966 17967 17937 17974 17978
= 17962 198
refl 17961
law 17981
subst 17980 19 20 1649 17982
subst 17963 17964 17937 17979 17983
addS 18 1
law 17985
subst 17960 17961 17937 17984 17986
intro 17987
gen 17988
mp 17940 17958 17989
gen 17990
gen 17991
mp 24 17935 17992
intro 17993
= 16634 13717
imp 14 17995
all 17996
= 2711 2
ind 14
+ 0 5
= 1 18000
refl 2
law 18002
subst 18001 2 1 17411 18003
subst 17389 1 2 18004 6927
mp 17998 17999 18005
= 17581 1
s 13
= 1 13720
spec 11 1 1649
spec 10 5 18010
subst 18009 13717 18008 18011 13750
= 17581 198
refl 9
law 18014
subst 18013 8 13 1649 18015
subst 18007 18008 13717 18012 18016
subst 16649 9 13717 18017 17628
intro 18018
gen 18019
mp 17997 18006 18020
gen 18021
mp 16 17994 18022
intro 18023
+ 6 198
s 16634
= 18025 18026
imp 10 18027
all 18028
+ 198 0
= 18030 6924
ind 10
+ 6 0
= 18033 1
subst 16589 1 2711 17951 16611
add0 198
law 18036
subst 18034 198 6924 18035 18037
mp 18031 18032 18038
+ 173 6
= 18040 1
s 7
s 13723
= 18043 1
s 9
s 17581
= 18046 198
refl 18045
law 18048
subst 18047 9 16634 17971 18049
= 18043 198
refl 18042
law 18052
subst 18051 7 9 1649 18053
subst 18044 18045 18026 18050 18054
addS 6 1
law 18056
subst 18041 18042 18026 18055 18057
intro 18058
gen 18059
mp 18029 18039 18060
gen 18061
mp 12 18024 18062
intro 18063
+ 0 198
= 18065 198
imp 3 18066
all 18067
+ 0 0
= 18069 0
ind 3
add0 0
law 18072
mp 18070 18071 18073
+ 0 6
= 18075 1
s 2
s 18000
= 18078 198
refl 18077
law 18080
subst 18079 2 1 1649 18081
addS 0 1
law 18083
subst 18076 18077 198 18082 18084
intro 18085
gen 18086
mp 18068 18074 18087
mp 4 18064 18088"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 9
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 4
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 5
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 3 result8
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 4 result10
    (link Peanis.Theory.pa target part10.rest 5 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = (Nat.succ 0)) → False) → (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → ((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1)))) → False)) → False) → ((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n1 + n6) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n0) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n6 : Nat, (((n1 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1)))) → False)) → False) → False) → (n2 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n3 = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n3) → False)) → False) → ((((n3 * n4) + n5) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n4 = (Nat.succ 0)))))))) → ((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = (Nat.succ 0)) → False) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → ((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1))))) → (∃ n5 : Nat, (((∃ n6 : Nat, ((n1 + n6) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)))))))) ∧ ((n6 * n5) = n0))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n1)) → (((n0 = 0) → False) → ((∃ n6 : Nat, ((n1 * n6) = n5)) → False)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1))))) → False) → (n2 = 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))))))) → ((((n3 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n3)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n3)) ∧ (((n3 * n4) + n5) = n0))))) → (n4 = (Nat.succ 0)))))))) → (∃ n2 : Nat, ((n1 + n2) = n0))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Peanlib.Checked.scope_ipp_ordcompl_bound

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace Peanlib.Checked.scope_ipp_ordcompl_bound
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

end Peanlib.Checked.scope_ipp_ordcompl_bound

namespace Peanlib.Compare

theorem ppBoundsNative (p k n : Nat) (hp : primeNat p) (hk : 0 < k) (e : Nat.pow p k = n) :
    p ≤ n ∧ k ≤ n := by
  have hne : p ≠ 1 := Nat.ne_of_gt hp.1
  have pa := Peanlib.Checked.nat_mul_le_pow.exportedNegative p hne k n
    ((nPowerIff Peanlib.Checked.power_total.exportedNegative p k n).mpr e.symm)
  have hmul := (nleIff (p*k) n).mp pa
  exact ⟨Nat.le_trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left p hk) hmul,
    Nat.le_trans (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right k (Nat.le_of_lt hp.1)) hmul⟩

instance ppUnboundedInner (p n : Nat) : Splits (∃ k, primeNat p ∧ 0 < k ∧ Nat.pow p k = n) :=
  ⟨splitReduced (fun k => primeNat p ∧ 0 < k ∧ Nat.pow p k = n) n.succ (fun k h =>
    ⟨k,Nat.lt_succ_of_le (ppBoundsNative p k n h.1 h.2.1 h.2.2).2,h⟩)⟩
instance ppUnboundedInnerStable (p n : Nat) : Stable (∃ k, primeNat p ∧ 0 < k ∧ Nat.pow p k = n) :=
  ⟨fun h => Splits.split.elim id (fun no => False.elim (h no))⟩
instance ppUnboundedOuterStable (n : Nat) : Stable (∃ p k, primeNat p ∧ 0 < k ∧ Nat.pow p k = n) :=
  by
    apply byBound n.succ
    intro p h
    obtain ⟨k,hp,hk,e⟩ := h
    exact ⟨p,Nat.lt_succ_of_le (ppBoundsNative p k n hp hk e).1,k,hp,hk,e⟩

-- A double-negative unique-prime witness is recovered through the already
-- constructive bounded prime-divisor search. Its uniqueness equality is
-- stable, so no general existential eliminator is assumed.
instance ippUniqueStable (n : Nat) :
    Stable (∃ p, (primeNat p ∧ p ∣ n) ∧
      ∀ q : Nat, (primeNat q ∧ q ∣ n) → q = p) := by
  constructor
  intro h
  obtain ⟨p,hp⟩ : ∃ p, primeNat p ∧ p ∣ n :=
    Stable.take (fun no => h (fun ⟨r,hr,_⟩ => no ⟨r,hr⟩))
  refine ⟨p,hp,?_⟩
  intro q hq
  apply Stable.take
  intro ne
  exact h (fun ⟨r,_,unique⟩ => ne ((unique q hq).trans (unique p hp).symm))

end Peanlib.Compare



namespace Peanlib.Compare
open Peanlib.ValuationView

theorem ordOneAtOne (h : primeNat 2) : (1 : Nat) / Nat.pow 2 (scalarFactor 1 2) = 1 := by
  have spec : PlainJoint 2 1 0 1 := by
    refine ⟨fun _ => rfl,fun _ => rfl,rfl,?_⟩
    intro _ _ hd
    exact (by decide : (1:Nat) % 2 ≠ 0) ((dvdMod 2 1).mp hd)
  have hv : padicValNat 2 1 = 0 := (sameJoint (wholeSpec 2 1) spec).1
  unfold scalarFactor
  rw [if_pos h, hv]

instance ippOrdWitnessStable (n : Nat) :
    Stable (∃ p, primeNat p ∧ n / Nat.pow p (scalarFactor n p) = 1) := by
  by_cases he : n = 1
  · subst n
    let two : primeNat 2 := (nPrimeIff 2).mp Peanlib.Checked.nat_prime_two.exportedNegative
    exact ⟨fun _ => ⟨2,two,ordOneAtOne two⟩⟩
  · apply byBound n.succ
    intro p h
    have hb := Peanlib.Checked.scope_ipp_ordcompl_bound.exportedNegative n p he ((nPrimeIff p).mpr h.1)
      (fun e x q ev pr dv => by
        have ee := (nScalarFactorIff Peanlib.Checked.power_total.exportedNegative n p e).mp ev
        subst e
        have xx := (nPowerIff Peanlib.Checked.power_total.exportedNegative p (scalarFactor n p) x).mp pr
        subst x
        have qq := (ndivIff n (Nat.pow p (scalarFactor n p)) q).mp dv
        exact qq.trans h.2)
    exact ⟨p,Nat.lt_succ_of_le ((nleIff p n).mp hb),h⟩

end Peanlib.Compare

namespace Peanlib.Structural
open Peanlib.Compare
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
theorem equivalent : (∀ n0 : Nat, (((n0 = (Nat.succ 0)) → False) → (((((∀ n1 : Nat, (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n1 : Nat, (((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → ((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1)))) → False)) → False) → ((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n1 + n6) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n0) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n6 : Nat, (((n1 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1)))) → False)) → False) → False) → (n2 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n3 = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n3) → False)) → False) → ((((n3 * n4) + n5) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n4 = (Nat.succ 0)))))))) → False)) → False) → False)) → False)) → ((((∀ n1 : Nat, (((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → ((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1)))) → False)) → False) → ((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n1 + n6) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n0) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n6 : Nat, (((n1 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1)))) → False)) → False) → False) → (n2 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n3 = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n3) → False)) → False) → ((((n3 * n4) + n5) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n4 = (Nat.succ 0)))))))) → False)) → False) → False)) → False) → ((∀ n1 : Nat, (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))) ↔ (∀ a0 : Nat, ((¬ (a0 = 1)) → ((BoundedPrimePow a0) ↔ (∃ a1 : Nat, ((primeNat a1) ∧ ((a0 / (Nat.pow a1 (Peanlib.ValuationView.scalarFactor a0 a1))) = 1)))))) :=
  (forall_congr' (fun a0 : Nat => (imp_congr (imp_congr Iff.rfl Iff.rfl) (nBiIff (nPrimePowIff Peanlib.Checked.power_total.exportedNegative a0) (nExistsIff (fun a1 : Nat => (nAndIff (nPrimeIff a1) (by
    constructor
    · intro source
      exact Iff.rfl.mp (source (Peanlib.ValuationView.scalarFactor a0 a1) (Nat.pow a1 (Peanlib.ValuationView.scalarFactor a0 a1)) (a0 / (Nat.pow a1 (Peanlib.ValuationView.scalarFactor a0 a1))) ((Peanlib.ValuationView.nScalarFactorIff Peanlib.Checked.power_total.exportedNegative a0 a1 (Peanlib.ValuationView.scalarFactor a0 a1)).mpr rfl) ((nPowerIff Peanlib.Checked.power_total.exportedNegative a1 (Peanlib.ValuationView.scalarFactor a0 a1) (Nat.pow a1 (Peanlib.ValuationView.scalarFactor a0 a1))).mpr rfl) ((ndivIff a0 (Nat.pow a1 (Peanlib.ValuationView.scalarFactor a0 a1)) (a0 / (Nat.pow a1 (Peanlib.ValuationView.scalarFactor a0 a1)))).mpr rfl))
    · intro source g0 g1 g2 hg0 hg1 hg2
      have eg0 := (Peanlib.ValuationView.nScalarFactorIff Peanlib.Checked.power_total.exportedNegative a0 a1 g0).mp hg0
      have eg1 := (nPowerIff Peanlib.Checked.power_total.exportedNegative a1 g0 g1).mp hg1
      have eg2 := (ndivIff a0 g1 g2).mp hg2
      subst g0
      subst g1
      subst g2
      exact Iff.rfl.mpr source))))))))
theorem original : (∀ a0 : Nat, ((¬ (a0 = 1)) → ((BoundedPrimePow a0) ↔ (∃ a1 : Nat, ((primeNat a1) ∧ ((a0 / (Nat.pow a1 (Peanlib.ValuationView.scalarFactor a0 a1))) = 1)))))) := equivalent.mp Replay.exportedNegative
end Peanlib.Structural
#print axioms Peanlib.Structural.equivalent
#print axioms Peanlib.Structural.original
