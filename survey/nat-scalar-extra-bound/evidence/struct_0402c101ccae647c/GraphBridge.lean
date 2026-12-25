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
theorem equivalent : (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = (Nat.succ 0)) → False) → ((((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))))) → (∀ n2 : Nat, (((((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n2) → False)) → False)))) → (((∀ n2 : Nat, (((((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n2) → False)) → False))) → (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0)))))))) → False)) → False)))) ↔ (∀ a0 : Nat, (∀ a1 : Nat, ((¬ (a0 = 1)) → ((Nat.Coprime a0 (facNat a1)) ↔ (a1 < (Peanlib.ScopeListSum.cleanMinFac a0)))))) :=
  (forall_congr' (fun a0 : Nat => (forall_congr' (fun a1 : Nat => (imp_congr (imp_congr Iff.rfl Iff.rfl) (nBiIff (by
    constructor
    · intro source
      exact (nCoprimeIff a0 (facNat a1)).mp (source (facNat a1) ((nFactorialIff Peanlib.Checked.factorial_total.exportedNegative a1 (facNat a1)).mpr rfl))
    · intro source g0 hg0
      have eg0 := (nFactorialIff Peanlib.Checked.factorial_total.exportedNegative a1 g0).mp hg0
      subst g0
      exact (nCoprimeIff a0 (facNat a1)).mpr source) (by
    constructor
    · intro source
      exact (nltIff a1 (Peanlib.ScopeListSum.cleanMinFac a0)).mp (source (Peanlib.ScopeListSum.cleanMinFac a0) ((Peanlib.ScopeListSum.nMinFacIff Peanlib.Checked.scope_minfac_search.exportedNegative Peanlib.Checked.scope_minfac_unique.exportedNegative a0 (Peanlib.ScopeListSum.cleanMinFac a0)).mpr rfl))
    · intro source g0 hg0
      have eg0 := (Peanlib.ScopeListSum.nMinFacIff Peanlib.Checked.scope_minfac_search.exportedNegative Peanlib.Checked.scope_minfac_unique.exportedNegative a0 g0).mp hg0
      subst g0
      exact (nltIff a1 (Peanlib.ScopeListSum.cleanMinFac a0)).mpr source)))))))
theorem original : (∀ a0 : Nat, (∀ a1 : Nat, ((¬ (a0 = 1)) → ((Nat.Coprime a0 (facNat a1)) ↔ (a1 < (Peanlib.ScopeListSum.cleanMinFac a0)))))) := equivalent.mp Replay.exportedNegative
end Peanlib.Structural
#print axioms Peanlib.Structural.equivalent
#print axioms Peanlib.Structural.original
