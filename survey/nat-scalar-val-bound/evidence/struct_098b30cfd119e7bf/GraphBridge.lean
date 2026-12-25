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
theorem equivalent : (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((n0 + (Nat.succ (Nat.succ 0))) = (Nat.succ 0)) → (n1 = (Nat.succ 0))) → (((((n0 + (Nat.succ (Nat.succ 0))) = (Nat.succ 0)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → (((((∀ n3 : Nat, (((n1 * n3) = (n0 + (Nat.succ (Nat.succ 0)))) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = (n0 + (Nat.succ (Nat.succ 0)))) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((((n1 * n2) + n3) = (n0 + (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (n0 + (Nat.succ (Nat.succ 0)))) → False)) → False)))))) ↔ (∀ a0 : Nat, (((a0 + 2) / (Peanlib.ScopeListSum.cleanMinFac (a0 + 2))) < (a0 + 2))) :=
  (forall_congr' (fun a0 : Nat => (by
    constructor
    · intro source
      exact (nltIff ((a0 + 2) / (Peanlib.ScopeListSum.cleanMinFac (a0 + 2))) (a0 + 2)).mp (source (Peanlib.ScopeListSum.cleanMinFac (a0 + 2)) ((a0 + 2) / (Peanlib.ScopeListSum.cleanMinFac (a0 + 2))) ((Peanlib.ScopeListSum.nMinFacIff Peanlib.Checked.scope_minfac_search.exportedNegative Peanlib.Checked.scope_minfac_unique.exportedNegative (a0 + 2) (Peanlib.ScopeListSum.cleanMinFac (a0 + 2))).mpr rfl) ((ndivIff (a0 + 2) (Peanlib.ScopeListSum.cleanMinFac (a0 + 2)) ((a0 + 2) / (Peanlib.ScopeListSum.cleanMinFac (a0 + 2)))).mpr rfl))
    · intro source g0 g1 hg0 hg1
      have eg0 := (Peanlib.ScopeListSum.nMinFacIff Peanlib.Checked.scope_minfac_search.exportedNegative Peanlib.Checked.scope_minfac_unique.exportedNegative (a0 + 2) g0).mp hg0
      have eg1 := (ndivIff (a0 + 2) g0 g1).mp hg1
      subst g0
      subst g1
      exact (nltIff ((a0 + 2) / (Peanlib.ScopeListSum.cleanMinFac (a0 + 2))) (a0 + 2)).mpr source)))
theorem original : (∀ a0 : Nat, (((a0 + 2) / (Peanlib.ScopeListSum.cleanMinFac (a0 + 2))) < (a0 + 2))) := equivalent.mp Replay.exportedNegative
end Peanlib.Structural
#print axioms Peanlib.Structural.equivalent
#print axioms Peanlib.Structural.original
