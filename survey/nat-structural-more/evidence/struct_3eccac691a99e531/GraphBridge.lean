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


namespace Peanlib.Checked.fib_total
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
s 1
+ 22 2
* 22 4
s 24
= 23 25
imp 26 8
all 27
imp 28 8
* 2 25
+ 30 1
= 12 31
imp 32 8
all 33
imp 34 8
imp 35 8
imp 29 36
imp 37 8
v n3
s 39
s 40
+ 41 2
v n7
= 42 43
imp 44 8
all 45
imp 46 8
s 12
+ 48 2
v n4
* 40 50
s 51
= 49 52
imp 53 8
all 54
imp 55 8
v n5
* 2 52
+ 58 12
= 57 59
imp 60 8
all 61
imp 62 8
imp 63 8
imp 56 64
imp 65 8
s 4
+ 67 2
* 41 50
s 69
= 68 70
imp 71 8
all 72
imp 73 8
* 2 70
+ 75 4
= 57 76
imp 77 8
all 78
imp 79 8
imp 80 8
imp 74 81
imp 82 8
+ 12 4
s 84
+ 85 2
s 41
* 87 50
s 88
= 86 89
imp 90 8
all 91
imp 92 8
* 2 89
+ 94 84
= 57 95
imp 96 8
all 97
imp 98 8
imp 99 8
imp 93 100
imp 101 8
imp 83 102
imp 66 103
imp 47 104
all 105
all 106
all 107
+ 40 2
s 50
* 110 4
s 111
= 109 112
imp 113 8
all 114
imp 115 8
* 2 112
+ 117 39
= 12 118
imp 119 8
all 120
imp 121 8
imp 122 8
imp 116 123
imp 124 8
imp 125 8
imp 108 126
imp 127 8
imp 128 8
imp 38 129
imp 130 8
imp 131 8
imp 21 132
imp 133 8
imp 134 8
all 135
imp 136 8
imp 137 8
all 138
imp 139 8
imp 140 8
all 141
imp 142 8
all 143"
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
s 51
+ 232 1
* 232 5
s 234
= 233 235
imp 236 89
all 237
imp 238 89
* 1 235
+ 240 51
= 17 241
imp 242 89
all 243
imp 244 89
imp 245 89
imp 239 246
imp 247 89
s 112
s 249
+ 250 1
= 251 0
imp 252 89
all 253
imp 254 89
* 249 127
s 256
= 169 257
imp 258 89
all 259
imp 260 89
v n5
* 1 257
+ 263 17
= 262 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 261 269
imp 270 89
* 250 127
s 272
= 7 273
imp 274 89
all 275
imp 276 89
* 1 273
+ 278 5
= 262 279
imp 280 89
all 281
imp 282 89
imp 283 89
imp 277 284
imp 285 89
s 18
+ 287 1
s 250
* 289 127
s 290
= 288 291
imp 292 89
all 293
imp 294 89
* 1 291
+ 296 18
= 262 297
imp 298 89
all 299
imp 300 89
imp 301 89
imp 295 302
imp 303 89
imp 286 304
imp 271 305
imp 255 306
all 307
all 308
all 309
imp 231 89
imp 310 311
imp 312 89
imp 313 89
imp 248 314
imp 315 89
imp 316 89
imp 231 317
imp 318 89
imp 319 89
all 320
imp 321 89
imp 322 89
all 323
imp 324 89
= 216 6
imp 326 89
all 327
imp 328 89
all 329
= 251 51
imp 331 89
all 332
imp 333 89
imp 334 306
all 335
all 336
all 337
imp 248 89
imp 338 339
imp 340 89
imp 341 89
imp 248 342
imp 343 89
imp 344 89
imp 231 345
imp 346 89
imp 347 89
all 348
imp 349 89
imp 350 89
all 351
imp 352 89
= 7 249
imp 354 89
all 355
imp 356 89
* 249 1
+ 358 5
= 359 17
imp 360 89
all 361
imp 362 89
imp 363 89
imp 357 364
imp 365 89
imp 366 89
all 367
imp 368 89
all 369
all 370
* 168 112
s 372
= 7 373
imp 374 89
all 375
imp 376 89
* 373 1
+ 378 5
= 379 127
imp 380 89
all 381
imp 382 89
imp 383 89
imp 377 384
imp 385 89
* 1 373
+ 387 5
= 127 388
imp 389 89
all 390
imp 391 89
imp 392 89
imp 377 393
imp 394 89
imp 386 395
all 396
all 397
all 398
all 399
imp 395 89
all 401
imp 402 89
all 403
all 404
all 405
= 216 17
imp 407 89
all 408
imp 409 89
= 216 5
imp 411 89
all 412
imp 413 89
= 216 69
imp 415 89
all 416
imp 417 89
imp 414 418
imp 410 419
all 420
all 421
* 112 1
= 423 17
imp 424 89
all 425
imp 426 89
= 423 69
imp 428 89
all 429
imp 430 89
imp 427 431
all 432
all 433
all 434
imp 173 108
all 436
all 437
= 25 69
imp 439 89
all 440
imp 441 89
imp 414 442
all 443
all 444
= 8 112
imp 446 89
all 447
imp 448 89
= 59 17
imp 450 89
all 451
imp 452 89
imp 449 453
imp 414 454
all 455
imp 121 89
imp 456 457
imp 458 89
imp 459 89
imp 414 460
imp 461 89
imp 462 89
all 463
imp 464 89
all 465
all 466
imp 414 197
all 468
* 5 5
* 5 470
s 471
= 58 472
imp 473 89
all 474
imp 475 89
imp 414 476
all 477
* 112 17
* 479 59
* 148 70
= 480 481
all 482
all 483
all 484
all 485
= 216 127
imp 487 89
all 488
imp 489 89
= 8 127
imp 491 89
all 492
imp 493 89
= 59 262
imp 495 89
all 496
imp 497 89
imp 494 498
imp 414 499
all 500
= 25 112
imp 502 89
all 503
imp 504 89
= 7 17
imp 506 89
all 507
imp 508 89
* 168 262
s 510
* 511 5
* 249 262
s 513
* 514 1
s 515
= 512 516
imp 517 89
all 518
imp 519 89
imp 520 89
all 521
imp 522 89
imp 509 523
imp 505 524
imp 501 525
imp 490 526
all 527
all 528
all 529
all 530
s 70
* 5 532
+ 533 1
* 17 534
s 535
s 69
* 537 532
= 536 538
all 539
all 540
all 541
= 59 112
imp 543 89
all 544
imp 545 89
imp 204 546
imp 414 547
all 548
= 7 112
imp 550 89
all 551
imp 552 89
* 6 127
s 554
* 555 1
* 257 17
s 557
= 556 558
imp 559 89
all 560
imp 561 89
imp 553 562
all 563
imp 564 89
all 565
imp 566 89
imp 549 567
imp 410 568
all 569
all 570
s 358
+ 479 5
* 572 573
+ 17 574
* 1 573
+ 576 17
* 577 249
+ 578 5
= 575 579
all 580
all 581
all 582
all 583
* 257 1
= 585 5
imp 586 89
all 587
imp 588 89
+ 262 5
= 590 264
imp 591 89
all 592
imp 593 89
imp 594 89
imp 261 595
imp 596 89
imp 589 597
imp 271 598
all 599
all 600
all 601
all 602
all 603
= 216 112
imp 605 89
all 606
imp 607 89
= 59 127
imp 609 89
all 610
imp 611 89
imp 449 612
imp 414 613
all 614
= 5 264
imp 616 89
all 617
imp 618 89
imp 619 89
imp 261 620
imp 621 89
= 169 262
imp 623 89
all 624
imp 625 89
v n6
* 168 627
s 628
= 7 629
imp 630 89
all 631
imp 632 89
v n7
* 1 629
+ 635 5
= 634 636
imp 637 89
all 638
imp 639 89
imp 640 89
imp 633 641
imp 642 89
= 112 636
imp 644 89
all 645
imp 646 89
imp 647 89
imp 633 648
imp 649 89
imp 643 650
imp 626 651
all 652
all 653
imp 654 89
imp 622 655
imp 656 89
imp 657 89
all 658
imp 659 89
imp 449 660
imp 615 661
imp 608 662
all 663
all 664
all 665
all 666
imp 395 494
all 668
all 669
all 670
all 671
imp 200 509
all 673
all 674
s 127
+ 676 1
s 262
= 677 678
imp 679 89
all 680
imp 681 89
* 676 5
+ 683 112
= 684 262
* 676 1
+ 686 17
= 687 262
imp 688 204
imp 685 689
imp 682 690
all 691
all 692
all 693
all 694
all 695
all 696
= 169 249
imp 698 89
all 699
imp 700 89
+ 358 17
= 702 127
imp 703 89
all 704
imp 705 89
imp 706 89
imp 701 707
imp 708 89
= 359 127
imp 710 89
all 711
imp 712 89
imp 713 89
imp 357 714
imp 715 89
imp 716 104
imp 709 717
all 718
all 719
all 720
all 721
imp 395 386
all 723
all 724
all 725
all 726
= 7 257
imp 728 89
all 729
imp 730 89
+ 263 5
= 262 732
imp 733 89
all 734
imp 735 89
imp 736 89
imp 731 737
imp 738 89
imp 739 104
imp 271 740
all 741
all 742
all 743
all 744
all 745
= 128 5
imp 747 89
all 748
imp 749 89
* 168 127
s 751
= 7 752
imp 753 89
all 754
imp 755 89
* 1 752
+ 757 5
= 112 758
imp 759 89
all 760
imp 761 89
imp 762 89
imp 756 763
imp 764 89
imp 643 765
imp 626 766
all 767
all 768
imp 769 89
all 770
imp 771 89
imp 750 772
imp 456 773
imp 414 774
all 775
all 776
all 777
all 778
+ 249 1
s 683
= 780 781
imp 782 89
all 783
imp 784 89
* 1 781
+ 786 112
= 17 787
imp 788 89
all 789
imp 790 89
imp 791 89
imp 785 792
imp 793 89
= 169 627
imp 795 89
all 796
imp 797 89
* 168 634
s 799
= 7 800
imp 801 89
all 802
imp 803 89
v n8
* 1 800
+ 806 5
= 805 807
imp 808 89
all 809
imp 810 89
imp 811 89
imp 804 812
imp 813 89
imp 814 395
imp 798 815
all 816
all 817
imp 818 89
imp 794 819
imp 820 89
imp 821 89
all 822
imp 823 89
imp 824 89
all 825
imp 826 89
all 827
all 828
all 829
all 830
* 168 805
s 832
= 7 833
imp 834 89
all 835
imp 836 89
v n9
* 1 833
+ 839 5
= 838 840
imp 841 89
all 842
imp 843 89
imp 844 89
imp 837 845
imp 846 89
imp 847 643
imp 626 848
all 849
all 850
= 169 112
imp 852 89
all 853
imp 854 89
= 262 758
imp 856 89
all 857
imp 858 89
imp 859 89
imp 756 860
imp 861 89
imp 862 643
imp 855 863
imp 851 864
all 865
all 866
all 867
all 868
all 869
all 870
all 871
s 634
= 251 873
imp 874 89
all 875
imp 876 89
imp 877 306
all 878
all 879
all 880
s 676
* 882 5
s 883
= 780 884
imp 885 89
all 886
imp 887 89
* 1 884
+ 889 112
= 17 890
imp 891 89
all 892
imp 893 89
imp 894 89
imp 888 895
imp 896 89
imp 897 89
imp 881 898
imp 899 89
imp 900 89
imp 248 901
imp 902 89
imp 903 89
imp 231 904
imp 905 89
imp 906 89
all 907
imp 908 89
imp 909 89
all 910
imp 911 89
= 251 805
imp 913 89
all 914
imp 915 89
imp 916 306
all 917
all 918
all 919
* 678 5
s 921
= 780 922
imp 923 89
all 924
imp 925 89
* 1 922
+ 927 112
= 17 928
imp 929 89
all 930
imp 931 89
imp 932 89
imp 926 933
imp 934 89
imp 935 89
imp 920 936
imp 937 89
imp 938 89
imp 248 939
imp 940 89
imp 941 89
imp 231 942
imp 943 89
imp 944 89
all 945
imp 946 89
imp 947 89
all 948
imp 949 89
s 805
s 951
= 251 952
imp 953 89
all 954
imp 955 89
imp 956 306
all 957
all 958
all 959
+ 112 127
s 961
+ 962 1
s 678
s 964
* 965 5
s 966
= 963 967
imp 968 89
all 969
imp 970 89
* 1 967
+ 972 961
= 17 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 971 978
imp 979 89
imp 980 89
imp 960 981
imp 982 89
imp 983 89
imp 248 984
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
imp 950 996
imp 997 89
imp 998 89
all 999
imp 1000 89
imp 912 1001
all 1002
all 1003
imp 912 89
all 1005
imp 1006 89
all 1007
= 251 634
imp 1009 89
all 1010
imp 1011 89
imp 1012 306
all 1013
all 1014
all 1015
imp 794 89
imp 1016 1017
imp 1018 89
imp 1019 89
imp 248 1020
imp 1021 89
imp 1022 89
imp 231 1023
imp 1024 89
imp 1025 89
all 1026
imp 1027 89
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
all 1032
imp 1033 89
imp 1034 1007
all 1035
= 780 218
imp 1037 89
all 1038
imp 1039 89
+ 223 112
= 17 1041
imp 1042 89
all 1043
imp 1044 89
imp 1045 89
imp 1040 1046
imp 1047 89
imp 1048 89
imp 310 1049
imp 1050 89
imp 1051 89
imp 248 1052
imp 1053 89
imp 1054 89
imp 231 1055
imp 1056 89
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
all 1061
imp 1062 89
imp 1063 89
all 1064
imp 1065 89
ind 1034
hyp
spec 1064 0 1068
mp 325 1069 1068
intro 1070
mp 1066 1067 1071
spec 1007 1 1068
intro 1073
gen 1074
mp 1036 1072 1075
intro 1076
s 873
= 251 1078
imp 1079 89
all 1080
imp 1081 89
imp 1082 306
all 1083
all 1084
all 1085
s 882
* 1087 5
s 1088
= 780 1089
imp 1090 89
all 1091
imp 1092 89
* 1 1089
+ 1094 112
= 17 1095
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
imp 1093 1100
imp 1101 89
imp 1102 89
imp 1086 1103
imp 1104 89
imp 1105 89
imp 248 1106
imp 1107 89
imp 1108 89
imp 231 1109
imp 1110 89
imp 1111 89
all 1112
imp 1113 89
imp 1114 89
all 1115
imp 1116 89
imp 1117 89
all 1118
imp 1119 89
imp 1007 1120
all 1121
= 780 235
imp 1123 89
all 1124
imp 1125 89
+ 240 112
= 17 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 1126 1132
imp 1133 89
imp 1134 89
imp 338 1135
imp 1136 89
imp 1137 89
imp 248 1138
imp 1139 89
imp 1140 89
imp 231 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
imp 1146 89
all 1147
imp 1148 89
imp 1149 89
all 1150
imp 1151 89
ind 1007
spec 1150 51 1068
mp 353 1154 1068
intro 1155
mp 1152 1153 1156
= 780 967
imp 1158 89
all 1159
imp 1160 89
+ 972 112
= 17 1162
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
imp 1161 1167
imp 1168 89
imp 1169 89
imp 960 1170
imp 1171 89
imp 1172 89
imp 248 1173
imp 1174 89
imp 1175 89
imp 231 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
imp 1184 89
all 1185
imp 1186 89
= 251 951
imp 1188 89
all 1189
imp 1190 89
imp 1191 306
all 1192
all 1193
all 1194
* 964 5
s 1196
= 780 1197
imp 1198 89
all 1199
imp 1200 89
* 1 1197
+ 1202 112
= 17 1203
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
imp 1201 1208
imp 1209 89
imp 1210 89
imp 1195 1211
imp 1212 89
imp 1213 89
imp 248 1214
imp 1215 89
imp 1216 89
imp 231 1217
imp 1218 89
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
= 251 838
imp 1226 89
all 1227
imp 1228 89
imp 1229 306
all 1230
all 1231
all 1232
s 627
* 1234 5
s 1235
= 780 1236
imp 1237 89
all 1238
imp 1239 89
* 1 1236
+ 1241 112
= 17 1242
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
imp 1240 1247
imp 1248 89
imp 1249 89
imp 1233 1250
imp 1251 89
imp 1252 89
imp 248 1253
imp 1254 89
imp 1255 89
imp 231 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
s 838
s 1265
= 251 1266
imp 1267 89
all 1268
imp 1269 89
imp 1270 306
all 1271
all 1272
all 1273
s 1234
s 1275
* 1276 5
s 1277
= 963 1278
imp 1279 89
all 1280
imp 1281 89
* 1 1278
+ 1283 961
= 17 1284
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
imp 1282 1289
imp 1290 89
imp 1291 89
imp 1274 1292
imp 1293 89
imp 1294 89
imp 248 1295
imp 1296 89
imp 1297 89
imp 231 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
imp 1264 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
imp 1225 1312
spec 1003 5 1068
spec 1313 1 1314
mp 912 1315 1068
= 780 1278
imp 1317 89
all 1318
imp 1319 89
+ 1283 112
= 17 1321
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
imp 1320 1326
imp 1327 89
imp 1328 89
imp 1274 1329
imp 1330 89
imp 1331 89
imp 248 1332
imp 1333 89
imp 1334 89
imp 231 1335
imp 1336 89
imp 1337 89
all 1338
imp 1339 89
imp 1340 89
all 1341
imp 1342 89
imp 1343 89
all 1344
imp 1345 89
spec 1344 13 1068
mp 995 1068 1068
intro 1348
intro 1349
mp 997 1068 1350
intro 1351
dne 1352
mp 995 1347 1353
intro 1354
mp 1346 1068 1355
intro 1356
gen 1357
mp 1000 1316 1358
intro 1359
dne 1360
mp 1187 1068 1361
intro 1362
gen 1363
mp 1006 1068 1364
intro 1365
dne 1366
intro 1367
gen 1368
mp 1122 1157 1369
mp 1008 1077 1370
intro 1371
+ 112 262
s 1373
+ 1374 1
= 1375 1278
imp 1376 89
all 1377
imp 1378 89
+ 1283 1373
= 17 1380
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
imp 1379 1385
imp 1386 89
imp 1387 89
imp 1274 1388
imp 1389 89
imp 1390 89
imp 248 1391
imp 1392 89
imp 1393 89
imp 231 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
imp 1264 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
v n10
= 251 1409
imp 1410 89
all 1411
imp 1412 89
imp 1413 306
all 1414
all 1415
all 1416
* 873 5
s 1418
= 780 1419
imp 1420 89
all 1421
imp 1422 89
* 1 1419
+ 1424 112
= 17 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
imp 1423 1430
imp 1431 89
imp 1432 89
imp 1417 1433
imp 1434 89
imp 1435 89
imp 248 1436
imp 1437 89
imp 1438 89
imp 231 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
all 1445
imp 1446 89
s 1409
s 1448
= 251 1449
imp 1450 89
all 1451
imp 1452 89
imp 1453 306
all 1454
all 1455
all 1456
+ 112 627
s 1458
+ 1459 1
s 1078
* 1461 5
s 1462
= 1460 1463
imp 1464 89
all 1465
imp 1466 89
* 1 1463
+ 1468 1458
= 17 1469
imp 1470 89
all 1471
imp 1472 89
imp 1473 89
imp 1467 1474
imp 1475 89
imp 1476 89
imp 1457 1477
imp 1478 89
imp 1479 89
imp 248 1480
imp 1481 89
imp 1482 89
imp 231 1483
imp 1484 89
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
all 1489
imp 1490 89
imp 1491 89
imp 1447 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
* 678 17
s 1498
= 7 1499
imp 1500 89
all 1501
imp 1502 89
* 1 1499
+ 1504 5
= 112 1505
imp 1506 89
all 1507
imp 1508 89
imp 1509 89
imp 1503 1510
imp 1511 89
imp 1512 89
all 1513
= 262 388
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
imp 377 1519
imp 1520 89
imp 1521 89
all 1522
imp 1523 89
all 1524
spec 405 5 1068
spec 1525 1 1526
spec 403 112 1527
v n11
= 251 1529
imp 1530 89
all 1531
imp 1532 89
imp 1533 306
all 1534
all 1535
all 1536
* 951 5
s 1538
= 780 1539
imp 1540 89
all 1541
imp 1542 89
* 1 1539
+ 1544 112
= 17 1545
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
imp 1543 1550
imp 1551 89
imp 1552 89
imp 1537 1553
imp 1554 89
imp 1555 89
imp 248 1556
imp 1557 89
imp 1558 89
imp 231 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
s 1529
s 1568
= 251 1569
imp 1570 89
all 1571
imp 1572 89
imp 1573 306
all 1574
all 1575
all 1576
+ 112 634
s 1578
+ 1579 1
s 952
* 1581 5
s 1582
= 1580 1583
imp 1584 89
all 1585
imp 1586 89
* 1 1583
+ 1588 1578
= 17 1589
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
imp 1587 1594
imp 1595 89
imp 1596 89
imp 1577 1597
imp 1598 89
imp 1599 89
imp 248 1600
imp 1601 89
imp 1602 89
imp 231 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
imp 1567 1612
imp 1613 89
imp 1614 89
all 1615
imp 1616 89
spec 1615 1 1068
= 127 224
imp 1619 89
all 1620
imp 1621 89
imp 1622 89
imp 222 1623
imp 1624 89
= 127 241
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
imp 239 1630
imp 1631 89
= 634 264
imp 1633 89
all 1634
imp 1635 89
imp 1636 89
imp 261 1637
imp 1638 89
= 634 279
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
imp 277 1644
imp 1645 89
= 634 297
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
imp 295 1651
imp 1652 89
imp 1646 1653
imp 1639 1654
imp 1229 1655
all 1656
all 1657
all 1658
= 169 1236
imp 1660 89
all 1661
imp 1662 89
+ 1241 17
= 127 1664
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
imp 1663 1669
imp 1670 89
imp 1671 89
imp 1659 1672
imp 1673 89
imp 1674 89
imp 1632 1675
imp 1676 89
imp 1677 89
imp 1625 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
spec 1445 17 1068
* 51 17
s 1685
= 216 1686
imp 1687 89
all 1688
imp 1689 89
* 1 1686
+ 1691 0
= 112 1692
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
imp 1690 1697
imp 1698 89
* 232 17
s 1700
= 233 1701
imp 1702 89
all 1703
imp 1704 89
* 1 1701
+ 1706 51
= 112 1707
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
imp 1705 1712
imp 1713 89
= 169 514
imp 1715 89
all 1716
imp 1717 89
* 1 514
+ 1719 17
= 627 1720
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
imp 1718 1725
imp 1726 89
* 250 262
s 1728
= 7 1729
imp 1730 89
all 1731
imp 1732 89
* 1 1729
+ 1734 5
= 627 1735
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
imp 1733 1740
imp 1741 89
* 289 262
s 1743
= 288 1744
imp 1745 89
all 1746
imp 1747 89
* 1 1744
+ 1749 18
= 627 1750
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
imp 1748 1755
imp 1756 89
imp 1742 1757
imp 1727 1758
imp 916 1759
all 1760
all 1761
all 1762
imp 1763 1513
imp 1764 89
imp 1765 89
imp 1714 1766
imp 1767 89
imp 1768 89
imp 1699 1769
imp 1770 89
spec 1681 5 1068
mp 1699 1068 1068
mp 1714 1068 1068
+ 882 1
= 1775 1265
imp 1776 89
all 1777
imp 1778 89
* 676 627
s 1780
= 780 1781
imp 1782 89
all 1783
imp 1784 89
* 1 1781
+ 1786 112
= 634 1787
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
imp 1785 1792
imp 1793 89
* 882 627
s 1795
= 7 1796
imp 1797 89
all 1798
imp 1799 89
* 1 1796
+ 1801 5
= 634 1802
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
imp 1800 1807
imp 1808 89
s 135
+ 1810 1
* 1087 627
s 1812
= 1811 1813
imp 1814 89
all 1815
imp 1816 89
* 1 1813
+ 1818 135
= 634 1819
imp 1820 89
all 1821
imp 1822 89
imp 1823 89
imp 1817 1824
imp 1825 89
imp 1809 1826
imp 1794 1827
imp 1779 1828
+ 964 1
= 1830 1448
imp 1831 89
all 1832
imp 1833 89
* 678 634
s 1835
= 169 1836
imp 1837 89
all 1838
imp 1839 89
* 1 1836
+ 1841 17
= 805 1842
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
imp 1840 1847
imp 1848 89
* 964 634
s 1850
= 7 1851
imp 1852 89
all 1853
imp 1854 89
* 1 1851
+ 1856 5
= 805 1857
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
imp 1855 1862
imp 1863 89
* 965 634
s 1865
= 288 1866
imp 1867 89
all 1868
imp 1869 89
* 1 1866
+ 1871 18
= 805 1872
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
imp 1870 1877
imp 1878 89
imp 1864 1879
imp 1849 1880
imp 1834 1881
all 1882
= 251 1568
imp 1884 89
all 1885
imp 1886 89
* 249 805
s 1888
= 169 1889
imp 1890 89
all 1891
imp 1892 89
* 1 1889
+ 1894 17
= 838 1895
imp 1896 89
all 1897
imp 1898 89
imp 1899 89
imp 1893 1900
imp 1901 89
* 250 805
s 1903
= 7 1904
imp 1905 89
all 1906
imp 1907 89
* 1 1904
+ 1909 5
= 838 1910
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
imp 1908 1915
imp 1916 89
* 289 805
s 1918
= 288 1919
imp 1920 89
all 1921
imp 1922 89
* 1 1919
+ 1924 18
= 838 1925
imp 1926 89
all 1927
imp 1928 89
imp 1929 89
imp 1923 1930
imp 1931 89
imp 1917 1932
imp 1902 1933
imp 1887 1934
all 1935
all 1936
spec 1937 17 1068
spec 1883 5 1938
spec 1829 1 1939
+ 805 1
= 1941 951
imp 1942 89
all 1943
imp 1944 89
= 1775 838
imp 1946 89
all 1947
imp 1948 89
+ 838 1
= 1950 5
imp 1951 89
all 1952
imp 1953 89
= 1775 5
imp 1955 89
all 1956
imp 1957 89
imp 1954 1958
imp 1949 1959
= 1830 17
imp 1961 89
all 1962
imp 1963 89
= 1830 5
imp 1965 89
all 1966
imp 1967 89
imp 108 1968
imp 1964 1969
all 1970
s 168
spec 125 1972 1068
spec 1971 634 1973
spec 1960 873 1974
mp 916 1975 1068
spec 102 634 1068
mp 1945 1976 1977
mp 1191 1940 1978
mp 1727 1979 1068
mp 1742 1980 1068
intro 1981
intro 1982
intro 1983
gen 1984
gen 1985
gen 1986
mp 1763 1068 1987
mp 1512 1988 1068
intro 1989
mp 1765 1774 1990
intro 1991
mp 1768 1773 1992
intro 1993
mp 1771 1772 1994
intro 1995
mp 1683 1684 1996
intro 1997
mp 1447 1068 1998
= 169 1266
imp 2000 89
all 2001
imp 2002 89
imp 643 395
imp 2003 2004
all 2005
all 2006
imp 2007 89
imp 1476 2008
imp 2009 89
imp 2010 89
all 2011
imp 2012 89
imp 2013 89
all 2014
= 780 1583
imp 2016 89
all 2017
imp 2018 89
+ 1588 112
= 17 2020
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
imp 2019 2025
imp 2026 89
= 169 1449
imp 2028 89
all 2029
imp 2030 89
imp 2031 815
all 2032
all 2033
imp 2034 89
imp 2027 2035
imp 2036 89
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
all 2041
imp 2042 89
+ 1 112
imp 847 395
imp 798 2045
all 2046
all 2047
imp 2048 89
imp 794 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
all 2057
= 1409 807
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
imp 804 2063
imp 2064 89
imp 2065 395
imp 798 2066
all 2067
all 2068
imp 2069 89
imp 794 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
all 2078
all 2079
spec 830 17 1068
spec 2080 5 2081
spec 2058 882 2082
spec 2043 2044 2083
+ 127 634
s 2085
+ 2086 1
= 2087 1583
imp 2088 89
all 2089
imp 2090 89
+ 1588 2085
= 17 2092
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
imp 2091 2097
imp 2098 89
imp 2099 89
imp 1577 2100
imp 2101 89
imp 2102 89
imp 248 2103
imp 2104 89
imp 2105 89
imp 231 2106
imp 2107 89
imp 2108 89
all 2109
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
v n12
s 2115
s 2116
= 251 2117
imp 2118 89
all 2119
imp 2120 89
imp 2121 306
all 2122
all 2123
all 2124
+ 262 805
s 2126
+ 2127 1
s 1266
* 2129 5
s 2130
= 2128 2131
imp 2132 89
all 2133
imp 2134 89
* 1 2131
+ 2136 2126
= 17 2137
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
imp 2135 2142
imp 2143 89
imp 2144 89
imp 2125 2145
imp 2146 89
imp 2147 89
imp 248 2148
imp 2149 89
imp 2150 89
imp 231 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
= 112 224
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
imp 222 2164
imp 2165 89
= 112 241
imp 2167 89
all 2168
imp 2169 89
imp 2170 89
imp 239 2171
imp 2172 89
= 627 264
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
imp 261 2178
imp 2179 89
= 627 279
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
imp 277 2185
imp 2186 89
= 627 297
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
imp 295 2192
imp 2193 89
imp 2187 2194
imp 2180 2195
imp 1573 2196
all 2197
all 2198
all 2199
= 112 2092
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
imp 2091 2205
imp 2206 89
imp 2207 89
imp 2200 2208
imp 2209 89
imp 2210 89
imp 2173 2211
imp 2212 89
imp 2213 89
imp 2166 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
spec 2157 5 1068
spec 2217 1 1068
* 51 127
s 2222
= 216 2223
imp 2224 89
all 2225
imp 2226 89
* 1 2223
+ 2228 0
= 262 2229
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
imp 2227 2234
imp 2235 89
= 216 1078
imp 2237 89
all 2238
imp 2239 89
= 216 952
imp 2241 89
all 2242
imp 2243 89
* 51 262
s 2245
= 7 2246
imp 2247 89
all 2248
imp 2249 89
* 1 2246
+ 2251 5
= 627 2252
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
imp 2250 2257
imp 2258 89
= 7 1686
imp 2260 89
all 2261
imp 2262 89
+ 1691 5
= 112 2264
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
imp 2263 2269
imp 2270 89
imp 2259 2271
imp 2244 2272
spec 2006 0 1068
spec 2273 0 2274
spec 329 1234 1068
mp 2240 2275 2276
mp 2236 2277 1068
mp 231 1068 2278
* 232 127
s 2280
= 233 2281
imp 2282 89
all 2283
imp 2284 89
* 1 2281
+ 2286 51
= 262 2287
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
imp 2285 2292
imp 2293 89
= 233 1078
imp 2295 89
all 2296
imp 2297 89
= 233 952
imp 2299 89
all 2300
imp 2301 89
* 232 262
s 2303
= 7 2304
imp 2305 89
all 2306
imp 2307 89
* 1 2304
+ 2309 5
= 627 2310
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
imp 2308 2315
imp 2316 89
= 7 1701
imp 2318 89
all 2319
imp 2320 89
+ 1706 5
= 112 2322
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
imp 2321 2327
imp 2328 89
imp 2317 2329
imp 2302 2330
spec 2006 51 1068
spec 2331 51 2332
= 216 873
imp 2334 89
all 2335
imp 2336 89
= 233 6
imp 2338 89
all 2339
imp 2340 89
imp 414 2341
spec 175 51 1068
spec 2342 1234 2343
spec 329 627 1068
mp 2337 2344 2345
mp 2298 2333 2346
mp 2294 2347 1068
mp 248 1068 2348
= 17 838
imp 2350 89
= 251 1448
imp 2352 89
all 2353
imp 2354 89
* 289 634
s 2356
= 288 2357
imp 2358 89
all 2359
imp 2360 89
* 1 2357
+ 2362 18
= 805 2363
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
imp 2361 2368
imp 2369 89
+ 289 1
= 2371 1449
imp 2372 89
all 2373
imp 2374 89
+ 1087 1
= 2376 1569
imp 2377 89
all 2378
imp 2379 89
* 1087 805
s 2381
= 7 2382
imp 2383 89
all 2384
imp 2385 89
* 1 2382
+ 2387 5
= 838 2388
imp 2389 89
all 2390
imp 2391 89
imp 2392 89
imp 2386 2393
imp 2394 89
* 1087 262
s 2396
= 7 2397
imp 2398 89
all 2399
imp 2400 89
* 1 2397
+ 2402 5
= 627 2403
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
imp 2401 2408
imp 2409 89
imp 2395 2410
imp 2380 2411
= 169 2117
imp 2413 89
all 2414
imp 2415 89
* 168 838
s 2417
= 7 2418
imp 2419 89
all 2420
imp 2421 89
* 1 2418
+ 2423 5
= 1409 2424
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
imp 2422 2429
imp 2430 89
imp 2431 643
imp 2416 2432
all 2433
spec 2434 1972 1068
spec 2412 8 2435
= 2376 6
imp 2437 89
all 2438
imp 2439 89
imp 1958 2440
spec 175 1972 1068
spec 2441 1265 2442
mp 2355 2443 1068
mp 2375 2436 2444
* 250 634
s 2446
= 7 2447
imp 2448 89
all 2449
imp 2450 89
* 1 2447
+ 2452 5
= 805 2453
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
imp 2451 2458
imp 2459 89
* 249 634
s 2461
= 169 2462
imp 2463 89
all 2464
imp 2465 89
* 1 2462
+ 2467 17
= 805 2468
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
imp 2466 2473
imp 2474 89
= 1775 1568
imp 2476 89
all 2477
imp 2478 89
* 676 805
s 2480
= 780 2481
imp 2482 89
all 2483
imp 2484 89
* 1 2481
+ 2486 112
= 838 2487
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
imp 2485 2492
imp 2493 89
* 882 805
s 2495
= 7 2496
imp 2497 89
all 2498
imp 2499 89
* 1 2496
+ 2501 5
= 838 2502
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
imp 2500 2507
imp 2508 89
= 1811 2382
imp 2510 89
all 2511
imp 2512 89
+ 2387 135
= 838 2514
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
imp 2513 2519
imp 2520 89
imp 2509 2521
imp 2494 2522
imp 2479 2523
= 1830 2116
imp 2525 89
all 2526
imp 2527 89
* 678 838
s 2529
= 169 2530
imp 2531 89
all 2532
imp 2533 89
* 1 2530
+ 2535 17
= 1409 2536
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
imp 2534 2541
imp 2542 89
* 964 838
s 2544
= 7 2545
imp 2546 89
all 2547
imp 2548 89
* 1 2545
+ 2550 5
= 1409 2551
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
imp 2549 2556
imp 2557 89
* 965 838
s 2559
= 288 2560
imp 2561 89
all 2562
imp 2563 89
* 1 2560
+ 2565 18
= 1409 2566
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
imp 2564 2571
imp 2572 89
imp 2558 2573
imp 2543 2574
imp 2528 2575
all 2576
v n13
s 2578
= 251 2579
imp 2580 89
all 2581
imp 2582 89
* 249 1409
s 2584
= 169 2585
imp 2586 89
all 2587
imp 2588 89
* 1 2585
+ 2590 17
= 1529 2591
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
imp 2589 2596
imp 2597 89
* 250 1409
s 2599
= 7 2600
imp 2601 89
all 2602
imp 2603 89
* 1 2600
+ 2605 5
= 1529 2606
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
imp 2604 2611
imp 2612 89
* 289 1409
s 2614
= 288 2615
imp 2616 89
all 2617
imp 2618 89
* 1 2615
+ 2620 18
= 1529 2621
imp 2622 89
all 2623
imp 2624 89
imp 2625 89
imp 2619 2626
imp 2627 89
imp 2613 2628
imp 2598 2629
imp 2583 2630
all 2631
all 2632
spec 2633 17 1068
spec 2577 5 2634
spec 2524 1 2635
mp 2355 2636 1068
= 780 1449
imp 2638 89
all 2639
imp 2640 89
all 2434
s 2579
= 169 2643
imp 2644 89
all 2645
imp 2646 89
* 168 1409
s 2648
= 7 2649
imp 2650 89
all 2651
imp 2652 89
* 1 2649
+ 2654 5
= 1529 2655
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
imp 2653 2660
imp 2661 89
imp 2662 814
imp 2647 2663
all 2664
all 2665
= 677 1569
imp 2667 89
all 2668
imp 2669 89
* 676 262
s 2671
= 7 2672
imp 2673 89
all 2674
imp 2675 89
* 1 2672
+ 2677 5
= 627 2678
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
imp 2676 2683
imp 2684 89
= 7 2481
imp 2686 89
all 2687
imp 2688 89
+ 2486 5
= 838 2690
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
imp 2689 2695
imp 2696 89
imp 2685 2697
imp 2670 2698
imp 2666 2699
v n14
s 2701
s 2702
= 169 2703
imp 2704 89
all 2705
imp 2706 89
* 168 1529
s 2708
= 7 2709
imp 2710 89
all 2711
imp 2712 89
* 1 2709
+ 2714 5
= 2115 2715
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
imp 2713 2720
imp 2721 89
imp 2722 847
imp 2707 2723
all 2724
all 2725
imp 643 2431
imp 2416 2727
imp 2726 2728
all 2729
* 168 2115
s 2731
= 7 2732
imp 2733 89
all 2734
imp 2735 89
* 1 2732
+ 2737 5
= 2578 2738
imp 2739 89
all 2740
imp 2741 89
imp 2742 89
imp 2736 2743
imp 2744 89
imp 2745 2431
imp 626 2746
all 2747
all 2748
imp 814 2662
imp 855 2750
imp 2749 2751
all 2752
all 2753
* 168 2578
s 2755
= 7 2756
imp 2757 89
all 2758
imp 2759 89
* 1 2756
+ 2761 5
= 2701 2762
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
imp 2760 2767
imp 2768 89
= 1529 636
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
imp 633 2774
imp 2775 89
imp 2769 2776
imp 626 2777
all 2778
all 2779
= 838 758
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
imp 756 2785
imp 2786 89
imp 2787 2722
imp 855 2788
imp 2780 2789
all 2790
all 2791
all 2792
* 168 2701
s 2794
= 7 2795
imp 2796 89
all 2797
imp 2798 89
v n15
* 1 2795
+ 2801 5
= 2800 2802
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
imp 2799 2807
imp 2808 89
imp 2809 643
imp 626 2810
all 2811
all 2812
imp 862 2745
imp 855 2814
imp 2813 2815
all 2816
all 2817
all 2818
all 2819
v n16
= 2821 840
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
imp 837 2826
imp 2827 89
imp 2828 643
imp 626 2829
all 2830
all 2831
= 2701 636
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
imp 633 2837
imp 2838 89
imp 862 2839
imp 855 2840
imp 2832 2841
all 2842
all 2843
all 2844
all 2845
all 2846
spec 871 634 1068
spec 2847 627 2848
spec 2820 127 2849
spec 2793 112 2850
spec 2754 1266 2851
spec 2730 17 2852
spec 2700 5 2853
mp 2642 2854 1068
= 780 250
imp 2856 89
all 2857
imp 2858 89
= 677 882
imp 2860 89
all 2861
imp 2862 89
= 677 5
imp 2864 89
all 2865
imp 2866 89
imp 1958 2867
imp 2863 2868
+ 678 1
= 2870 17
imp 2871 89
all 2872
imp 2873 89
= 2870 5
imp 2875 89
all 2876
imp 2877 89
imp 108 2878
imp 2874 2879
all 2880
spec 125 168 1068
spec 2881 1972 2882
spec 2869 1266 2883
spec 102 168 1068
mp 2859 2884 2885
mp 1453 2886 1068
mp 2641 2855 2887
mp 271 2888 1068
mp 2475 2637 2889
= 1775 1569
imp 2891 89
all 2892
imp 2893 89
* 882 262
s 2895
= 7 2896
imp 2897 89
all 2898
imp 2899 89
* 1 2896
+ 2901 5
= 627 2902
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
imp 2900 2907
imp 2908 89
imp 2909 2509
imp 2894 2910
imp 2666 2911
spec 2730 168 2852
spec 2912 1 2913
mp 2642 2914 1068
mp 1453 2915 1068
mp 286 2916 1068
mp 2460 2890 2917
mp 2370 2445 2918
intro 2919
= 780 1409
imp 2921 89
all 2922
imp 2923 89
= 1775 6
imp 2925 89
all 2926
imp 2927 89
imp 2867 2928
spec 175 168 1068
spec 2929 838 2930
= 113 1409
imp 2932 89
all 2933
imp 2934 89
= 112 1
imp 2936 89
imp 2937 2867
imp 750 2938
spec 210 17 1068
spec 2939 838 2940
= 780 1448
imp 2942 89
all 2943
imp 2944 89
= 677 6
imp 2946 89
all 2947
imp 2948 89
imp 2949 750
spec 437 17 1068
spec 2950 838 2951
imp 2928 2867
spec 437 168 1068
spec 2953 1265 2954
mp 1453 2955 1068
mp 2945 2952 2956
mp 2935 2941 2957
mp 2351 2958 1068
mp 2924 2931 2959
mp 2355 2920 2960
mp 304 1068 2961
intro 2962
+ 112 17
s 2964
+ 2965 1
s 6
s 2967
* 2968 262
s 2969
= 2966 2970
imp 2971 89
all 2972
imp 2973 89
* 1 2970
+ 2975 2964
= 627 2976
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
imp 2974 2981
imp 2982 89
= 1 112
refl 17
law 2985
subst 2984 17 838 1068 2986
+ 5 17
s 2988
+ 2989 1
s 1569
* 2991 262
s 2992
= 2990 2993
imp 2994 89
all 2995
imp 2996 89
* 1 2993
+ 2998 2988
= 627 2999
imp 3000 89
all 3001
imp 3002 89
imp 3003 89
imp 2997 3004
imp 3005 89
* 1448 127
s 3007
= 169 3008
imp 3009 89
all 3010
imp 3011 89
* 1 3008
+ 3013 17
= 262 3014
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
imp 3012 3019
imp 3020 89
+ 1234 1
= 3022 3008
imp 3023 89
all 3024
imp 3025 89
+ 3013 627
= 262 3027
imp 3028 89
all 3029
imp 3030 89
imp 3031 89
imp 3026 3032
imp 3033 89
+ 873 1
* 1568 262
s 3036
= 3035 3037
imp 3038 89
all 3039
imp 3040 89
* 1 3037
+ 3042 634
= 627 3043
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
imp 3041 3048
imp 3049 89
= 7 3037
imp 3051 89
all 3052
imp 3053 89
+ 3042 5
= 627 3055
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
imp 3054 3060
imp 3061 89
= 627 1
imp 3062 3063
imp 3050 3064
* 2116 627
s 3066
= 169 3067
imp 3068 89
all 3069
imp 3070 89
* 1 3067
+ 3072 17
= 634 3073
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
imp 3071 3078
imp 3079 89
= 7 3067
imp 3081 89
all 3082
imp 3083 89
+ 3072 5
= 634 3085
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
imp 3084 3090
imp 3091 89
imp 3092 104
imp 3080 3093
all 3094
= 7 2462
imp 3096 89
all 3097
imp 3098 89
+ 2467 5
= 805 3100
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
imp 3099 3105
imp 3106 89
imp 3107 104
imp 2475 3108
all 3109
all 3110
= 838 264
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
imp 261 3116
imp 3117 89
= 838 732
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
imp 731 3123
imp 3124 89
imp 3125 104
imp 3118 3126
all 3127
all 3128
all 3129
spec 745 127 1068
spec 3130 112 3131
spec 3111 838 3132
spec 3095 262 3133
spec 3065 5 3134
* 1448 634
s 3136
= 3022 3137
imp 3138 89
all 3139
imp 3140 89
* 1 3137
+ 3142 627
= 805 3143
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
imp 3141 3148
imp 3149 89
+ 1448 1
= 3151 1449
imp 3152 89
all 3153
imp 3154 89
+ 1568 1
= 3156 1569
imp 3157 89
all 3158
imp 3159 89
* 1568 805
s 3161
= 7 3162
imp 3163 89
all 3164
imp 3165 89
* 1 3162
+ 3167 5
= 838 3168
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
imp 3166 3173
imp 3174 89
imp 3175 3062
imp 3160 3176
spec 2434 838 1068
spec 3177 262 3178
= 3151 1448
imp 3180 89
all 3181
imp 3182 89
= 3156 1568
imp 3184 89
all 3185
imp 3186 89
= 3156 5
imp 3188 89
all 3189
imp 3190 89
imp 3191 3191
imp 3187 3192
+ 2116 1
= 3194 17
imp 3195 89
all 3196
imp 3197 89
= 3194 5
imp 3199 89
all 3200
imp 3201 89
imp 108 3202
imp 3198 3203
all 3204
spec 125 1265 1068
spec 3205 1265 3206
spec 3193 1266 3207
spec 92 1265 1068
mp 3183 3208 3209
spec 102 1265 1068
mp 3155 3210 3211
mp 3155 3179 3212
mp 3150 3213 1068
mp 3034 3135 3214
* 6 262
s 3216
= 780 3217
imp 3218 89
all 3219
imp 3220 89
* 1 3217
+ 3222 112
= 627 3223
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
imp 3221 3228
imp 3229 89
subst 3230 17 838 1068 1068
mp 3021 3215 3231
+ 634 5
s 3233
+ 3234 1
= 3235 2993
imp 3236 89
all 3237
imp 3238 89
+ 2998 3233
= 627 3240
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
imp 3239 3245
imp 3246 89
* 1449 127
s 3248
= 7 3249
imp 3250 89
all 3251
imp 3252 89
* 1 3249
+ 3254 5
= 262 3255
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
imp 3253 3260
imp 3261 89
+ 1265 1
= 3263 3249
imp 3264 89
all 3265
imp 3266 89
+ 3254 838
= 262 3268
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
imp 3267 3273
imp 3274 89
* 1569 262
s 3276
= 3151 3277
imp 3278 89
all 3279
imp 3280 89
* 1 3277
+ 3282 1409
= 627 3283
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
imp 3281 3288
imp 3289 89
= 7 3277
imp 3291 89
all 3292
imp 3293 89
+ 3282 5
= 627 3295
imp 3296 89
all 3297
imp 3298 89
imp 3299 89
imp 3294 3300
imp 3301 89
= 838 1
imp 3302 3303
imp 3290 3304
* 2117 627
s 3306
= 169 3307
imp 3308 89
all 3309
imp 3310 89
* 1 3307
+ 3312 17
= 634 3313
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
imp 3311 3318
imp 3319 89
= 7 3307
imp 3321 89
all 3322
imp 3323 89
+ 3312 5
= 634 3325
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
imp 3324 3330
imp 3331 89
imp 3332 104
imp 3320 3333
all 3334
spec 3111 1265 3132
spec 3335 805 3336
spec 3305 1 3337
* 1449 634
s 3339
= 3263 3340
imp 3341 89
all 3342
imp 3343 89
* 1 3340
+ 3345 838
= 805 3346
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
imp 3344 3351
imp 3352 89
+ 1449 1
= 3354 1449
imp 3355 89
all 3356
imp 3357 89
+ 1569 1
= 3359 1569
imp 3360 89
all 3361
imp 3362 89
* 1569 805
s 3364
= 7 3365
imp 3366 89
all 3367
imp 3368 89
* 1 3365
+ 3370 5
= 838 3371
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
imp 3369 3376
imp 3377 89
imp 3378 3302
imp 3363 3379
spec 2434 1265 1068
spec 3380 805 3381
spec 92 1266 1068
mp 3358 3382 3383
mp 3353 3384 1068
mp 3275 3338 3385
* 2967 262
s 3387
= 169 3388
imp 3389 89
all 3390
imp 3391 89
* 1 3388
+ 3393 17
= 627 3394
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
imp 3392 3399
imp 3400 89
subst 3401 17 838 1068 1068
mp 3262 3386 3402
subst 3247 805 1 3403 1068
subst 3006 262 5 3232 3404
subst 2983 838 17 2987 3405
mp 304 1068 3406
intro 3407
mp 2351 2963 3408
intro 3409
dne 3410
intro 3411
intro 3412
intro 3413
gen 3414
gen 3415
gen 3416
mp 1457 1068 3417
mp 1476 3418 1068
intro 3419
mp 1479 2349 3420
intro 3421
mp 1482 2279 3422
intro 3423
mp 1485 2221 3424
intro 3425
mp 2219 2220 3426
intro 3427
intro 3428
mp 2007 1068 1068
intro 3430
intro 3431
mp 2009 1068 3432
intro 3433
dne 3434
mp 2007 3429 3435
intro 3436
mp 1476 1068 1068
intro 3438
intro 3439
mp 2009 1068 3440
intro 3441
dne 3442
mp 1476 3437 3443
intro 3444
mp 2010 3445 1068
mp 2159 1068 3446
intro 3447
gen 3448
mp 2012 1068 3449
intro 3450
dne 3451
mp 2114 1068 3452
intro 3453
gen 3454
mp 2015 2084 3455
intro 3456
dne 3457
mp 1491 1999 3458
intro 3459
mp 1494 1618 3460
intro 3461
mp 1617 1068 3462
intro 3463
gen 3464
mp 1514 1528 3465
intro 3466
dne 3467
intro 3468
mp 897 1068 1068
intro 3470
intro 3471
mp 899 1068 3472
intro 3473
dne 3474
mp 897 3469 3475
intro 3476
mp 881 1068 1068
intro 3478
intro 3479
mp 899 1068 3480
intro 3481
dne 3482
mp 881 3477 3483
intro 3484
mp 900 1068 1068
intro 3486
intro 3487
mp 902 1068 3488
intro 3489
dne 3490
mp 900 3485 3491
intro 3492
mp 248 1068 1068
intro 3494
intro 3495
mp 902 1068 3496
intro 3497
dne 3498
mp 248 3493 3499
intro 3500
mp 903 1068 1068
intro 3502
intro 3503
mp 905 1068 3504
intro 3505
dne 3506
mp 903 3501 3507
intro 3508
mp 231 1068 1068
intro 3510
intro 3511
mp 905 1068 3512
intro 3513
dne 3514
mp 231 3509 3515
intro 3516
mp 906 3517 1068
mp 1497 1068 3518
intro 3519
gen 3520
mp 908 1068 3521
intro 3522
dne 3523
mp 1408 1068 3524
intro 3525
gen 3526
mp 911 1068 3527
intro 3528
dne 3529
intro 3530
gen 3531
gen 3532
mp 1004 1372 3533
intro 3534
imp 3107 89
all 3536
imp 847 89
all 3538
imp 3539 89
= 1409 388
imp 3541 89
all 3542
imp 3543 89
imp 3544 89
imp 377 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
all 3550
spec 405 627 1068
spec 3551 262 3552
spec 3540 5 3553
= 7 514
imp 3555 89
all 3556
imp 3557 89
+ 1719 5
= 627 3559
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
imp 3558 3564
imp 3565 89
= 169 1781
imp 3567 89
all 3568
imp 3569 89
+ 1786 17
= 634 3571
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
imp 3570 3576
imp 3577 89
= 7 1781
imp 3579 89
all 3580
imp 3581 89
+ 1786 5
= 634 3583
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
imp 3582 3588
imp 3589 89
imp 3590 104
imp 3578 3591
= 7 1836
imp 3593 89
all 3594
imp 3595 89
+ 1841 5
= 805 3597
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
imp 3596 3602
imp 3603 89
imp 3604 104
imp 1849 3605
all 3606
= 7 1889
imp 3608 89
all 3609
imp 3610 89
+ 1894 5
= 838 3612
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
imp 3611 3617
imp 3618 89
imp 3619 104
imp 1902 3620
all 3621
all 3622
= 1409 264
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
imp 261 3628
imp 3629 89
= 1409 732
imp 3631 89
all 3632
imp 3633 89
imp 3634 89
imp 731 3635
imp 3636 89
imp 3637 104
imp 3630 3638
all 3639
all 3640
all 3641
spec 745 262 1068
spec 3642 127 3643
spec 3623 17 3644
spec 3607 1 3645
spec 3592 5 3646
= 780 127
imp 3648 89
all 3649
imp 3650 89
= 677 262
imp 3652 89
all 3653
imp 3654 89
imp 2697 3590
imp 3655 3656
imp 2431 814
imp 798 3658
all 3659
spec 3660 17 1068
spec 3657 1 3661
mp 3651 3662 1068
mp 3107 3663 1068
mp 3566 3647 3664
mp 1727 3665 1068
subst 2697 1 5 3666 1068
mp 2475 1068 3667
intro 3668
gen 3669
mp 3537 3554 3670
intro 3671
dne 3672
intro 3673
intro 3674
intro 3675
gen 3676
gen 3677
gen 3678
gen 3679
gen 3680
gen 3681
gen 3682
mp 872 3535 3683
intro 3684
imp 494 453
imp 414 3686
all 3687
+ 262 17
+ 3689 1
= 3690 5
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
imp 3688 3695
imp 3696 89
imp 3697 89
imp 414 3698
imp 3699 89
imp 3700 89
all 3701
+ 627 112
+ 3703 1
= 3704 5
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
imp 456 3709
imp 3710 89
imp 3711 89
imp 414 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
spec 466 113 1068
spec 3717 5 3718
= 677 922
imp 3720 89
all 3721
imp 3722 89
+ 927 127
= 17 3724
imp 3725 89
all 3726
imp 3727 89
imp 3728 89
imp 3723 3729
imp 3730 89
= 169 634
imp 3732 89
all 3733
imp 3734 89
imp 3735 2045
all 3736
all 3737
imp 3738 89
imp 3731 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
imp 814 765
imp 798 3748
all 3749
all 3750
imp 3751 89
all 3752
+ 262 1
= 3754 5
imp 3755 89
all 3756
imp 3757 89
= 8 262
imp 3759 89
all 3760
imp 3761 89
imp 3762 453
imp 414 3763
all 3764
+ 627 1
= 3766 5
imp 3767 89
all 3768
imp 3769 89
imp 847 765
imp 3735 3771
all 3772
all 3773
imp 3774 89
all 3775
imp 3776 89
imp 3770 3777
imp 3765 3778
imp 414 3779
+ 634 1
= 3781 5
imp 3782 89
all 3783
imp 3784 89
imp 2431 765
imp 626 3786
all 3787
all 3788
imp 3789 89
all 3790
imp 3791 89
imp 3785 3792
imp 456 3793
imp 414 3794
all 3795
= 1941 5
imp 3797 89
all 3798
imp 3799 89
imp 2776 765
imp 626 3801
all 3802
all 3803
imp 3804 89
all 3805
imp 3806 89
imp 3800 3807
imp 456 3808
imp 414 3809
all 3810
all 3811
spec 778 127 1068
spec 3812 112 3813
spec 3796 17 3814
spec 3780 1 3815
mp 414 3816 1068
mp 3688 3817 1068
= 3754 3689
imp 3819 89
all 3820
imp 3821 89
= 3766 3703
imp 3823 89
all 3824
imp 3825 89
imp 3708 3770
imp 3826 3827
= 3781 17
imp 3829 89
all 3830
imp 3831 89
imp 108 3785
imp 3832 3833
all 3834
+ 127 5
spec 125 127 1068
spec 3835 3836 3837
spec 3828 1 3838
= 3836 3836
spec 3820 5 1068
refl 3836
law 3842
mp 3840 3841 3843
intro 3844
mp 3822 3839 3845
mp 3694 3846 1068
mp 3758 3818 3847
= 2870 1236
imp 3849 89
all 3850
imp 3851 89
+ 1241 262
= 17 3853
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
imp 3852 3858
imp 3859 89
= 169 805
imp 3861 89
all 3862
imp 3863 89
imp 2431 395
imp 3864 3865
all 3866
all 3867
imp 3868 89
imp 3860 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
* 678 112
s 3878
= 677 3879
imp 3880 89
all 3881
imp 3882 89
* 1 3879
+ 3884 127
= 5 3885
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
imp 3883 3890
imp 3891 89
= 7 511
imp 3893 89
all 3894
imp 3895 89
* 1 511
+ 3897 5
= 127 3898
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
imp 3896 3903
imp 3904 89
= 112 3898
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
imp 3896 3910
imp 3911 89
imp 3905 3912
imp 3735 3913
all 3914
all 3915
imp 3916 89
imp 3892 3917
imp 3918 89
imp 3919 89
all 3920
imp 3762 546
imp 414 3922
all 3923
= 8 627
imp 3925 89
all 3926
imp 3927 89
imp 3928 612
imp 414 3929
all 3930
* 1234 127
s 3932
= 169 3933
imp 3934 89
all 3935
imp 3936 89
* 1 3933
+ 3938 17
= 5 3939
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
imp 3937 3944
imp 3945 89
= 262 636
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
imp 633 3951
imp 3952 89
imp 3953 650
imp 3864 3954
all 3955
all 3956
imp 3957 89
imp 3946 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
imp 449 3963
imp 3931 3964
imp 608 3965
imp 449 498
imp 414 3967
all 3968
= 5 1720
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
imp 1718 3974
imp 3975 89
= 627 807
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
imp 804 3981
imp 3982 89
= 112 807
imp 3984 89
all 3985
imp 3986 89
imp 3987 89
imp 804 3988
imp 3989 89
imp 3983 3990
imp 626 3991
all 3992
all 3993
imp 3994 89
imp 3976 3995
imp 3996 89
imp 3997 89
all 3998
imp 3999 89
imp 494 4000
imp 3969 4001
imp 490 4002
all 4003
spec 666 1 1068
spec 665 5 4005
spec 4004 112 4006
spec 3966 17 4007
mp 410 4008 1068
mp 3924 4009 1068
= 3704 17
imp 4011 89
all 4012
imp 4013 89
= 113 3703
imp 4015 89
all 4016
imp 4017 89
+ 634 127
= 128 4019
imp 4020 89
all 4021
imp 4022 89
+ 4019 1
= 4024 5
imp 4025 89
all 4026
imp 4027 89
imp 4028 750
imp 4023 4029
= 3754 17
imp 4031 89
all 4032
imp 4033 89
imp 108 3758
imp 4034 4035
all 4036
spec 125 17 1068
spec 4037 3689 4038
spec 4030 5 4039
+ 17 262
= 4041 3689
spec 4016 262 1068
= 113 2044
spec 15 17 1068
spec 4044 262 4045
mp 4042 4043 4046
intro 4047
mp 4018 4040 4048
mp 4014 4049 1068
mp 117 4010 4050
= 3022 1419
imp 4052 89
all 4053
imp 4054 89
+ 1424 627
= 17 4056
imp 4057 89
all 4058
imp 4059 89
imp 4060 89
imp 4055 4061
imp 4062 89
= 169 838
imp 4064 89
all 4065
imp 4066 89
imp 2662 395
imp 4067 4068
all 4069
all 4070
imp 4071 89
imp 4063 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
spec 4078 1 1068
imp 847 3912
imp 3735 4082
all 4083
all 4084
imp 4085 89
imp 3892 4086
imp 4087 89
spec 3872 17 1068
mp 3892 1068 1068
= 780 805
imp 4091 89
all 4092
imp 4093 89
* 249 627
s 4095
= 7 4096
imp 4097 89
all 4098
imp 4099 89
* 1 4096
+ 4101 5
= 262 4102
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
imp 4100 4107
imp 4108 89
= 127 4102
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
imp 4100 4114
imp 4115 89
imp 4109 4116
imp 4094 4117
= 262 807
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
imp 804 4123
imp 4124 89
imp 3983 4125
imp 4067 4126
all 4127
spec 4128 5 1068
spec 4118 1 4129
mp 3735 4130 1068
* 249 838
s 4132
= 7 4133
imp 4134 89
all 4135
imp 4136 89
* 1 4133
+ 4138 5
= 1409 4139
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
imp 4137 4144
imp 4145 89
imp 4146 4109
imp 4094 4147
imp 2662 3983
imp 4067 4149
all 4150
spec 4151 5 1068
spec 4148 1 4152
mp 3735 4153 1068
mp 847 4154 1068
mp 3905 4131 4155
intro 4156
intro 4157
gen 4158
gen 4159
mp 4085 4090 4160
intro 4161
mp 4088 4089 4162
intro 4163
mp 3874 4081 4164
intro 4165
intro 4166
mp 3916 1068 1068
intro 4168
intro 4169
mp 3918 1068 4170
intro 4171
dne 4172
mp 3916 4167 4173
intro 4174
intro 4090
intro 4176
mp 3918 1068 4177
intro 4178
dne 4179
mp 3892 4175 4180
intro 4181
mp 3919 4182 1068
mp 4080 1068 4183
intro 4184
gen 4185
mp 3921 4051 4186
intro 4187
dne 4188
mp 3877 1068 4189
intro 4190
gen 4191
mp 3753 3848 4192
intro 4193
dne 4194
intro 4195
mp 3694 1068 1068
intro 4197
intro 4198
mp 3696 1068 4199
intro 4200
dne 4201
mp 3694 4196 4202
intro 4203
mp 3688 1068 1068
intro 4205
intro 4206
mp 3696 1068 4207
intro 4208
dne 4209
mp 3688 4204 4210
intro 4211
mp 3697 1068 1068
intro 4213
intro 4214
mp 3699 1068 4215
intro 4216
dne 4217
mp 3697 4212 4218
intro 4219
mp 414 1068 1068
intro 4221
intro 4222
mp 3699 1068 4223
intro 4224
dne 4225
mp 414 4220 4226
intro 4227
mp 3700 4228 1068
mp 3747 1068 4229
intro 4230
gen 4231
mp 3702 3719 4232
intro 4233
dne 4234
gen 4235
gen 4236
gen 4237
gen 4238
mp 831 3685 4239
intro 4240
= 169 127
imp 4242 89
all 4243
imp 4244 89
imp 814 3912
imp 4245 4246
all 4247
all 4248
imp 4249 89
all 4250
imp 4251 89
imp 449 4252
all 4253
= 25 17
imp 4255 89
all 4256
imp 4257 89
spec 4253 5 1068
spec 92 5 1068
mp 4258 4259 4260
intro 4261
= 169 676
imp 4263 89
all 4264
imp 4265 89
imp 4266 4246
all 4267
all 4268
imp 4269 89
all 4270
imp 4271 89
imp 553 4272
imp 4253 4273
all 4274
= 2 17
imp 4276 89
all 4277
imp 4278 89
= 169 0
imp 4280 89
all 4281
imp 4282 89
imp 4283 766
all 4284
all 4285
imp 4286 89
all 4287
imp 4288 89
imp 4279 4289
ind 4253
= 627 3898
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
imp 3896 4296
imp 4297 89
= 0 388
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
imp 377 4303
imp 4304 89
imp 4298 4305
imp 4283 4306
all 4307
all 4308
spec 4287 0 1068
= 169 17
imp 4311 89
all 4312
imp 4313 89
spec 181 5 1068
= 780 0
imp 4316 89
all 4317
imp 4318 89
= 780 5
imp 4320 89
all 4321
imp 4322 89
imp 97 4323
imp 4319 4324
= 677 17
imp 4326 89
all 4327
imp 4328 89
imp 108 2867
imp 4329 4330
all 4331
spec 125 6 1068
spec 4332 0 4333
spec 4325 5 4334
mp 4283 4335 1068
spec 97 5 1068
mp 4279 4336 4337
mp 4314 4315 4338
intro 4339
dne 4340
intro 4341
intro 4342
gen 4343
gen 4344
mp 4309 4310 4345
intro 4346
intro 4347
mp 4290 4291 4348
mp 449 1068 1068
= 169 678
imp 4351 89
all 4352
imp 4353 89
imp 847 650
imp 4354 4355
all 4356
all 4357
imp 4358 89
all 4359
imp 4360 89
= 634 4102
imp 4362 89
all 4363
imp 4364 89
imp 4365 89
imp 4100 4366
imp 4367 89
imp 4368 89
all 4369
imp 814 89
all 4371
imp 4372 89
= 838 388
imp 4374 89
all 4375
imp 4376 89
imp 4377 89
imp 377 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
all 4383
spec 405 262 1068
spec 4384 127 4385
spec 4373 5 4386
= 169 1234
imp 4388 89
all 4389
imp 4390 89
imp 2431 3990
imp 4391 4392
all 4393
all 4394
imp 4395 89
all 4396
imp 4397 89
= 169 2672
imp 4399 89
all 4400
imp 4401 89
+ 2677 17
= 5 4403
imp 4404 89
all 4405
imp 4406 89
imp 4407 89
imp 4402 4408
imp 4409 89
imp 4125 3990
imp 798 4411
all 4412
all 4413
imp 4414 89
imp 4410 4415
imp 4416 89
imp 4417 89
all 4418
= 216 262
imp 4420 89
all 4421
imp 4422 89
= 59 627
imp 4424 89
all 4425
imp 4426 89
imp 3762 4427
imp 414 4428
all 4429
* 678 627
s 4431
= 169 4432
imp 4433 89
all 4434
imp 4435 89
* 1 4432
+ 4437 17
= 5 4438
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
imp 4436 4443
imp 4444 89
= 627 840
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
imp 837 4450
imp 4451 89
= 112 840
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
imp 837 4457
imp 4458 89
imp 4452 4459
imp 3735 4460
all 4461
all 4462
imp 4463 89
imp 4445 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
imp 3762 4469
imp 4430 4470
imp 4423 4471
= 216 627
imp 4473 89
all 4474
imp 4475 89
= 59 634
imp 4477 89
all 4478
imp 4479 89
imp 449 4480
imp 414 4481
all 4482
= 5 2468
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
imp 2466 4488
imp 4489 89
= 634 2424
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
imp 2422 4495
imp 4496 89
= 112 2424
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
imp 2422 4502
imp 4503 89
imp 4497 4504
imp 626 4505
all 4506
all 4507
imp 4508 89
imp 4490 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
imp 3928 4514
imp 4483 4515
imp 4476 4516
all 4517
= 805 636
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
imp 633 4523
imp 4524 89
imp 4525 650
imp 626 4526
all 4527
all 4528
imp 4529 89
imp 622 4530
imp 4531 89
imp 4532 89
all 4533
imp 4534 89
imp 449 4535
imp 615 4536
imp 608 4537
all 4538
all 4539
spec 666 5 1068
spec 4540 112 4541
spec 4518 17 4542
spec 4472 1 4543
mp 490 4544 1068
= 8 634
imp 4546 89
all 4547
imp 4548 89
imp 4549 4427
imp 414 4550
spec 4551 1 1068
mp 414 4552 1068
= 128 627
imp 4554 89
all 4555
imp 4556 89
= 25 262
imp 4558 89
all 4559
imp 4560 89
imp 3758 108
imp 4561 4562
spec 125 1 1068
spec 124 112 4564
spec 4563 262 4565
mp 494 4566 1068
mp 4557 4567 1068
mp 3928 4553 4568
intro 4569
intro 4570
gen 4571
mp 501 4545 4572
= 3781 127
imp 4574 89
all 4575
imp 4576 89
= 25 805
imp 4578 89
all 4579
imp 4580 89
imp 3800 108
imp 4581 4582
spec 124 627 4564
spec 4583 112 4584
* 676 634
s 4586
= 7 4587
imp 4588 89
all 4589
imp 4590 89
* 1 4587
+ 4592 5
= 805 4593
imp 4594 89
all 4595
imp 4596 89
imp 4597 89
imp 4591 4598
imp 4599 89
= 8 805
imp 4601 89
all 4602
imp 4603 89
imp 4600 4604
= 8 838
imp 4606 89
all 4607
imp 4608 89
imp 847 4609
all 4610
= 8 1409
imp 4612 89
all 4613
imp 4614 89
imp 3547 4615
all 4616
all 4617
spec 671 627 1068
spec 4618 262 4619
spec 4611 17 4620
spec 4605 1 4621
mp 4368 4622 1068
mp 4549 4585 4623
mp 4577 4624 1068
mp 494 4573 4625
= 169 873
imp 4627 89
all 4628
imp 4629 89
imp 2662 4459
imp 4630 4631
all 4632
all 4633
imp 4634 89
all 4635
imp 4636 89
spec 4635 1 1068
= 5 262
imp 4639 89
= 780 634
imp 4641 89
all 4642
imp 4643 89
= 627 3612
imp 4645 89
all 4646
imp 4647 89
imp 4648 89
imp 3611 4649
imp 4650 89
= 127 3612
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
imp 3611 4656
imp 4657 89
imp 4651 4658
imp 4644 4659
= 262 2424
imp 4661 89
all 4662
imp 4663 89
imp 4664 89
imp 2422 4665
imp 4666 89
imp 4497 4667
imp 3864 4668
all 4669
spec 4670 5 1068
spec 4660 1 4671
mp 798 4672 1068
= 7 2585
imp 4674 89
all 4675
imp 4676 89
+ 2590 5
= 1529 4678
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
imp 4677 4683
imp 4684 89
imp 4685 4651
imp 4644 4686
imp 2722 4497
imp 3864 4688
all 4689
spec 4690 5 1068
spec 4687 1 4691
mp 798 4692 1068
mp 2431 4693 1068
mp 4125 4673 4694
intro 4695
= 25 627
imp 4697 89
all 4698
imp 4699 89
= 17 1
imp 4701 89
imp 4702 4323
imp 121 4703
spec 210 5 1068
spec 4704 262 4705
= 780 6
imp 4707 89
all 4708
imp 4709 89
imp 4710 121
spec 437 5 1068
spec 4711 262 4712
mp 4391 4713 1068
mp 4700 4706 4714
mp 4640 4715 1068
mp 798 4696 4716
mp 3990 1068 4717
intro 4718
* 6 805
s 4720
= 169 4721
imp 4722 89
all 4723
imp 4724 89
* 1 4721
+ 4726 17
= 127 4727
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
imp 4725 4732
imp 4733 89
= 1 17
refl 5
law 4736
subst 4735 5 262 1068 4737
* 1234 838
s 4739
= 7 4740
imp 4741 89
all 4742
imp 4743 89
* 1 4740
+ 4745 5
= 1409 4746
imp 4747 89
all 4748
imp 4749 89
imp 4750 89
imp 4744 4751
imp 4752 89
* 873 805
s 4754
= 7 4755
imp 4756 89
all 4757
imp 4758 89
* 1 4755
+ 4760 5
= 127 4761
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
imp 4759 4766
imp 4767 89
= 677 4740
imp 4769 89
all 4770
imp 4771 89
+ 4745 127
= 1409 4773
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
imp 4772 4778
imp 4779 89
* 873 1409
s 4781
= 2870 4782
imp 4783 89
all 4784
imp 4785 89
* 1 4782
+ 4787 262
= 1529 4788
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
imp 4786 4793
imp 4794 89
= 7 4782
imp 4796 89
all 4797
imp 4798 89
+ 4787 5
= 1529 4800
imp 4801 89
all 4802
imp 4803 89
imp 4804 89
imp 4799 4805
imp 4806 89
= 127 1
imp 4807 4808
imp 4795 4809
* 951 1529
s 4811
= 169 4812
imp 4813 89
all 4814
imp 4815 89
* 1 4812
+ 4817 17
= 2115 4818
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
imp 4816 4823
imp 4824 89
= 7 4812
imp 4826 89
all 4827
imp 4828 89
+ 4817 5
= 2115 4830
imp 4831 89
all 4832
imp 4833 89
imp 4834 89
imp 4829 4835
imp 4836 89
imp 4837 104
imp 4825 4838
all 4839
* 249 2115
s 4841
= 169 4842
imp 4843 89
all 4844
imp 4845 89
* 1 4842
+ 4847 17
= 2578 4848
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
imp 4846 4853
imp 4854 89
= 7 4842
imp 4856 89
all 4857
imp 4858 89
+ 4847 5
= 2578 4860
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
imp 4859 4865
imp 4866 89
imp 4867 104
imp 4855 4868
all 4869
all 4870
= 2701 264
imp 4872 89
all 4873
imp 4874 89
imp 4875 89
imp 261 4876
imp 4877 89
= 2701 732
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
imp 731 4883
imp 4884 89
imp 4885 104
imp 4878 4886
all 4887
all 4888
all 4889
spec 745 838 1068
spec 4890 805 4891
spec 4871 262 4892
spec 4840 112 4893
spec 4810 1 4894
mp 4780 4895 1068
mp 4753 4896 1068
subst 4768 112 1 4897 1068
intro 4898
* 6 1409
s 4900
= 169 4901
imp 4902 89
all 4903
imp 4904 89
* 1 4901
+ 4906 17
= 1529 4907
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
imp 4905 4912
imp 4913 89
= 1 627
refl 262
law 4916
subst 4915 262 5 4738 4917
subst 4914 5 262 4918 1068
mp 4753 4899 4919
subst 4734 262 5 4738 4920
mp 3990 1068 4921
intro 4922
mp 4640 4719 4923
intro 4924
dne 4925
intro 4926
intro 4927
gen 4928
gen 4929
mp 4395 4638 4930
intro 4931
intro 4932
mp 4414 1068 1068
intro 4934
intro 4935
mp 4416 1068 4936
intro 4937
dne 4938
mp 4414 4933 4939
intro 4940
mp 4410 1068 1068
intro 4942
intro 4943
mp 4416 1068 4944
intro 4945
dne 4946
mp 4410 4941 4947
intro 4948
mp 4417 4949 1068
mp 4637 1068 4950
intro 4951
gen 4952
mp 4419 4626 4953
intro 4954
dne 4955
mp 4398 1068 4956
intro 4957
gen 4958
mp 4370 4387 4959
intro 4960
dne 4961
mp 4361 1068 4962
intro 4963
gen 4964
mp 4251 4350 4965
intro 4966
dne 4967
intro 4968
= 25 168
imp 4970 89
all 4971
imp 4972 89
imp 186 108
imp 4973 4974
spec 124 193 4564
spec 4975 17 4976
spec 102 1 1068
mp 102 4977 4978
mp 553 4979 1068
mp 449 4969 4980
intro 4981
intro 4982
gen 4983
mp 4275 4349 4984
mp 4254 4262 4985
intro 4986
intro 4987
intro 4988
gen 4989
gen 4990
gen 4991
gen 4992
mp 779 4241 4993
intro 4994
+ 585 5
= 4996 262
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
imp 731 5001
imp 5002 89
+ 585 17
= 5004 262
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
imp 261 5009
imp 5010 89
= 780 2672
imp 5012 89
all 5013
imp 5014 89
* 2672 1
+ 5016 112
= 5017 627
imp 5018 89
all 5019
imp 5020 89
imp 5021 89
imp 5015 5022
imp 5023 89
+ 5016 5
= 5025 627
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
imp 2676 5030
imp 5031 89
imp 5032 4701
imp 5024 5033
* 4432 1
+ 5035 17
= 5036 634
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
imp 4436 5041
imp 5042 89
= 7 4432
imp 5044 89
all 5045
imp 5046 89
+ 5035 5
= 5048 634
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
imp 5047 5053
imp 5054 89
imp 5055 104
imp 5043 5056
all 5057
= 702 805
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
imp 701 5063
imp 5064 89
= 359 805
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
imp 357 5070
imp 5071 89
imp 5072 104
imp 5065 5073
all 5074
all 5075
spec 721 127 1068
spec 5076 372 5077
spec 5058 5 5078
spec 5034 1 5079
imp 2685 5032
* 629 1
+ 5082 5
= 5083 634
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
imp 633 5088
imp 5089 89
imp 643 5090
all 5091
= 805 388
imp 5093 89
all 5094
imp 5095 89
imp 5096 89
imp 377 5097
imp 5098 89
= 379 805
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
imp 377 5104
imp 5105 89
imp 5099 5106
all 5107
all 5108
spec 726 127 1068
spec 5109 112 5110
spec 5092 17 5111
spec 5081 5 5112
mp 271 5113 1068
mp 5011 5080 5114
spec 5081 1 5112
mp 739 5116 1068
mp 5003 5115 5117
intro 5118
intro 5119
gen 5120
gen 5121
gen 5122
gen 5123
gen 5124
mp 746 4995 5125
intro 5126
mp 377 1068 1068
intro 5128
intro 5129
mp 394 1068 5130
intro 5131
dne 5132
mp 377 1068 5133
mp 392 1068 1068
intro 5135
intro 5136
mp 394 1068 5137
intro 5138
dne 5139
spec 5006 1 1068
* 257 5
+ 5142 17
= 5143 1
= 1 262
refl 127
law 5146
subst 5145 127 388 1068 5147
= 5143 42
= 585 263
spec 66 373 1068
spec 5150 1 5151
refl 379
law 5153
subst 5149 378 387 5152 5154
subst 5144 388 127 5148 5155
mp 380 5141 5156
intro 5157
mp 5008 1068 5158
intro 5159
gen 5160
mp 391 5140 5161
intro 5162
dne 5163
mp 383 5134 5164
intro 5165
intro 5166
gen 5167
gen 5168
gen 5169
gen 5170
mp 727 5127 5171
intro 5172
imp 688 89
all 5174
= 112 17
+ 683 17
= 684 5177
+ 1 127
= 5179 2044
= 127 112
imp 5180 5181
+ 1 262
= 5183 13
= 262 5
imp 5184 5185
all 5186
spec 46 112 1068
spec 5187 17 5188
spec 5182 683 5189
+ 1498 127
= 5191 1
* 678 1
+ 5193 112
+ 1498 112
= 5194 5195
= 1 5
imp 449 4701
imp 121 5198
spec 214 5 1068
spec 5199 1 5200
= 780 678
imp 5202 89
all 5203
imp 5204 89
= 677 1234
imp 5206 89
all 5207
imp 5208 89
+ 921 112
= 5210 627
+ 5193 127
= 5212 627
imp 5213 204
imp 5211 5214
imp 5209 5215
= 2870 873
imp 5217 89
all 5218
imp 5219 89
+ 1235 127
= 5221 634
* 1234 1
+ 5223 262
= 5224 634
imp 5225 204
imp 5222 5226
imp 5220 5227
all 5228
= 3022 951
imp 5230 89
all 5231
imp 5232 89
+ 1418 262
= 5234 805
* 873 1
+ 5236 17
= 5237 805
imp 5238 204
imp 5235 5239
imp 5233 5240
all 5241
all 5242
= 677 1265
imp 5244 89
all 5245
imp 5246 89
+ 1538 112
= 5248 838
* 951 1
+ 5250 17
= 5251 838
imp 5252 204
imp 5249 5253
imp 5247 5254
all 5255
all 5256
all 5257
= 684 1409
= 687 1409
imp 5260 204
imp 5259 5261
imp 682 5262
all 5263
all 5264
all 5265
all 5266
spec 696 262 1068
spec 5267 127 5268
spec 5258 17 5269
spec 5243 112 5270
spec 5229 1 5271
spec 5216 5 5272
mp 5205 5273 1068
mp 688 5274 1068
mp 685 5275 1068
mp 108 5201 5276
= 2870 1234
imp 5278 89
all 5279
imp 5280 89
= 5191 627
= 5194 627
imp 5283 449
imp 5282 5284
imp 5281 5285
= 3022 873
imp 5287 89
all 5288
imp 5289 89
+ 1235 262
= 5291 634
+ 5223 127
= 5293 634
imp 5294 204
imp 5292 5295
imp 5290 5296
all 5297
= 3035 951
imp 5299 89
all 5300
imp 5301 89
+ 1418 627
= 5303 805
imp 5304 5239
imp 5302 5305
all 5306
all 5307
spec 5258 112 5269
spec 5308 17 5309
spec 5298 5 5310
spec 5286 1 5311
mp 682 5312 1068
mp 685 5313 1068
mp 688 5314 1068
mp 204 5277 5315
subst 4735 5 1 5316 4737
refl 1
law 5318
subst 5197 1 5 5317 5319
refl 5177
law 5321
subst 5196 5 1 5320 5322
= 1 5210
refl 687
law 5325
subst 5324 687 262 1068 5326
subst 3063 687 5177 5323 5327
subst 5192 262 5177 5328 1068
mp 5178 5190 5329
mp 5176 1068 5330
intro 5331
gen 5332
mp 5175 1068 5333
intro 5334
dne 5335
mp 37 1068 5336
intro 5337
gen 5338
mp 705 1068 5339
intro 5340
dne 5341
intro 5342
mp 713 1068 1068
intro 5344
intro 5345
mp 715 1068 5346
intro 5347
dne 5348
mp 713 5343 5349
intro 5350
mp 357 1068 1068
intro 5352
intro 5353
mp 715 1068 5354
intro 5355
dne 5356
mp 357 5351 5357
intro 5358
mp 716 5359 1068
intro 5360
mp 706 1068 1068
intro 5362
intro 5363
mp 708 1068 5364
intro 5365
dne 5366
mp 706 5361 5367
intro 5368
mp 701 1068 1068
intro 5370
intro 5371
mp 708 1068 5372
intro 5373
dne 5374
mp 701 5369 5375
intro 5376
mp 709 5377 1068
intro 5378
intro 5379
gen 5380
gen 5381
gen 5382
gen 5383
mp 722 5173 5384
intro 5385
s 5191
+ 5387 1
= 5388 5191
imp 5389 89
all 5390
imp 5391 89
spec 181 684 1068
+ 5210 1
= 5394 5191
imp 5395 89
all 5396
imp 5397 89
= 5388 5210
imp 5399 89
all 5400
imp 5401 89
* 1234 112
+ 5403 262
s 5404
+ 5405 1
* 1234 17
+ 5407 127
= 5406 5408
imp 5409 89
all 5410
imp 5411 89
+ 5408 1
= 5413 5
imp 5414 89
all 5415
imp 5416 89
= 5406 5
imp 5418 89
all 5419
imp 5420 89
imp 5417 5421
imp 5412 5422
* 873 127
+ 5424 627
s 5425
+ 5426 1
= 5427 17
imp 5428 89
all 5429
imp 5430 89
= 5427 5
imp 5432 89
all 5433
imp 5434 89
imp 108 5435
imp 5431 5436
all 5437
s 684
spec 125 5439 1068
spec 5438 687 5440
spec 5423 684 5441
+ 1498 678
+ 5443 1
= 5444 5210
imp 5445 89
all 5446
imp 5447 89
= 5388 5443
imp 5449 89
all 5450
imp 5451 89
+ 5403 1234
= 5406 5453
imp 5454 89
all 5455
imp 5456 89
+ 5453 1
= 5458 5
imp 5459 89
all 5460
imp 5461 89
imp 5462 5421
imp 5457 5463
+ 683 676
spec 5438 5465 5440
spec 5464 687 5466
+ 1498 676
+ 5468 1
= 5469 5443
imp 5470 89
all 5471
imp 5472 89
= 5388 5468
imp 5474 89
all 5475
imp 5476 89
+ 5403 678
= 5406 5478
imp 5479 89
all 5480
imp 5481 89
+ 5478 1
= 5483 5
imp 5484 89
all 5485
imp 5486 89
imp 5487 5421
imp 5482 5488
+ 683 249
spec 5438 5490 5440
spec 5489 5465 5491
= 5439 5490
= 5387 1
imp 5494 5421
spec 110 5439 1068
spec 5495 5490 5496
= 1 5468
addS 683 112
law 5499
refl 5490
law 5501
subst 5498 5490 5439 5500 5502
mp 5493 5497 5503
mp 5477 5492 5504
+ 1498 1
= 5506 1498
imp 5507 89
all 5508
imp 5509 89
+ 5403 1
= 5511 5403
imp 5512 89
all 5513
imp 5514 89
+ 5403 5
= 5483 5516
imp 5517 89
all 5518
imp 5519 89
imp 2878 5520
imp 5515 5521
+ 5424 1
= 5523 5424
imp 5524 89
all 5525
imp 5526 89
+ 5424 17
+ 5528 1
+ 5424 5
= 5529 5530
imp 5531 89
all 5532
imp 5533 89
imp 108 5534
imp 5527 5535
all 5536
* 951 262
+ 5538 1
= 5539 112
imp 5540 89
all 5541
imp 5542 89
+ 5538 17
+ 5544 1
= 5545 135
imp 5546 89
all 5547
imp 5548 89
imp 108 5549
imp 5543 5550
all 5551
all 5552
spec 144 683 1068
spec 5553 683 5554
spec 5537 249 5555
spec 5522 676 5556
spec 92 683 1068
mp 5510 5557 5558
mp 682 5559 1068
mp 5473 5505 5560
mp 5452 5467 5561
+ 921 1
= 5563 5210
imp 5564 89
all 5565
imp 5566 89
= 5444 921
imp 5568 89
all 5569
imp 5570 89
= 5458 5407
imp 5572 89
all 5573
imp 5574 89
+ 5407 1
= 5576 5
imp 5577 89
all 5578
imp 5579 89
imp 5580 5462
imp 5575 5581
+ 5424 873
+ 5583 1
= 5584 17
imp 5585 89
all 5586
imp 5587 89
= 5584 5
imp 5589 89
all 5590
imp 5591 89
imp 108 5592
imp 5588 5593
all 5594
spec 125 5465 1068
spec 5595 686 5596
spec 5582 687 5597
* 678 168
+ 5599 1
= 5600 921
imp 5601 89
all 5602
imp 5603 89
= 5444 5599
imp 5605 89
all 5606
imp 5607 89
* 1234 249
= 5458 5609
imp 5610 89
all 5611
imp 5612 89
+ 5609 1
= 5614 5
imp 5615 89
all 5616
imp 5617 89
imp 5618 5462
imp 5613 5619
* 676 6
spec 5595 5621 5596
spec 5620 686 5622
= 5465 5621
= 5443 1
imp 5625 5462
spec 110 5465 1068
spec 5626 5621 5627
= 1 5599
mulS 676 5
law 5630
refl 5621
law 5632
subst 5629 5621 5465 5631 5633
mp 5624 5628 5634
mp 5608 5623 5635
= 2870 678
imp 5637 89
all 5638
imp 5639 89
= 3022 1234
imp 5641 89
all 5642
imp 5643 89
= 5614 1235
imp 5645 89
all 5646
imp 5647 89
imp 4323 5648
imp 5644 5649
= 3035 873
imp 5651 89
all 5652
imp 5653 89
* 873 17
+ 5655 1
= 5656 1418
imp 5657 89
all 5658
imp 5659 89
imp 108 5660
imp 5654 5661
all 5662
+ 951 1
= 5664 112
imp 5665 89
all 5666
imp 5667 89
* 951 17
+ 5669 1
= 5670 148
imp 5671 89
all 5672
imp 5673 89
imp 108 5674
imp 5668 5675
all 5676
all 5677
spec 157 676 1068
spec 5678 676 5679
spec 5663 6 5680
spec 5650 1 5681
spec 92 676 1068
mp 5640 5682 5683
mp 186 5684 1068
mp 5604 5636 5685
mp 5571 5598 5686
= 687 687
spec 5565 17 1068
mp 5688 5689 5326
intro 5690
mp 5567 5687 5691
mp 5448 5562 5692
mp 5402 5442 5693
= 687 684
= 5210 1
imp 5696 5417
spec 110 687 1068
spec 5697 684 5698
= 1 5191
refl 684
law 5701
subst 5700 684 262 1068 5702
subst 5696 262 684 5703 1068
mp 5695 5699 5704
mp 5398 5694 5705
mp 5392 5393 5706
intro 5707
imp 204 89
spec 674 1 1068
spec 673 5 5710
mp 5709 5711 1068
mp 186 5708 5712
intro 5713
dne 5714
intro 5715
intro 5716
intro 5717
gen 5718
gen 5719
gen 5720
gen 5721
gen 5722
gen 5723
mp 697 5386 5724
intro 5725
imp 5197 89
spec 210 1 1068
spec 209 5 5728
imp 457 449
spec 206 5 1068
spec 5730 1 5731
mp 200 5732 1068
mp 204 5729 5733
imp 4701 121
spec 110 5 1068
spec 5735 1 5736
subst 5197 1 5 1068 5319
mp 104 5737 5738
mp 108 1068 5739
intro 5740
mp 5727 5734 5741
intro 5742
gen 5743
gen 5744
mp 675 5726 5745
intro 5746
+ 5 387
= 5748 127
spec 4559 387 1068
* 5 257
+ 17 5751
= 5752 1
= 25 42
spec 15 5 1068
spec 5754 387 5755
subst 5753 388 127 5148 5756
mp 5749 5750 5757
intro 5758
mp 4561 1068 5759
intro 5760
gen 5761
mp 391 5140 5762
intro 5763
dne 5764
intro 5765
gen 5766
gen 5767
gen 5768
gen 5769
mp 672 5747 5770
intro 5771
= 7 127
imp 5773 89
all 5774
imp 5775 89
* 3217 1
* 2672 17
s 5778
= 5777 5779
imp 5780 89
all 5781
imp 5782 89
imp 5776 5783
all 5784
imp 5785 89
all 5786
imp 204 498
imp 414 5788
all 5789
* 6 627
s 5791
* 5792 1
* 4096 17
s 5794
= 5793 5795
imp 5796 89
all 5797
imp 5798 89
imp 553 5799
all 5800
imp 5801 89
all 5802
imp 5803 89
imp 5790 5804
imp 490 5805
spec 570 17 1068
spec 5806 5 5807
mp 608 5808 1068
mp 615 5809 1068
+ 2677 112
= 5 5811
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
imp 5015 5816
imp 5817 89
imp 814 3990
imp 798 5819
all 5820
all 5821
imp 5822 89
imp 5818 5823
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
s 5142
* 256 262
+ 5830 17
* 5829 5831
+ 262 5832
= 5833 264
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
imp 261 5838
imp 5839 89
* 4432 112
s 5841
* 4431 634
+ 5843 127
* 5842 5844
+ 634 5845
= 5846 636
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
imp 633 5851
imp 5852 89
imp 643 5853
imp 626 5854
all 5855
all 5856
imp 5857 89
imp 5840 5858
imp 5859 89
s 378
* 372 127
+ 5862 5
* 5861 5863
+ 127 5864
spec 5826 5865 1068
= 25 256
imp 5867 89
all 5868
imp 5869 89
imp 121 4710
spec 175 5 1068
spec 5871 372 5872
= 128 256
imp 5874 89
all 5875
imp 5876 89
= 25 127
imp 5878 89
all 5879
imp 5880 89
= 113 262
imp 5882 89
all 5883
imp 5884 89
imp 3758 121
imp 5885 5886
= 128 17
imp 5888 89
all 5889
imp 5890 89
imp 108 750
imp 5891 5892
all 5893
spec 125 5 1068
spec 5894 112 5895
spec 5887 372 5896
mp 5881 5897 1068
+ 2222 1
= 5899 256
imp 5900 89
all 5901
imp 5902 89
= 128 2222
imp 5904 89
all 5905
imp 5906 89
= 3754 2245
imp 5908 89
all 5909
imp 5910 89
+ 2245 1
= 5912 5
imp 5913 89
all 5914
imp 5915 89
imp 5916 3758
imp 5911 5917
= 3766 17
imp 5919 89
all 5920
imp 5921 89
imp 108 3770
imp 5922 5923
all 5924
* 51 112
spec 125 112 1068
spec 5925 5926 5927
spec 5918 372 5928
= 112 5926
imp 4808 3758
spec 110 112 1068
spec 5931 5926 5932
= 1 2222
spec 56 112 1068
refl 5926
law 5936
subst 5934 5926 112 5935 5937
mp 5930 5933 5938
mp 5907 5929 5939
= 128 127
imp 5941 89
all 5942
imp 5943 89
= 216 249
imp 5945 89
all 5946
imp 5947 89
= 216 676
imp 5949 89
all 5950
imp 5951 89
= 5912 683
imp 5953 89
all 5954
imp 5955 89
imp 3758 5956
imp 5952 5957
= 216 678
imp 5959 89
all 5960
imp 5961 89
+ 1685 1
= 5963 921
imp 5964 89
all 5965
imp 5966 89
imp 108 5967
imp 5962 5968
all 5969
= 5963 148
imp 5971 89
all 5972
imp 5973 89
imp 108 5974
imp 608 5975
all 5976
all 5977
spec 157 51 1068
spec 5978 168 5979
spec 5970 112 5980
spec 5958 112 5981
spec 329 17 1068
mp 5948 5982 5983
spec 92 112 1068
mp 5944 5984 5985
mp 5903 5940 5986
mp 5877 5898 5987
mp 5870 5873 5988
mp 261 1068 5989
* 1 5863
+ 5991 127
* 5992 373
+ 5993 5
= 5865 5994
spec 5835 5992 1068
s 585
* 5997 5831
+ 262 5998
* 1 5831
+ 6000 262
* 6001 257
+ 6002 17
= 5999 6003
s 5016
* 2671 627
+ 6006 5
* 6005 6007
+ 627 6008
* 1 6007
+ 6010 627
* 6011 2672
+ 6012 5
= 6009 6013
all 6014
s 5035
* 4431 17
+ 6017 5
* 6016 6018
+ 17 6019
* 1 6018
+ 6021 17
* 6022 4432
+ 6023 5
= 6020 6024
all 6025
all 6026
spec 583 372 1068
spec 6027 127 6028
spec 6015 5 6029
spec 6004 1 6030
mp 5995 5996 6031
intro 6032
mp 5837 5990 6033
intro 6034
mp 5840 1068 6035
= 5082 5845
imp 6037 89
all 6038
imp 6039 89
* 2462 1
= 6041 5
imp 6042 89
all 6043
imp 6044 89
+ 805 5
= 6046 2468
imp 6047 89
all 6048
imp 6049 89
imp 6050 89
imp 2466 6051
imp 6052 89
imp 6045 6053
imp 2475 6054
+ 6006 112
* 5779 6056
= 169 2481
imp 6058 89
all 6059
imp 6060 89
+ 2486 17
= 838 6062
imp 6063 89
all 6064
imp 6065 89
imp 6066 89
imp 6061 6067
imp 6068 89
* 2481 1
= 6070 5
imp 6071 89
all 6072
imp 6073 89
+ 838 5
= 6075 6062
imp 6076 89
all 6077
imp 6078 89
imp 6079 89
imp 6061 6080
imp 6081 89
imp 6074 6082
imp 6069 6083
all 6084
= 169 4133
imp 6086 89
all 6087
imp 6088 89
+ 4138 17
= 1409 6090
imp 6091 89
all 6092
imp 6093 89
imp 6094 89
imp 6089 6095
imp 6096 89
* 4133 1
= 6098 5
imp 6099 89
all 6100
imp 6101 89
+ 1409 5
= 6103 6090
imp 6104 89
all 6105
imp 6106 89
imp 6107 89
imp 6089 6108
imp 6109 89
imp 6102 6110
imp 6097 6111
all 6112
all 6113
= 1529 264
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
imp 261 6119
imp 6120 89
+ 1529 5
= 6122 264
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
imp 261 6127
imp 6128 89
imp 589 6129
imp 6121 6130
all 6131
all 6132
all 6133
spec 603 627 1068
spec 6134 262 6135
spec 6114 5 6136
spec 6085 1 6137
spec 6055 6057 6138
mp 643 6139 1068
= 5082 5842
imp 6141 89
all 6142
imp 6143 89
* 1234 634
s 6145
* 6146 127
s 6147
= 6041 6148
imp 6149 89
all 6150
imp 6151 89
* 6148 5
= 6041 6153
imp 6154 89
all 6155
imp 6156 89
imp 6152 6157
= 6070 17
imp 6159 89
all 6160
imp 6161 89
= 6070 69
imp 6163 89
all 6164
imp 6165 89
imp 6162 6166
all 6167
spec 434 3217 1068
spec 6168 5779 6169
spec 6158 6056 6170
= 7 627
imp 6172 89
all 6173
imp 6174 89
* 6 634
s 6176
* 6177 1
= 6178 6148
imp 6179 89
all 6180
imp 6181 89
imp 6175 6182
spec 6183 5 1068
mp 626 6184 1068
mp 6144 6171 6185
mp 6040 6140 6186
intro 6187
intro 6188
gen 6189
gen 6190
mp 5857 6036 6191
intro 6192
mp 5860 5866 6193
intro 6194
mp 5828 1068 6195
intro 6196
gen 6197
mp 5787 5810 6198
intro 6199
dne 6200
intro 6201
intro 6202
intro 6203
gen 6204
gen 6205
gen 6206
gen 6207
mp 667 5772 6208
intro 6209
mp 261 1068 1068
intro 6211
intro 6212
mp 270 1068 6213
intro 6214
dne 6215
mp 261 1068 6216
mp 268 1068 1068
intro 6218
intro 6219
mp 270 1068 6220
intro 6221
dne 6222
+ 627 17
= 6224 5811
imp 6225 89
all 6226
imp 6227 89
= 5016 17
imp 6229 89
all 6230
+ 634 112
+ 4437 127
= 6232 6233
imp 6234 89
all 6235
imp 6236 89
* 8 2672
+ 6238 112
= 6224 6239
spec 6235 8 1068
* 18 4432
+ 6242 127
= 2044 6243
* 5 2672
+ 6245 112
= 1 634
refl 627
law 6248
subst 6247 627 6246 1068 6249
* 17 4432
+ 6251 127
+ 6252 1
= 6253 6243
* 4432 5
= 1 6255
refl 5016
law 6257
subst 6256 5016 17 1068 6258
subst 2984 17 5016 6259 2986
+ 6252 6255
= 6261 1
* 127 262
* 1 6263
* 1 262
* 5 6263
* 5 262
+ 6267 112
+ 6266 6268
+ 5 6269
+ 6265 6270
+ 6264 6271
+ 1 6272
= 1 6243
= 6243 1
+ 6266 6267
+ 5 6276
+ 6265 6277
+ 6264 6278
+ 1 6279
+ 6280 112
* 262 627
* 5 6282
* 5 627
* 17 6282
* 17 627
+ 6285 6286
+ 17 6287
+ 6284 6288
+ 6283 6289
+ 5 6290
+ 6291 127
= 6292 1
+ 6279 112
+ 1 6294
+ 6290 127
+ 5 6296
= 6297 8
= 6296 1
+ 6278 112
+ 6264 6300
+ 6289 127
+ 6283 6302
+ 6283 1
= 6303 6304
= 6302 1
+ 6277 112
+ 6265 6307
+ 6288 127
+ 6284 6309
+ 6284 1
= 6310 6311
= 6309 1
+ 6276 112
+ 5 6314
+ 6287 127
+ 17 6316
= 6317 25
+ 6287 1
+ 6286 1
+ 6285 6320
= 6319 6321
* 627 634
* 112 6323
+ 6324 5
+ 6325 1
+ 6324 8
= 6326 6327
all 6328
spec 23 6266 1068
spec 6329 6267 6330
spec 6322 112 6331
refl 6315
law 6333
subst 6318 6314 6269 6332 6334
+ 6288 1
+ 17 6319
= 6336 6337
+ 112 8
= 159 6339
all 6340
spec 23 5 1068
spec 6341 6276 6342
spec 6338 112 6343
subst 6313 6315 6270 6335 6344
refl 6308
law 6346
subst 6312 6307 6270 6345 6347
+ 6289 1
+ 6284 6336
= 6349 6350
* 17 634
+ 6352 5
+ 6353 1
+ 6352 8
= 6354 6355
all 6356
spec 23 6265 1068
spec 6357 6277 6358
spec 6351 112 6359
subst 6306 6308 6271 6348 6360
refl 6301
law 6362
subst 6305 6300 6271 6361 6363
+ 6290 1
+ 6283 6349
= 6365 6366
* 17 6323
+ 6368 5
+ 6369 1
+ 6368 8
= 6370 6371
all 6372
spec 23 6264 1068
spec 6373 6278 6374
spec 6367 112 6375
subst 6299 6301 6272 6364 6376
refl 6295
law 6378
subst 6298 6294 6272 6377 6379
+ 6291 1
+ 5 6365
= 6381 6382
spec 23 1 1068
spec 22 6279 6384
spec 6383 112 6385
subst 6293 6295 6273 6380 6386
= 6243 5179
= 6242 1
+ 6263 262
+ 51 6390
* 13 6391
+ 6282 627
+ 51 6393
* 2988 6394
= 6395 1
+ 6264 6265
+ 1 6397
+ 6398 6277
+ 6283 6284
+ 5 6400
+ 6401 6288
= 6402 1
+ 6397 6277
+ 1 6404
+ 6400 6288
+ 5 6406
= 6407 8
+ 6400 1
+ 6283 6311
= 6409 6410
spec 6373 6265 6374
spec 6411 6277 6412
refl 6405
law 6414
subst 6408 6404 6279 6413 6415
+ 6401 1
+ 5 6409
= 6417 6418
spec 22 6397 6384
spec 6419 6277 6420
subst 6403 6405 6280 6416 6421
* 1 6391
* 5 6391
+ 6423 6424
* 5 6394
* 17 6394
+ 6426 6427
= 6428 1
+ 6398 6424
+ 6401 6427
= 6431 6417
= 6427 1
* 5 51
* 5 6390
+ 6434 6435
* 17 51
* 17 6393
+ 6437 6438
= 6439 1
+ 5 6435
+ 17 6438
= 6442 25
+ 6282 1
* 17 6444
+ 6285 70
= 6445 6446
* 112 8
+ 148 423
= 6448 6449
all 6450
spec 74 5 1068
spec 6451 6263 6452
spec 6447 262 6453
refl 6441
law 6455
subst 6443 6435 6276 6454 6456
+ 1 6438
= 6439 6458
spec 53 5 1068
refl 6436
law 6461
subst 6459 6434 5 6460 6462
subst 6440 6441 6277 6457 6463
* 17 216
+ 6437 70
= 6465 6466
spec 6451 51 6452
spec 6467 6390 6468
subst 6433 6436 6277 6464 6469
refl 6430
law 6471
subst 6432 6424 6277 6470 6472
+ 1 6427
= 6428 6474
= 6426 1
* 1 6390
+ 52 6477
* 5 6393
+ 6434 6479
= 6480 1
+ 1 6477
+ 5 6479
= 6483 8
* 5 6444
+ 6283 59
= 6485 6486
spec 74 1 1068
spec 73 6263 6488
spec 6487 262 6489
refl 6482
law 6491
subst 6484 6477 6397 6490 6492
+ 1 6479
= 6480 6494
spec 53 1 1068
refl 6478
law 6497
subst 6495 52 1 6496 6498
subst 6481 6482 6398 6493 6499
* 5 216
+ 6434 59
= 6501 6502
spec 73 51 6488
spec 6503 6390 6504
subst 6476 6478 6398 6500 6505
refl 6425
law 6507
subst 6475 6423 6398 6506 6508
subst 6429 6430 6399 6473 6509
* 2988 1
+ 59 70
= 6511 6512
spec 80 1 1068
spec 79 5 6514
spec 6513 6391 6515
subst 6396 6425 6399 6510 6516
subst 6396 6399 6280 6422 6517
* 13 2672
* 2988 4432
= 6520 6511
= 4432 1
+ 6390 51
+ 6393 51
= 6524 1
+ 51 262
+ 6263 6526
+ 6282 216
+ 51 6444
= 6528 6529
+ 6323 8
+ 6323 1
+ 5 6532
= 6531 6533
all 6534
spec 34 6263 1068
spec 6535 51 6536
spec 6530 262 6537
+ 262 51
+ 6263 6539
+ 627 51
+ 6282 6541
= 6542 6444
+ 1 627
= 3766 6544
spec 15 262 1068
spec 6545 51 6546
refl 6540
law 6548
subst 6543 6539 6526 6547 6549
+ 6393 1
+ 6282 3766
= 6551 6552
+ 6323 5
+ 6554 1
= 6555 6531
all 6556
spec 23 6263 1068
spec 6557 262 6558
spec 6553 51 6559
subst 6525 6540 6527 6550 6560
subst 6525 6527 6391 6538 6561
s 6390
= 1 6524
+ 6390 0
s 6565
+ 6393 0
s 6567
= 6568 193
add0 6390
law 6570
refl 6566
law 6572
subst 6569 6565 6390 6571 6573
addS 6390 0
law 6575
subst 6525 6566 6563 6574 6576
refl 6523
law 6578
subst 6564 6523 6563 6577 6579
= 4432 193
= 4431 1
+ 51 127
* 6583 262
* 6526 627
= 6585 1
+ 262 6263
spec 6545 6263 6546
+ 2245 6263
* 51 627
+ 6590 6282
+ 1 6282
= 6591 6592
spec 56 262 1068
refl 6589
law 6595
subst 6593 2245 262 6594 6596
* 6526 1
* 262 1
+ 55 6599
= 6598 6600
+ 51 5
* 6602 1
+ 55 59
= 6603 6604
all 6605
spec 80 51 1068
spec 6606 127 6607
spec 6601 262 6608
subst 6586 6589 6587 6597 6609
subst 6586 6587 6390 6588 6610
* 1 627
= 4431 6612
= 678 1
+ 127 51
= 3754 5183
spec 15 127 1068
spec 6616 51 6617
= 1 6539
= 6539 1
+ 127 0
s 6621
+ 262 0
s 6623
= 6624 193
add0 127
law 6626
refl 6622
law 6628
subst 6625 6621 127 6627 6629
addS 127 0
law 6631
subst 6620 6622 676 6630 6632
refl 6615
law 6634
subst 6619 6615 676 6633 6635
subst 6614 6615 6583 6618 6636
refl 2671
law 6638
subst 6613 676 6583 6637 6639
subst 6582 6584 6390 6611 6640
refl 2672
law 6642
subst 6581 2671 6390 6641 6643
subst 6522 6563 6523 6580 6644
subst 6522 6523 6391 6562 6645
refl 6519
law 6647
subst 6521 2672 6391 6646 6648
= 6242 4437
spec 5754 1 5755
refl 6238
law 6652
subst 6650 8 13 6651 6653
subst 6389 6519 6392 6649 6654
subst 6389 6392 6280 6518 6655
refl 6239
law 6657
subst 6388 6238 6280 6656 6658
subst 6275 6281 6273 6387 6659
subst 6274 6239 6273 6660 6658
+ 6270 6398
+ 6286 127
+ 6285 6663
+ 17 6664
+ 6665 6401
= 6666 1
+ 6265 6269
+ 6264 6668
+ 1 6669
+ 5 6670
+ 6284 6664
+ 6283 6672
+ 5 6673
+ 17 6674
= 6675 1
+ 5 6669
+ 1 6677
+ 17 6673
+ 5 6679
= 6680 8
= 6679 1
+ 5 6668
+ 6264 6683
+ 17 6672
+ 6283 6685
= 6686 6304
+ 17 6311
+ 6284 25
= 6688 6689
+ 5 113
= 6339 6691
all 6692
spec 34 5 1068
spec 6693 6265 6694
spec 6690 6269 6695
refl 6684
law 6697
subst 6687 6683 6271 6696 6698
+ 17 6304
+ 6283 25
= 6700 6701
spec 6693 6264 6694
spec 6702 6668 6703
subst 6682 6684 6272 6699 6704
refl 6678
law 6706
subst 6681 6677 6272 6705 6707
spec 6693 1 6694
spec 32 6669 6709
subst 6676 6678 6273 6708 6710
+ 6269 6398
+ 5 6712
+ 6664 6401
+ 17 6714
= 6715 25
= 6714 1
+ 6265 6268
+ 6264 6718
+ 1 6719
+ 6266 6720
+ 6284 6663
+ 6283 6722
+ 5 6723
+ 6285 6724
= 6725 1
+ 6266 6719
+ 1 6727
+ 6285 6723
+ 5 6729
= 6730 8
= 6729 1
+ 6266 6718
+ 6264 6733
+ 6285 6722
+ 6283 6735
= 6736 6304
+ 6285 6311
+ 6285 1
+ 6284 6739
= 6738 6740
+ 6324 1
+ 5 6742
= 6327 6743
all 6744
spec 34 6266 1068
spec 6745 6265 6746
spec 6741 6268 6747
refl 6734
law 6749
subst 6737 6733 6668 6748 6750
+ 6285 6304
+ 6283 6739
= 6752 6753
spec 6745 6264 6746
spec 6754 6718 6755
subst 6732 6734 6669 6751 6756
refl 6728
law 6758
subst 6731 6727 6669 6757 6759
+ 6285 8
+ 5 6739
= 6761 6762
spec 6745 1 6746
spec 6763 6719 6764
subst 6726 6728 6670 6760 6765
+ 6268 6398
+ 6266 6767
+ 6663 6401
+ 6285 6769
= 6770 6739
= 6769 1
+ 6265 112
+ 6264 6773
+ 1 6774
+ 6267 6775
+ 6284 127
+ 6283 6777
+ 5 6778
+ 6286 6779
= 6780 1
+ 6267 6774
+ 1 6782
+ 6286 6778
+ 5 6784
= 6785 8
= 6784 1
+ 6267 6773
+ 6264 6788
+ 6286 6777
+ 6283 6790
= 6791 6304
+ 6286 6311
+ 6284 6320
= 6793 6794
* 112 634
+ 6796 8
+ 6796 1
+ 5 6798
= 6797 6799
all 6800
spec 34 6267 1068
spec 6801 6265 6802
spec 6795 112 6803
refl 6789
law 6805
subst 6792 6788 6718 6804 6806
+ 6286 6304
+ 6283 6320
= 6808 6809
spec 6801 6264 6802
spec 6810 6773 6811
subst 6787 6789 6719 6807 6812
refl 6783
law 6814
subst 6786 6782 6719 6813 6815
+ 6286 8
+ 5 6320
= 6817 6818
spec 6801 1 6802
spec 6819 6774 6820
subst 6781 6783 6720 6816 6821
+ 112 6398
+ 6267 6823
+ 127 6401
+ 6286 6825
= 6826 6320
= 6825 1
+ 112 6397
+ 1 6829
+ 127 6400
+ 5 6831
= 6832 8
= 6831 1
+ 112 6265
+ 6264 6835
+ 127 6284
+ 6283 6837
= 6838 6304
= 128 5179
spec 15 112 1068
spec 6840 6265 6841
refl 6836
law 6843
subst 6839 6835 6773 6842 6844
+ 127 6304
+ 6283 128
= 6846 6847
+ 262 8
+ 5 3754
= 6849 6850
all 6851
spec 34 112 1068
spec 6852 6264 6853
spec 6848 6265 6854
subst 6834 6836 6774 6845 6855
refl 6830
law 6857
subst 6833 6829 6774 6856 6858
+ 127 8
+ 5 128
= 6860 6861
spec 6852 1 6853
spec 6862 6397 6863
subst 6828 6830 6775 6859 6864
refl 6824
law 6866
subst 6827 6823 6775 6865 6867
+ 6663 1
+ 6286 128
= 6869 6870
+ 6796 5
+ 6872 1
= 6873 6797
all 6874
spec 23 6267 1068
spec 6875 112 6876
spec 6871 6398 6877
subst 6772 6824 6776 6868 6878
subst 6772 6776 6720 6822 6879
refl 6768
law 6881
subst 6771 6767 6720 6880 6882
+ 6664 1
+ 6285 6869
= 6884 6885
spec 6329 6268 6330
spec 6886 6398 6887
subst 6717 6768 6721 6883 6888
subst 6717 6721 6670 6766 6889
refl 6713
law 6891
subst 6716 6712 6670 6890 6892
+ 6665 1
+ 17 6884
= 6894 6895
spec 6341 6269 6342
spec 6896 6398 6897
subst 6667 6713 6671 6893 6898
subst 6667 6671 6273 6711 6899
+ 6270 5016
+ 6665 6255
= 6902 6894
= 6255 1
* 6391 1
* 6394 5
= 6906 1
* 6390 1
+ 55 6908
* 6393 5
+ 217 6910
= 6911 1
+ 1 6908
+ 5 6910
= 6914 8
= 6910 1
* 6263 1
+ 6917 6599
* 6282 5
* 627 5
+ 6919 6920
= 6921 1
+ 6264 6599
+ 6283 6920
= 6924 6304
* 627 1
= 6926 6612
spec 66 262 1068
spec 6927 1 6928
refl 6923
law 6930
subst 6925 6599 6265 6929 6931
+ 1 6920
= 6921 6933
= 6919 1
* 127 6265
* 262 6284
= 6937 1
* 1 127
* 6939 262
* 6267 1
* 5 6599
= 6941 6942
spec 86 1 1068
spec 85 127 6944
spec 6943 262 6945
* 127 1
* 6947 262
* 262 5
* 6949 627
= 6950 6612
= 6599 6265
spec 66 127 1068
spec 6952 1 6953
refl 6948
law 6955
subst 6951 6947 6939 6954 6956
= 1 6950
* 6949 1
* 262 59
= 6959 6960
* 6920 1
* 627 59
= 6962 6963
all 6964
spec 86 127 1068
spec 6965 1 6966
spec 6961 262 6967
subst 6958 6948 6936 6968 6956
subst 6938 6948 6940 6957 6969
subst 6938 6940 6264 6946 6970
* 127 6599
* 262 6920
= 6973 6599
refl 6972
law 6975
subst 6974 6599 6265 6929 6976
* 6282 1
* 262 6926
= 6978 6979
spec 6965 262 6966
spec 6980 1 6981
subst 6935 6972 6936 6977 6982
subst 6935 6936 6264 6971 6983
refl 6918
law 6985
subst 6934 6917 6264 6984 6986
subst 6922 6923 6397 6932 6987
* 6393 1
+ 6978 6926
= 6989 6990
* 6554 1
* 6323 1
+ 6993 59
= 6992 6994
all 6995
spec 80 6263 1068
spec 6996 262 6997
spec 6991 1 6998
subst 6916 6918 6397 6988 6999
refl 6913
law 7001
subst 6915 6908 6397 7000 7002
+ 1 6910
= 6911 7004
spec 56 1 1068
refl 6909
law 7007
subst 7005 55 1 7006 7008
subst 6912 6913 6398 7003 7009
* 6394 1
+ 55 6989
= 7011 7012
spec 6606 6390 6607
spec 7013 1 7014
subst 6907 6909 6398 7010 7015
= 6255 64
subst 7017 2672 6391 6646 6258
subst 6904 6905 6398 7016 7018
refl 6901
law 7020
subst 6903 5016 6398 7019 7021
+ 1 6255
= 6261 7023
= 6252 1
= 6252 5179
= 6251 1
= 6251 70
refl 6245
law 7029
subst 7028 2672 6391 6646 7030
subst 7027 6424 6277 6470 7031
refl 6246
law 7033
subst 7026 6245 6277 7032 7034
subst 7025 6307 6270 6345 7035
+ 6246 5016
refl 7037
law 7038
subst 7024 6246 6270 7036 7039
subst 6262 6901 6662 7022 7040
subst 6262 6662 6273 6900 7041
subst 6262 6273 6239 6661 7042
subst 6254 5016 17 6260 7043
subst 6244 6246 627 6250 7044
mp 6240 6241 7045
intro 7046
mp 6237 1068 7047
intro 7048
gen 7049
mp 6231 1068 7050
intro 7051
dne 7052
mp 6228 1068 7053
intro 7054
gen 7055
mp 267 6223 7056
intro 7057
dne 7058
mp 594 6217 7059
intro 7060
intro 7061
intro 7062
gen 7063
gen 7064
gen 7065
gen 7066
gen 7067
mp 604 6210 7068
intro 7069
* 127 112
+ 7071 17
* 781 7072
+ 112 7073
= 7074 1
* 5 112
* 1 7076
* 17 112
* 1 7078
* 112 112
* 17 7080
* 1 7081
+ 17 7078
+ 5 7083
+ 7082 7084
+ 7079 7085
+ 7077 7086
+ 64 7087
* 5 7072
+ 7089 112
* 7090 676
+ 7091 17
= 1 7092
= 7092 1
+ 7082 7083
+ 7079 7095
+ 7077 7096
+ 64 7097
+ 7098 5
* 5 17
* 17 127
* 5 7101
* 112 127
* 5 7103
* 127 127
* 112 7105
* 5 7106
+ 112 7103
+ 7107 7108
+ 7104 7109
+ 7102 7110
+ 7100 7111
+ 7112 17
= 7113 1
+ 7097 5
+ 64 7115
+ 7111 17
+ 7100 7117
+ 7100 1
= 7118 7119
= 7117 1
+ 7096 5
+ 7077 7122
+ 7110 17
+ 7102 7124
+ 7102 1
= 7125 7126
= 7124 1
+ 7095 5
+ 7079 7129
+ 7109 17
+ 7104 7131
+ 7104 1
= 7132 7133
= 7131 1
+ 7083 5
+ 7082 7136
+ 7108 17
+ 7107 7138
+ 7107 1
= 7139 7140
= 7138 1
+ 5 7078
+ 17 7143
+ 112 25
+ 17 113
= 7145 7146
all 6862
spec 34 17 1068
spec 7148 5 7149
spec 7147 7078 7150
+ 7078 5
+ 17 7152
+ 7103 17
+ 112 7154
= 7155 113
+ 7103 1
+ 1 7103
= 7157 7158
spec 15 7078 1068
spec 7159 5 7160
refl 7153
law 7162
subst 7156 7152 7143 7161 7163
+ 7108 1
+ 112 7157
= 7165 7166
+ 3836 1
= 7168 6860
all 7169
spec 23 17 1068
spec 7170 7078 7171
spec 7167 5 7172
subst 7142 7153 7144 7164 7173
subst 7142 7144 7084 7151 7174
refl 7137
law 7176
subst 7141 7136 7084 7175 7177
+ 7109 1
+ 7107 7165
= 7179 7180
* 262 262
* 127 7182
* 17 7183
+ 7184 5
+ 7185 1
+ 7184 8
= 7186 7187
all 7188
spec 23 7082 1068
spec 7189 7083 7190
spec 7181 5 7191
subst 7135 7137 7085 7178 7192
refl 7130
law 7194
subst 7134 7129 7085 7193 7195
+ 7110 1
+ 7104 7179
= 7197 7198
* 17 6263
+ 7200 5
+ 7201 1
+ 7200 8
= 7202 7203
all 7204
spec 23 7079 1068
spec 7205 7095 7206
spec 7199 5 7207
subst 7128 7130 7086 7196 7208
refl 7123
law 7210
subst 7127 7122 7086 7209 7211
+ 7111 1
+ 7102 7197
= 7213 7214
* 112 262
* 17 7216
+ 7217 5
+ 7218 1
+ 7217 8
= 7219 7220
all 7221
spec 23 7077 1068
spec 7222 7096 7223
spec 7215 5 7224
subst 7121 7123 7087 7212 7225
refl 7116
law 7227
subst 7120 7115 7087 7226 7228
+ 7112 1
+ 7100 7213
= 7230 7231
+ 7152 1
+ 7078 8
= 7233 7234
all 7235
spec 23 64 1068
spec 7236 7097 7237
spec 7232 5 7238
subst 7114 7116 7088 7229 7239
= 7092 42
= 7091 1
+ 7079 17
+ 64 7243
+ 51 112
* 7244 7245
+ 7104 112
+ 7100 7247
* 7248 6583
= 7249 1
+ 64 7077
+ 7251 7096
+ 7100 7102
+ 7253 1
+ 7100 7126
= 7254 7255
spec 7236 7077 7237
spec 7256 7096 7257
* 64 7245
* 7243 7245
+ 7259 7260
* 7100 6583
* 7247 6583
+ 7262 7263
= 7264 1
+ 7251 7260
+ 7253 7263
= 7267 7254
= 7263 1
+ 7079 7082
+ 7270 7083
+ 7104 7107
+ 7272 1
+ 7104 7140
= 7273 7274
spec 7205 7082 7206
spec 7275 7083 7276
* 7079 7245
* 17 7245
+ 7278 7279
* 7104 6583
* 112 6583
+ 7281 7282
= 7283 1
+ 7270 7279
+ 7272 7282
= 7286 7273
= 7282 1
+ 6437 7078
* 112 51
+ 7290 7103
= 7291 7158
spec 53 17 1068
refl 7289
law 7294
subst 7292 6437 17 7293 7295
* 112 216
+ 7290 423
= 7297 7298
* 127 8
* 127 5
+ 7301 6947
= 7300 7302
all 7303
spec 74 17 1068
spec 7304 51 7305
spec 7299 112 7306
subst 7288 7289 7083 7296 7307
refl 7285
law 7309
subst 7287 7279 7083 7308 7310
+ 1 7282
= 7283 7312
= 7281 1
* 7079 51
* 7079 112
+ 7315 7316
* 7104 51
* 7104 127
+ 7318 7319
= 7320 1
+ 7079 7316
+ 7104 7319
= 7323 7133
= 7319 1
* 7078 112
* 1 7326
* 7103 127
* 5 7328
= 7329 59
* 7103 1
* 112 6947
= 7331 7332
* 7301 1
* 127 59
= 7334 7335
all 7336
spec 86 17 1068
spec 7337 112 7338
spec 7333 112 7339
refl 7327
law 7341
subst 7330 7326 7081 7340 7342
* 7104 1
* 5 7331
= 7344 7345
spec 85 7078 6944
spec 7346 112 7347
subst 7325 7327 7082 7343 7348
refl 7322
law 7350
subst 7324 7316 7082 7349 7351
+ 1 7319
= 7320 7353
spec 53 7079 1068
refl 7317
law 7356
subst 7354 7315 7079 7355 7357
subst 7321 7322 7270 7352 7358
* 7104 216
+ 7318 7344
= 7360 7361
* 7200 8
* 7200 5
* 7200 1
+ 7364 7365
= 7363 7366
all 7367
spec 74 7079 1068
spec 7368 51 7369
spec 7362 112 7370
subst 7314 7317 7270 7359 7371
refl 7280
law 7373
subst 7313 7278 7270 7372 7374
subst 7284 7285 7271 7311 7375
* 7247 1
+ 7344 423
= 7377 7378
* 7201 1
+ 7365 59
= 7380 7381
all 7382
spec 80 7079 1068
spec 7383 17 7384
spec 7379 7245 7385
subst 7269 7280 7271 7376 7386
subst 7269 7271 7096 7277 7387
refl 7266
law 7389
subst 7268 7260 7096 7388 7390
+ 1 7263
= 7264 7392
= 7262 1
* 64 51
* 64 112
+ 7395 7396
* 7100 51
* 7100 127
+ 7398 7399
= 7400 1
+ 64 7396
+ 7100 7399
= 7403 7119
* 7100 1
* 5 70
= 7405 7406
spec 85 5 6944
spec 7407 112 7408
refl 7402
law 7410
subst 7404 7396 7077 7409 7411
+ 1 7399
= 7400 7413
spec 53 64 1068
refl 7397
law 7416
subst 7414 7395 64 7415 7417
subst 7401 7402 7251 7412 7418
* 7100 216
+ 7398 7405
= 7420 7421
* 7078 8
* 7078 5
* 7078 1
+ 7424 7425
= 7423 7426
all 7427
spec 74 64 1068
spec 7428 51 7429
spec 7422 112 7430
subst 7394 7397 7251 7419 7431
refl 7261
law 7433
subst 7393 7259 7251 7432 7434
subst 7265 7266 7252 7391 7435
* 7248 1
+ 7405 7377
= 7437 7438
* 7152 1
+ 7425 59
= 7440 7441
all 7442
spec 80 64 1068
spec 7443 7243 7444
spec 7439 7245 7445
subst 7250 7261 7252 7436 7446
subst 7250 7252 7098 7258 7447
* 7244 249
* 7248 676
= 7450 7437
= 676 1
+ 112 51
spec 6840 51 6841
= 1 6615
= 6615 1
+ 112 0
s 7457
= 6622 193
add0 112
law 7460
refl 7458
law 7462
subst 7459 7457 112 7461 7463
addS 112 0
law 7465
subst 7456 7458 249 7464 7466
refl 7453
law 7468
subst 7455 7453 249 7467 7469
subst 7452 7453 7245 7454 7470
refl 7449
law 7472
subst 7451 249 7245 7471 7473
* 1 676
= 7091 7475
= 7090 1
+ 64 7079
+ 7478 17
+ 7100 7104
+ 7480 1
+ 7100 7133
= 7481 7482
spec 7236 7079 7237
spec 7483 17 7484
= 7090 2044
= 7089 1
* 1 7143
* 5 25
+ 7100 59
= 7489 7490
spec 73 5 6488
spec 7491 7078 7492
= 7089 59
= 7072 1
= 7072 42
= 6947 6939
spec 66 112 1068
spec 7497 17 7498
refl 573
law 7500
subst 7496 479 7078 7499 7501
subst 7495 7152 7143 7161 7502
refl 576
law 7504
subst 7494 573 7143 7503 7505
subst 7487 7488 7478 7493 7506
refl 577
law 7508
subst 7486 576 7478 7507 7509
subst 7477 7479 7244 7485 7510
refl 578
law 7512
subst 7476 577 7244 7511 7513
subst 7242 7449 7246 7474 7514
subst 7242 7246 7098 7448 7515
refl 579
law 7517
subst 7241 578 7098 7516 7518
subst 7094 7099 7088 7240 7519
subst 7093 579 7088 7520 7518
+ 7082 7143
+ 7079 7522
+ 7077 7523
+ 64 7524
+ 17 7525
+ 17 7103
+ 7107 7527
+ 7104 7528
+ 7102 7529
+ 7100 7530
+ 112 7531
= 7532 1
+ 17 7524
+ 64 7534
+ 112 7530
+ 7100 7536
= 7537 7119
= 7536 1
+ 17 7523
+ 7077 7540
+ 112 7529
+ 7102 7542
= 7543 7126
= 7542 1
+ 17 7522
+ 7079 7546
+ 112 7528
+ 7104 7548
= 7549 7133
= 7548 1
+ 7082 7144
+ 112 7527
+ 7107 7553
= 7554 7140
refl 7552
law 7556
subst 7555 7144 7084 7151 7557
+ 112 7140
+ 7107 113
= 7559 7560
spec 7148 7082 7149
spec 7561 7143 7562
subst 7551 7552 7085 7558 7563
refl 7547
law 7565
subst 7550 7546 7085 7564 7566
+ 112 7133
+ 7104 113
= 7568 7569
spec 7148 7079 7149
spec 7570 7522 7571
subst 7545 7547 7086 7567 7572
refl 7541
law 7574
subst 7544 7540 7086 7573 7575
+ 112 7126
+ 7102 113
= 7577 7578
spec 7148 7077 7149
spec 7579 7523 7580
subst 7539 7541 7087 7576 7581
refl 7535
law 7583
subst 7538 7534 7087 7582 7584
+ 112 7119
+ 7100 113
= 7586 7587
spec 7148 64 7149
spec 7588 7524 7589
subst 7533 7535 7088 7585 7590
= 7074 113
= 7073 1
* 1 112
+ 1 7594
+ 51 7595
* 7596 7143
* 5 127
+ 5 7598
+ 51 7599
* 7600 7527
= 7601 1
+ 7077 7270
+ 64 7603
+ 7143 7604
+ 7102 7272
+ 7100 7606
+ 7527 7607
= 7608 1
+ 7082 7078
+ 7079 7610
+ 7077 7611
+ 64 7612
+ 5 7613
+ 7107 7103
+ 7104 7615
+ 7102 7616
+ 7100 7617
+ 17 7618
= 7619 1
+ 5 7612
+ 64 7621
+ 17 7617
+ 7100 7623
= 7624 7119
= 7623 1
+ 5 7611
+ 7077 7627
+ 17 7616
+ 7102 7629
= 7630 7126
= 7629 1
+ 5 7610
+ 7079 7633
+ 17 7615
+ 7104 7635
= 7636 7133
+ 17 7140
+ 7107 25
= 7638 7639
spec 6693 7082 6694
spec 7640 7078 7641
refl 7634
law 7643
subst 7637 7633 7522 7642 7644
+ 17 7133
+ 7104 25
= 7646 7647
spec 6693 7079 6694
spec 7648 7610 7649
subst 7632 7634 7523 7645 7650
refl 7628
law 7652
subst 7631 7627 7523 7651 7653
+ 17 7126
+ 7102 25
= 7655 7656
spec 6693 7077 6694
spec 7657 7611 7658
subst 7626 7628 7524 7654 7659
refl 7622
law 7661
subst 7625 7621 7524 7660 7662
+ 17 7119
+ 7100 25
= 7664 7665
spec 6693 64 6694
spec 7666 7612 7667
subst 7620 7622 7525 7663 7668
+ 7078 7604
+ 5 7670
+ 7103 7607
+ 17 7672
= 7673 25
= 7672 1
+ 7078 7603
+ 64 7676
+ 7103 7606
+ 7100 7678
= 7679 7119
= 7678 1
+ 7078 7270
+ 7077 7682
+ 7103 7272
+ 7102 7684
= 7685 7126
= 7684 1
+ 7078 7082
+ 7079 7688
+ 7103 7107
+ 7104 7690
= 7691 7133
spec 7159 7082 7160
refl 7689
law 7694
subst 7692 7688 7610 7693 7695
+ 7103 7133
+ 7104 7157
= 7697 7698
+ 6263 8
+ 6263 1
+ 5 7701
= 7700 7702
all 7703
spec 34 7078 1068
spec 7704 7079 7705
spec 7699 7082 7706
subst 7687 7689 7611 7696 7707
refl 7683
law 7709
subst 7686 7682 7611 7708 7710
+ 7103 7126
+ 7102 7157
= 7712 7713
spec 7704 7077 7705
spec 7714 7270 7715
subst 7681 7683 7612 7711 7716
refl 7677
law 7718
subst 7680 7676 7612 7717 7719
+ 7103 7119
+ 7100 7157
= 7721 7722
spec 7704 64 7705
spec 7723 7603 7724
subst 7675 7677 7613 7720 7725
refl 7671
law 7727
subst 7674 7670 7613 7726 7728
+ 7527 1
+ 17 7157
= 7730 7731
spec 6341 7078 6342
spec 7732 7604 7733
subst 7609 7671 7614 7729 7734
subst 7609 7614 7525 7669 7735
* 51 7143
* 7595 7143
+ 7737 7738
* 51 7527
* 7599 7527
+ 7740 7741
= 7742 1
+ 7143 7738
+ 7527 7741
= 7745 7730
= 7741 1
+ 7077 7082
+ 7478 7748
+ 7102 7107
+ 7480 7750
= 7751 1
+ 7079 7748
+ 64 7753
+ 7104 7750
+ 7100 7755
= 7756 7119
+ 7104 7126
+ 7102 7133
= 7758 7759
+ 7200 1
+ 5 7761
= 7203 7762
all 7763
spec 34 7079 1068
spec 7764 7077 7765
spec 7760 7082 7766
refl 7754
law 7768
subst 7757 7753 7603 7767 7769
spec 7483 7748 7484
subst 7752 7754 7604 7770 7771
* 7594 7143
+ 7488 7773
* 5 7527
* 7598 7527
+ 7775 7776
= 7777 1
+ 7478 7773
+ 7480 7776
= 7780 7481
= 7776 1
* 7594 5
* 7594 7078
+ 7783 7784
* 7598 17
* 7598 7103
+ 7786 7787
= 7788 1
+ 7077 7784
+ 7102 7787
= 7791 7126
= 7787 1
* 112 7078
* 1 7794
* 127 7103
* 5 7796
= 7797 59
= 7796 1
* 479 112
* 7071 127
= 7801 6939
refl 7800
law 7803
subst 7802 479 7078 7499 7804
= 1 7801
* 7071 1
* 127 423
= 7807 7808
all 6961
spec 86 112 1068
spec 7810 17 7811
spec 7809 112 7812
subst 7806 7800 7794 7813 7804
subst 7799 7800 7326 7805 7814
subst 7799 7326 7081 7340 7815
refl 7795
law 7817
subst 7798 7794 7081 7816 7818
* 7598 1
* 5 6947
= 7820 7821
spec 85 112 6944
spec 7822 7078 7823
subst 7793 7795 7082 7819 7824
refl 7790
law 7826
subst 7792 7784 7082 7825 7827
+ 1 7787
= 7788 7829
= 7786 1
* 1 148
* 5 146
= 7833 59
spec 7497 5 7498
refl 7832
law 7836
subst 7834 148 7076 7835 7837
spec 7822 5 7823
subst 7831 7832 7077 7838 7839
refl 7785
law 7841
subst 7830 7783 7077 7840 7842
subst 7789 7790 7748 7828 7843
* 7598 25
+ 7786 7820
= 7845 7846
* 17 262
* 7848 8
* 7848 5
* 7848 1
+ 7850 7851
= 7849 7852
all 7853
spec 74 7594 1068
spec 7854 5 7855
spec 7847 7078 7856
subst 7782 7785 7748 7844 7857
refl 7779
law 7859
subst 7781 7773 7748 7858 7860
+ 1 7776
= 7777 7862
refl 7774
law 7864
subst 7863 7488 7478 7493 7865
subst 7778 7779 7749 7861 7866
* 7599 1
+ 59 7820
= 7868 7869
spec 79 7594 6514
spec 7870 7143 7871
subst 7747 7774 7749 7867 7872
subst 7747 7749 7604 7772 7873
refl 7744
law 7875
subst 7746 7738 7604 7874 7876
+ 1 7741
= 7742 7878
= 7740 1
* 51 7078
+ 217 7881
* 51 7103
+ 1685 7883
= 7884 1
+ 5 7881
+ 17 7883
= 7887 25
spec 56 7078 1068
refl 7886
law 7890
subst 7888 7881 7078 7889 7891
+ 1 7883
= 7884 7893
spec 56 5 1068
refl 7882
law 7896
subst 7894 217 5 7895 7897
subst 7885 7886 7143 7892 7898
* 51 25
+ 1685 55
= 7900 7901
* 51 8
+ 217 55
= 7903 7904
all 7905
spec 74 51 1068
spec 7906 5 7907
spec 7902 7078 7908
subst 7880 7882 7143 7899 7909
refl 7739
law 7911
subst 7879 7737 7143 7910 7912
subst 7743 7744 7605 7877 7913
* 7600 1
+ 55 7868
= 7915 7916
spec 6606 7595 6607
spec 7917 7143 7918
subst 7602 7739 7605 7914 7919
subst 7602 7605 7525 7736 7920
* 7596 573
* 7600 7072
= 7923 7915
refl 7922
law 7925
subst 7924 573 7143 7503 7926
* 1 7072
= 7073 7928
= 781 1
+ 7595 51
+ 7599 51
= 7932 1
+ 51 7594
+ 1 7934
+ 5 216
+ 51 8
= 7936 7937
spec 34 1 1068
spec 33 51 7939
spec 7938 7594 7940
+ 7594 51
+ 1 7942
+ 7598 51
+ 5 7944
= 7945 8
+ 7598 1
+ 1 7598
= 7947 7948
spec 15 7594 1068
spec 7949 51 7950
refl 7943
law 7952
subst 7946 7942 7934 7951 7953
+ 7599 1
+ 5 7947
= 7955 7956
spec 22 7594 6384
spec 7957 51 7958
subst 7933 7943 7935 7954 7959
subst 7933 7935 7596 7941 7960
s 7595
= 1 7932
+ 7595 0
s 7964
+ 7599 0
s 7966
= 7967 193
add0 7595
law 7969
refl 7965
law 7971
subst 7968 7964 7595 7970 7972
addS 7595 0
law 7974
subst 7933 7965 7962 7973 7975
refl 7931
law 7977
subst 7963 7931 7962 7976 7978
= 781 193
= 683 1
* 7245 1
* 6583 5
= 7983 1
+ 55 423
+ 217 7301
= 7986 1
+ 1 423
+ 5 7301
= 7989 8
spec 7497 1 7498
refl 7988
law 7992
subst 7990 423 7594 7991 7993
+ 1 7301
= 7986 7995
refl 7985
law 7997
subst 7996 55 1 7006 7998
subst 7987 7988 7595 7994 7999
* 6583 1
+ 55 6947
= 8001 8002
spec 6606 112 6607
spec 8003 1 8004
subst 7984 7985 7595 8000 8005
= 683 64
refl 358
law 8008
subst 8007 249 7245 7471 8009
subst 7981 7982 7595 8006 8010
refl 572
law 8012
subst 7980 358 7595 8011 8013
subst 7930 7962 7931 7979 8014
subst 7930 7931 7596 7961 8015
refl 574
law 8017
subst 7929 572 7596 8016 8018
subst 7593 7922 7597 7927 8019
subst 7593 7597 7525 7921 8020
refl 575
law 8022
subst 7592 574 7525 8021 8023
subst 7075 7526 7088 7591 8024
subst 7075 7088 579 7521 8025
gen 8026
gen 8027
gen 8028
gen 8029
mp 584 7070 8030
intro 8031
imp 553 5783
all 8033
imp 8034 89
all 8035
imp 8036 89
imp 204 8037
all 8038
spec 8038 1 1068
spec 92 1 1068
mp 92 8040 8041
intro 8042
imp 357 5783
all 8044
imp 8045 89
all 8046
imp 8047 89
imp 509 8048
imp 8038 8049
all 8050
= 7 0
imp 8052 89
all 8053
imp 8054 89
imp 8055 562
all 8056
imp 8057 89
all 8058
imp 8059 89
imp 97 8060
ind 8038
* 6 112
s 8063
* 8064 1
* 373 0
s 8066
= 8065 8067
imp 8068 89
all 8069
imp 8070 89
imp 8055 8071
all 8072
spec 8058 0 1068
spec 181 1 1068
imp 97 186
imp 4283 8076
= 780 17
imp 8078 89
all 8079
imp 8080 89
imp 108 4323
imp 8081 8082
all 8083
spec 125 193 1068
spec 8084 0 8085
spec 8077 1 8086
mp 8055 8087 1068
spec 97 1 1068
mp 97 8088 8089
mp 180 8075 8090
intro 8091
dne 8092
intro 8093
gen 8094
mp 8073 8074 8095
intro 8096
intro 8097
mp 8061 8062 8098
spec 4975 5 4976
mp 102 8100 4978
mp 509 8101 1068
mp 204 1068 8102
= 7 676
imp 8104 89
all 8105
imp 8106 89
* 4432 17
s 8108
= 5793 8109
imp 8110 89
all 8111
imp 8112 89
imp 8107 8113
all 8114
imp 8115 89
all 8116
imp 8117 89
* 514 5
= 8119 6005
imp 8120 89
all 8121
imp 8122 89
imp 8123 89
all 8124
= 113 112
imp 8126 89
all 8127
imp 8128 89
* 629 5
= 8130 6016
imp 8131 89
all 8132
imp 8133 89
imp 8134 89
all 8135
imp 8136 89
imp 5776 8137
imp 5944 8138
imp 4430 8139
imp 4423 8140
imp 3928 4480
imp 414 8142
all 8143
* 800 5
s 6041
= 8145 8146
imp 8147 89
all 8148
imp 8149 89
imp 8150 89
all 8151
imp 8152 89
imp 509 8153
imp 4561 8154
imp 8144 8155
imp 4476 8156
all 8157
= 216 634
imp 8159 89
all 8160
imp 8161 89
= 59 805
imp 8163 89
all 8164
imp 8165 89
imp 494 8166
imp 414 8167
all 8168
* 833 5
* 1889 1
s 8171
= 8170 8172
imp 8173 89
all 8174
imp 8175 89
imp 8176 89
all 8177
imp 8178 89
imp 509 8179
imp 505 8180
imp 8169 8181
imp 8162 8182
all 8183
all 8184
spec 530 112 1068
spec 8185 17 8186
spec 8158 17 8187
spec 8141 5 8188
mp 490 8189 1068
mp 501 8190 1068
spec 92 17 1068
mp 8129 8191 8192
mp 855 8193 1068
= 7 678
imp 8195 89
all 8196
imp 8197 89
* 6146 17
s 8199
= 6178 8200
imp 8201 89
all 8202
imp 8203 89
imp 8198 8204
all 8205
imp 8206 89
all 8207
imp 8208 89
= 7 1234
imp 8210 89
all 8211
imp 8212 89
* 4721 1
* 4755 17
s 8215
= 8214 8216
imp 8217 89
all 8218
imp 8219 89
imp 8213 8220
all 8221
imp 8222 89
all 8223
imp 8224 89
* 127 8200
+ 8226 17
* 6146 8227
s 8228
= 6178 8229
imp 8230 89
all 8231
imp 8232 89
imp 8198 8233
all 8234
* 17 6005
+ 8236 1
spec 8223 8237 1068
* 833 1
= 8239 5
imp 8240 89
all 8241
imp 8242 89
s 6255
* 5842 8244
* 112 8244
+ 8246 5
* 4432 8247
s 8248
= 1 8229
* 6146 1
s 8251
* 127 8252
+ 8253 1
* 6146 8254
s 8255
* 6148 8252
= 8256 8257
* 4755 1
s 8259
* 5 8260
+ 8261 1
* 4755 8262
s 8263
* 4755 5
s 8265
* 8266 8260
= 8264 8267
all 8268
spec 541 4432 1068
spec 8269 112 8270
spec 8258 5 8271
refl 8249
law 8273
subst 8250 8249 8245 8272 8274
= 1 127
imp 8276 89
* 6148 8200
= 6178 8278
imp 8279 89
all 8280
imp 8281 89
* 4755 262
s 8283
= 8239 8284
imp 8285 89
all 8286
imp 8287 89
* 8284 5
= 8239 8289
imp 8290 89
all 8291
imp 8292 89
imp 8288 8293
= 6098 17
imp 8295 89
all 8296
imp 8297 89
= 6098 69
imp 8299 89
all 8300
imp 8301 89
imp 8298 8302
all 8303
* 193 627
s 8305
spec 434 8306 1068
spec 8304 5842 8307
spec 8294 8244 8308
= 7 262
imp 8310 89
all 8311
imp 8312 89
= 8214 8284
imp 8314 89
all 8315
imp 8316 89
imp 6175 8317
spec 8318 1 1068
spec 209 127 5728
spec 437 1 1068
spec 436 127 8321
mp 8198 8322 1068
mp 3762 8320 8323
mp 8277 8324 1068
mp 8313 8319 8325
mp 6182 8309 8326
mp 8282 1068 8327
intro 8328
* 4755 112
s 8330
* 8284 8331
= 8214 8332
imp 8333 89
all 8334
imp 8335 89
subst 5197 1 127 1068 5319
* 1234 805
s 8338
* 8339 1
= 8340 5
imp 8341 89
all 8342
imp 8343 89
* 8244 5842
= 1 8278
* 6148 1
* 1 6148
= 8347 8348
spec 66 5842 1068
spec 8349 8244 8350
refl 8245
law 8352
subst 8346 8245 8345 8351 8353
* 1836 1
= 8355 8200
imp 8356 89
all 8357
imp 8358 89
= 8340 8331
imp 8360 89
all 8361
imp 8362 89
* 8331 5
= 8340 8364
imp 8365 89
all 8366
imp 8367 89
imp 8363 8368
* 873 838
s 8370
* 8371 1
= 8372 17
imp 8373 89
all 8374
imp 8375 89
= 8372 69
imp 8377 89
all 8378
imp 8379 89
imp 8376 8380
all 8381
spec 434 1781 1068
spec 8382 8244 8383
spec 8369 5842 8384
* 1781 17
= 8386 8244
spec 8357 17 1068
mp 8387 8388 1068
intro 8389
mp 8359 8385 8390
subst 8344 8345 8245 8354 8391
subst 8336 127 1 8337 8392
mp 8282 1068 8393
intro 8394
mp 8277 8329 8395
intro 8396
dne 8397
subst 8243 8245 8249 8275 8398
intro 8399
gen 8400
mp 8235 8238 8401
intro 8402
mp 8225 1068 8403
intro 8404
gen 8405
mp 8122 1068 8406
intro 8407
dne 8408
mp 8209 1068 8409
intro 8410
gen 8411
mp 8125 8194 8412
intro 8413
dne 8414
mp 8118 1068 8415
intro 8416
gen 8417
mp 8036 8103 8418
intro 8419
dne 8420
intro 8421
intro 8422
gen 8423
mp 8051 8099 8424
mp 8039 8043 8425
intro 8426
intro 8427
gen 8428
gen 8429
mp 571 8032 8430
intro 8431
s 148
* 17 8433
+ 8434 5
* 112 8435
s 8436
= 8437 1
* 17 17
* 5 8439
* 1 8440
* 1 17
+ 8442 7100
+ 8441 8443
+ 51 8444
s 479
* 8446 8433
= 1 8447
= 8447 1
+ 51 7100
+ 51 8442
* 8450 8451
+ 51 7078
+ 51 7076
* 8453 8454
= 8455 1
+ 8441 7100
+ 8451 8457
* 5 7081
+ 8459 7078
+ 8454 8460
= 8461 1
+ 8442 8457
+ 51 8463
+ 7076 8460
+ 51 8465
= 8466 216
+ 8459 1
+ 7076 8468
+ 7076 1
+ 8459 8470
= 8469 8471
+ 7101 8
+ 7101 1
+ 5 8474
= 8473 8475
all 8476
spec 34 8442 1068
spec 8477 8441 8478
spec 8472 7100 8479
refl 8464
law 8481
subst 8467 8463 8444 8480 8482
+ 8454 1
+ 51 8470
= 8484 8485
+ 6602 1
= 8487 7937
all 8488
spec 23 51 1068
spec 8489 8442 8490
spec 8486 8457 8491
subst 8462 8464 8445 8483 8492
* 51 8451
* 7100 8451
+ 8494 8495
* 51 8454
* 7078 8454
+ 8497 8498
= 8499 1
+ 8451 8495
+ 8454 8498
= 8502 8484
= 8498 1
+ 7100 8441
+ 7078 1
+ 1 7078
= 8506 8507
spec 15 7100 1068
spec 8508 8441 8509
* 7100 8442
+ 7398 8511
* 7078 51
* 7078 7076
+ 8513 8514
= 8515 1
+ 7100 8511
+ 7078 8514
= 8518 8506
= 8514 1
* 1 8439
* 5 8521
* 5 7080
* 17 8523
= 8524 1
* 64 8439
spec 7407 8439 7408
* 59 8439
* 69 7080
* 1 7080
= 8529 8530
= 70 8442
spec 66 5 1068
spec 8532 1 8533
refl 8528
law 8535
subst 8531 59 64 8534 8536
= 1 8529
* 148 1
* 112 59
= 8539 8540
all 8541
spec 86 5 1068
spec 8542 1 8543
spec 84 8439 8544
subst 8538 8528 8522 8545 8536
subst 8525 8528 8526 8537 8546
subst 8525 8526 8441 8527 8547
* 17 8442
* 5 8549
* 112 7076
* 17 8551
= 8552 70
= 8551 1
* 8442 17
* 7076 1
* 5 423
= 8556 8557
spec 85 17 6944
spec 8558 17 8559
* 70 17
* 148 112
= 8562 7594
= 423 7594
spec 66 17 1068
spec 8564 1 8565
refl 8561
law 8567
subst 8563 70 8442 8566 8568
= 1 8562
spec 7337 1 7338
spec 8541 17 8571
subst 8570 8561 8549 8572 8568
subst 8554 8561 8555 8569 8573
subst 8554 8555 8521 8560 8574
refl 8550
law 8576
subst 8553 8549 8521 8575 8577
* 17 423
= 7425 8579
spec 8542 17 8543
spec 8580 8442 8581
subst 8520 8550 8522 8578 8582
subst 8520 8522 8441 8548 8583
refl 8517
law 8585
subst 8519 8511 8441 8584 8586
+ 1 8514
= 8515 8588
spec 53 7100 1068
refl 8512
law 8591
subst 8589 7398 7100 8590 8592
subst 8516 8517 8505 8587 8593
* 7078 216
+ 8513 7425
= 8595 8596
* 7103 8
* 7103 5
+ 8599 7331
= 8598 8600
all 8601
spec 74 7100 1068
spec 8602 51 8603
spec 8597 8442 8604
subst 8504 8512 8505 8594 8605
subst 8504 8505 8457 8510 8606
refl 8501
law 8608
subst 8503 8495 8457 8607 8609
+ 1 8498
= 8499 8611
= 8497 1
* 51 51
* 51 8442
+ 8614 8615
* 51 7076
+ 8614 8617
= 8618 1
+ 51 8615
+ 51 8617
= 8621 216
spec 56 8442 1068
refl 8620
law 8624
subst 8622 8615 8442 8623 8625
+ 1 8617
= 8618 8627
spec 56 51 1068
refl 8616
law 8630
subst 8628 8614 51 8629 8631
subst 8619 8620 8451 8626 8632
* 51 216
+ 8614 55
= 8634 8635
spec 7906 51 7907
spec 8636 8442 8637
subst 8613 8616 8451 8633 8638
refl 8496
law 8640
subst 8612 8494 8451 8639 8641
subst 8500 8501 8458 8610 8642
* 8453 1
+ 55 7425
= 8644 8645
spec 6606 7100 6607
spec 8646 8451 8647
subst 8456 8496 8458 8643 8648
subst 8456 8458 8445 8493 8649
* 8450 532
* 8453 8433
= 8652 8644
= 8433 1
+ 8442 51
+ 1 7076
= 8470 8656
spec 15 8442 1068
spec 8657 51 8658
s 8442
+ 7076 51
= 1 8661
= 8661 1
+ 8442 0
s 8664
+ 7076 0
s 8666
= 8667 193
add0 8442
law 8669
refl 8665
law 8671
subst 8668 8664 8442 8670 8672
addS 8442 0
law 8674
subst 8663 8665 8660 8673 8675
refl 8655
law 8677
subst 8662 8655 8660 8676 8678
= 8433 193
refl 532
law 8681
subst 8680 70 8442 8566 8682
subst 8654 8660 8655 8679 8683
subst 8654 8655 8451 8659 8684
refl 8651
law 8686
subst 8653 532 8451 8685 8687
* 1 8433
= 8447 8689
= 8446 1
+ 7100 51
spec 8508 51 8509
s 7100
+ 7078 51
= 1 8695
= 8695 1
+ 7100 0
s 8698
+ 7078 0
s 8700
= 8701 193
add0 7100
law 8703
refl 8699
law 8705
subst 8702 8698 7100 8704 8706
addS 7100 0
law 8708
subst 8697 8699 8694 8707 8709
refl 8692
law 8711
subst 8696 8692 8694 8710 8712
= 8446 193
spec 8564 5 8565
refl 537
law 8716
subst 8714 69 7100 8715 8717
subst 8691 8694 8692 8713 8718
subst 8691 8692 8450 8693 8719
refl 538
law 8721
subst 8690 537 8450 8720 8722
subst 8449 8651 8452 8688 8723
subst 8449 8452 8445 8650 8724
subst 8448 538 8445 8725 8722
+ 8444 51
+ 7076 7078
+ 8459 8728
+ 8729 51
= 8730 1
+ 51 8443
+ 8441 8732
+ 8459 216
+ 51 8468
= 8734 8735
* 17 7106
+ 8737 8
+ 8737 1
+ 5 8739
= 8738 8740
all 8741
spec 34 8441 1068
spec 8742 51 8743
spec 8736 8443 8744
+ 8443 51
+ 8441 8746
+ 8728 51
+ 8459 8748
= 8749 8468
= 8748 1
+ 8442 8450
+ 7076 216
= 8753 8485
spec 8477 51 8478
spec 8754 7100 8755
+ 8442 8692
+ 7076 8695
= 8758 8470
refl 8757
law 8760
subst 8759 8692 8450 8693 8761
+ 8728 1
+ 7076 8506
= 8763 8764
+ 7101 5
+ 8766 1
= 8767 8473
all 8768
spec 23 8442 1068
spec 8769 7100 8770
spec 8765 51 8771
subst 8751 8757 8752 8762 8772
subst 8751 8752 8732 8756 8773
refl 8747
law 8775
subst 8750 8746 8732 8774 8776
+ 8729 1
+ 8459 8763
= 8778 8779
+ 8737 5
+ 8781 1
= 8782 8738
all 8783
spec 23 8441 1068
spec 8784 8443 8785
spec 8780 51 8786
subst 8731 8747 8733 8777 8787
subst 8731 8733 8445 8745 8788
s 8444
= 1 8730
+ 8444 0
s 8792
+ 8729 0
s 8794
= 8795 193
add0 8444
law 8797
refl 8793
law 8799
subst 8796 8792 8444 8798 8800
addS 8444 0
law 8802
subst 8731 8793 8790 8801 8803
refl 8727
law 8805
subst 8791 8727 8790 8804 8806
= 8437 193
= 8436 1
* 1 7100
+ 8810 5
+ 1 8811
* 17 8812
* 5 7078
+ 8814 17
+ 5 8815
* 112 8816
= 8817 1
* 17 8811
+ 70 8819
* 112 8815
+ 148 8821
= 8822 1
+ 8442 8819
+ 7076 8821
= 8825 8470
= 8821 1
* 17 8810
+ 8828 69
* 112 8814
+ 8830 479
= 8831 1
+ 8441 69
+ 8459 479
= 8834 8468
refl 8833
law 8836
subst 8835 69 7100 8715 8837
+ 1 479
= 8831 8839
= 8830 1
* 17 7100
* 1 8842
* 5 7794
= 8844 59
= 7794 1
* 7100 17
spec 8580 17 8581
* 69 17
= 7800 7594
refl 8849
law 8851
subst 8850 69 7100 8715 8852
= 1 7800
* 479 1
* 112 70
= 8855 8856
spec 7337 5 7338
spec 8857 17 8858
subst 8854 8849 8842 8859 8852
subst 8846 8849 8847 8853 8860
subst 8846 8847 8440 8848 8861
refl 8843
law 8863
subst 8845 8842 8440 8862 8864
* 8442 7100
spec 8558 7100 8559
* 70 7100
* 148 7078
= 8869 7079
refl 8868
law 8871
subst 8870 70 8442 8566 8872
= 1 8869
spec 8541 7100 8571
subst 8874 8868 8828 8875 8872
subst 8841 8868 8866 8873 8876
subst 8841 8866 8843 8867 8877
subst 8841 8843 8441 8865 8878
refl 8829
law 8880
subst 8840 8828 8441 8879 8881
subst 8832 8833 8457 8838 8882
+ 8814 1
* 112 8884
+ 8830 423
= 8885 8886
spec 7304 8810 7305
spec 8887 5 8888
subst 8827 8829 8457 8883 8889
refl 8824
law 8891
subst 8826 8819 8457 8890 8892
+ 1 8821
= 8822 8894
refl 8820
law 8896
subst 8895 70 8442 8566 8897
subst 8823 8824 8463 8893 8898
spec 7304 1 7305
spec 6450 8811 8900
subst 8818 8820 8463 8899 8901
subst 8818 8463 8444 8480 8902
= 8436 423
= 8435 1
+ 8811 1
+ 8815 5
= 8907 1
+ 8810 13
+ 8814 8
+ 5 8884
= 8910 8911
* 17 7103
+ 8913 8
+ 8913 1
+ 5 8915
= 8914 8916
all 8917
spec 34 8810 1068
spec 8918 1 8919
spec 8912 5 8920
+ 8810 8
+ 8814 18
= 8923 8884
refl 8922
law 8925
subst 8924 8 13 6651 8926
+ 8815 1
+ 8814 25
= 8928 8929
+ 8913 5
+ 8931 1
= 8932 8914
all 8933
spec 23 8810 1068
spec 8934 5 8935
spec 8930 1 8936
subst 8908 8922 8909 8927 8937
subst 8908 8909 8812 8921 8938
= 8435 13
= 8434 1
* 5 8451
* 17 8454
= 8943 1
+ 5 8810
spec 5754 8810 5755
* 5 8442
+ 6434 8947
* 17 7076
+ 6437 8949
= 8950 1
+ 5 8947
+ 17 8949
= 8953 25
= 8949 1
* 64 17
spec 7407 17 7408
* 59 17
* 69 112
= 8959 7594
refl 8958
law 8961
subst 8960 59 64 8534 8962
= 1 8959
spec 84 17 8544
subst 8964 8958 8947 8965 8962
subst 8955 8958 8956 8963 8966
subst 8955 8956 8810 8957 8967
refl 8952
law 8969
subst 8954 8947 8810 8968 8970
+ 1 8949
= 8950 8972
refl 8948
law 8974
subst 8973 6434 5 6460 8975
subst 8951 8952 8945 8971 8976
spec 6467 8442 6468
subst 8944 8948 8945 8977 8978
subst 8944 8945 8811 8946 8979
= 8434 70
refl 533
law 8982
subst 8981 532 8451 8685 8983
subst 8941 8942 8811 8980 8984
refl 534
law 8986
subst 8940 533 8811 8985 8987
subst 8905 8906 8812 8939 8988
refl 535
law 8990
subst 8904 534 8812 8989 8991
subst 8809 8813 8444 8903 8992
refl 536
law 8994
subst 8808 535 8444 8993 8995
subst 8438 8790 8727 8807 8996
subst 8438 8727 8445 8789 8997
subst 8438 8445 538 8726 8998
gen 8999
gen 9000
gen 9001
mp 542 8432 9002
intro 9003
* 4096 5
* 1781 1
s 9006
= 9005 9007
imp 9008 89
all 9009
imp 9010 89
imp 9011 89
all 9012
imp 9013 89
= 58 262
imp 9015 89
all 9016
spec 4429 193 1068
spec 329 1 1068
mp 329 9018 9019
= 113 127
imp 9021 89
all 9022
imp 9023 89
imp 750 186
imp 4245 9025
spec 8084 17 8085
spec 9026 112 9027
+ 193 5
= 9029 17
spec 551 5 1068
+ 6 17
= 9032 1
+ 51 13
+ 168 5
= 1 9035
= 9035 1
+ 51 17
+ 9038 5
= 9039 1
+ 51 18
= 9041 216
refl 7937
law 9043
subst 9042 8 13 6651 9044
+ 9038 1
+ 51 25
= 9046 9047
spec 8489 5 8490
spec 9048 1 9049
subst 9040 7937 9034 9045 9050
= 9035 13
= 168 1
+ 5 51
spec 5754 51 5755
+ 17 51
= 1 9056
= 9056 1
+ 5 0
s 9059
+ 17 0
s 9061
= 9062 193
add0 5
law 9064
refl 9060
law 9066
subst 9063 9059 5 9065 9067
addS 5 0
law 9069
subst 9058 9060 6 9068 9070
refl 9054
law 9072
subst 9057 9054 6 9071 9073
subst 9053 9054 6602 9055 9074
refl 7
law 9076
subst 9052 6 6602 9075 9077
subst 9037 8487 9034 9051 9078
subst 9036 7 9034 9079 9077
+ 216 5
spec 8489 1 8490
spec 8488 5 9082
= 9032 42
= 6 1
+ 1 51
spec 15 1 1068
spec 14 51 9087
= 1 9054
= 9054 1
+ 1 0
s 9091
= 9060 193
add0 1
law 9094
refl 9092
law 9096
subst 9093 9091 1 9095 9097
addS 1 0
law 9099
subst 9090 9092 193 9098 9100
refl 9086
law 9102
subst 9089 9086 193 9101 9103
subst 9085 9086 216 9088 9104
refl 9029
law 9106
subst 9084 193 216 9105 9107
subst 9033 9081 9034 9083 9108
subst 9033 9034 7 9080 9109
subst 9033 7 17 1068 9110
mp 9030 9031 9111
intro 9112
mp 553 9028 9113
mp 9024 9114 1068
mp 5776 9020 9115
* 4587 5
s 8355
= 9117 9118
imp 9119 89
all 9120
imp 9121 89
imp 9122 89
all 9123
imp 9124 89
* 4096 1
* 4095 4095
* 4095 9127
s 9128
= 9126 9129
imp 9130 89
all 9131
= 216 4095
imp 9133 89
all 9134
imp 9135 89
spec 477 510 1068
= 216 683
imp 9138 89
all 9139
imp 9140 89
imp 414 9141
imp 5952 9142
spec 421 168 1068
spec 9143 262 9144
mp 5948 9145 5983
mp 4476 9146 1068
mp 9136 9137 9147
* 678 805
s 9149
* 9150 5
s 8340
= 9151 9152
imp 9153 89
all 9154
imp 9155 89
imp 9156 89
all 9157
imp 9158 89
* 676 17
* 676 4586
* 9160 9161
+ 9162 5
* 4587 9163
= 9164 9118
imp 9165 89
all 9166
imp 9167 89
* 249 5
* 249 4095
* 9169 9170
+ 9171 1
spec 9157 9172 1068
* 4096 9172
* 1781 9171
s 9175
= 9174 9176
spec 9166 9171 1068
= 9164 1
* 4096 9171
+ 9180 9126
* 4587 9162
+ 9182 9117
= 9183 1
+ 9180 9129
* 4586 4586
* 4586 9186
s 9187
+ 9182 9188
= 9189 1
* 628 9171
s 9191
+ 9180 9192
* 2461 9162
s 9194
+ 9182 9195
= 9196 1
+ 4096 628
* 9198 9171
s 9199
+ 4587 2461
* 9201 9162
s 9202
* 1 9162
s 9204
= 9203 9205
= 1 1836
= 1836 1
+ 249 168
* 9209 627
s 9210
+ 676 249
* 9212 634
s 9213
= 9214 1
+ 4095 628
s 9216
= 1 9201
+ 4587 1
+ 4586 1
s 9220
= 9219 9221
spec 11 4095 1068
spec 9222 628 9223
refl 9198
law 9225
subst 9218 9198 9217 9224 9226
= 9214 193
* 9212 1
+ 686 358
= 9229 9230
+ 678 5
* 9232 1
+ 5193 59
= 9233 9234
all 9235
spec 80 249 1068
spec 9236 168 9237
spec 9231 627 9238
refl 9211
law 9240
subst 9228 9210 9216 9239 9241
subst 9215 9217 9198 9227 9242
* 1 634
s 9244
= 1836 9245
+ 249 17
s 9247
= 1 9212
addS 249 17
law 9250
refl 9209
law 9252
subst 9249 9209 9248 9251 9253
= 678 193
+ 676 112
= 1 9256
refl 9247
law 9258
subst 9257 9247 127 1068 9259
refl 676
law 9261
subst 9255 127 9247 9260 9262
subst 6614 9248 9209 9254 9263
refl 1781
law 9265
subst 9246 676 9209 9264 9266
subst 9208 9211 9198 9243 9267
subst 9207 1781 9198 9268 9266
refl 9200
law 9270
subst 9206 9198 1781 9269 9271
+ 9180 9191
s 9273
+ 9182 9194
s 9275
= 9276 193
= 1 9202
* 9201 1
* 4587 1
* 2461 1
+ 9280 9281
= 9279 9282
+ 9150 5
* 9284 1
* 9150 1
+ 9286 59
= 9285 9287
all 9288
spec 80 4096 1068
spec 9289 628 9290
spec 9283 9171 9291
refl 9199
law 9293
subst 9278 9199 9273 9292 9294
refl 9274
law 9296
subst 9277 9273 9199 9295 9297
addS 9180 9191
law 9299
subst 9197 9274 9200 9298 9300
subst 9197 9200 9176 9272 9301
+ 9182 193
= 9189 9303
= 1 9194
= 9194 1
* 168 9169
* 627 9170
* 9307 9308
* 634 9161
* 1 9310
= 9311 9187
* 249 9160
= 1 9313
= 9313 1
* 168 5
* 249 9316
* 249 17
* 676 9318
= 9319 686
refl 9317
law 9321
subst 9320 9316 627 1068 9322
+ 8814 7076
+ 7100 9324
+ 5 9325
= 1 9319
= 9319 1
+ 5 7100
* 7245 9329
* 6583 7083
= 9331 1
+ 9329 9324
+ 7083 1
+ 17 8506
= 9334 9335
spec 6341 7100 6342
spec 9336 9324 9337
* 51 9329
* 112 9329
+ 9339 9340
* 51 7083
* 127 7083
+ 9342 9343
= 9344 1
+ 9329 9340
+ 7083 9343
= 9347 9334
= 9343 1
+ 7076 8814
+ 1 7101
= 8474 9351
spec 15 7076 1068
spec 9352 8814 9353
* 112 7100
+ 148 9355
* 127 7078
+ 146 9357
= 9358 1
+ 7076 9355
+ 7101 9357
= 9361 8474
= 9357 1
* 5 479
* 17 7071
= 9365 70
refl 9364
law 9367
subst 9366 479 7078 7499 9368
* 7076 17
* 7101 1
* 17 6947
= 9371 9372
spec 8542 112 8543
spec 9373 17 9374
* 148 17
* 146 112
= 9377 7594
refl 9376
law 9379
subst 9378 148 7076 7835 9380
= 1 9377
* 146 1
* 127 70
= 9383 9384
spec 7810 5 7811
spec 9385 17 9386
subst 9382 9376 9355 9387 9380
subst 9363 9376 9370 9381 9388
subst 9363 9370 9364 9375 9389
subst 9363 9364 8814 9369 9390
refl 9360
law 9392
subst 9362 9355 8814 9391 9393
+ 1 9357
= 9358 9395
refl 9356
law 9397
subst 9396 148 7076 7835 9398
subst 9359 9360 9350 9394 9399
* 127 25
+ 146 6947
= 9401 9402
* 262 8
+ 6949 6599
= 9404 9405
all 9406
spec 74 112 1068
spec 9407 5 9408
spec 9403 7100 9409
subst 9349 9356 9350 9400 9410
subst 9349 9350 9324 9354 9411
refl 9346
law 9413
subst 9348 9340 9324 9412 9414
+ 1 9343
= 9344 9416
= 9342 1
* 51 7100
+ 217 9419
+ 1685 7881
= 9421 1
+ 5 9419
+ 17 7881
= 9424 25
spec 56 7100 1068
refl 9423
law 9427
subst 9425 9419 7100 9426 9428
+ 1 7881
= 9421 9430
refl 9420
law 9432
subst 9431 217 5 7895 9433
subst 9422 9423 9329 9429 9434
spec 7902 7100 7908
subst 9418 9420 9329 9435 9436
refl 9341
law 9438
subst 9417 9339 9329 9437 9439
subst 9345 9346 9333 9415 9440
spec 8003 9329 8004
subst 9332 9341 9333 9441 9442
subst 9332 9333 9326 9338 9443
* 7245 9316
* 6583 9318
= 9446 8001
= 9318 1
* 9038 5
* 7245 17
= 9450 1
+ 217 69
+ 1685 479
= 9453 1
+ 5 69
+ 17 479
= 9456 25
refl 9455
law 9458
subst 9457 69 7100 8715 9459
= 9453 8839
refl 9452
law 9462
subst 9461 217 5 7895 9463
subst 9454 9455 9329 9460 9464
= 7982 7985
spec 6606 17 6607
spec 9466 5 9467
subst 9451 9452 9329 9465 9468
= 9318 8442
= 249 1
spec 4044 51 4045
= 1 7453
= 7453 1
= 7458 193
add0 17
law 9476
refl 9062
law 9478
subst 9475 9061 17 9477 9479
addS 17 0
law 9481
subst 9474 9062 168 9480 9482
refl 9056
law 9484
subst 9473 9056 168 9483 9485
subst 9471 9056 9038 9472 9486
refl 9316
law 9488
subst 9470 168 9038 9487 9489
subst 9448 9449 9329 9469 9490
refl 9445
law 9492
subst 9447 9316 9329 9491 9493
* 1 9318
= 9319 9495
subst 9496 249 7245 7471 9322
subst 9328 9445 9330 9494 9497
subst 9328 9330 9326 9444 9498
subst 9327 9317 9326 9499 9322
+ 5 7076
* 9038 9501
+ 17 7101
* 7245 9503
= 9504 1
+ 7100 8814
+ 9501 9506
+ 7078 8913
+ 9503 9508
= 9509 1
+ 7076 9506
+ 5 9511
+ 7101 9508
+ 17 9513
= 9514 25
= 9513 1
+ 7100 9350
+ 7101 8913
+ 7078 9518
= 9519 8506
refl 9517
law 9521
subst 9520 9350 9324 9354 9522
+ 7101 8506
+ 7078 8474
= 9524 9525
+ 7216 8
+ 7216 1
+ 5 9528
= 9527 9529
all 9530
spec 34 7076 1068
spec 9531 7100 9532
spec 9526 8814 9533
subst 9516 9517 9325 9523 9534
refl 9512
law 9536
subst 9515 9511 9325 9535 9537
+ 9503 1
+ 17 8474
= 9539 9540
spec 6341 7076 6342
spec 9541 9506 9542
subst 9510 9512 9326 9538 9543
* 51 9501
* 17 9501
+ 9545 9546
* 51 9503
* 112 9503
+ 9548 9549
= 9550 1
+ 9501 9546
+ 9503 9549
= 9553 9539
= 9549 1
+ 69 8949
* 112 7101
+ 479 9557
= 9558 1
+ 7100 8949
+ 7078 9557
= 9561 8506
= 9557 1
* 7100 112
spec 8580 112 8581
* 479 127
= 9566 6939
refl 8959
law 9568
subst 9567 69 7100 8715 9569
= 1 9566
spec 8857 112 8858
subst 9571 8959 8949 9572 9569
subst 9563 8959 9564 9570 9573
subst 9563 9564 8814 9565 9574
refl 9560
law 9576
subst 9562 8949 8814 9575 9577
+ 1 9557
= 9558 9579
refl 9556
law 9581
subst 9580 69 7100 8715 9582
subst 9559 9560 9506 9578 9583
* 112 25
+ 479 423
= 9585 9586
spec 7304 5 7305
spec 9587 7076 9588
subst 9555 9556 9506 9584 9589
refl 9552
law 9591
subst 9554 9546 9506 9590 9592
+ 1 9549
= 9550 9594
= 9548 1
+ 217 8617
* 51 7101
+ 1685 9598
= 9599 1
+ 5 8617
+ 17 9598
= 9602 25
spec 56 7076 1068
refl 9601
law 9605
subst 9603 8617 7076 9604 9606
+ 1 9598
= 9599 9608
refl 9597
law 9610
subst 9609 217 5 7895 9611
subst 9600 9601 9501 9607 9612
spec 7902 7076 7908
subst 9596 9597 9501 9613 9614
refl 9547
law 9616
subst 9595 9545 9501 9615 9617
subst 9551 9552 9507 9593 9618
spec 9466 9501 9467
subst 9505 9547 9507 9619 9620
subst 9505 9507 9326 9544 9621
* 9038 9169
* 7245 9160
= 9624 7982
= 9160 1
* 7245 5
* 6583 17
= 9628 1
+ 217 148
+ 1685 146
= 9631 1
+ 5 148
+ 17 146
= 9634 25
refl 9633
law 9636
subst 9635 148 7076 7835 9637
+ 1 146
= 9631 9639
refl 9630
law 9641
subst 9640 217 5 7895 9642
subst 9632 9633 9501 9638 9643
spec 8003 5 8004
subst 9629 9630 9501 9644 9645
= 9160 8442
refl 9169
law 9648
subst 9647 249 7245 7471 9649
subst 9626 9627 9501 9646 9650
refl 9623
law 9652
subst 9625 9169 9501 9651 9653
* 1 9160
= 9313 9655
refl 9307
law 9657
subst 9656 168 9038 9487 9658
subst 9315 9623 9502 9654 9659
subst 9315 9502 9326 9622 9660
subst 9315 9326 9317 9500 9661
subst 9315 9317 4095 9323 9662
subst 9314 9307 4095 9663 9658
* 4586 1
= 9665 9187
= 1 9310
= 9310 1
* 627 249
* 9669 4095
* 634 676
* 9671 4586
* 1 4586
= 9672 9673
* 634 1
= 9675 9244
spec 66 627 1068
spec 9676 249 9677
refl 9670
law 9679
subst 9674 9669 4095 9678 9680
= 1 9672
* 9671 1
* 634 686
= 9683 9684
* 805 5
* 9686 1
* 805 59
= 9687 9688
all 9689
spec 86 627 1068
spec 9690 249 9691
spec 9685 4095 9692
subst 9682 9670 9308 9693 9680
subst 9668 9670 9127 9681 9694
refl 9308
law 9696
subst 9667 9308 9127 9695 9697
refl 9128
law 9699
subst 9666 9127 9308 9698 9700
subst 9312 4095 9307 9664 9701
* 9160 1
* 2461 9703
* 9313 9675
= 9704 9705
* 2480 59
* 805 1
* 683 9708
= 9707 9709
all 9710
* 1498 59
* 921 70
= 9712 9713
all 9714
all 9715
spec 485 168 1068
spec 9716 627 9717
spec 9711 9169 9718
spec 9706 9170 9719
subst 9306 9309 9128 9702 9720
refl 9191
law 9722
subst 9305 9191 9128 9721 9723
refl 9185
law 9725
subst 9304 9128 9191 9724 9726
subst 9190 9193 9176 9302 9727
+ 9182 1
= 9183 9729
refl 9181
law 9731
subst 9730 9126 9129 1068 9732
subst 9184 9185 9176 9728 9733
+ 9162 1
* 4587 9735
+ 9182 9280
= 9736 9737
* 9150 8
+ 9151 9286
= 9739 9740
all 9741
spec 74 4096 1068
spec 9742 9171 9743
spec 9738 1 9744
subst 9179 9181 9176 9734 9745
mp 9177 9178 9746
intro 9747
mp 9168 9173 9748
intro 9749
mp 9159 1068 9750
intro 9751
gen 9752
mp 9132 9148 9753
intro 9754
dne 9755
mp 9125 1068 9756
intro 9757
gen 9758
mp 9017 9116 9759
intro 9760
dne 9761
mp 9014 1068 9762
intro 9763
gen 9764
mp 508 1068 9765
intro 9766
dne 9767
intro 9768
intro 9769
intro 9770
intro 9771
gen 9772
gen 9773
gen 9774
gen 9775
mp 531 9004 9776
intro 9777
* 7071 69
= 9779 1
* 112 83
* 112 69
* 127 9782
= 9783 1
* 112 7406
* 146 148
= 1 9786
spec 9385 70 9386
refl 481
law 9789
subst 9787 481 9785 9788 9790
= 9783 6947
= 9782 1
* 17 148
= 1 9794
= 9794 1
= 9794 70
refl 7406
law 9798
subst 9797 70 8442 8566 9799
subst 9796 8947 8810 8968 9800
subst 9795 7406 8810 9801 9799
* 17 64
= 9355 1
* 1 69
= 9364 59
refl 9805
law 9807
subst 9806 69 7100 8715 9808
* 8442 5
spec 8558 5 8559
* 70 5
= 9376 8442
refl 9812
law 9814
subst 9813 70 8442 8566 9815
= 1 9376
spec 8541 5 8571
subst 9817 9812 9803 9818 9815
subst 9804 9812 9810 9816 9819
subst 9804 9810 9805 9811 9820
subst 9804 9805 8810 9809 9821
= 9782 423
refl 83
law 9824
subst 9823 59 64 8534 9825
subst 9793 9803 8810 9822 9826
subst 9793 8810 7406 9802 9827
refl 9781
law 9829
subst 9792 83 7406 9828 9830
subst 9784 9785 481 9791 9831
spec 7809 59 7812
subst 9780 9781 481 9832 9833
gen 9834
gen 9835
gen 9836
gen 9837
mp 486 9778 9838
intro 9839
spec 468 1 1068
mp 414 9841 1068
* 168 1
* 17 8439
s 9844
= 9843 9845
imp 9846 89
all 9847
imp 9848 89
s 59
* 6 9850
= 9851 472
spec 9847 9850 1068
s 64
* 193 9854
* 1 1
* 1 9856
s 9857
= 9855 9858
subst 4735 5 193 1068 4737
* 6 5
s 9861
* 2967 9862
= 9863 1
+ 9856 9857
+ 9856 9865
+ 9856 9866
+ 1 9867
+ 1 9868
+ 1 9869
+ 51 9870
+ 51 9871
* 193 193
* 193 9873
s 9874
* 6 6
* 6 9876
s 9877
= 1 9878
= 9878 1
+ 9871 51
+ 470 471
+ 470 9882
+ 470 9883
+ 5 9884
+ 5 9885
+ 5 9886
+ 51 9887
+ 9888 51
= 9889 1
+ 9870 51
+ 51 9891
+ 9887 51
+ 51 9893
= 9894 216
= 9893 1
+ 51 9869
+ 1 9897
spec 7938 9869 7940
+ 9869 51
+ 1 9900
+ 9886 51
+ 5 9902
= 9903 8
= 9902 1
+ 51 9868
+ 1 9906
spec 7938 9868 7940
+ 9868 51
+ 1 9909
+ 9885 51
+ 5 9911
= 9912 8
= 9911 1
+ 51 9867
+ 1 9915
spec 7938 9867 7940
+ 9867 51
+ 1 9918
+ 9884 51
+ 5 9920
= 9921 8
= 9920 1
+ 51 9866
+ 9856 9924
+ 470 216
+ 470 1
+ 51 9927
= 9926 9928
+ 8439 8
+ 8439 1
+ 5 9931
= 9930 9932
all 9933
spec 34 9856 1068
spec 9934 51 9935
spec 9929 9866 9936
+ 9866 51
+ 9856 9938
+ 9883 51
+ 470 9940
= 9941 9927
= 9940 1
+ 51 9865
+ 9856 9944
spec 9929 9865 9936
+ 9865 51
+ 9856 9947
+ 9882 51
+ 470 9949
= 9950 9927
= 9949 1
+ 51 9857
+ 9856 9953
spec 9929 9857 9936
+ 9857 51
+ 9856 9956
+ 471 51
+ 470 9958
= 9959 9927
+ 471 1
+ 1 471
= 9961 9962
spec 15 9857 1068
spec 9963 51 9964
refl 9957
law 9966
subst 9960 9956 9953 9965 9967
+ 9882 1
+ 470 9961
= 9969 9970
+ 8439 5
+ 9972 1
= 9973 9930
all 9974
spec 23 9856 1068
spec 9975 9857 9976
spec 9971 51 9977
subst 9952 9957 9954 9968 9978
subst 9952 9954 9944 9955 9979
refl 9948
law 9981
subst 9951 9947 9944 9980 9982
+ 9883 1
+ 470 9969
= 9984 9985
spec 9975 9865 9976
spec 9986 51 9987
subst 9943 9948 9945 9983 9988
subst 9943 9945 9924 9946 9989
refl 9939
law 9991
subst 9942 9938 9924 9990 9992
+ 9884 1
+ 470 9984
= 9994 9995
spec 9975 9866 9976
spec 9996 51 9997
subst 9923 9939 9925 9993 9998
subst 9923 9925 9915 9937 9999
refl 9919
law 10001
subst 9922 9918 9915 10000 10002
+ 9885 1
+ 5 9994
= 10004 10005
spec 22 9867 6384
spec 10006 51 10007
subst 9914 9919 9916 10003 10008
subst 9914 9916 9906 9917 10009
refl 9910
law 10011
subst 9913 9909 9906 10010 10012
+ 9886 1
+ 5 10004
= 10014 10015
spec 22 9868 6384
spec 10016 51 10017
subst 9905 9910 9907 10013 10018
subst 9905 9907 9897 9908 10019
refl 9901
law 10021
subst 9904 9900 9897 10020 10022
+ 9887 1
+ 5 10014
= 10024 10025
spec 22 9869 6384
spec 10026 51 10027
subst 9896 9901 9898 10023 10028
subst 9896 9898 9871 9899 10029
refl 9892
law 10031
subst 9895 9891 9871 10030 10032
+ 9888 1
+ 51 10024
= 10034 10035
spec 8489 9870 8490
spec 10036 51 10037
subst 9890 9892 9872 10033 10038
s 9871
= 1 9889
+ 9871 0
s 10042
+ 9888 0
s 10044
= 10045 193
add0 9871
law 10047
refl 10043
law 10049
subst 10046 10042 9871 10048 10050
addS 9871 0
law 10052
subst 9890 10043 10040 10051 10053
refl 9881
law 10055
subst 10041 9881 10040 10054 10056
= 9878 193
= 9877 1
+ 1 9856
+ 1 10060
+ 51 10061
* 216 10062
+ 5 470
+ 5 10064
+ 51 10065
* 6602 10066
= 10067 1
+ 1 9866
+ 10062 10069
+ 5 9883
+ 10066 10071
= 10072 1
+ 10061 10069
+ 51 10074
+ 10065 10071
+ 51 10076
= 10077 216
= 10076 1
+ 10060 10069
+ 1 10080
+ 10064 10071
+ 5 10082
= 10083 8
= 10082 1
+ 9856 10069
+ 1 10086
+ 470 10071
+ 5 10088
= 10089 8
+ 470 8
+ 5 9927
= 10091 10092
spec 9934 1 9935
spec 10093 9866 10094
refl 10087
law 10096
subst 10090 10086 9868 10095 10097
+ 10064 1
= 10099 10092
spec 22 9856 6384
spec 10100 10069 10101
subst 10085 10087 9869 10098 10102
refl 10081
law 10104
subst 10084 10080 9869 10103 10105
+ 10065 1
+ 5 10099
= 10107 10108
spec 22 10060 6384
spec 10109 10069 10110
subst 10079 10081 9870 10106 10111
refl 10075
law 10113
subst 10078 10074 9870 10112 10114
+ 10066 1
+ 51 10107
= 10116 10117
spec 8489 10061 8490
spec 10118 10069 10119
subst 10073 10075 9871 10115 10120
* 51 10062
* 1 10062
+ 10122 10123
* 51 10066
* 5 10066
+ 10125 10126
= 10127 1
+ 10062 10123
+ 10066 10126
= 10130 10116
= 10126 1
* 1 10061
+ 52 10133
* 5 10065
+ 6434 10135
= 10136 1
+ 1 10133
+ 5 10135
= 10139 8
= 10135 1
* 1 10060
+ 9856 10142
* 5 10064
+ 470 10144
= 10145 9927
* 5 8
+ 470 59
= 10147 10148
spec 73 1 6488
spec 10149 9856 10150
refl 10143
law 10152
subst 10146 10142 9865 10151 10153
spec 10149 10060 10150
subst 10141 10143 9866 10154 10155
refl 10138
law 10157
subst 10140 10133 9866 10156 10158
+ 1 10135
= 10136 10160
refl 10134
law 10162
subst 10161 52 1 6496 10163
subst 10137 10138 10069 10159 10164
spec 6503 10061 6504
subst 10132 10134 10069 10165 10166
refl 10129
law 10168
subst 10131 10123 10069 10167 10169
+ 1 10126
= 10127 10171
= 10125 1
* 51 10061
+ 8614 10174
* 51 10065
+ 8614 10176
= 10177 1
+ 51 10174
+ 51 10176
= 10180 216
= 10176 1
* 51 10060
+ 55 10183
* 51 10064
+ 217 10185
= 10186 1
+ 1 10183
+ 5 10185
= 10189 8
= 10185 1
* 51 9856
+ 55 10192
* 51 470
+ 217 10194
= 10195 1
+ 1 10192
+ 5 10194
= 10198 8
spec 56 9856 1068
refl 10197
law 10201
subst 10199 10192 9856 10200 10202
+ 1 10194
= 10195 10204
refl 10193
law 10206
subst 10205 55 1 7006 10207
subst 10196 10197 10060 10203 10208
spec 7906 1 7907
spec 7905 9856 10210
subst 10191 10193 10060 10209 10211
refl 10188
law 10213
subst 10190 10183 10060 10212 10214
+ 1 10185
= 10186 10216
refl 10184
law 10218
subst 10217 55 1 7006 10219
subst 10187 10188 10061 10215 10220
spec 7905 10060 10210
subst 10182 10184 10061 10221 10222
refl 10179
law 10224
subst 10181 10174 10061 10223 10225
+ 1 10176
= 10177 10227
refl 10175
law 10229
subst 10228 8614 51 8629 10230
subst 10178 10179 10062 10226 10231
spec 8636 10061 8637
subst 10173 10175 10062 10232 10233
refl 10124
law 10235
subst 10172 10122 10062 10234 10236
subst 10128 10129 10070 10170 10237
spec 6606 1 6607
spec 6605 10062 10239
subst 10068 10124 10070 10238 10240
subst 10068 10070 9871 10121 10241
* 216 9873
* 6602 9876
= 10244 6603
= 9876 1
* 216 216
* 6602 6602
= 10248 1
+ 216 10060
spec 8488 10060 9082
* 1 216
+ 8634 10252
* 51 6602
* 5 6602
+ 10254 10255
= 10256 1
+ 216 10252
+ 6602 10255
= 10259 8487
= 10255 1
+ 52 9856
+ 6434 470
+ 1 470
= 10263 10264
refl 10262
law 10266
subst 10265 52 1 6496 10267
spec 6503 1 6504
subst 10261 10262 10060 10268 10269
refl 10258
law 10271
subst 10260 10252 10060 10270 10272
+ 1 10255
= 10256 10274
= 10254 1
+ 8614 217
= 10277 1
+ 51 55
+ 51 217
= 10280 216
refl 10279
law 10282
subst 10281 55 1 7006 10283
+ 1 217
= 10277 10285
refl 8635
law 10287
subst 10286 8614 51 8629 10288
subst 10278 10279 216 10284 10289
spec 8636 1 8637
subst 10276 8635 216 10290 10291
refl 10253
law 10293
subst 10275 8634 216 10292 10294
subst 10257 10258 10250 10273 10295
spec 6605 216 10239
subst 10249 10253 10250 10296 10297
subst 10249 10250 10062 10251 10298
* 216 193
* 6602 6
= 10301 6603
refl 10300
law 10303
subst 10302 193 216 9105 10304
* 1 6
= 9876 10306
refl 9873
law 10308
subst 10307 193 216 9105 10309
subst 10246 10300 10247 10305 10310
subst 10246 10247 10062 10299 10311
refl 10243
law 10313
subst 10245 9873 10062 10312 10314
* 1 9876
= 9877 10316
refl 9874
law 10318
subst 10317 193 216 9105 10319
subst 10059 10243 10063 10315 10320
subst 10059 10063 9871 10242 10321
refl 9875
law 10323
subst 10058 9874 9871 10322 10324
subst 9880 10040 9881 10057 10325
subst 9880 9881 9872 10039 10326
subst 9879 9875 9872 10327 10324
+ 51 216
+ 51 10060
* 10329 10330
+ 51 6602
+ 51 10064
* 10332 10333
= 10334 1
+ 1 10069
+ 51 10336
+ 10330 10337
+ 5 10071
+ 51 10339
+ 10333 10340
= 10341 1
+ 10060 10337
+ 51 10343
+ 10064 10340
+ 51 10345
= 10346 216
= 10345 1
+ 9856 10337
+ 1 10349
+ 470 10340
+ 5 10351
= 10352 8
= 10351 1
+ 9856 10336
+ 51 10355
+ 470 10339
+ 51 10357
= 10358 216
= 10357 1
spec 10093 10069 10094
subst 10360 10087 9869 10098 10361
refl 10356
law 10363
subst 10359 10355 9869 10362 10364
spec 9929 10336 9936
subst 10354 10356 9897 10365 10366
refl 10350
law 10368
subst 10353 10349 9897 10367 10369
spec 10100 10337 10101
subst 10348 10350 9898 10370 10371
subst 10348 9898 9871 9899 10372
refl 10344
law 10374
subst 10347 10343 9871 10373 10375
+ 10333 1
+ 51 10099
= 10377 10378
spec 8489 10060 8490
spec 10379 10337 10380
subst 10342 10344 9872 10376 10381
* 51 10330
* 216 10330
+ 10383 10384
* 51 10333
* 6602 10333
+ 10386 10387
= 10388 1
+ 10330 10384
+ 10333 10387
= 10391 10377
= 10387 1
+ 1 9865
+ 10330 10394
+ 5 9882
+ 10333 10396
= 10397 1
+ 10060 10394
+ 51 10399
+ 10064 10396
+ 51 10401
= 10402 216
= 10401 1
+ 9856 10394
+ 1 10405
+ 470 10396
+ 5 10407
= 10408 8
spec 10093 9865 10094
refl 10406
law 10411
subst 10409 10405 10069 10410 10412
spec 10100 10394 10101
subst 10404 10406 10336 10413 10414
refl 10400
law 10416
subst 10403 10399 10336 10415 10417
spec 10379 10394 10380
subst 10398 10400 10337 10418 10419
* 1 10330
+ 10383 10421
* 5 10333
+ 10386 10423
= 10424 1
+ 10330 10421
+ 10333 10423
= 10427 10377
= 10423 1
+ 52 10142
+ 6434 10144
= 10431 1
+ 1 10142
+ 5 10144
= 10434 8
refl 10433
law 10436
subst 10435 10142 9865 10151 10437
+ 1 10144
= 10431 10439
refl 10430
law 10441
subst 10440 52 1 6496 10442
subst 10432 10433 10394 10438 10443
spec 6503 10060 6504
subst 10429 10430 10394 10444 10445
refl 10426
law 10447
subst 10428 10421 10394 10446 10448
+ 1 10423
= 10424 10450
= 10386 1
+ 8614 10183
+ 8614 10185
= 10454 1
+ 51 10183
+ 51 10185
= 10457 216
refl 10456
law 10459
subst 10458 10183 10060 10212 10460
= 10454 10216
refl 10453
law 10463
subst 10462 8614 51 8629 10464
subst 10455 10456 10330 10461 10465
spec 8636 10060 8637
subst 10452 10453 10330 10466 10467
refl 10422
law 10469
subst 10451 10383 10330 10468 10470
subst 10425 10426 10395 10449 10471
spec 6605 10330 10239
subst 10393 10422 10395 10472 10473
subst 10393 10395 10337 10420 10474
refl 10390
law 10476
subst 10392 10384 10337 10475 10477
+ 1 10387
= 10388 10479
refl 10385
law 10481
subst 10480 10383 10330 10468 10482
subst 10389 10390 10338 10478 10483
* 10332 1
+ 55 6603
= 10485 10486
spec 6606 216 6607
spec 10487 10330 10488
subst 10335 10385 10338 10484 10489
subst 10335 10338 9872 10382 10490
* 193 1
s 10492
* 10329 10493
* 10332 9862
= 10495 10485
= 9862 1
+ 10060 51
+ 10064 51
= 10499 1
+ 51 9856
+ 1 10501
spec 7938 9856 7940
+ 9856 51
+ 1 10504
+ 470 51
+ 5 10506
= 10507 8
= 9927 10264
spec 15 9856 1068
spec 10509 51 10510
refl 10505
law 10512
subst 10508 10504 10501 10511 10513
spec 10100 51 10101
subst 10500 10505 10502 10514 10515
subst 10500 10502 10330 10503 10516
s 10060
= 1 10499
+ 10060 0
s 10520
+ 10064 0
s 10522
= 10523 193
add0 10060
law 10525
refl 10521
law 10527
subst 10524 10520 10060 10526 10528
addS 10060 0
law 10530
subst 10500 10521 10518 10529 10531
refl 10498
law 10533
subst 10519 10498 10518 10532 10534
= 9862 193
= 9861 1
* 216 1
* 6602 5
= 10539 1
+ 55 9856
+ 217 470
= 10542 10264
refl 10541
law 10544
subst 10543 55 1 7006 10545
spec 6605 1 10239
subst 10540 10541 10060 10546 10547
= 9861 64
refl 10492
law 10550
subst 10549 193 216 9105 10551
subst 10537 10538 10060 10548 10552
refl 10493
law 10554
subst 10536 10492 10060 10553 10555
subst 10497 10518 10498 10535 10556
subst 10497 10498 10330 10517 10557
refl 10494
law 10559
subst 10496 10493 10330 10558 10560
* 1 9862
= 9863 10562
s 193
= 2967 1
+ 216 51
+ 6602 51
= 10567 1
+ 51 9086
+ 51 9054
= 10570 216
refl 10569
law 10572
subst 10571 9086 216 9088 10573
spec 8488 51 9082
subst 10568 10569 10329 10574 10575
s 216
= 1 10567
+ 216 0
s 10579
+ 6602 0
s 10581
= 10582 193
add0 216
law 10584
refl 10580
law 10586
subst 10583 10579 216 10585 10587
addS 216 0
law 10589
subst 10568 10580 10577 10588 10590
refl 10566
law 10592
subst 10578 10566 10577 10591 10593
= 2967 193
refl 10564
law 10596
subst 10595 193 216 9105 10597
subst 10565 10577 10566 10594 10598
subst 10565 10566 10329 10576 10599
* 10564 10493
refl 10601
law 10602
subst 10563 10564 10329 10600 10603
subst 9864 10494 10331 10561 10604
subst 9864 10331 9872 10491 10605
subst 9864 9872 9875 10328 10606
subst 9859 193 5 9860 10607
mp 9852 9853 10608
intro 10609
mp 9849 1068 10610
intro 10611
gen 10612
mp 196 9842 10613
intro 10614
dne 10615
intro 10616
gen 10617
mp 478 9840 10618
intro 10619
spec 198 1 1068
= 0 1
imp 10622 89
imp 414 10623
spec 189 0 1068
spec 10624 1 10625
mp 414 10626 1068
subst 5197 1 0 1068 5319
mp 10622 10627 10628
intro 10629
mp 192 10621 10630
intro 10631
gen 10632
mp 469 10620 10633
intro 10634
= 8 249
imp 10636 89
all 10637
imp 10638 89
imp 10639 453
imp 414 10640
all 10641
imp 10642 457
imp 10643 89
imp 10644 89
imp 414 10645
imp 10646 89
imp 10647 89
all 10648
imp 10649 89
imp 465 10650
all 10651
= 8 0
imp 10653 89
all 10654
imp 10655 89
imp 10656 453
imp 414 10657
all 10658
imp 10659 200
imp 10660 89
imp 10661 89
imp 414 10662
imp 10663 89
imp 10664 89
all 10665
imp 10666 89
ind 465
= 59 168
imp 10669 89
all 10670
imp 10671 89
imp 10656 10672
imp 414 10673
all 10674
imp 102 89
imp 10675 10676
imp 10677 89
imp 10678 89
imp 329 10679
imp 10680 89
spec 10665 193 1068
mp 329 1068 9019
= 216 0
imp 10684 89
all 10685
imp 10686 89
spec 181 0 1068
imp 108 414
imp 410 10689
all 10690
spec 125 51 1068
spec 10691 1 10692
spec 10690 0 10693
mp 414 10694 1068
mp 10656 10695 1068
mp 10687 10688 10696
intro 10697
dne 10698
intro 10699
intro 10700
gen 10701
mp 10675 1068 10702
mp 102 10703 4978
intro 10704
mp 10678 10683 10705
intro 10706
mp 10681 10682 10707
intro 10708
mp 10667 10668 10709
= 8 676
imp 10711 89
all 10712
imp 10713 89
imp 10714 453
imp 414 10715
all 10716
imp 750 89
imp 10717 10718
imp 10719 89
imp 10720 89
imp 414 10721
imp 10722 89
imp 10723 89
all 10724
imp 10725 89
* 5 168
= 216 10727
imp 10728 89
all 10729
imp 10730 89
* 17 249
= 59 10732
imp 10733 89
all 10734
imp 10735 89
imp 10639 10736
imp 414 10737
all 10738
= 113 10727
imp 10740 89
all 10741
imp 10742 89
imp 10743 89
imp 10739 10744
imp 10745 89
imp 10746 89
imp 10731 10747
imp 10748 89
spec 10724 10306 1068
= 216 168
imp 10751 89
all 10752
imp 10753 89
spec 421 1 1068
spec 420 6 10755
mp 414 10756 1068
spec 329 5 1068
mp 10754 10757 10758
mp 10731 1068 10759
= 1 168
imp 10761 89
= 70 112
imp 10763 89
all 10764
imp 10765 89
= 70 148
imp 10767 89
all 10768
imp 10769 89
imp 10766 10770
spec 434 1 1068
spec 433 5 10772
spec 10771 168 10773
imp 494 546
imp 414 10775
spec 10776 1 1068
mp 414 10777 1068
spec 436 17 8321
spec 209 168 5728
mp 10639 10780 1068
mp 10762 10781 1068
mp 357 10779 10782
mp 449 10778 10783
mp 453 10774 10784
mp 10736 1068 10785
intro 10786
= 64 10727
spec 10734 5 1068
= 8442 10732
subst 5197 1 168 1068 5319
* 1 249
= 358 10792
spec 66 168 1068
spec 10793 5 10794
subst 10790 168 1 10791 10795
mp 10788 10789 10796
intro 10797
mp 10736 1068 10798
intro 10799
mp 10762 10787 10800
intro 10801
dne 10802
intro 10803
intro 10804
gen 10805
mp 10739 1068 10806
= 8 10727
imp 10808 89
all 10809
imp 10810 89
spec 4037 1 4038
spec 5893 10306 10812
mp 121 10813 1068
spec 444 1 1068
spec 443 6 10815
mp 10754 10816 10758
mp 10811 10814 10817
mp 10743 10807 10818
intro 10819
mp 10746 10760 10820
intro 10821
mp 10749 10750 10822
intro 10823
intro 10824
mp 121 1068 1068
intro 10826
intro 10827
mp 458 1068 10828
intro 10829
dne 10830
mp 121 10825 10831
intro 10832
mp 456 1068 1068
intro 10834
intro 10835
mp 458 1068 10836
intro 10837
dne 10838
mp 456 10833 10839
intro 10840
mp 459 1068 1068
intro 10842
intro 10843
mp 461 1068 10844
intro 10845
dne 10846
mp 459 10841 10847
intro 10848
mp 461 1068 4223
intro 10850
dne 10851
mp 414 10849 10852
intro 10853
mp 462 10854 1068
mp 10726 1068 10855
intro 10856
gen 10857
mp 464 1068 10858
intro 10859
dne 10860
intro 10861
gen 10862
mp 10652 10710 10863
gen 10864
mp 467 10635 10865
intro 10866
+ 6437 1
= 10868 69
imp 10869 89
all 10870
imp 10871 89
= 25 6437
imp 10873 89
all 10874
imp 10875 89
= 113 7290
imp 10877 89
all 10878
imp 10879 89
+ 7290 1
= 10881 5
imp 10882 89
all 10883
imp 10884 89
imp 10885 121
imp 10880 10886
spec 5894 6434 5895
spec 10887 59 10888
= 5 6434
spec 5735 6434 5736
= 1 6437
refl 6434
law 10893
subst 10892 6434 5 6460 10894
mp 10890 10891 10895
mp 10876 10889 10896
= 10881 148
imp 10898 89
all 10899
imp 10900 89
imp 414 10901
imp 8129 10902
= 147 7301
imp 10904 89
all 10905
imp 10906 89
imp 108 10907
imp 5944 10908
all 10909
= 3754 112
imp 10911 89
all 10912
imp 10913 89
* 262 17
+ 10915 1
= 10916 148
imp 10917 89
all 10918
imp 10919 89
imp 108 10920
imp 10914 10921
all 10922
all 10923
spec 157 5 1068
spec 10924 5 10925
spec 10910 51 10926
spec 10903 1 10927
mp 4258 10928 4260
mp 414 10929 1068
mp 10872 10897 10930
intro 10931
gen 10932
gen 10933
mp 445 10867 10934
intro 10935
+ 9056 1
= 10937 9054
imp 10938 89
all 10939
imp 10940 89
= 7168 18
imp 10942 89
all 10943
imp 10944 89
imp 10945 5891
all 10946
spec 166 5 1068
spec 10947 1 10948
spec 164 51 10949
= 169 9054
imp 10951 89
all 10952
imp 10953 89
= 10937 168
imp 10955 89
all 10956
imp 10957 89
+ 7453 1
= 10959 249
imp 10960 89
all 10961
imp 10962 89
= 10959 5
imp 10964 89
all 10965
imp 10966 89
imp 4323 10967
imp 10963 10968
+ 6615 1
= 10970 17
imp 10971 89
all 10972
imp 10973 89
= 10970 5
imp 10975 89
all 10976
imp 10977 89
imp 108 10978
imp 10974 10979
all 10980
spec 125 9054 1068
spec 10981 6 10982
spec 10969 9086 10983
= 9054 6
imp 9058 10967
spec 110 9054 1068
spec 10986 6 10987
refl 6
law 10989
subst 10761 6 6602 9075 10990
subst 9058 6602 6 10991 9055
mp 10985 10988 10992
mp 10958 10984 10993
= 7 9054
imp 10995 89
all 10996
imp 10997 89
= 780 168
imp 10999 89
all 11000
imp 11001 89
imp 186 4323
imp 11002 11003
spec 4332 193 4333
spec 11004 9086 11005
mp 173 11006 1068
= 193 9086
imp 9085 186
spec 110 193 1068
spec 11009 9086 11010
subst 9089 9086 216 9088 9103
subst 9085 216 9086 11012 9105
mp 11008 11011 11013
mp 10998 11007 11014
mp 10954 10994 11015
mp 10941 10950 11016
intro 11017
gen 11018
gen 11019
mp 438 10936 11020
intro 11021
= 6947 479
imp 11023 89
all 11024
imp 11025 89
* 112 64
= 11027 69
spec 11024 64 1068
* 127 7100
= 11030 1
* 423 5
* 7301 17
= 11033 8442
refl 11032
law 11035
subst 11034 423 17 1068 11036
= 1 11033
spec 7810 1 7811
spec 7336 5 11039
subst 11038 11032 11027 11040 11036
subst 11031 11032 69 11037 11041
mp 11028 11029 11042
intro 11043
mp 11026 1068 11044
intro 11045
gen 11046
mp 426 1068 11047
intro 11048
dne 11049
intro 11050
gen 11051
gen 11052
gen 11053
mp 435 11022 11054
intro 11055
+ 8614 1
= 11057 69
imp 11058 89
all 11059
imp 11060 89
= 216 8614
imp 11062 89
all 11063
imp 11064 89
= 11057 5
imp 11066 89
all 11067
imp 11068 89
imp 11069 414
imp 11065 11070
spec 10691 8614 10692
spec 11071 59 11072
= 51 8614
= 51 1
imp 11075 414
spec 110 51 1068
spec 11076 8614 11077
= 1 8614
refl 8614
law 11080
subst 11079 8614 51 8629 11081
mp 11074 11078 11082
mp 11065 11073 11083
= 11057 148
imp 11085 89
all 11086
imp 11087 89
imp 414 11088
imp 608 11089
= 5963 7301
imp 11091 89
all 11092
imp 11093 89
imp 108 11094
imp 490 11095
all 11096
spec 5978 5 5979
spec 11097 51 11098
spec 11090 1 11099
mp 410 11100 1068
mp 414 11101 1068
mp 11061 11084 11102
intro 11103
intro 11104
gen 11105
gen 11106
mp 422 11056 11107
intro 11108
imp 386 89
all 11110
= 4996 17
imp 11112 89
all 11113
imp 11114 89
imp 11115 89
imp 731 11116
imp 11117 89
imp 11118 89
all 11119
imp 11120 89
* 193 5
spec 370 11122 1068
spec 11121 17 11123
imp 739 89
all 11125
imp 11126 89
spec 11125 1 1068
imp 5003 739
* 511 1
+ 11130 5
= 11131 627
imp 11132 89
all 11133
imp 11134 89
imp 11135 89
imp 3896 11136
imp 11137 89
imp 11138 4298
all 11139
= 379 634
imp 11141 89
all 11142
imp 11143 89
imp 11144 89
imp 377 11145
imp 11146 89
= 634 388
imp 11148 89
all 11149
imp 11150 89
imp 11151 89
imp 377 11152
imp 11153 89
imp 11147 11154
all 11155
all 11156
spec 399 112 1068
spec 11157 17 11158
spec 11140 5 11159
spec 11129 1 11160
mp 386 11161 1068
mp 395 11128 11162
intro 11163
mp 11127 1068 11164
intro 11165
gen 11166
mp 11111 11124 11167
intro 11168
dne 11169
gen 11170
gen 11171
gen 11172
mp 406 11109 11173
intro 11174
mp 385 1068 5130
intro 11176
dne 11177
mp 377 1068 11178
mp 383 1068 1068
intro 11180
intro 11181
mp 385 1068 11182
intro 11183
dne 11184
spec 266 1 1068
= 262 1
= 1 5143
subst 11188 379 127 1068 5154
subst 11187 379 388 5155 11189
mp 389 11186 11190
intro 11191
mp 268 1068 11192
intro 11193
gen 11194
mp 382 11185 11195
intro 11196
dne 11197
mp 392 11179 11198
intro 11199
intro 11200
gen 11201
gen 11202
gen 11203
gen 11204
mp 400 11175 11205
intro 11206
= 359 168
imp 11208 89
all 11209
imp 11210 89
imp 11211 89
imp 357 11212
imp 11213 89
imp 11214 89
all 11215
imp 11216 89
imp 369 11217
all 11218
= 7 168
imp 11220 89
all 11221
imp 11222 89
+ 9843 5
= 11224 0
imp 11225 89
all 11226
imp 11227 89
imp 11228 89
imp 11223 11229
imp 11230 89
imp 11231 89
all 11232
imp 11233 89
ind 369
+ 58 0
= 11236 0
imp 11237 89
all 11238
imp 11239 89
imp 11240 89
imp 329 11241
imp 11242 89
spec 11232 0 1068
* 193 0
+ 11245 0
= 11246 0
spec 11238 0 1068
* 6 0
+ 11249 0
= 11250 1
mul0 193
law 11252
add0 11245
law 11254
subst 11251 11245 0 11253 11255
mp 11247 11248 11256
intro 11257
mp 11240 10683 11258
intro 11259
mp 11243 11244 11260
intro 11261
mp 11234 11235 11262
+ 686 5
= 11264 249
imp 11265 89
all 11266
imp 11267 89
imp 11268 89
imp 8107 11269
imp 11270 89
imp 11271 89
all 11272
imp 11273 89
mp 363 1068 1068
intro 11275
intro 11276
mp 365 1068 11277
intro 11278
dne 11279
+ 5193 5
= 11281 676
imp 11282 89
all 11283
imp 11284 89
imp 11285 89
imp 8198 11286
imp 11287 89
imp 11288 89
all 11289
imp 11290 89
= 6 249
imp 11292 89
+ 1972 1
= 11294 676
imp 11295 89
all 11296
imp 11297 89
+ 686 168
= 11299 249
imp 11300 89
all 11301
imp 11302 89
imp 11303 89
imp 11298 11304
imp 11305 89
spec 11289 6 1068
imp 9053 89
= 251 5
imp 11309 89
all 11310
imp 11311 89
imp 11308 11312
imp 4323 11313
spec 210 6 1068
spec 11314 249 11315
mp 4266 11316 1068
mp 11293 11317 1068
mp 11298 1068 11318
+ 358 6
= 11320 168
spec 11301 1 1068
+ 683 168
= 11323 1
s 359
s 5177
= 11326 193
refl 11325
law 11328
subst 11327 359 17 1068 11329
addS 358 5
law 11331
subst 11324 11325 168 11330 11332
mp 11321 11322 11333
intro 11334
mp 11303 11319 11335
intro 11336
mp 11306 11307 11337
intro 11338
mp 11291 1068 11339
intro 11340
+ 686 0
= 11342 249
imp 11343 89
all 11344
imp 11345 89
imp 11346 89
imp 5952 11347
imp 11348 89
spec 11289 0 1068
spec 329 112 1068
mp 5952 1068 11351
* 249 193
+ 11353 0
= 11354 168
spec 11344 193 1068
+ 5621 0
= 11357 1
+ 358 249
= 5465 1
+ 64 1
+ 64 168
= 11361 11362
= 1 676
subst 10761 6 249 1068 10990
refl 249
law 11366
subst 11364 249 6 11365 11367
+ 58 6
refl 11369
law 11370
subst 11363 6 249 11368 11371
subst 11360 11320 168 11333 11372
mulS 249 1
law 11374
add0 11353
law 11376
subst 11358 11353 11359 11375 11377
subst 11358 11359 168 11373 11378
mp 11355 11356 11379
intro 11380
mp 11346 11352 11381
intro 11382
mp 11349 11350 11383
intro 11384
mp 11291 1068 11385
intro 11386
mp 11293 11341 11387
intro 11388
dne 11389
mp 11291 1068 11390
intro 11391
gen 11392
mp 362 11280 11393
intro 11394
dne 11395
intro 11396
mp 365 1068 5354
intro 11398
dne 11399
mp 357 11397 11400
mp 11274 1068 11401
intro 11402
gen 11403
mp 368 1068 11404
intro 11405
dne 11406
intro 11407
gen 11408
mp 11219 11263 11409
gen 11410
mp 371 11207 11411
intro 11412
s 232
s 11414
= 11415 224
imp 11416 89
all 11417
imp 11418 89
imp 11419 89
imp 222 11420
imp 11421 89
= 11415 241
imp 11423 89
all 11424
imp 11425 89
imp 11426 89
imp 239 11427
imp 11428 89
= 11415 264
imp 11430 89
all 11431
imp 11432 89
imp 11433 89
imp 261 11434
imp 11435 89
= 11415 279
imp 11437 89
all 11438
imp 11439 89
imp 11440 89
imp 277 11441
imp 11442 89
= 11415 297
imp 11444 89
all 11445
imp 11446 89
imp 11447 89
imp 295 11448
imp 11449 89
imp 11443 11450
imp 11436 11451
imp 334 11452
all 11453
all 11454
all 11455
imp 11429 89
imp 11456 11457
imp 11458 89
imp 11459 89
imp 11429 11460
imp 11461 89
imp 11462 89
imp 11422 11463
imp 11464 89
imp 11465 89
all 11466
imp 11467 89
spec 351 11415 1068
s 8614
= 216 11470
imp 11471 89
all 11472
imp 11473 89
* 1 11470
+ 11475 0
= 11415 11476
imp 11477 89
all 11478
imp 11479 89
imp 11480 89
imp 11474 11481
imp 11482 89
* 232 51
s 11484
= 233 11485
imp 11486 89
all 11487
imp 11488 89
* 1 11485
+ 11490 51
= 11415 11491
imp 11492 89
all 11493
imp 11494 89
imp 11495 89
imp 11489 11496
imp 11497 89
* 249 51
s 11499
= 169 11500
imp 11501 89
all 11502
imp 11503 89
* 1 11500
+ 11505 17
= 11415 11506
imp 11507 89
all 11508
imp 11509 89
imp 11510 89
imp 11504 11511
imp 11512 89
* 250 51
s 11514
= 7 11515
imp 11516 89
all 11517
imp 11518 89
* 1 11515
+ 11520 5
= 11415 11521
imp 11522 89
all 11523
imp 11524 89
imp 11525 89
imp 11519 11526
imp 11527 89
* 289 51
s 11529
= 288 11530
imp 11531 89
all 11532
imp 11533 89
* 1 11530
+ 11535 18
= 11415 11536
imp 11537 89
all 11538
imp 11539 89
imp 11540 89
imp 11534 11541
imp 11542 89
imp 11528 11543
imp 11513 11544
imp 334 11545
all 11546
all 11547
all 11548
imp 11498 89
imp 11549 11550
imp 11551 89
imp 11552 89
imp 11498 11553
imp 11554 89
imp 11555 89
imp 11483 11556
imp 11557 89
spec 11466 51 1068
+ 51 51
= 11560 11470
spec 11472 51 1068
= 1 11470
= 11470 1
= 1 11560
= 11560 1
+ 51 0
s 11567
= 11568 193
add0 51
law 11570
refl 11568
law 11572
subst 11569 11567 51 11571 11573
addS 51 0
law 11575
subst 11566 11568 232 11574 11576
refl 11560
law 11578
subst 11565 11560 232 11577 11579
= 11470 193
refl 11470
law 11582
subst 11581 8614 51 8629 11583
subst 11564 232 11560 11580 11584
subst 11563 11470 11560 11585 11583
mp 11561 11562 11586
intro 11587
mp 11474 1068 11588
* 232 11470
+ 11590 0
= 11415 11591
spec 11478 232 1068
= 11415 1
+ 51 11560
+ 51 11595
= 1 11591
= 11591 1
+ 11596 0
add0 11596
law 11600
= 11591 9091
= 11590 1
* 11560 11560
= 11604 1
+ 11560 11560
+ 11560 1
= 11607 10329
spec 8489 51 8490
spec 11608 11560 11609
* 51 11560
+ 11611 11611
= 11612 1
+ 11560 11611
= 11614 11607
= 11611 1
+ 8614 8614
= 11617 1
+ 51 8614
= 11619 216
refl 11619
law 11621
subst 11620 8614 51 8629 11622
+ 1 8614
= 11617 11624
refl 11617
law 11626
subst 11625 8614 51 8629 11627
subst 11618 11619 11560 11623 11628
spec 8636 51 8637
subst 11616 11617 11560 11629 11630
refl 11614
law 11632
subst 11615 11611 11560 11631 11633
+ 1 11611
= 11612 11635
refl 11612
law 11637
subst 11636 11611 11560 11631 11638
subst 11613 11614 11606 11634 11639
* 11560 1
+ 55 55
= 11641 11642
spec 6606 51 6607
spec 11643 11560 11644
subst 11605 11612 11606 11640 11645
subst 11605 11606 11596 11610 11646
* 11560 11470
= 11648 11641
refl 11648
law 11650
subst 11649 11470 11560 11585 11651
= 11590 11475
refl 11590
law 11654
subst 11653 232 11560 11580 11655
subst 11603 11648 11604 11652 11656
subst 11603 11604 11596 11647 11657
refl 11591
law 11659
subst 11602 11590 11596 11658 11660
subst 11598 11599 11596 11601 11661
subst 11597 11591 11596 11662 11660
+ 11595 51
= 11664 1
+ 11560 51
+ 51 11666
= 11667 216
spec 11608 51 11609
refl 11667
law 11670
subst 11668 11666 11595 11669 11671
+ 11595 1
+ 51 11607
= 11673 11674
spec 8489 11560 8490
spec 11675 51 11676
subst 11665 11667 11596 11672 11677
s 11595
= 1 11664
+ 11595 0
s 11681
= 11682 193
add0 11595
law 11684
refl 11682
law 11686
subst 11683 11681 11595 11685 11687
addS 11595 0
law 11689
subst 11665 11682 11679 11688 11690
refl 11664
law 11692
subst 11680 11664 11679 11691 11693
= 11415 193
= 11414 1
s 11560
= 1 11666
= 11666 1
+ 11560 0
s 11700
= 11701 193
add0 11560
law 11703
refl 11701
law 11705
subst 11702 11700 11560 11704 11706
addS 11560 0
law 11708
subst 11699 11701 11697 11707 11709
refl 11666
law 11711
subst 11698 11666 11697 11710 11712
= 11414 193
refl 11414
law 11715
subst 11714 232 11560 11580 11716
subst 11696 11697 11666 11713 11717
subst 11696 11666 11595 11669 11718
refl 11415
law 11720
subst 11695 11414 11595 11719 11721
subst 11594 11679 11664 11694 11722
subst 11594 11664 11596 11678 11723
subst 11594 11596 11591 11663 11724
mp 11592 11593 11725
intro 11726
mp 11480 11589 11727
intro 11728
mp 11483 1068 11729
+ 232 51
= 11731 11485
spec 11487 51 1068
= 11731 1
= 1 11485
= 11485 1
= 11485 193
= 11484 1
* 11560 51
= 11739 1
spec 11643 51 11644
subst 11740 11617 11560 11629 11741
= 11484 52
refl 11484
law 11744
subst 11743 232 11560 11580 11745
subst 11738 11739 11560 11742 11746
refl 11485
law 11748
subst 11737 11484 11560 11747 11749
subst 11736 11697 11666 11713 11750
subst 11736 11666 11595 11669 11751
subst 11735 11485 11595 11752 11749
= 11731 9086
refl 11731
law 11755
subst 11754 232 11560 11580 11756
subst 11734 11666 11595 11669 11757
subst 11734 11595 11485 11753 11758
mp 11732 11733 11759
intro 11760
mp 11489 1068 11761
* 51 11485
+ 11763 51
= 11415 11764
spec 11493 51 1068
= 1 11764
= 11764 1
= 11764 9086
= 11763 1
* 51 11595
= 11771 1
+ 8614 11611
= 11773 1
+ 51 11611
= 11775 216
refl 11775
law 11777
subst 11776 11611 11560 11631 11778
= 11773 11635
refl 11773
law 11781
subst 11780 8614 51 8629 11782
subst 11774 11775 11595 11779 11783
spec 8636 11560 8637
subst 11772 11773 11595 11784 11785
= 11763 55
refl 11763
law 11788
subst 11787 11485 11595 11752 11789
subst 11770 11771 11595 11786 11790
refl 11764
law 11792
subst 11769 11763 11595 11791 11793
subst 11768 11664 11596 11678 11794
subst 11767 11764 11596 11795 11793
subst 11594 11596 11764 11796 11724
mp 11765 11766 11797
intro 11798
mp 11495 11762 11799
intro 11800
mp 11498 1068 11801
= 251 249
imp 11803 89
all 11804
imp 11805 89
spec 181 168 1068
= 1775 51
imp 11808 89
all 11809
imp 11810 89
imp 414 1958
imp 11811 11812
spec 1971 51 1973
spec 11813 168 11814
mp 334 11815 1068
mp 5948 11816 5983
mp 11806 11807 11817
intro 11818
dne 11819
intro 11820
intro 11821
intro 11822
gen 11823
gen 11824
gen 11825
mp 11549 1068 11826
mp 11498 11827 11801
intro 11828
mp 11552 11802 11829
intro 11830
mp 11555 11730 11831
intro 11832
mp 11558 11559 11833
intro 11834
mp 11468 11469 11835
intro 11836
mp 353 11413 11837
intro 11838
imp 97 329
spec 175 0 1068
spec 11840 1 11841
mp 97 11842 8089
gen 11843
mp 330 11839 11844
intro 11845
imp 255 11452
all 11847
all 11848
all 11849
imp 11422 89
imp 11850 11851
imp 11852 89
imp 11853 89
imp 11429 11854
imp 11855 89
imp 11856 89
imp 11422 11857
imp 11858 89
imp 11859 89
all 11860
imp 11861 89
spec 323 11415 1068
imp 255 11545
all 11864
all 11865
all 11866
imp 11483 89
imp 11867 11868
imp 11869 89
imp 11870 89
imp 11498 11871
imp 11872 89
imp 11873 89
imp 11483 11874
imp 11875 89
spec 11860 51 1068
= 2 249
imp 11878 89
all 11879
imp 11880 89
= 1775 0
imp 11882 89
all 11883
imp 11884 89
imp 97 1958
imp 11885 11886
spec 1971 0 1973
spec 11887 168 11888
mp 255 11889 1068
spec 97 168 1068
mp 11881 11890 11891
mp 11806 11807 11892
intro 11893
dne 11894
intro 11895
intro 11896
intro 11897
gen 11898
gen 11899
gen 11900
mp 11867 1068 11901
mp 11483 11902 11729
intro 11903
mp 11870 11802 11904
intro 11905
mp 11873 11730 11906
intro 11907
mp 11876 11877 11908
intro 11909
mp 11862 11863 11910
intro 11911
mp 325 11846 11912
intro 11913
spec 4332 1 4333
spec 8083 5 11915
spec 4704 1 4705
mp 108 11917 1068
mp 187 11918 1068
mp 186 11916 11919
mp 204 11920 1068
mp 4314 4315 11921
intro 11922
dne 11923
intro 11924
intro 11925
gen 11926
gen 11927
mp 215 11914 11928
intro 11929
mp 192 10621 1068
= 677 112
imp 11932 89
all 11933
imp 11934 89
spec 11933 1 1068
+ 676 5
= 11937 1
= 1 133
refl 135
law 11940
subst 11939 135 17 1068 11941
subst 2984 17 135 11942 2986
= 11937 128
+ 51 2044
+ 112 193
+ 127 6
= 1 11947
= 11947 1
+ 112 216
+ 127 6602
= 11951 1
+ 51 113
+ 51 3836
= 11954 216
spec 6840 1 6841
refl 11953
law 11957
subst 11955 113 2044 11956 11958
+ 127 216
+ 51 128
= 11960 11961
spec 6852 51 6853
spec 11962 1 11963
subst 11952 11953 11945 11959 11964
= 11947 128
refl 11946
law 11967
subst 11966 193 216 9105 11968
subst 11949 11950 11945 11965 11969
subst 11948 11946 11945 11970 11968
+ 7245 1
+ 6583 5
= 11973 1
+ 6583 1
= 11975 11961
spec 8489 112 8490
spec 11976 1 11977
subst 11974 11953 11945 11959 11978
= 11937 13
refl 780
law 11981
subst 11980 249 7245 7471 11982
subst 11938 11972 11945 11979 11983
subst 11938 11945 11946 11971 11984
subst 11944 193 5 9860 11985
subst 11938 135 17 11943 11986
mp 8078 11936 11987
intro 11988
mp 11935 1068 11989
intro 11990
gen 11991
mp 196 11931 11992
intro 11993
dne 11994
mp 8081 1068 11995
intro 11996
= 112 113
= 1 7457
refl 9061
law 12000
subst 11999 9061 17 9477 12001
subst 11998 0 1 10628 12002
subst 2936 25 5 1068 12003
mp 37 1068 12004
intro 12005
dne 12006
mp 8081 1068 12007
intro 12008
mp 192 11997 12009
intro 12010
dne 12011
mp 8081 1068 12012
intro 12013
gen 12014
mp 107 1068 12015
intro 12016
dne 12017
intro 12018
intro 12019
gen 12020
gen 12021
mp 211 11930 12022
intro 12023
imp 186 89
= 8 168
imp 12026 89
all 12027
imp 12028 89
imp 12025 12029
all 12030
imp 206 12031
all 12032
imp 97 89
imp 12034 10656
all 12035
ind 206
mp 97 1068 8089
intro 12038
dne 12039
intro 12040
gen 12041
mp 12036 12037 12042
= 25 249
imp 12044 89
all 12045
imp 12046 89
spec 175 1 1068
spec 174 17 12048
imp 10718 494
spec 12050 1 1068
imp 750 2949
spec 175 17 1068
spec 12052 1 12053
mp 121 12054 1068
subst 2867 193 5 9860 12055
mp 8081 1068 12056
intro 12057
mp 457 12051 12058
mp 449 12049 12059
subst 10714 193 5 9860 12060
mp 12047 1068 12061
intro 12062
gen 12063
mp 196 11931 12064
intro 12065
dne 12066
mp 12029 1068 12067
intro 12068
spec 97 6 1068
subst 10639 0 1 10628 12070
mp 12029 1068 12071
intro 12072
mp 192 12069 12073
intro 12074
dne 12075
intro 12076
gen 12077
intro 12078
gen 12079
mp 12033 12043 12080
mp 207 12024 12081
intro 12082
= 193 0
imp 12084 89
= 6 193
imp 12086 89
all 12087
imp 12088 89
imp 12085 12089
imp 198 12090
all 12091
= 0 0
imp 12093 89
= 0 193
imp 12095 89
all 12096
imp 12097 89
imp 12094 12098
ind 198
refl 0
law 12101
mp 12093 1068 12102
intro 12103
dne 12104
intro 12105
mp 12099 12100 12106
= 193 193
spec 12087 1 1068
refl 193
law 12110
mp 12108 12109 12111
intro 12112
intro 12113
intro 12114
gen 12115
mp 12092 12107 12116
mp 199 12083 12117
intro 12118
mp 186 11916 1068
spec 110 1 1068
spec 109 5 12121
subst 4735 5 1 1068 4737
mp 5197 12122 12123
mp 204 12120 12124
mp 4314 4315 12125
intro 12126
intro 12127
gen 12128
gen 12129
mp 190 12119 12130
intro 12131
nz 1
law 12133
+ 5 193
= 12135 9059
+ 1 6
= 12137 9091
= 6 0
imp 12138 12139
+ 1 168
= 12141 13
= 168 5
imp 12142 12143
all 12144
spec 46 193 1068
spec 12145 0 12146
spec 12140 5 12147
+ 17 6
= 12149 1
= 1 9061
refl 9059
law 12152
subst 12151 9059 5 9065 12153
subst 9037 5 9059 12154 1068
+ 17 6602
= 12156 1
+ 17 216
= 12158 9047
spec 6693 51 6694
spec 12159 1 12160
subst 12157 7937 9034 9045 12161
= 12149 25
refl 12135
law 12164
subst 12163 193 216 9105 12165
subst 12150 7936 9034 12162 12166
subst 12150 9034 7 9080 12167
subst 12150 7 9059 12155 12168
mp 12136 12148 12169
mp 12084 12134 12170
mp 89 1068 12171
intro 12172
gen 12173
mp 179 1068 12174
intro 12175
dne 12176
intro 12177
gen 12178
mp 182 12132 12179
intro 12180
spec 11000 1 1068
+ 249 5
= 12183 193
= 1 135
refl 25
law 12186
subst 12185 25 5 1068 12187
subst 4735 5 25 12188 4737
= 12183 1
+ 51 42
s 25
= 1 1810
= 1810 1
+ 42 51
+ 5 112
+ 12196 51
= 12197 1
+ 1 9038
spec 7938 17 7940
+ 1 9056
+ 5 7453
= 12202 8
refl 12201
law 12204
subst 12203 9056 9038 9472 12205
+ 12196 1
= 12207 6691
spec 22 17 6384
spec 12208 51 12209
subst 12198 12201 12199 12206 12210
subst 12198 12199 12191 12200 12211
s 42
= 1 12197
+ 42 0
s 12215
+ 12196 0
s 12217
= 12218 193
add0 42
law 12220
refl 12216
law 12222
subst 12219 12215 42 12221 12223
addS 42 0
law 12225
subst 12198 12216 12213 12224 12226
refl 12195
law 12228
subst 12214 12195 12213 12227 12229
= 1810 193
spec 4044 1 4045
refl 12192
law 12233
subst 12231 25 42 12232 12234
subst 12194 12213 12195 12230 12235
subst 12194 12195 12191 12212 12236
subst 12193 12192 12191 12237 12234
+ 7245 5
= 12239 1
+ 51 135
= 12241 216
refl 9047
law 12243
subst 12242 25 42 12232 12244
= 11972 11953
spec 8489 17 8490
spec 12246 1 12247
subst 12240 9047 12191 12245 12248
= 12183 13
refl 169
law 12251
subst 12250 168 9038 9487 12252
subst 12190 9046 12191 12249 12253
subst 12190 12191 12192 12238 12254
subst 12184 25 5 12189 12255
mp 170 12182 12256
intro 12257
mp 11002 1068 12258
intro 12259
gen 12260
mp 107 1068 12261
intro 12262
dne 12263
intro 12264
gen 12265
gen 12266
mp 176 12181 12267
intro 12268
spec 130 1 1068
+ 113 5
= 12271 18
= 7168 113
= 3836 112
imp 12273 12274
= 3690 8
= 3689 5
imp 12276 12277
all 12278
spec 40 113 1068
spec 12279 17 12280
spec 12275 5 12281
+ 3836 17
= 12283 1
+ 1 12196
+ 133 5
= 1 12286
= 12286 1
+ 17 127
+ 12289 5
= 12290 1
+ 5 2044
spec 32 112 6709
+ 17 3836
= 12294 25
refl 6691
law 12296
subst 12295 113 2044 11956 12297
+ 12289 1
+ 17 128
= 12299 12300
spec 6341 112 6342
spec 12301 1 12302
subst 12291 6691 12292 12298 12303
subst 12291 12292 12285 12293 12304
= 12286 13
spec 6840 5 6841
refl 159
law 12308
subst 12306 135 12196 12307 12309
subst 12288 12207 12285 12305 12310
subst 12287 159 12285 12311 12309
+ 2044 5
+ 5 127
+ 12314 17
= 12315 1
+ 1 135
+ 5 133
= 12318 8
refl 12317
law 12320
subst 12319 135 12196 12307 12321
+ 12314 1
= 12323 6861
spec 22 112 6384
spec 12324 5 12325
subst 12316 12317 12285 12322 12326
= 12283 42
refl 12271
law 12329
subst 12328 113 2044 11956 12330
subst 12284 12313 12285 12327 12331
subst 12284 12285 159 12312 12332
subst 12284 159 18 1068 12333
mp 12272 12282 12334
mp 114 12270 12335
intro 12336
mp 132 1068 12337
intro 12338
gen 12339
mp 162 1068 12340
intro 12341
dne 12342
intro 12343
gen 12344
gen 12345
gen 12346
mp 167 12269 12347
intro 12348
* 262 112
+ 12350 1
= 12351 146
imp 12352 89
all 12353
imp 12354 89
* 627 127
+ 12356 1
= 12357 12350
imp 12358 89
all 12359
imp 12360 89
+ 7076 6947
+ 12350 12362
= 12363 146
spec 12359 12362 1068
+ 7101 64
+ 12356 12366
= 12367 7594
= 1 6224
refl 590
law 12370
subst 12369 590 127 1068 12371
subst 5145 127 590 12372 5147
* 6224 5
+ 7101 12374
+ 12356 12375
* 6224 1
= 12376 12377
= 1 3836
refl 113
law 12380
subst 12379 113 17 1068 12381
subst 2984 17 113 12382 2986
= 12376 1
+ 7076 7216
+ 6265 12385
+ 64 12386
* 590 113
* 6224 3836
= 1 12389
= 12389 1
+ 5 262
* 12392 2044
+ 17 627
* 12394 12314
= 12395 1
+ 64 7076
+ 6265 7216
+ 12397 12398
+ 7100 7101
* 127 627
+ 6284 12401
+ 12400 12402
= 12403 1
+ 7076 12398
+ 64 12405
+ 7101 12402
+ 7100 12407
= 12408 7119
+ 7101 6311
+ 6284 8474
= 12410 12411
spec 9531 6265 9532
spec 12412 7216 12413
refl 12406
law 12415
subst 12409 12405 12386 12414 12416
+ 12400 1
+ 7100 8474
= 12418 12419
spec 7236 7076 7237
spec 12420 12398 12421
subst 12404 12406 12387 12417 12422
* 5 2044
* 262 2044
+ 12424 12425
* 17 12314
* 627 12314
+ 12427 12428
= 12429 1
+ 12397 12425
+ 12400 12428
= 12432 12418
= 12428 1
+ 6599 12350
+ 6920 12356
= 12436 1
+ 6265 12350
+ 6284 12356
= 12439 6311
spec 6927 112 6928
refl 12438
law 12442
subst 12440 12350 7216 12441 12443
+ 1 12356
= 12436 12445
refl 12435
law 12447
subst 12446 6599 6265 6929 12448
subst 12437 12438 12398 12444 12449
* 627 8
+ 6920 6926
= 12451 12452
* 634 8
* 634 5
+ 12455 9675
= 12454 12456
all 12457
spec 74 262 1068
spec 12458 1 12459
spec 12453 112 12460
subst 12434 12435 12398 12450 12461
refl 12431
law 12463
subst 12433 12425 12398 12462 12464
+ 1 12428
= 12429 12466
= 12427 1
+ 59 7076
+ 69 7101
= 12470 9351
refl 12469
law 12472
subst 12471 59 64 8534 12473
spec 6451 1 6452
spec 72 112 12475
subst 12468 12469 12397 12474 12476
refl 12426
law 12478
subst 12467 12424 12397 12477 12479
subst 12430 12431 12399 12465 12480
* 12394 1
+ 70 6926
= 12482 12483
* 135 1
+ 423 59
= 12485 12486
all 12487
spec 80 5 1068
spec 12488 262 12489
spec 12484 2044 12490
subst 12396 12426 12399 12481 12491
subst 12396 12399 12387 12423 12492
* 12392 113
* 12394 3836
= 12495 12482
refl 12494
law 12497
subst 12496 113 2044 11956 12498
* 1 3836
= 12389 12500
spec 6545 5 6546
refl 12388
law 12503
subst 12501 590 12392 12502 12504
subst 12391 12494 12393 12499 12505
subst 12391 12393 12387 12493 12506
subst 12390 12388 12387 12507 12504
+ 6265 7076
+ 64 12509
+ 7216 12510
+ 6284 7101
+ 7100 12512
+ 12401 12513
= 12514 1
+ 7216 12509
+ 64 12516
+ 12401 12512
+ 7100 12518
= 12519 7119
= 12518 1
+ 7216 7076
+ 6265 12522
+ 12401 7101
+ 6284 12524
= 12525 6311
+ 12401 1
+ 1 12401
= 12527 12528
spec 15 7216 1068
spec 12529 7076 12530
refl 12523
law 12532
subst 12526 12522 12385 12531 12533
+ 12401 6311
+ 6284 12527
= 12535 12536
* 262 634
+ 12538 8
+ 12538 1
+ 5 12540
= 12539 12541
all 12542
spec 34 7216 1068
spec 12543 6265 12544
spec 12537 7076 12545
subst 12521 12523 12386 12534 12546
refl 12517
law 12548
subst 12520 12516 12386 12547 12549
+ 12401 7119
+ 7100 12527
= 12551 12552
spec 12543 64 12544
spec 12553 12509 12554
subst 12515 12517 12387 12550 12555
* 590 1
+ 7076 12557
+ 7216 12558
+ 12401 12375
= 12560 12527
= 12375 1
+ 64 6265
+ 7076 12563
+ 7100 6284
+ 7101 12565
= 12566 1
+ 7076 6265
+ 64 12568
+ 7101 6284
+ 7100 12570
= 12571 7119
spec 9352 6265 9353
refl 12569
law 12574
subst 12572 12568 12509 12573 12575
+ 7101 7119
= 12577 12419
spec 9531 64 9532
spec 12578 6265 12579
subst 12567 12569 12510 12576 12580
= 12375 8474
= 12374 1
* 12392 1
* 12394 5
= 12585 1
+ 59 6599
+ 69 6920
= 12588 1
+ 64 6599
+ 7100 6920
= 12591 7119
refl 12590
law 12593
subst 12592 6599 6265 6929 12594
= 12588 6933
refl 12587
law 12597
subst 12596 59 64 8534 12598
subst 12589 12590 12563 12595 12599
spec 12484 1 12490
subst 12586 12587 12563 12600 12601
= 12374 64
refl 12557
law 12604
subst 12603 590 12392 12502 12605
subst 12583 12584 12563 12602 12606
refl 12558
law 12608
subst 12582 12557 12563 12607 12609
subst 12562 12564 12510 12581 12610
refl 12559
law 12612
subst 12561 12558 12510 12611 12613
+ 1 12375
= 12376 12615
+ 12350 12558
refl 12617
law 12618
subst 12616 12350 7216 12441 12619
subst 12384 12559 12511 12614 12620
subst 12384 12511 12387 12556 12621
subst 12384 12387 12388 12508 12622
subst 12378 113 17 12383 12623
subst 12368 590 127 12373 12624
mp 12364 12365 12625
intro 12626
mp 12361 1068 12627
intro 12628
gen 12629
mp 116 1068 12630
intro 12631
dne 12632
mp 12355 1068 12633
intro 12634
gen 12635
mp 131 1068 12636
intro 12637
dne 12638
intro 12639
intro 12640
gen 12641
gen 12642
gen 12643
gen 12644
mp 158 12349 12645
intro 12646
+ 262 112
+ 12648 1
= 12649 133
imp 12650 89
all 12651
imp 12652 89
+ 627 127
+ 12654 1
= 12655 12648
imp 12656 89
all 12657
imp 12658 89
+ 12648 8
= 12660 133
spec 12657 8 1068
+ 12654 18
= 12663 2044
+ 6224 1
= 12663 12665
= 12663 1
+ 5 1373
+ 1 12668
+ 590 113
+ 6224 3836
= 1 12671
= 12671 1
+ 12392 2044
+ 12394 12314
= 12675 1
+ 1 1373
+ 5 12677
spec 32 1373 6709
+ 262 2044
+ 5 12680
+ 627 12314
+ 17 12682
= 12683 25
= 12682 1
+ 1 12648
+ 5 12654
= 12687 8
spec 6545 112 6546
refl 12686
law 12690
subst 12688 12648 1373 12689 12691
+ 627 8
+ 5 3766
= 12693 12694
+ 634 8
+ 5 3781
= 12696 12697
all 12698
spec 34 262 1068
spec 12699 1 12700
spec 12695 112 12701
subst 12685 12686 12677 12692 12702
refl 12681
law 12704
subst 12684 12680 12677 12703 12705
+ 12394 1
+ 17 3766
= 12707 12708
spec 6341 262 6342
spec 12709 2044 12710
subst 12676 12681 12678 12706 12711
subst 12676 12678 12669 12679 12712
+ 12392 113
+ 12394 3836
= 12715 12707
refl 12714
law 12717
subst 12716 113 2044 11956 12718
+ 1 3836
= 12671 12720
refl 12670
law 12722
subst 12721 590 12392 12502 12723
subst 12673 12714 12674 12719 12724
subst 12673 12674 12669 12713 12725
subst 12672 12670 12669 12726 12723
+ 1373 13
+ 127 627
+ 12729 2988
= 12730 1
+ 1 12392
+ 112 12732
+ 5 12394
+ 127 12734
= 12735 1
+ 112 12392
+ 1 12737
+ 127 12394
+ 5 12739
= 12740 8
+ 127 25
= 12742 12300
spec 6852 5 6853
spec 12743 262 12744
refl 12738
law 12746
subst 12741 12737 12668 12745 12747
spec 6862 12392 6863
subst 12736 12738 12669 12748 12749
+ 262 13
+ 112 12751
+ 627 2988
+ 127 12753
= 12754 128
= 12753 1
+ 1 590
+ 5 6224
= 12758 8
refl 12757
law 12760
subst 12759 590 12392 12502 12761
spec 12695 5 12701
subst 12756 12757 12732 12762 12763
refl 12752
law 12765
subst 12755 12751 12732 12764 12766
+ 12729 1
+ 127 3766
= 12768 12769
+ 590 1
= 12771 6849
all 12772
spec 23 112 1068
spec 12773 262 12774
spec 12770 13 12775
subst 12731 12752 12733 12767 12776
subst 12731 12733 12669 12750 12777
+ 1373 8
+ 12729 18
= 12780 12768
refl 12779
law 12782
subst 12781 8 13 6651 12783
+ 1 18
= 12663 12785
refl 12660
law 12787
subst 12786 12648 1373 12689 12788
subst 12667 12779 12728 12784 12789
subst 12667 12728 12669 12778 12790
subst 12667 12669 12670 12727 12791
subst 12666 113 17 12383 12792
subst 12664 590 127 12373 12793
mp 12661 12662 12794
intro 12795
mp 12659 1068 12796
intro 12797
gen 12798
mp 116 1068 12799
intro 12800
dne 12801
mp 12653 1068 12802
intro 12803
gen 12804
mp 131 1068 12805
intro 12806
dne 12807
intro 12808
intro 12809
gen 12810
gen 12811
gen 12812
gen 12813
mp 145 12647 12814
intro 12815
= 6860 17
spec 10912 8 1068
+ 262 18
= 12819 1
= 12819 13
= 1 3689
subst 12822 3836 112 1068 3843
refl 112
law 12824
subst 8276 112 3836 12823 12825
+ 1 12314
+ 3689 5
= 1 12828
= 12828 1
+ 4041 5
= 12831 1
+ 5 5179
spec 32 127 6709
+ 17 590
= 12835 25
spec 6616 1 6617
refl 6861
law 12838
subst 12836 128 5179 12837 12839
+ 4041 1
+ 17 3754
= 12841 12842
spec 6341 127 6342
spec 12843 1 12844
subst 12832 6861 12833 12840 12845
subst 12832 12833 12827 12834 12846
= 12828 13
spec 6616 5 6617
refl 7168
law 12850
subst 12848 3836 12314 12849 12851
subst 12830 12323 12827 12847 12852
subst 12829 7168 12827 12853 12851
+ 127 13
+ 262 2988
= 12856 1
+ 5 3689
= 12858 8
refl 12720
law 12860
subst 12859 3836 12314 12849 12861
all 12695
spec 34 127 1068
spec 12863 1 12864
spec 6851 5 12865
subst 12857 12720 12827 12862 12866
= 12819 3754
refl 6860
law 12869
subst 12868 8 13 6651 12870
subst 12820 12855 12827 12867 12871
subst 12820 12827 7168 12854 12872
subst 12821 3836 112 12826 12873
subst 12820 113 17 12383 12874
mp 12817 12818 12875
intro 12876
mp 10914 1068 12877
intro 12878
gen 12879
mp 116 1068 12880
intro 12881
dne 12882
mp 5891 1068 12883
intro 12884
gen 12885
mp 116 1068 12886
intro 12887
dne 12888
intro 12889
intro 12890
gen 12891
gen 12892
gen 12893
mp 126 12816 12894
intro 12895
= 9059 1
spec 106 0 1068
= 9061 1
subst 12899 5 1 1068 9065
mp 12897 12898 12900
intro 12901
intro 12902
gen 12903
gen 12904
mp 111 12896 12905
intro 12906
= 9086 193
spec 100 51 1068
= 1 6
subst 12910 193 216 9105 12111
subst 9090 216 193 12911 9088
mp 12908 12909 12912
intro 12913
gen 12914
mp 103 12907 12915
intro 12916
spec 95 1 1068
spec 3 1 1068
mp 3 12918 12919
intro 12920
gen 12921
mp 98 12917 12922
intro 12923
= 9091 1
spec 90 0 1068
mp 12925 12926 9095
intro 12927
gen 12928
mp 93 12924 12929
intro 12930
* 69 193
* 5 193
* 17 12933
= 12932 12934
imp 84 12935
all 12936
* 59 0
* 1 0
* 5 12939
= 12938 12940
ind 84
* 69 0
= 12943 1
* 5 0
* 17 0
= 12946 70
= 1 12945
mul0 1
law 12949
refl 12939
law 12951
subst 12948 12939 0 12950 12952
refl 12945
law 12954
subst 12947 0 12939 12953 12955
= 1 12946
mul0 5
law 12958
subst 12957 12945 0 12959 12955
subst 10622 12945 12940 12956 12960
mul0 59
law 12962
subst 12944 0 12940 12961 12963
mp 12941 12942 12964
* 479 6
= 12966 1
+ 82 69
* 479 5
+ 12969 479
= 12970 1
+ 83 69
+ 9782 479
= 12973 1
+ 59 5
* 17 12975
+ 69 17
* 112 12977
= 12978 423
* 17 6
= 1 12980
mulS 5 1
law 12982
refl 12933
law 12984
subst 12981 12933 12975 12983 12985
refl 12976
law 12987
subst 12979 12975 12933 12986 12988
= 1 12978
+ 69 1
* 112 12991
+ 9782 423
= 12992 12993
spec 7304 59 7305
spec 12994 5 12995
subst 12990 12976 12972 12996 12988
subst 12974 12976 12934 12989 12997
= 12970 8839
refl 12968
law 13000
subst 12999 82 83 1068 13001
subst 12971 12972 12934 12998 13002
mulS 69 1
law 13004
subst 12967 12968 12934 13003 13005
intro 13006
gen 13007
mp 12937 12965 13008
gen 13009
gen 13010
mp 87 12931 13011
intro 13012
* 2964 5
= 13014 1
* 1 18
* 5 2964
= 13017 1
+ 8442 64
+ 7076 7100
= 13020 1
+ 70 64
+ 148 7100
+ 148 1
= 13023 13024
spec 66 1 1068
spec 65 5 13026
refl 13022
law 13028
subst 13025 64 59 13027 13029
+ 1 7100
= 13020 13031
spec 65 17 13026
refl 13019
law 13034
subst 13032 8442 70 13033 13035
subst 13021 13022 77 13030 13036
* 5 113
+ 7076 59
= 13038 13039
spec 73 17 6488
spec 13040 5 13041
subst 13018 13019 77 13037 13042
* 2964 1
* 1 2964
= 13044 13045
spec 66 18 1068
spec 13046 1 13047
subst 13015 13016 77 13043 13048
gen 13049
gen 13050
gen 13051
mp 81 13013 13052
intro 13053
* 17 12135
* 17 193
+ 69 13056
= 13055 13057
imp 72 13058
all 13059
* 5 9091
+ 59 12945
= 13061 13062
ind 72
* 17 9059
= 13065 1
= 69 1
+ 59 0
+ 69 0
= 13069 12991
refl 13068
law 13071
subst 13070 0 12945 12960 13072
= 1 13069
add0 59
law 13075
subst 13074 13068 59 13076 13072
subst 13067 13068 13062 13073 13077
= 13065 70
refl 13061
law 13080
subst 13079 9091 1 9095 13081
subst 13066 59 13062 13078 13082
mp 13063 13064 13083
* 112 12149
= 13085 1
* 17 9
* 112 287
= 13088 1
+ 68 17
* 112 18
+ 13091 112
= 13092 1
+ 71 17
+ 479 148
+ 13095 112
= 13096 1
+ 70 17
+ 69 13098
+ 148 112
+ 479 13100
+ 479 1
= 13101 13102
* 112 6
= 1 13104
mulS 17 1
law 13106
refl 13056
law 13108
subst 13105 13056 13098 13107 13109
refl 13099
law 13111
subst 13103 13098 13056 13110 13112
+ 13095 1
+ 479 13024
= 13114 13115
+ 7071 5
+ 13117 1
+ 7071 8
= 13118 13119
all 13120
spec 23 69 1068
spec 13121 70 13122
spec 13116 17 13123
subst 13097 13099 13057 13113 13124
= 13092 2044
refl 13090
law 13127
subst 13126 68 71 1068 13128
subst 13093 13094 13057 13125 13129
mulS 17 8
law 13131
subst 13089 13090 13057 13130 13132
= 13085 423
addS 5 1
law 13135
refl 13055
law 13137
subst 13134 12135 9 13136 13138
subst 13086 13087 13057 13133 13139
intro 13140
gen 13141
mp 13060 13084 13142
gen 13143
gen 13144
mp 75 13054 13145
intro 13146
= 12933 11122
imp 65 13148
all 13149
= 12939 48
ind 65
= 12945 1
* 0 5
= 1 13154
spec 49 1 1068
refl 48
law 13157
subst 13155 48 0 13156 13158
subst 13153 0 48 13159 12950
mp 13151 13152 13160
= 12980 1
= 12977 1
+ 64 5
* 6 17
= 1 13165
spec 62 1 1068
spec 61 5 13167
refl 11122
law 13169
subst 13166 11122 13164 13168 13170
= 12977 42
refl 12975
law 13173
subst 13172 59 64 1068 13174
subst 13163 13164 11122 13171 13175
subst 13162 12975 11122 13176 12983
intro 13177
gen 13178
mp 13150 13161 13179
gen 13180
mp 67 13147 13181
intro 13182
* 6 193
+ 12933 193
= 13184 13185
imp 61 13186
all 13187
+ 12939 0
= 11245 13189
ind 61
= 11249 1
+ 12945 0
= 1 13193
add0 12939
law 13195
refl 13189
law 13197
subst 13194 13189 12939 13196 13198
subst 10622 12939 13189 13199 12953
subst 13192 0 13189 13200 11253
mp 13190 13191 13201
* 168 6
= 13203 1
+ 9316 168
= 13205 1
+ 60 6
+ 69 5
+ 13208 168
= 13209 1
+ 60 5
s 13211
+ 13208 17
s 13213
= 13214 1
+ 12975 1
s 13216
+ 12977 5
s 13218
= 13219 1
+ 12975 193
+ 12977 6
= 13222 12137
refl 13221
law 13224
subst 13223 12975 12933 12986 13225
= 1 13222
addS 12975 1
law 13228
subst 13227 13221 13217 13229 13225
subst 13220 13221 13185 13226 13230
= 13214 193
+ 13208 1
+ 12991 5
= 13233 13234
+ 573 1
+ 13102 5
= 13236 13237
all 13238
spec 29 59 1068
spec 13239 1 13240
spec 13235 5 13241
refl 13212
law 13243
subst 13232 13211 13216 13242 13244
subst 13215 13217 13185 13231 13245
addS 60 5
law 13247
subst 13210 13212 13185 13246 13248
= 13205 12141
subst 13250 58 60 1068 11371
subst 13206 13207 13185 13249 13251
mulS 6 1
law 13253
subst 13204 11369 13185 13252 13254
intro 13255
gen 13256
mp 13188 13202 13257
gen 13258
mp 63 13183 13259
intro 13260
* 51 193
= 13262 193
imp 56 13263
all 13264
* 51 0
= 13266 0
ind 56
mul0 51
law 13269
mp 13267 13268 13270
* 51 6
= 13272 1
+ 55 51
+ 217 51
= 13275 1
+ 55 0
s 13277
+ 217 0
s 13279
= 13280 1
s 55
= 218 193
refl 13282
law 13284
subst 13283 55 1 1068 13285
= 13280 193
add0 55
law 13288
refl 13278
law 13290
subst 13287 13277 55 13289 13291
subst 13281 13282 193 13286 13292
addS 55 0
law 13294
subst 13276 13278 193 13293 13295
mulS 51 1
law 13297
subst 13273 13274 193 13296 13298
intro 13299
gen 13300
mp 13265 13271 13301
mp 57 13261 13302
intro 13303
= 6434 1
+ 12939 1
+ 12945 5
= 13307 1
= 13307 13
refl 13306
law 13310
subst 13309 12939 0 12950 13311
subst 13308 2 1 12919 13312
mulS 1 0
law 13314
subst 13305 13306 1 13313 13315
gen 13316
mp 54 13304 13317
intro 13318
* 0 193
= 13320 0
imp 49 13321
all 13322
* 0 0
= 13324 0
ind 49
mul0 0
law 13327
mp 13325 13326 13328
* 0 6
= 13330 1
+ 48 0
+ 13154 0
= 13333 1
add0 48
law 13335
subst 13334 48 0 1068 13336
mulS 0 1
law 13338
subst 13331 13332 0 13337 13339
intro 13340
gen 13341
mp 13323 13329 13342
mp 50 13319 13343
intro 13344
= 113 25
imp 13346 5176
= 128 8
= 127 5
imp 13348 13349
all 13350
spec 40 17 1068
spec 13351 5 13352
spec 13347 1 13353
= 135 1
= 12196 1
spec 14 5 9087
subst 13356 13 8 13357 1068
subst 13355 42 8 13358 12232
mp 36 13354 13359
intro 13360
gen 13361
gen 13362
gen 13363
mp 47 13345 13364
intro 13365
+ 17 193
= 13367 12135
imp 13368 37
imp 38 13369
all 13370
= 9059 9091
imp 13372 104
ind 38
subst 12899 9091 1 9095 1068
subst 4701 9059 1 13375 12154
intro 13376
mp 13373 13374 13377
= 12192 9
inj 25 8
law 13380
+ 112 6
= 13382 1
subst 13383 12135 9 13136 1068
= 1 13382
addS 17 1
law 13386
refl 13367
law 13388
subst 13385 13367 12192 13387 13389
subst 12194 13367 9 13384 13390
mp 13379 13381 13391
mp 36 1068 13392
intro 13393
intro 13394
gen 13395
mp 13371 13378 13396
gen 13397
gen 13398
mp 41 13366 13399
intro 13400
+ 112 18
= 13402 1
+ 2964 5
= 13404 1
+ 2988 1
+ 17 112
+ 13407 1
= 13408 7146
spec 6341 17 6342
spec 13409 1 13410
= 13404 13
spec 4044 5 4045
refl 19
law 13414
subst 13412 18 2988 13413 13415
subst 13405 13406 31 13411 13416
= 1 13404
+ 2964 1
= 13419 7145
spec 7170 5 7171
spec 13420 1 13421
subst 13418 19 20 13422 13415
subst 13403 19 31 13417 13423
gen 13424
gen 13425
gen 13426
mp 35 13401 13427
intro 13428
+ 17 13
+ 135 17
= 1 13431
spec 7170 1 7171
spec 6340 5 13433
refl 26
law 13435
subst 13432 26 13430 13434 13436
= 13402 113
refl 20
law 13439
subst 13438 8 13 6651 13440
subst 13403 13430 26 13437 13441
subst 13405 20 26 13442 13422
gen 13443
gen 13444
gen 13445
mp 30 13429 13446
intro 13447
+ 18 193
+ 17 12135
= 13449 13450
imp 21 13451
all 13452
+ 8 0
+ 5 9091
= 13454 13455
ind 21
+ 18 0
= 13458 1
= 18 25
= 1 9059
refl 9091
law 13462
subst 13461 9091 1 9095 13463
refl 8
law 13465
subst 13460 1 9091 13464 13466
add0 8
law 13468
subst 13459 8 13455 13467 13469
mp 13456 13457 13470
+ 2964 6
= 13472 1
s 19
s 13404
= 13475 1
s 20
s 13402
= 13478 1
+ 17 9
+ 112 287
= 13481 113
= 1 12149
subst 13483 12135 9 13136 12165
refl 13480
law 13485
subst 13482 9 12135 13484 13486
= 1 13481
addS 17 8
law 13489
subst 13488 13480 13477 13490 13486
subst 13479 13480 13450 13487 13491
= 13475 193
refl 13474
law 13494
subst 13493 19 20 1068 13495
subst 13476 13477 13450 13492 13496
addS 18 1
law 13498
subst 13473 13474 13450 13497 13499
intro 13500
gen 13501
mp 13453 13471 13502
gen 13503
gen 13504
mp 24 13448 13505
intro 13506
= 12135 9029
imp 14 13508
all 13509
= 9091 2
ind 14
+ 0 5
= 1 13513
refl 2
law 13515
subst 13514 2 1 12919 13516
subst 12897 1 2 13517 9095
mp 13511 13512 13518
= 287 1
s 13
= 1 9032
spec 11 1 1068
spec 10 5 13523
subst 13522 9029 13521 13524 9107
= 287 193
refl 9
law 13527
subst 13526 8 13 1068 13528
subst 13520 13521 9029 13525 13529
subst 12150 9 9029 13530 13136
intro 13531
gen 13532
mp 13510 13519 13533
gen 13534
mp 16 13507 13535
intro 13536
+ 6 193
s 12135
= 13538 13539
imp 10 13540
all 13541
+ 193 0
= 13543 9092
ind 10
+ 6 0
= 13546 1
subst 12086 1 9091 13464 12111
add0 193
law 13549
subst 13547 193 9092 13548 13550
mp 13544 13545 13551
+ 168 6
= 13553 1
s 7
s 9035
= 13556 1
s 9
s 287
= 13559 193
refl 13558
law 13561
subst 13560 9 12135 13484 13562
= 13556 193
refl 13555
law 13565
subst 13564 7 9 1068 13566
subst 13557 13558 13539 13563 13567
addS 6 1
law 13569
subst 13554 13555 13539 13568 13570
intro 13571
gen 13572
mp 13542 13552 13573
gen 13574
mp 12 13537 13575
intro 13576
+ 0 193
= 13578 193
imp 3 13579
all 13580
+ 0 0
= 13582 0
ind 3
add0 0
law 13585
mp 13583 13584 13586
+ 0 6
= 13588 1
s 2
s 13513
= 13591 193
refl 13590
law 13593
subst 13592 2 1 1068 13594
addS 0 1
law 13596
subst 13589 13590 193 13595 13597
intro 13598
gen 13599
mp 13581 13587 13600
mp 4 13577 13601"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 8
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 2
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 5
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 5
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 2
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 8 result1
    (link Peanis.Theory.pa target part1.rest 2 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 5 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 5 result8
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 2 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ (Nat.succ n4)) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n5 + n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + (n5 + n6))) → False)) → False) → False)) → False))))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ (Nat.succ n4)) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n5 + n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + (n5 + n6))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1))))))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Peanlib.Checked.fib_total

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace Peanlib.Checked.fib_total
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

end Peanlib.Checked.fib_total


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
theorem equivalent : (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ (Nat.succ n8)) + n11) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))) → False)) → False) → False)) → False))))))) → (((((∀ n8 : Nat, ((((Nat.succ n1) + n8) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) * n7))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ (Nat.succ n8)) + n11) = (n0 + (Nat.succ 0))) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))) → False)) → False) → False)) → False))))))) → (((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n7))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n2)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ (Nat.succ n8)) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))) → False)) → False) → False)) → False))))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n4)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n4))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = (n3 + n5))))))))))))) ↔ (∀ a0 : Nat, ((fibNat ((2 * a0) + 1)) = ((Nat.pow (fibNat (a0 + 1)) 2) + (Nat.pow (fibNat a0) 2)))) :=
  (forall_congr' (fun a0 : Nat => (by
    constructor
    · intro source
      exact Iff.rfl.mp (source (fibNat ((2 * a0) + 1)) (fibNat (a0 + 1)) (Nat.pow (fibNat (a0 + 1)) 2) (fibNat a0) (Nat.pow (fibNat a0) 2) ((nFibIff Peanlib.Checked.fib_total.exportedNegative ((2 * a0) + 1) (fibNat ((2 * a0) + 1))).mpr rfl) ((nFibIff Peanlib.Checked.fib_total.exportedNegative (a0 + 1) (fibNat (a0 + 1))).mpr rfl) ((nPowerIff Peanlib.Checked.power_total.exportedNegative (fibNat (a0 + 1)) 2 (Nat.pow (fibNat (a0 + 1)) 2)).mpr rfl) ((nFibIff Peanlib.Checked.fib_total.exportedNegative a0 (fibNat a0)).mpr rfl) ((nPowerIff Peanlib.Checked.power_total.exportedNegative (fibNat a0) 2 (Nat.pow (fibNat a0) 2)).mpr rfl))
    · intro source g0 g1 g2 g3 g4 hg0 hg1 hg2 hg3 hg4
      have eg0 := (nFibIff Peanlib.Checked.fib_total.exportedNegative ((2 * a0) + 1) g0).mp hg0
      have eg1 := (nFibIff Peanlib.Checked.fib_total.exportedNegative (a0 + 1) g1).mp hg1
      have eg2 := (nPowerIff Peanlib.Checked.power_total.exportedNegative g1 2 g2).mp hg2
      have eg3 := (nFibIff Peanlib.Checked.fib_total.exportedNegative a0 g3).mp hg3
      have eg4 := (nPowerIff Peanlib.Checked.power_total.exportedNegative g3 2 g4).mp hg4
      subst g0
      subst g1
      subst g2
      subst g3
      subst g4
      exact Iff.rfl.mpr source)))
theorem original : (∀ a0 : Nat, ((fibNat ((2 * a0) + 1)) = ((Nat.pow (fibNat (a0 + 1)) 2) + (Nat.pow (fibNat a0) 2)))) := equivalent.mp Replay.exportedNegative
end Peanlib.Structural
#print axioms Peanlib.Structural.equivalent
#print axioms Peanlib.Structural.original
