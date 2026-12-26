import Lean.Util.CollectAxioms
import Mathlib.Data.List.PeriodicityLemma
import Mathlib.Data.List.Permutation
import Replay
set_option linter.style.haveILetI false
local instance (priority := 2000) : HPow Nat Nat Nat := ⟨Nat.pow⟩



/- Lemmas used for comparing an exported theorem to a familiar Lean
   statement. There is no import of Mathlib and no reference to a theorem
   being ported. The independent PA derivation needs none of this file. -/
namespace Peanlib.Compare
set_option genInjectivity false

def delta (x y : Nat) : Nat := x - y + (y - x)
def below (a b : Nat) : Prop := ∃ k : Nat, a + k = b
def gap (a b z : Nat) : Prop := (a + z = b  →  False)  →  b + z = a

theorem leIff (x y : Nat) : below x y ↔ x ≤ y :=
  ⟨fun ⟨_, e⟩ => Nat.le.intro e, Nat.le.dest⟩

theorem ltIff (x y : Nat) : below x.succ y ↔ x < y :=
  leIff _ _

theorem dvdIff (x y : Nat) : (∃ z : Nat, x * z = y) ↔ x ∣ y :=
  ⟨fun ⟨z,e⟩ => ⟨z,e.symm⟩, fun ⟨z,e⟩ => ⟨z,e.symm⟩⟩

theorem biIff {P Q R S : Prop} (h : P ↔ R) (k : Q ↔ S) :
    ((P  →  Q) ∧ (Q  →  P)) ↔ (R ↔ S) :=
  ⟨fun f => ⟨(imp_congr h k).mp f.1, (imp_congr k h).mp f.2⟩,
   fun f => ⟨(imp_congr h k).mpr f.mp, (imp_congr k h).mpr f.mpr⟩⟩

theorem orIff (em : ∀ P : Prop, P ∨ ¬P) {P Q R S : Prop} (h : P ↔ R) (k : Q ↔ S) :
    ((P  →  False)  →  Q) ↔ (R ∨ S) :=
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
    ((below y x  →  y + z = x) ∧ (below x y  →  z = 0)) ↔ z = x - y := by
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
    ((below x y  →  z = x) ∧ (below y x  →  z = y)) ↔ z = min x y := by
  constructor
  · intro h
    exact (Nat.le_total x y).elim
      (fun g => (h.1 (Nat.le.dest g)).trans (Nat.min_eq_left g).symm)
      (fun g => (h.2 (Nat.le.dest g)).trans (minRight g).symm)
  · intro h
    exact ⟨fun g => h.trans (Nat.min_eq_left ((leIff _ _).mp g)),
           fun g => h.trans (minRight ((leIff _ _).mp g))⟩

theorem maxIff (x y z : Nat) :
    ((below x y  →  z = y) ∧ (below y x  →  z = x)) ↔ z = max x y := by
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
def nle (x y : Nat) : Prop := (∀ k : Nat, x + k = y  →  False)  →  False

theorem nleIff (x y : Nat) : nle x y ↔ x ≤ y :=
  ⟨fun h => Decidable.byContradiction (fun bad => h (fun _ e => bad (Nat.le.intro e))),
   fun h bad => let ⟨k,e⟩ := Nat.le.dest h; bad k e⟩

theorem nltIff (x y : Nat) : nle x.succ y ↔ x < y := nleIff _ _

theorem nside (x y a b c d : Nat) :
    (((nle x y  →  a = b)  →  (nle y x  →  c = d)  →  False)  →  False) ↔
      ((below x y  →  a = b) ∧ (below y x  →  c = d)) := by
  have xy := (nleIff x y).trans (leIff x y).symm
  have yx := (nleIff y x).trans (leIff y x).symm
  exact ⟨fun k => ⟨fun h => Decidable.byContradiction (fun f => k (fun p _ => f (p (xy.mpr h)))),
                    fun h => Decidable.byContradiction (fun f => k (fun _ q => f (q (yx.mpr h))))⟩,
         fun k f => f (fun h => k.1 (xy.mp h)) (fun h => k.2 (yx.mp h))⟩

theorem nsubIff (x y z : Nat) :
    (((nle y x  →  y + z = x)  →  (nle x y  →  z = 0)  →  False)  →  False) ↔ z = x - y :=
  (nside _ _ _ _ _ _).trans (subIff x y z)

theorem nminIff (x y z : Nat) :
    (((nle x y  →  z = x)  →  (nle y x  →  z = y)  →  False)  →  False) ↔ z = min x y :=
  (nside _ _ _ _ _ _).trans (minIff x y z)

theorem nmaxIff (x y z : Nat) :
    (((nle x y  →  z = y)  →  (nle y x  →  z = x)  →  False)  →  False) ↔ z = max x y :=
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
  take : (¬¬P)  →  P

instance eqStable (a b : Nat) : Stable (a = b) := ⟨Decidable.byContradiction⟩
instance ltStable (a b : Nat) : Stable (a < b) := ⟨Decidable.byContradiction⟩
instance leStable (a b : Nat) : Stable (a ≤ b) := ⟨Decidable.byContradiction⟩
instance notStable (p : Prop) : Stable (¬p) := ⟨fun h p => h (fun no => no p)⟩
instance falseStable : Stable False := ⟨fun h => h id⟩
instance dvdStable (a b : Nat) : Stable (a ∣ b) :=
  ⟨fun h => (dvdMod a b).mpr (Decidable.byContradiction fun k => h (fun p => k ((dvdMod _ _).mp p)))⟩
instance impStable {P Q : Prop} [Stable Q] : Stable (P  →  Q) :=
  ⟨fun h p => Stable.take fun f => h (fun k => f (k p))⟩
instance allStable {P : Nat  →  Prop} [∀ n, Stable (P n)] : Stable (∀ n, P n) :=
  ⟨fun h n => Stable.take fun f => h (fun k => f (k n))⟩
instance andStable {P Q : Prop} [Stable P] [Stable Q] : Stable (P ∧ Q) :=
  ⟨fun h => ⟨Stable.take fun f => h fun t => f t.1, Stable.take fun f => h fun t => f t.2⟩⟩
instance iffStable {P Q : Prop} [Stable P] [Stable Q] : Stable (P ↔ Q) :=
  ⟨fun h => ⟨fun p => Stable.take fun f => h fun t => f (t.mp p),
              fun q => Stable.take fun f => h fun t => f (t.mpr q)⟩⟩

theorem nDvdIff (a b : Nat) :
    ((∀ k : Nat, a * k = b  →  False)  →  False) ↔ a ∣ b :=
  ⟨fun k => Stable.take (fun f => k fun t h => f ⟨t,h.symm⟩),
   fun ⟨t,h⟩ k => k t h.symm⟩

theorem nAndIff {P Q R S : Prop} [Stable R] [Stable S] (a : P ↔ R) (b : Q ↔ S) :
    ((P  →  Q  →  False)  →  False) ↔ R ∧ S :=
  ⟨fun h => ⟨Stable.take fun k => h fun p _ => k (a.mp p),
             Stable.take fun k => h fun _ q => k (b.mp q)⟩,
   fun h k => k (a.mpr h.1) (b.mpr h.2)⟩

theorem nBiIff {P Q R S : Prop} [Stable R] [Stable S] (a : P ↔ R) (b : Q ↔ S) :
    (((P  →  Q)  →  (Q  →  P)  →  False)  →  False) ↔ (R ↔ S) :=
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
    ((P  →  False)  →  Q) ↔ (R ∨ S) :=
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
    ((∀ u : Nat, ((∀ v : Nat, a + m * u = b + m * v  →  False)  →  False)  →  False)  →  False)
       ↔ a % m = b % m :=
  ⟨fun h => Decidable.byContradiction (fun bad => h fun _ k => k fun _ e => bad (readBalanced e)),
   fun e bad => bad (b / m) (fun k => k (a / m) (writeBalanced e))⟩

def nRem (a m r : Nat) : Prop :=
  ((m = 0  →  r = a)  → 
    (nle 1 m  →  ((nle r.succ m  →  ((∀ q : Nat, m * q + r = a  →  False)  →  False)  →  False)  →  False))  → 
    False)  →  False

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
  ((m = 0  →  q = 0)  → 
    (nle 1 m  →  ((∀ r : Nat, ((nle r.succ m  →  m * q + r = a  →  False)  →  False)  →  False)  →  False))  → 
    False)  →  False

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
theorem nExistsIff {P Q : Nat  →  Prop} [Stable (∃ n, Q n)] (h : ∀ n, P n ↔ Q n) :
    ((∀ n, P n  →  False)  →  False) ↔ ∃ n, Q n :=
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
    ((∀ k : Nat, a = k + k  →  False)  →  False) ↔ twiceNat a :=
  ⟨fun h => Stable.take (fun f => h fun k hk => f ⟨k,hk⟩),
   fun ⟨k,h⟩ no => no k h⟩
-- Work directly with the fuel used by Init's gcd implementation.
-- Its general recursion equation uses function extensionality. For
-- this step the recursive function is applied to just one smaller pair.
abbrev GKey := (_ : Nat) ×' Nat
abbrev measureG (p : GKey) : Nat := PSigma.casesOn p fun a _ => a
abbrev stepG : (p : GKey)  →  ((q : GKey)  →  measureG q < measureG p  →  Nat)  →  Nat :=
  fun p => PSigma.casesOn
    (motive := fun p => ((q : GKey)  →  measureG q < measureG p  →  Nat)  →  Nat) p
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

def greatest (a b g : Nat) := g ∣ a ∧ g ∣ b ∧ ∀ d : Nat, d ∣ a  →  d ∣ b  →  d ∣ g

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

abbrev nPair (P Q : Prop) := (P  →  Q  →  False)  →  False
abbrev nDvd (a b : Nat) := (∀ k : Nat, a * k = b  →  False)  →  False

theorem nGcdIff (a b g : Nat) :
    nPair (nDvd g a) (nPair (nDvd g b) (∀ d, nDvd d a  →  nDvd d b  →  nDvd d g)) ↔
    g = Nat.gcd a b :=
  (nAndIff (nDvdIff _ _) (nAndIff (nDvdIff _ _)
    (forall_congr' fun d : Nat =>
      imp_congr (nDvdIff d a) (imp_congr (nDvdIff d b) (nDvdIff d g))))).trans (greatestIff a b g)


end Peanlib.Compare
namespace Peanlib.ScopeListSum
universe u
abbrev NEx (P : Nat  →  Prop) := (∀ x, P x  →  False)  →  False

abbrev NLe (x y : Nat) := NEx (fun k => x+k=y)

abbrev NLt (x y : Nat) := NLe x.succ y

theorem nLeIff (x y : Nat) : NLe x y ↔ x≤y := by
  constructor
  · intro h
    exact Decidable.byContradiction (fun no => h (fun _ e => no (Nat.le.intro e)))
  · intro h no
    let ⟨k,e⟩ := Nat.le.dest h
    exact no k e

theorem nLtIff (x y : Nat) : NLt x y ↔ x<y := nLeIff _ _

abbrev VecShift := ∀ n i,NLt i n → NLt (i+1) (n+1)

abbrev VecUnshift := ∀ n i,NLt (i+1) (n+1) → NLt i n

abbrev VecZero := ∀ n,NLt 0 (n+1)

abbrev SortStrict := ∀ i j:Nat,NLe i j → (i=j → False) → NLt i j

abbrev SortTrans := ∀ i j k:Nat,NLt i j → NLt j k → NLt i k

theorem rotGetMem {α:Type u} (l:List α) (i:Nat) (hi:i<l.length) : l.get ⟨i,hi⟩∈l := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>
    cases i with
    | zero=>exact .head _
    | succ i=>exact .tail _ (ih i (Nat.lt_of_succ_lt_succ hi))

theorem rotMemGet {α:Type u} {a:α} {l:List α} (h:a∈l) : ∃ i,∃ hi:i<l.length,l.get ⟨i,hi⟩=a := by
  induction h with
  | head l=>exact ⟨0,Nat.succ_pos _,rfl⟩
  | tail b h ih=>
    obtain ⟨i,hi,e⟩:=ih
    exact ⟨i+1,Nat.succ_lt_succ hi,e⟩

def _root_.List.rotGetOpt {α:Type u} : List α → Nat → Option α
  | [], _=>none
  | a::_,0=>some a
  | _::l,i+1=>List.rotGetOpt l i

theorem rotGetSome {α:Type u} (l:List α) (i:Nat) (hi:i<l.length) : l.rotGetOpt i=some (l.get ⟨i,hi⟩) := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>
    cases i with
    | zero=>rfl
    | succ i=>exact ih i (Nat.lt_of_succ_lt_succ hi)


theorem sortPairIndexPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:α → α → Prop) (l:List α) :
    List.Pairwise r l↔∀ (i j:Fin l.length),i.val<j.val → r (l.get i) (l.get j) := by
  constructor
  · intro h
    induction h with
    | nil=>intro i j h;exact False.elim (Nat.not_lt_zero _ i.isLt)
    | @cons a l hhead htail ih=>
      intro i j hij
      obtain ⟨i,hi⟩:=i
      obtain ⟨j,hj⟩:=j
      cases i with
      | zero=>cases j with
        | zero=>exact False.elim (Nat.lt_irrefl _ hij)
        | succ j=>
          have hj':j<l.length:=(nLtIff _ _).mp (unshift l.length j ((nLtIff _ _).mpr hj))
          exact hhead _ (rotGetMem l j hj')
      | succ i=>cases j with
        | zero=>exact False.elim (Nat.not_lt_zero _ hij)
        | succ j=>
          have hi':i<l.length:=(nLtIff _ _).mp (unshift l.length i ((nLtIff _ _).mpr hi))
          have hj':j<l.length:=(nLtIff _ _).mp (unshift l.length j ((nLtIff _ _).mpr hj))
          have hij':i<j:=(nLtIff _ _).mp (unshift j i ((nLtIff _ _).mpr hij))
          exact ih ⟨i,hi'⟩ ⟨j,hj'⟩ hij'
  · intro h
    induction l with
    | nil=>exact List.Pairwise.nil
    | cons a l ih=>
      apply List.Pairwise.cons
      · intro b hb
        obtain ⟨j,hj,e⟩:=rotMemGet hb
        have hj':j+1<l.length+1:=(nLtIff _ _).mp (shift l.length j ((nLtIff _ _).mpr hj))
        have h0:0<l.length+1:=(nLtIff _ _).mp (zero l.length)
        have h' := h ⟨0,h0⟩ ⟨j+1,hj'⟩ ((nLtIff _ _).mp (zero j))
        change r a (l.get ⟨j,hj⟩) at h'
        exact e ▸ h'
      · apply ih
        intro i j hij
        have hi':i.val+1<l.length+1:=(nLtIff _ _).mp (shift l.length i.val ((nLtIff _ _).mpr i.isLt))
        have hj':j.val+1<l.length+1:=(nLtIff _ _).mp (shift l.length j.val ((nLtIff _ _).mpr j.isLt))
        have h':i.val+1<j.val+1:=(nLtIff _ _).mp (shift j.val i.val ((nLtIff _ _).mpr hij))
        exact h ⟨i.val+1,hi'⟩ ⟨j.val+1,hj'⟩ h'

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u v
abbrev BasicLEShift := ∀ n m:Nat,NLe n m → NLe (n+1) (m+1)
abbrev BasicLEUnshift := ∀ n m:Nat,NLe (n+1) (m+1) → NLe n m
theorem basicLengthPosPA {α:Type u} (zero:VecZero) (l:List α) (h:l≠[]) : 0<l.length := by
  cases l with
  | nil=>exact False.elim (h rfl)
  | cons a l=>exact (nLtIff _ _).mp (zero l.length)
theorem basicMemGetPA {α:Type u} (shift:VecShift) (zero:VecZero) {a:α} {l:List α} (h:a∈l) : ∃ i:Fin l.length,l.get i=a := by
  induction h with
  | head l=>exact ⟨⟨0,(nLtIff _ _).mp (zero l.length)⟩,rfl⟩
  | tail b h ih=>
    obtain ⟨i,e⟩:=ih
    exact ⟨⟨i.val+1,(nLtIff _ _).mp (shift _ _ ((nLtIff _ _).mpr i.isLt))⟩,e⟩
theorem basicGetMemPA {α:Type u} (unshift:VecUnshift) (l:List α) (i:Fin l.length) : l.get i∈l := by
  induction l with
  | nil=>exact False.elim (Nat.not_lt_zero _ i.isLt)
  | cons a l ih=>
    obtain ⟨i,h⟩:=i
    cases i with
    | zero=>exact List.Mem.head _
    | succ i=>exact List.Mem.tail _ (ih ⟨i,(nLtIff _ _).mp (unshift l.length i ((nLtIff _ _).mpr h))⟩)
theorem basicExistsGetPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (p:α → Prop) :
    (∃ a,a∈l ∧ p a)↔∃ i:Fin l.length,p (l.get i) := by
  constructor
  · intro h;obtain ⟨a,ha,hp⟩:=h
    obtain ⟨i,e⟩:=basicMemGetPA shift zero ha
    exact ⟨i,e.symm ▸ hp⟩
  · intro h;obtain ⟨i,hp⟩:=h
    exact ⟨l.get i,basicGetMemPA unshift l i,hp⟩
theorem basicForallGetPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (p:α → Prop) :
    (∀ a∈l,p a)↔∀ i:Fin l.length,p (l.get i) := by
  constructor
  · intro h i;exact h _ (basicGetMemPA unshift l i)
  · intro h a ha;obtain ⟨i,e⟩:=basicMemGetPA shift zero ha;exact e ▸ h i
theorem basicGetSurjPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) :
    Function.Surjective l.get↔∀ a:α,a∈l := by
  constructor
  · intro h a;obtain ⟨i,e⟩:=h a;exact e ▸ basicGetMemPA unshift l i
  · intro h a;exact basicMemGetPA shift zero (h a)
theorem basicOptSomePA {α:Type u} (shift:VecShift) (zero:VecZero) (l:List α) (n:Nat) (a:α) (h:l.rotGetOpt n=some a) :
    ∃ hn:n<l.length,l.get ⟨n,hn⟩=a := by
  induction l generalizing n with
  | nil=>exact nomatch h
  | cons b l ih=>cases n with
    | zero=>exact ⟨(nLtIff _ _).mp (zero l.length),Option.some.inj h⟩
    | succ n=>
      obtain ⟨hn,e⟩:=ih n h
      exact ⟨(nLtIff _ _).mp (shift l.length n ((nLtIff _ _).mpr hn)),e⟩
theorem basicOptEndPA {α:Type u} (shift:VecShift) (zero:VecZero) (l:List α) : l.rotGetOpt l.length=none := by
  cases e:l.rotGetOpt l.length with
  | none=>rfl
  | some a=>
    obtain ⟨hn,_⟩:= basicOptSomePA shift zero l l.length a e
    exact False.elim (Nat.lt_irrefl _ hn)
theorem basicOptSurjPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) :
    Function.Surjective l.rotGetOpt↔∀ a:α,a∈l := by
  constructor
  · intro h a
    obtain ⟨n,e⟩:=h (some a)
    obtain ⟨hn,v⟩:=basicOptSomePA shift zero l n a e
    exact v ▸ basicGetMemPA unshift l ⟨n,hn⟩
  · intro h o
    cases o with
    | none=>exact ⟨l.length,basicOptEndPA shift zero l⟩
    | some a=>
      obtain ⟨i,e⟩:=basicMemGetPA shift zero (h a)
      exact ⟨i.val,(rotGetSome l i.val i.isLt).trans (congrArg some e)⟩
theorem basicGetTailPA {α:Type u} (shift:VecShift) (l:List α) (i:Nat) (hi:i<l.tail.length) (hj:i+1<l.length) : l.tail.get ⟨i,hi⟩=l.get ⟨i+1,hj⟩ := by
  cases l with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l=>
    have hj':i+1<(a::l).length := (nLtIff _ _).mp (shift l.length i ((nLtIff _ _).mpr hi))
    exact (rfl : l.get ⟨i,hi⟩=(a::l).get ⟨i+1,hj'⟩)
theorem basicGetMemTailPA {α:Type u} (unshift:VecUnshift) (l:List α) (i:Nat) (ne:i≠0) (hi:i<l.length) : l.get ⟨i,hi⟩∈l.tail := by
  cases l with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l=>cases i with
    | zero=>exact False.elim (ne rfl)
    | succ i=>exact basicGetMemPA unshift l ⟨i,(nLtIff _ _).mp (unshift l.length i ((nLtIff _ _).mpr hi))⟩
theorem basicMapLengthCF {α:Type u} {β:Type v} (f:α → β) (l:List α) : (l.map f).length=l.length := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg Nat.succ ih
theorem basicMapReadPA {α:Type u} {β:Type v} (unshift:VecUnshift) (f:α → β) (l:List α) (i:Nat) (h:i<l.length) (hm:i<(l.map f).length) : f (l.get ⟨i,h⟩)=(l.map f).get ⟨i,hm⟩ := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>cases i with
    | zero=>rfl
    | succ i=>
      have h':i<l.length:=(nLtIff _ _).mp (unshift l.length i ((nLtIff _ _).mpr h))
      have hm':i<(l.map f).length:=(nLtIff _ _).mp (unshift (l.map f).length i ((nLtIff _ _).mpr hm))
      exact ih i h' hm'
theorem basicExtGetPA {α:Type u} (shift:VecShift) (zero:VecZero) (l t:List α) (e:l.length=t.length)
    (h:∀ i (hi:i<l.length) (hj:i<t.length),l.get ⟨i,hi⟩=t.get ⟨i,hj⟩) : l=t := by
  induction l generalizing t with
  | nil=>cases t with | nil=>rfl | cons b t=>exact nomatch e
  | cons a l ih=>cases t with
    | nil=>exact nomatch e
    | cons b t=>
      have hh:=h 0 ((nLtIff _ _).mp (zero l.length)) ((nLtIff _ _).mp (zero t.length))
      change a=b at hh
      cases hh
      apply congrArg (List.cons a)
      exact ih t (Nat.succ.inj e) (fun i hi hj=>h (i+1) ((nLtIff _ _).mp (shift l.length i ((nLtIff _ _).mpr hi))) ((nLtIff _ _).mp (shift t.length i ((nLtIff _ _).mpr hj))))
theorem basicMaxSuccPA (s:BasicLEShift) (u:BasicLEUnshift) (n m:Nat) : max (n+1) (m+1)=max n m+1 := by
  rw [Nat.max_def (n:=n+1) (m:=m+1),Nat.max_def (n:=n) (m:=m)]
  by_cases h:n≤m
  · rw [if_pos h,if_pos ((nLeIff _ _).mp (s n m ((nLeIff _ _).mpr h)))]
  · rw [if_neg h,if_neg (fun h'=>h ((nLeIff _ _).mp (u n m ((nLeIff _ _).mpr h'))))]
theorem basicMaxLELeftCF (n m:Nat) : n≤max n m := by
  rw [Nat.max_def]
  by_cases h:n≤m
  · rw [if_pos h];exact h
  · rw [if_neg h]
theorem basicMaxLERightCF (n m:Nat) : m≤max n m := by
  rw [Nat.max_def]
  by_cases h:n≤m
  · rw [if_pos h]
  · rw [if_neg h]
    exact (Nat.le_total n m).elim (fun e=>False.elim (h e)) id
theorem basicExtOptPA {α:Type u} (shift:VecShift) (zero:VecZero) (s:BasicLEShift) (u:BasicLEUnshift) (l t:List α)
    (h:∀ i, i<max l.length t.length → l.rotGetOpt i=t.rotGetOpt i) : l=t := by
  induction l generalizing t with
  | nil=>cases t with
    | nil=>rfl
    | cons b t=>
      have e:=h 0 (Nat.lt_of_lt_of_le ((nLtIff _ _).mp (zero t.length)) (basicMaxLERightCF 0 (t.length+1)))
      exact nomatch e
  | cons a l ih=>cases t with
    | nil=>
      have e:=h 0 (Nat.lt_of_lt_of_le ((nLtIff _ _).mp (zero l.length)) (basicMaxLELeftCF (l.length+1) 0))
      exact nomatch e
    | cons b t=>
      have e:=h 0 (Nat.lt_of_lt_of_le ((nLtIff _ _).mp (zero l.length)) (basicMaxLELeftCF (l.length+1) (t.length+1)))
      have e':a=b:=Option.some.inj e
      cases e'
      apply congrArg (List.cons a)
      apply ih t
      intro i hi
      have h':i+1<max (l.length+1) (t.length+1):=by
        rw [basicMaxSuccPA s u]
        exact (nLtIff _ _).mp (shift _ _ ((nLtIff _ _).mpr hi))
      exact h (i+1) h'
theorem basicOptGetProofCF {α:Type u} (l:List α) (i:Fin l.length) : (l.rotGetOpt i.val).isSome=true := by rw [rotGetSome l i.val i.isLt];rfl
theorem basicOptionSomeGetCF {α:Type u} (o:Option α) (h:o.isSome=true) : o=some (o.get h) := by
  cases o with
  | none=>exact Bool.noConfusion h
  | some a=>rfl
theorem basicOptGetPA {α:Type u} (shift:VecShift) (zero:VecZero) (l:List α) (i:Fin l.length) :
    l.get i=(l.rotGetOpt i.val).get (basicOptGetProofCF l i) := by
  have e:=basicOptionSomeGetCF (l.rotGetOpt i.val) (basicOptGetProofCF l i)
  obtain ⟨hi,he⟩:=basicOptSomePA shift zero l i.val _ e
  exact he
theorem basicLengthOnePA {α:Type u} (zero:VecZero) (shift:VecShift) (l:List α) (h:l.length=1) :
    l=[l.get ⟨0,show 0<l.length from h.symm ▸ (nLtIff _ _).mp (zero 0)⟩] := by
  cases l with
  | nil=>exact nomatch h
  | cons a l=>cases l with
    | nil=>rfl
    | cons b t=>
      have h':1<(a::b::t).length := (nLtIff _ _).mp (shift (t.length+1) 0 (zero t.length))
      exact False.elim (Nat.lt_irrefl 1 (h ▸ h'))
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u v
theorem basicNonemptyLenCF {α:Type u} (l:List α) (h:l≠[]) : 0<l.length := by
  cases l with | nil=>exact False.elim (h rfl) | cons a l=>exact Nat.succ_pos _
theorem basicLastBoundCF {α:Type u} (l:List α) (h:l≠[]) : l.length-1<l.length := by
  cases l with | nil=>exact False.elim (h rfl) | cons a l=>exact Nat.lt_succ_self _
theorem basicLastNeCF {α:Type u} (l:List α) (h:l.length-1<l.length) : l≠[] := fun e=>Nat.not_lt_zero _ (e ▸ h)
theorem basicLastReadPA {α:Type u} (unshift:VecUnshift) (l:List α) (h:l.length-1<l.length) : l.get ⟨l.length-1,h⟩=l.getLast (basicLastNeCF l h) := by
  induction l with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>cases l with
    | nil=>rfl
    | cons b l=>
      have h':(b::l).length-1<(b::l).length:=(nLtIff _ _).mp (unshift (l.length+1) l.length ((nLtIff _ _).mpr h))
      exact ih h'
theorem basicLastOptCF {α:Type u} (l:List α) (h:l≠[]) : l.getLast?=some (l.getLast h) := by
  cases l with | nil=>exact False.elim (h rfl) | cons a l=>rfl
theorem basicLastOptReadPA {α:Type u} (unshift:VecUnshift) (l:List α) (h:l≠[]) : l.getLast?=l.rotGetOpt (l.length-1) := by
  have hi:=basicLastBoundCF l h
  exact (basicLastOptCF l h).trans ((congrArg some (basicLastReadPA unshift l hi).symm).trans (rotGetSome l _ hi).symm)
theorem basicHeadReadPA {α:Type u} (zero:VecZero) (l:List α) (h:l≠[]) : l.head h=l.get ⟨0,basicNonemptyLenCF l h⟩ := by
  have hi:=basicLengthPosPA zero l h
  cases l with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l=>rfl
theorem basicSetLengthCF {α:Type u} (l:List α) (i:Nat) (a:α) : (l.set i a).length=l.length := by
  induction l generalizing i with
  | nil=>cases i <;> rfl
  | cons b l ih=>cases i with
    | zero=>rfl
    | succ i=>exact congrArg Nat.succ (ih i)
theorem basicSetReadPA {α:Type u} (unshift:VecUnshift) (l:List α) (i j:Nat) (h:i≠j) (a:α) (hj:j<(l.set i a).length) :
    (l.set i a).get ⟨j,hj⟩=l.get ⟨j,basicSetLengthCF l i a ▸ hj⟩ := by
  induction l generalizing i j with
  | nil=>exact False.elim (Nat.not_lt_zero _ (basicSetLengthCF [] i a ▸ hj))
  | cons b l ih=>cases i with
    | zero=>cases j with
      | zero=>exact False.elim (h rfl)
      | succ j=>rfl
    | succ i=>cases j with
      | zero=>rfl
      | succ j=>
        have hj':j<(l.set i a).length:=(nLtIff _ _).mp (unshift (l.set i a).length j ((nLtIff _ _).mpr hj))
        exact ih i j (fun e=>h (congrArg Nat.succ e)) hj'
theorem basicPmapLengthCF {α:Type u} {β:Type v} {P:α → Prop} (f:∀ a,P a → β) (l:List α) (H:∀ a,a∈l → P a) : (l.pmap f H).length=l.length := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg Nat.succ (ih _)
theorem basicAttachLenCF {α:Type u} (l:List α) : l.attach.length=l.length := basicPmapLengthCF (fun a h=>(⟨a,h⟩:{x // x∈l})) l (fun _ h=>h)
theorem basicPmapValReadPA {α:Type u} {P:α → Prop} (unshift:VecUnshift) (l:List α) (H:∀ a,a∈l → P a) (i:Nat)
    (hi:i<(l.pmap (fun a h=>(⟨a,h⟩:Subtype P)) H).length) (hj:i<l.length) : ((l.pmap (fun a h=>(⟨a,h⟩:Subtype P)) H).get ⟨i,hi⟩).val=l.get ⟨i,hj⟩ := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hj)
  | cons a l ih=>cases i with
    | zero=>rfl
    | succ i=>
      have hi':i<(l.pmap (fun a h=>(⟨a,h⟩:Subtype P)) (fun a h=>H a (List.Mem.tail _ h))).length := (nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hi))
      have hj':i<l.length:=(nLtIff _ _).mp (unshift l.length i ((nLtIff _ _).mpr hj))
      exact ih _ i hi' hj'
theorem basicAttachReadPA {α:Type u} (unshift:VecUnshift) (l:List α) (i:Fin l.attach.length) : (l.attach.get i).val=l.get ⟨i.val,basicAttachLenCF l ▸ i.isLt⟩ :=
  basicPmapValReadPA unshift l (fun _ h=>h) i.val i.isLt (basicAttachLenCF l ▸ i.isLt)
theorem basicLastOptExactPA {α:Type u} (unshift:VecUnshift) (l:List α) (h:l≠[]) : l.getLast?=some (l.getLast h) :=
  (basicLastOptReadPA unshift l h).trans ((rotGetSome l _ (basicLastBoundCF l h)).trans (congrArg some (basicLastReadPA unshift l (basicLastBoundCF l h))))
theorem basicLastOptMemPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (a:α) (h:a∈l.getLast?) : ∃ hn:l≠[],a=l.getLast hn := by
  cases l with
  | nil=>exact nomatch h
  | cons b l=>
    have hn:b::l≠[]:=fun h=>nomatch h
    have he : (b::l).getLast?=some a:=h
    have e: (b::l).rotGetOpt ((b::l).length-1)=some a:=(basicLastOptReadPA unshift (b::l) hn).symm.trans he
    obtain ⟨hi,hr⟩:=basicOptSomePA shift zero (b::l) _ a e
    exact ⟨hn,hr.symm.trans (basicLastReadPA unshift (b::l) hi)⟩
theorem basicLastOptConsPA {α:Type u} (unshift:VecUnshift) (l:List α) (x y:α) (h:x∈l.getLast?) : x∈(y::l).getLast? := by
  cases l with
  | nil=>exact nomatch h
  | cons a l=>
    have hn:a::l≠[]:=fun h=>nomatch h
    have hn':y::a::l≠[]:=fun h=>nomatch h
    have e: (y::a::l).getLast?=(a::l).getLast?:=
      (basicLastOptReadPA unshift (y::a::l) hn').trans (basicLastOptReadPA unshift (a::l) hn).symm
    exact e.symm ▸ h
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u
theorem rotAppendNil {α:Type u} (l:List α) : l++[]=l := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih

theorem rotAppendAssoc {α:Type u} (l r t:List α) : (l++r)++t=l++(r++t) := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih

theorem rotReverseAux {α:Type u} (l r t:List α) : l.reverseAux (r++t)=l.reverseAux r++t := by
  induction l generalizing r with | nil=>rfl | cons a l ih=>exact ih (a::r)

theorem rotReverseCons {α:Type u} (a:α) (l:List α) : (a::l).reverse=l.reverse++[a] := rotReverseAux l [] [a]

theorem rotAppendLen {α:Type u} (l r:List α) : (l++r).length=l.length+r.length := by
  induction l with
  | nil=>exact (Nat.zero_add _).symm
  | cons a l ih=>exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

theorem rotGetAppendLeft {α:Type u} (l r:List α) (i:Nat) (h:i<l.length) : (l++r).rotGetOpt i=l.rotGetOpt i := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>
    cases i with
    | zero=>rfl
    | succ i=>exact ih i (Nat.lt_of_succ_lt_succ h)

theorem rotGetAppendAt {α:Type u} (l r:List α) (j:Nat) : (l++r).rotGetOpt (l.length+j)=r.rotGetOpt j := by
  induction l with
  | nil=>change r.rotGetOpt (0+j)=r.rotGetOpt j; rw [Nat.zero_add]
  | cons a l ih=>
    change (a::(l++r)).rotGetOpt (l.length.succ+j)=r.rotGetOpt j
    rw [Nat.succ_add]
    exact ih

theorem undo (x z : Nat) : x+z-x=z := by
  induction x with
  | zero => exact Nat.zero_add z
  | succ x ih => exact (congrArg (fun a => a-x.succ) (Nat.succ_add x z)).trans ((Nat.succ_sub_succ (x+z) x).trans ih)

theorem readSub {a b z : Nat} (h : a+z=b) : z=b-a := (undo a z).symm.trans (congrArg (fun w => w-a) h)

theorem addSub {x y : Nat} (h : x≤y) : x+(y-x)=y := by
  obtain ⟨z,e⟩ := Nat.le.dest h
  exact (congrArg (fun v => x+v) (readSub e)).symm.trans e

theorem rotRevAuxLen {α:Type u} (l r:List α) : (l.reverseAux r).length=l.length+r.length := by
  induction l generalizing r with
  | nil=>exact (Nat.zero_add _).symm
  | cons a l ih=>exact (ih (a::r)).trans (Nat.succ_add _ _).symm

theorem rotRevLen {α:Type u} (l:List α) : l.reverse.length=l.length := rotRevAuxLen l []

theorem rotCompWitness (i m:Nat) (hi:i<m) : i+(m-(i+1))+1=m := by
  exact (Nat.add_right_comm i (m-(i+1)) 1).trans (addSub hi)

theorem rotRevGet {α:Type u} (l:List α) (i j:Nat) (e:i+j+1=l.length) : l.reverse.rotGetOpt i=l.rotGetOpt j := by
  induction l generalizing i j with
  | nil=>exact False.elim (Nat.noConfusion e)
  | cons a l ih=>
    cases j with
    | zero=>
      have h:i=l.length:=Nat.succ.inj e
      rw [rotReverseCons,h,←rotRevLen l]
      exact rotGetAppendAt l.reverse [a] 0
    | succ j=>
      have h:i+j+1=l.length:=Nat.succ.inj e
      have hi:i<l.length:=Eq.mpr (congrArg (fun z=>i<z) h.symm) (Nat.succ_le_succ (Nat.le_add_right i j))
      have hr:i<l.reverse.length:=(rotRevLen l).symm ▸ hi
      rw [rotReverseCons,rotGetAppendLeft _ _ _ hr]
      exact ih i j h

abbrev VecComplement := ∀ n i j,i+j+1=n → NLt j n

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u v
abbrev BasicOutside := ∀ n i:Nat,(NLt i n → False) → NLe n i
theorem basicAppendMemPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (l t:List α) (a:α) :
    a∈l++t↔a∈l ∨ a∈t := by
  constructor
  · intro h
    obtain ⟨i,e⟩:=basicMemGetPA shift zero h
    have ro : (l++t).rotGetOpt i.val=some a:=(rotGetSome (l++t) i.val i.isLt).trans (congrArg some e)
    by_cases hi:i.val<l.length
    · have re:l.rotGetOpt i.val=some a:=(rotGetAppendLeft l t i.val hi).symm.trans ro
      obtain ⟨hn,hget⟩:=basicOptSomePA shift zero l i.val a re
      exact Or.inl (hget ▸ basicGetMemPA unshift l ⟨i.val,hn⟩)
    · have hle:l.length≤i.val:=(nLeIff _ _).mp (outside _ _ (fun h=>hi ((nLtIff _ _).mp h)))
      obtain ⟨j,ej⟩:=Nat.le.dest hle
      have re:t.rotGetOpt j=some a:=(rotGetAppendAt l t j).symm.trans (ej.symm ▸ ro)
      obtain ⟨hn,hget⟩:=basicOptSomePA shift zero t j a re
      exact Or.inr (hget ▸ basicGetMemPA unshift t ⟨j,hn⟩)
  · intro h
    cases h with
    | inl h=>
      obtain ⟨i,e⟩:=basicMemGetPA shift zero h
      have re:(l++t).rotGetOpt i.val=some a:=(rotGetAppendLeft l t i.val i.isLt).trans ((rotGetSome l _ i.isLt).trans (congrArg some e))
      obtain ⟨hn,hr⟩:=basicOptSomePA shift zero (l++t) _ a re
      exact hr ▸ basicGetMemPA unshift (l++t) ⟨_,hn⟩
    | inr h=>
      obtain ⟨i,e⟩:=basicMemGetPA shift zero h
      have re:(l++t).rotGetOpt (l.length+i.val)=some a:=(rotGetAppendAt l t i.val).trans ((rotGetSome t _ i.isLt).trans (congrArg some e))
      obtain ⟨hn,hr⟩:=basicOptSomePA shift zero (l++t) _ a re
      exact hr ▸ basicGetMemPA unshift (l++t) ⟨_,hn⟩
theorem basicConsMemPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (a b:α) (l:List α) :
    a∈b::l↔a=b ∨ a∈l := by
  constructor
  · intro h
    obtain ⟨i,e⟩:=basicMemGetPA shift zero h
    obtain ⟨k,hk⟩:=i
    cases k with
    | zero=>exact Or.inl e.symm
    | succ k=>
      have hi:k<l.length:=(nLtIff _ _).mp (unshift l.length k ((nLtIff _ _).mpr hk))
      exact Or.inr (e ▸ basicGetMemPA unshift l ⟨k,hi⟩)
  · intro h
    cases h with
    | inl h=>exact h.symm ▸ basicGetMemPA unshift (b::l) ⟨0,(nLtIff _ _).mp (zero l.length)⟩
    | inr h=>
      obtain ⟨i,e⟩:=basicMemGetPA shift zero h
      have hi:i.val+1<(b::l).length:=(nLtIff _ _).mp (shift l.length i.val ((nLtIff _ _).mpr i.isLt))
      exact e ▸ basicGetMemPA unshift (b::l) ⟨i.val+1,hi⟩
theorem basicSingletonMemPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (a b:α) : a∈[b]↔a=b := by
  have h:=basicConsMemPA shift unshift zero a b []
  exact ⟨fun hm=>(h.mp hm).elim id (fun h=>nomatch h),fun h'=>h.mpr (Or.inl h')⟩
theorem basicConsExistsPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (p:α → Prop) (a:α) (l:List α) : (∃ x,x∈a::l ∧ p x)↔p a ∨ ∃ x,x∈l ∧ p x := by
  constructor
  · intro h;obtain ⟨x,hx,hp⟩:=h
    cases (basicConsMemPA shift unshift zero x a l).mp hx with
    | inl e=>exact Or.inl (e ▸ hp)
    | inr e=>exact Or.inr ⟨x,e,hp⟩
  · intro h
    cases h with
    | inl h=>exact ⟨a,(basicConsMemPA shift unshift zero a a l).mpr (Or.inl rfl),h⟩
    | inr h=>obtain ⟨x,hx,hp⟩:=h;exact ⟨x,(basicConsMemPA shift unshift zero x a l).mpr (Or.inr hx),hp⟩
theorem basicMapMemPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α → β) (l:List α) (b:β) :
    b∈l.map f↔∃ a,a∈l ∧ f a=b := by
  constructor
  · intro h
    obtain ⟨i,e⟩:=basicMemGetPA shift zero h
    have hi:i.val<l.length:=basicMapLengthCF f l ▸ i.isLt
    exact ⟨l.get ⟨i.val,hi⟩,basicGetMemPA unshift l ⟨i.val,hi⟩,(basicMapReadPA unshift f l i.val hi i.isLt).trans e⟩
  · intro h;obtain ⟨a,ha,e⟩:=h
    obtain ⟨i,eq⟩:=basicMemGetPA shift zero ha
    have hi:i.val<(l.map f).length:=(basicMapLengthCF f l).symm ▸ i.isLt
    have ef:= (basicMapReadPA unshift f l i.val i.isLt hi).symm.trans ((congrArg f eq).trans e)
    exact ef ▸ basicGetMemPA unshift (l.map f) ⟨i.val,hi⟩
theorem basicMapMemInjPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α → β) (inj:Function.Injective f) (l:List α) (a:α) : f a∈l.map f↔a∈l := by
  constructor
  · intro h;obtain ⟨b,hb,e⟩:=(basicMapMemPA shift unshift zero f l (f a)).mp h
    exact inj e ▸ hb
  · intro h;exact (basicMapMemPA shift unshift zero f l (f a)).mpr ⟨a,h,rfl⟩
theorem basicMapMemInvPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α → α) (inv:Function.Involutive f) (l:List α) (a:α) : a∈l.map f↔f a∈l := by
  constructor
  · intro h
    obtain ⟨b,hb,e⟩:=(basicMapMemPA shift unshift zero f l a).mp h
    exact ((inv b).symm.trans (congrArg f e)) ▸ hb
  · intro h;exact (basicMapMemPA shift unshift zero f l a).mpr ⟨f a,h,inv a⟩
theorem basicNatAddRightCancelCF (n m k:Nat) (h:n+k=m+k) : n=m := by
  induction k with
  | zero=>exact h
  | succ k ih=>exact ih (Nat.succ.inj h)
theorem basicNatAddLeftCancelCF (n m k:Nat) (h:k+n=k+m) : n=m := basicNatAddRightCancelCF n m k ((Nat.add_comm n k).trans (h.trans (Nat.add_comm k m)))
theorem basicAppendLeftInjPA {α:Type u} (shift:VecShift) (zero:VecZero) (t l r:List α) (e:l++t=r++t) : l=r := by
  have el : l.length+t.length=r.length+t.length:=(rotAppendLen l t).symm.trans ((congrArg List.length e).trans (rotAppendLen r t))
  have hlen : l.length=r.length:=basicNatAddRightCancelCF _ _ _ el
  apply basicExtGetPA shift zero l r hlen
  intro i hi hj
  apply Option.some.inj
  rw [←rotGetSome l i hi,←rotGetSome r i hj,←rotGetAppendLeft l t i hi,←rotGetAppendLeft r t i hj,e]
theorem basicAppendRightInjPA {α:Type u} (shift:VecShift) (zero:VecZero) (s l r:List α) (e:s++l=s++r) : l=r := by
  have el:s.length+l.length=s.length+r.length:=(rotAppendLen s l).symm.trans ((congrArg List.length e).trans (rotAppendLen s r))
  have hlen:l.length=r.length:=basicNatAddLeftCancelCF _ _ _ el
  apply basicExtGetPA shift zero l r hlen
  intro i hi hj
  apply Option.some.inj
  rw [←rotGetSome l i hi,←rotGetSome r i hj,←rotGetAppendAt s l i,←rotGetAppendAt s r i,e]
theorem basicSeparatorPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (l t r s:List α) (a b:α) (hl:b∉l) (hr:b∉r) (h:l++a::r=t++b::s) :
    l=t ∧ a=b ∧ r=s := by
  induction l generalizing t with
  | nil=>cases t with
    | nil=>
      change a::r=b::s at h
      cases h
      exact ⟨rfl,rfl,rfl⟩
    | cons x t=>
      have hm:b∈t++b::s:=(basicAppendMemPA shift unshift zero outside t (b::s) b).mpr (Or.inr (List.Mem.head _))
      have er:r=t++b::s:=List.cons.inj h |>.2
      exact False.elim (hr (er.symm ▸ hm))
  | cons x l ih=>cases t with
    | nil=>
      have ex:x=b:=List.cons.inj h |>.1
      exact False.elim (hl (ex ▸ List.Mem.head _))
    | cons y t=>
      have ex:x=y:=List.cons.inj h |>.1
      cases ex
      have et:l++a::r=t++b::s:=List.cons.inj h |>.2
      obtain ⟨el,ea,er⟩:=ih t (fun hm=>hl (List.Mem.tail _ hm)) et
      exact ⟨congrArg (List.cons x) el,ea,er⟩
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u
theorem ofFnSplitFuel (m : Nat) (hm : 0<m) (fuel n : Nat) (hn : n<fuel) :
    m * Nat.div.go m hm fuel n hn + Nat.modCore.go m hm fuel n hn = n := by
  induction fuel generalizing n with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ k ih =>
    rw [Nat.div.go,Nat.modCore.go]
    by_cases h : m≤n
    · rw [dif_pos h,dif_pos h,Nat.mul_succ,Nat.add_comm (_ * _),Nat.add_assoc]
      exact (congrArg (fun r => m+r) (ih _ (Nat.div_rec_fuel_lemma hm h hn))).trans (addSub h)
    · rw [dif_neg h,dif_neg h]; exact Nat.zero_add _

theorem ofFnSplitCore {m : Nat} (hm : 0<m) (n : Nat) : m*(n/m)+Nat.modCore n m=n := by
  change m*Nat.div n m+Nat.modCore n m=n
  unfold Nat.div Nat.modCore
  rw [dif_pos hm,dif_pos hm]
  exact ofFnSplitFuel m hm _ n _

theorem ofFnRemSmall {m n : Nat} (h : n<m) : Nat.modCore n m=n := by
  have hm : 0<m := Nat.lt_of_le_of_lt (Nat.zero_le n) h
  unfold Nat.modCore
  rw [dif_pos hm,Nat.modCore.go,dif_neg (Nat.not_le_of_lt h)]

theorem ofFnSplitNat {m : Nat} (hm : 0<m) (n : Nat) : m*(n/m)+n%m=n := by
  have e : n%m=Nat.modCore n m := by
    cases n with
    | zero => exact (ofFnRemSmall hm).symm
    | succ n =>
      change (if m≤n.succ then Nat.modCore n.succ m else n.succ)=_
      by_cases h : m≤n.succ
      · exact if_pos h
      · exact (if_neg h).trans (ofFnRemSmall (Nat.lt_of_not_ge h)).symm
  exact (congrArg (fun r => m*(n/m)+r) e).trans (ofFnSplitCore hm n)

theorem ofFnModMulAddCF (m k j:Nat) (h:j<m) : (k*m+j)%m=j := by
  let x:=k*m+j
  let q:=x/m
  let r:=x%m
  have hm:0<m:=Nat.lt_of_le_of_lt (Nat.zero_le j) h
  have hr:r<m:=Nat.mod_lt x hm
  have e:m*q+r=m*k+j:=(ofFnSplitNat hm x).trans (congrArg (fun v=>v+j) (Nat.mul_comm k m))
  have hq:q=k:=Nat.le_antisymm (Nat.le_of_not_gt (fun hlt=>by
    have h1:m*(k+1)≤m*q:=Nat.mul_le_mul_left m (Nat.succ_le_of_lt hlt)
    have h2:m*q≤m*k+j:=Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq e)
    have h3:m*k+j<m*(k+1):=(Nat.add_lt_add_left h _).trans_eq (Nat.mul_succ m k).symm
    exact Nat.not_lt_of_ge (Nat.le_trans h1 h2) h3))
    (Nat.le_of_not_gt (fun hlt=>by
      have h1:m*(q+1)≤m*k:=Nat.mul_le_mul_left m (Nat.succ_le_of_lt hlt)
      have h2:m*k≤m*q+r:=Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq e.symm)
      have h3:m*q+r<m*(q+1):=(Nat.add_lt_add_left hr _).trans_eq (Nat.mul_succ m q).symm
      exact Nat.not_lt_of_ge (Nat.le_trans h1 h2) h3))
  rw [hq] at e
  exact (undo (m*k) r).symm.trans ((congrArg (fun z=>z-m*k) e).trans (undo (m*k) j))
theorem periodShiftBoundPA (shift:VecShift) (unshift:VecUnshift) (_zero:VecZero) (i p n:Nat) :
    i<n-p ↔ i+p<n := by
  induction p generalizing n with
  | zero=>rfl
  | succ p ih=>
    cases n with
    | zero=>
      constructor
      · intro h
        rw [Nat.zero_sub] at h
        exact False.elim (Nat.not_lt_zero _ h)
      · intro h;exact False.elim (Nat.not_lt_zero _ h)
    | succ n=>
      rw [Nat.succ_sub_succ_eq_sub, Nat.add_succ]
      exact ⟨fun h=>(nLtIff _ _).mp (shift n (i+p) ((nLtIff _ _).mpr ((ih n).mp h))),fun h=>(ih n).mpr ((nLtIff _ _).mp (unshift n (i+p) ((nLtIff _ _).mpr h)))⟩
theorem periodPrefixReadPA {α:Type u} (shift:VecShift) (_unshift:VecUnshift) (zero:VecZero) (l r:List α) :
    l.IsPrefix r ↔ (∀ i, i<l.length  →  l.rotGetOpt i=r.rotGetOpt i) := by
  constructor
  · intro h i hi
    obtain ⟨t,e⟩:=h
    rw [←e,rotGetAppendLeft l t i hi]
  · induction l generalizing r with
    | nil=>intro _;exact ⟨r,rfl⟩
    | cons a l ih=>
      intro h
      have h0:=h 0 ((nLtIff _ _).mp (zero l.length))
      cases r with
      | nil=>nomatch h0
      | cons b r=>
        have e:a=b:=Option.some.inj h0
        subst b
        obtain ⟨t,e⟩:=ih r (fun i hi=>h (i+1) ((nLtIff _ _).mp (shift l.length i ((nLtIff _ _).mpr hi))))
        exact ⟨t,congrArg (List.cons a) e⟩
theorem periodPrefixCancelCF {α:Type u} (s l r:List α) : (s++l).IsPrefix (s++r)↔l.IsPrefix r := by
  constructor
  · intro h
    obtain ⟨t,e⟩:=h
    refine ⟨t,?_⟩
    rw [rotAppendAssoc] at e
    induction s with
    | nil=>exact e
    | cons a s ih=>exact ih (List.cons.inj e).2
  · intro h
    obtain ⟨t,e⟩:=h
    exact ⟨t,(rotAppendAssoc s l t).trans (congrArg (fun x=>s++x) e)⟩
theorem periodDropPrefixCF {α:Type u} (w:List α) (p:Nat) : w.HasPeriod p↔(w.drop p).IsPrefix w := by
  unfold List.HasPeriod
  have h:=periodPrefixCancelCF (w.take p) (w.drop p) w
  rw [List.take_append_drop] at h
  exact h
theorem periodDropReadCF {α:Type u} (w:List α) (p i:Nat) : (w.drop p).rotGetOpt i=w.rotGetOpt (p+i) := by
  induction p generalizing w with
  | zero=>exact congrArg w.rotGetOpt (Nat.zero_add i).symm
  | succ p ih=>
    cases w with
    | nil=>cases i <;> rfl
    | cons a w=>
      rw [Nat.succ_add]
      exact ih w
theorem periodIndexPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (w:List α) (p:Nat) :
    w.HasPeriod p↔∀ i, i+p<w.length → w.rotGetOpt i=w.rotGetOpt (i+p) := by
  constructor
  · intro h i hi
    have q:=(periodPrefixReadPA shift unshift zero _ _).mp ((periodDropPrefixCF w p).mp h)
    have hb:i<(w.drop p).length:=by rw [List.length_drop];exact (periodShiftBoundPA shift unshift zero i p w.length).mpr hi
    exact (q i hb).symm.trans ((periodDropReadCF w p i).trans (congrArg w.rotGetOpt (Nat.add_comm p i)))
  · intro h
    apply (periodDropPrefixCF w p).mpr
    apply (periodPrefixReadPA shift unshift zero _ _).mpr
    intro i hi
    have hb:i+p<w.length:=(periodShiftBoundPA shift unshift zero i p w.length).mp (by rw [← List.length_drop];exact hi)
    exact ((periodDropReadCF w p i).trans (congrArg w.rotGetOpt (Nat.add_comm p i))).trans (h i hb).symm
theorem periodIndexSubPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (w:List α) (p:Nat) :
    w.HasPeriod p↔∀ i, i<w.length-p → w.rotGetOpt i=w.rotGetOpt (i+p) := by
  have e:=periodIndexPA shift unshift zero w p
  exact ⟨fun h i hi=>e.mp h i ((periodShiftBoundPA shift unshift zero i p _).mp hi),fun h=>e.mpr (fun i hi=>h i ((periodShiftBoundPA shift unshift zero i p _).mpr hi))⟩
theorem periodLargePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (w:List α) (p:Nat) (h:w.length≤p) :
    w.HasPeriod p := by
  apply (periodIndexPA shift unshift zero w p).mpr
  intro i hi
  exact False.elim (Nat.not_lt_of_ge (Nat.le_trans h (Nat.le_add_left p i)) hi)
theorem periodFactorPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l w r:List α) (p:Nat)
    (h:(l++w++r).HasPeriod p) : w.HasPeriod p := by
  apply (periodIndexPA shift unshift zero w p).mpr
  intro i hi
  have hi0:i<w.length:=Nat.lt_of_le_of_lt (Nat.le_add_right i p) hi
  rw [rotAppendAssoc] at h
  have hread:∀ j, j<w.length → (l++(w++r)).rotGetOpt (l.length+j)=w.rotGetOpt j:=fun j hj=>(rotGetAppendAt l (w++r) j).trans (rotGetAppendLeft w r j hj)
  have hh:l.length+i+p<(l++(w++r)).length:=by
    rw [rotAppendLen,rotAppendLen,Nat.add_assoc]
    exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le hi (Nat.le_add_right w.length r.length)) _
  have e:=(periodIndexPA shift unshift zero _ p).mp h (l.length+i) hh
  rw [Nat.add_assoc,hread i hi0,hread (i+p) hi] at e
  exact e
theorem periodDropAddPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (w:List α) (q k:Nat)
    (h:w.HasPeriod q) (g:w.HasPeriod (k+q)) : (w.drop q).HasPeriod k := by
  apply (periodIndexPA shift unshift zero _ k).mpr
  intro i hi
  have hbound:i+k+q<w.length:=(periodShiftBoundPA shift unshift zero (i+k) q _).mp (by rw [← List.length_drop];exact hi)
  have e1:i+q<w.length:=Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_add_right i k) q) hbound
  have e2:i+(k+q)<w.length:=Nat.add_assoc i k q ▸ hbound
  rw [periodDropReadCF,periodDropReadCF,Nat.add_comm q i,Nat.add_comm q (i+k)]
  exact ((periodIndexPA shift unshift zero w q).mp h i e1).symm.trans (((periodIndexPA shift unshift zero w (k+q)).mp g i e2).trans (congrArg w.rotGetOpt (Nat.add_assoc i k q).symm))

theorem periodModZeroCF (i:Nat) : i % 0=i := by
  cases i with
  | zero=>rfl
  | succ i=>
    change (if 0≤i+1 then Nat.modCore (i+1) 0 else i+1)=i+1
    rw [if_pos (Nat.zero_le _),Nat.modCore,dif_neg (Nat.lt_irrefl 0)]
theorem periodAddMulCF (a b p:Nat) : (a+b)*p=a*p+b*p := by
  induction b with
  | zero=>exact (congrArg (fun x=>x*p) (Nat.add_zero a)).trans ((congrArg (fun x=>a*p+x) (Nat.zero_mul p)).trans (Nat.add_zero _)).symm
  | succ b ih=>rw [Nat.add_succ,Nat.succ_mul,ih,Nat.succ_mul,Nat.add_assoc]
theorem periodModShiftCF (p i k:Nat) (hp:0<p) : (i+k*p)%p=i%p := by
  have h:=ofFnSplitNat hp i
  have e:i+k*p=(i/p+k)*p+i%p:=by
    rw [periodAddMulCF,Nat.mul_comm (i/p) p]
    have q:=h.symm
    calc
      i+k*p=(p*(i/p)+i%p)+k*p:=congrArg (fun z=>z+k*p) q
      _=p*(i/p)+k*p+i%p:=by rw [Nat.add_assoc,Nat.add_comm (i%p),←Nat.add_assoc]
  exact (congrArg (fun x=>x%p) e).trans (ofFnModMulAddCF p (i/p+k) (i%p) (Nat.mod_lt _ hp))
theorem periodRepeatReadPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (w:List α) (p:Nat) (h:w.HasPeriod p) (k j:Nat) :
    k*p+j<w.length  →  w.rotGetOpt j=w.rotGetOpt (k*p+j) := by
  induction k with
  | zero=>intro _;rw [Nat.zero_mul,Nat.zero_add]
  | succ k ih=>
    intro hi
    have e:(k+1)*p+j=k*p+j+p:=by rw [Nat.succ_mul,Nat.add_assoc,Nat.add_comm p j,←Nat.add_assoc]
    rw [e] at hi ⊢
    exact (ih (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hi)).trans ((periodIndexPA shift unshift zero w p).mp h (k*p+j) hi)
theorem periodModReadPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (w:List α) (p i:Nat) (h:w.HasPeriod p) (hi:i<w.length) :
    w.rotGetOpt (i%p)=w.rotGetOpt i := by
  cases p with
  | zero=>rw [periodModZeroCF]
  | succ p=>
    have e:(i/(p+1))*(p+1)+i%(p+1)=i:=(congrArg (fun x=>x+i%(p+1)) (Nat.mul_comm _ _)).trans (ofFnSplitNat (Nat.succ_pos p) i)
    have ht:=periodRepeatReadPA shift unshift zero w (p+1) h (i/(p+1)) (i%(p+1)) (e.symm ▸ hi)
    exact ht.trans (congrArg w.rotGetOpt e)
theorem periodModIffPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (w:List α) (p:Nat) :
    w.HasPeriod p↔∀ i,i<w.length → w.rotGetOpt i=w.rotGetOpt (i%p) := by
  constructor
  · intro h i hi;exact (periodModReadPA shift unshift zero w p i h hi).symm
  · intro h
    apply (periodIndexPA shift unshift zero w p).mpr
    intro i hi
    cases p with
    | zero=>rfl
    | succ p=>
      have e:(i+(p+1))%(p+1)=i%(p+1):=by
        have ht:=periodModShiftCF (p+1) i 1 (Nat.succ_pos p)
        rw [Nat.one_mul] at ht
        exact ht
      exact (h i (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hi)).trans ((congrArg w.rotGetOpt e.symm).trans (h (i+(p+1)) hi).symm)

theorem periodTakeLenCF {α:Type u} (w:List α) (n:Nat) (h:n≤w.length) : (w.take n).length=n := by
  induction n generalizing w with
  | zero=>rfl
  | succ n ih=>
    cases w with
    | nil=>exact False.elim (Nat.not_succ_le_zero _ h)
    | cons a w=>exact congrArg Nat.succ (ih w (Nat.le_of_succ_le_succ h))
theorem periodTakeReadPA {α:Type u} (_shift:VecShift) (unshift:VecUnshift) (_zero:VecZero) (w:List α) (n i:Nat) (hn:n≤w.length) (hi:i<n) :
    (w.take n).rotGetOpt i=w.rotGetOpt i := by
  induction n generalizing w i with
  | zero=>exact False.elim (Nat.not_lt_zero _ hi)
  | succ n ih=>
    cases w with
    | nil=>exact False.elim (Nat.not_succ_le_zero _ hn)
    | cons a w=>
      cases i with
      | zero=>rfl
      | succ i=>exact ih w i (Nat.le_of_succ_le_succ hn) ((nLtIff _ _).mp (unshift n i ((nLtIff _ _).mpr hi)))
theorem periodExtendReadPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (w:List α) (p n:Nat) (hp:0<p) (hd:p∣n) (hn:n≤w.length) (h:w.HasPeriod p) :
    ∀ j,j<(w.take n++w).length → (w.take n++w).rotGetOpt j=w.rotGetOpt (j%p) := by
  intro j hj
  rw [rotAppendLen,periodTakeLenCF w n hn] at hj
  by_cases hsmall:j<n
  · have ht:j<(w.take n).length:=(periodTakeLenCF w n hn).symm ▸ hsmall
    exact (rotGetAppendLeft _ _ j ht).trans ((periodTakeReadPA shift unshift zero w n j hn hsmall).trans ((periodModReadPA shift unshift zero w p j h (Nat.lt_of_lt_of_le hsmall hn)).symm))
  · have hjn:n≤j:=Nat.le_of_not_gt hsmall
    have e:n+(j-n)=j:=addSub hjn
    have ht:j-n<w.length:=by
      apply Nat.lt_of_not_ge
      intro bad
      have hb:n+w.length≤n+(j-n):=Nat.add_le_add_left bad n
      exact Nat.not_lt_of_ge (e ▸ hb) hj
    have er:(w.take n).length+(j-n)=j:=(congrArg (fun x=>x+(j-n)) (periodTakeLenCF w n hn)).trans e
    obtain ⟨k,hk⟩:=hd
    have e2:j=(j-n)+k*p:=e.symm.trans ((congrArg (fun x=>x+(j-n)) hk).trans ((Nat.add_comm _ _).trans (congrArg (fun x=>(j-n)+x) (Nat.mul_comm p k))))
    have em:j%p=(j-n)%p:=(congrArg (fun x=>x%p) e2).trans (periodModShiftCF p (j-n) k hp)
    have hr:(w.take n++w).rotGetOpt j=w.rotGetOpt (j-n):=(congrArg (w.take n++w).rotGetOpt er.symm).trans (rotGetAppendAt (w.take n) w (j-n))
    exact hr.trans ((periodModReadPA shift unshift zero w p (j-n) h ht).symm.trans (congrArg w.rotGetOpt em.symm))
theorem periodExtendPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (w:List α) (p n:Nat) (hd:p∣n) (hn:n≤w.length) (h:w.HasPeriod p) :
    (w.take n++w).HasPeriod p := by
  cases p with
  | zero=>
    apply (periodIndexPA shift unshift zero _ 0).mpr
    intro i hi;rfl
  | succ p=>
    let v:=w.take n++w
    have hp:0<p+1:=Nat.succ_pos _
    have H:=periodExtendReadPA shift unshift zero w (p+1) n hp hd hn h
    apply (periodModIffPA shift unshift zero v (p+1)).mpr
    intro i hi
    have hm:i%(p+1)≤i:=Nat.le_trans (Nat.le_add_left (i%(p+1)) ((p+1)*(i/(p+1)))) (Nat.le_of_eq (ofFnSplitNat hp i))
    have hm':i%(p+1)<v.length:=Nat.lt_of_le_of_lt hm hi
    have e:(i%(p+1))%(p+1)=i%(p+1):=by
      have g:=ofFnModMulAddCF (p+1) 0 (i%(p+1)) (Nat.mod_lt i hp)
      rw [Nat.zero_mul,Nat.zero_add] at g
      exact g
    exact (H i hi).trans ((congrArg w.rotGetOpt e.symm).trans (H _ hm').symm)
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
abbrev NPair (P Q : Prop) := (P  →  Q  →  False)  →  False
abbrev modulus (b i : Nat) := (i.succ*b).succ
abbrev Cell (a b i x : Nat) := NPair (NLt x (modulus b i)) (NEx fun q => a=q*modulus b i+x)
abbrev Table (a b n : Nat) (f : Nat  →  Nat) := ∀ i, NLt i n  →  Cell a b i (f i)
abbrev AppendLaw := ∀ a b n y : Nat, NEx fun c => NEx fun d => NPair (Cell c d n y)
    (∀ i x, NLt i n  →  Cell a b i x  →  Cell c d i x)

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

theorem cellUnique {a b i x y : Nat} (p : Cell a b i x) (q : Cell a b i y) : x=y := by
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
  have e : modulus b i*u+x=modulus b i*v+y := by
    rw [Nat.mul_comm (modulus b i) u,Nat.mul_comm (modulus b i) v]
    exact eu.symm.trans ev
  exact ne (splitUnique ((nLtIff _ _).mp hx) ((nLtIff _ _).mp hy) e).2

-- This is a double-negative existential, not a choice of a witness code.
-- The only extension primitive is the separately certified PA append law
-- bundled into the unconditional negative export of every scope target.
theorem tableExists (append : AppendLaw) (f : Nat  →  Nat) (n : Nat) :
    NEx fun a => NEx fun b => Table a b n f := by
  induction n with
  | zero =>
    intro no
    apply no 0
    intro no'
    apply no' 0
    intro i hi
    exact False.elim (Nat.not_lt_zero _ ((nLtIff _ _).mp hi))
  | succ n ih =>
    intro no
    apply ih
    intro a ax
    apply ax
    intro b old
    apply append a b n (f n)
    intro c cx
    apply cx
    intro d both
    apply both
    intro last keep
    apply no c
    intro no'
    apply no' d
    intro i hi
    by_cases e : i=n
    · exact e.symm ▸ last
    · have hi' : i<n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ((nLtIff _ _).mp hi)) e
      have live : NLt i n := (nLtIff _ _).mpr hi'
      exact keep i (f i) live (old i live)


end Peanlib.ScopeListSum
namespace Peanlib.ScopeListSum
universe u
-- Floyd–Warshall reachability on arithmetic indices, not on the list carrier.
-- The intermediate vertices of reach k are all strictly below k.
abbrev periodEdge (p q i j:Nat) : Prop := i=j ∨ i+p=j ∨ j+p=i ∨ i+q=j ∨ j+q=i
def periodReach (p q:Nat) : Nat  →  Nat  →  Nat  →  Prop
  | 0,i,j=>periodEdge p q i j
  | k+1,i,j=>periodReach p q k i j ∨ (periodReach p q k i k ∧ periodReach p q k k j)
def periodReachDec (p q:Nat) : (k i j:Nat)  →  Decidable (periodReach p q k i j)
  | 0,i,j=>inferInstanceAs (Decidable (periodEdge p q i j))
  | k+1,i,j=>@instDecidableOr _ _ (periodReachDec p q k i j)
      (@instDecidableAnd _ _ (periodReachDec p q k i k) (periodReachDec p q k k j))
theorem periodReachBase (p q k i j:Nat) (h:periodEdge p q i j) : periodReach p q k i j := by
  induction k with
  | zero=>exact h
  | succ k ih=>exact Or.inl ih
theorem periodReachSym (p q k i j:Nat) (h:periodReach p q k i j) : periodReach p q k j i := by
  induction k generalizing i j with
  | zero=>
    change periodEdge p q i j at h
    change periodEdge p q j i
    cases h with
    | inl e=>exact Or.inl e.symm
    | inr h=>cases h with
      | inl e=>exact Or.inr (Or.inr (Or.inl e))
      | inr h=>cases h with
        | inl e=>exact Or.inr (Or.inl e)
        | inr h=>cases h with
          | inl e=>exact Or.inr (Or.inr (Or.inr (Or.inr e)))
          | inr e=>exact Or.inr (Or.inr (Or.inr (Or.inl e)))
  | succ k ih=>
    cases h with
    | inl h=>exact Or.inl (ih i j h)
    | inr h=>exact Or.inr ⟨ih k j h.2,ih i k h.1⟩
-- A vertex already admitted to the Floyd–Warshall table may join paths.
theorem periodReachTrans (p q k i j x:Nat) (hx:x<k) (h:periodReach p q k i x) (g:periodReach p q k x j) :
    periodReach p q k i j := by
  induction k generalizing i j x with
  | zero=>exact False.elim (Nat.not_lt_zero _ hx)
  | succ k ih=>
    by_cases e:x=k
    · subst x
      have h':periodReach p q k i k:=h.elim id (fun h=>h.1)
      have g':periodReach p q k k j:=g.elim id (fun h=>h.2)
      exact Or.inr ⟨h',g'⟩
    · have hx':x<k:=Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hx) e
      cases h with
      | inl h=>cases g with
        | inl g=>exact Or.inl (ih i j x hx' h g)
        | inr g=>exact Or.inr ⟨ih i k x hx' h g.1,g.2⟩
      | inr h=>cases g with
        | inl g=>exact Or.inr ⟨h.1,ih k j x hx' h.2 g⟩
        | inr g=>exact Or.inr ⟨h.1,g.2⟩
def periodMark (p q n start i:Nat) : Nat :=
  @ite Nat (periodReach p q n start i) (periodReachDec p q n start i) 1 0
theorem periodMarkStart (p q n i:Nat) : periodMark p q n i i=1 :=
  @if_pos (periodReach p q n i i) (periodReachDec p q n i i) (periodReachBase p q n i i (Or.inl rfl)) Nat 1 0
theorem periodMarkEdge (p q n start i j:Nat) (hi:i<n) (hj:j<n) (edge:periodEdge p q i j) :
    periodMark p q n start i=periodMark p q n start j := by
  have h:=periodReachBase p q n i j edge
  have hrev:=periodReachSym p q n i j h
  letI : Decidable (periodReach p q n start i):=periodReachDec p q n start i
  letI : Decidable (periodReach p q n start j):=periodReachDec p q n start j
  by_cases hi':periodReach p q n start i
  · have hj':periodReach p q n start j:=periodReachTrans p q n start j i hi hi' h
    unfold periodMark
    exact (@if_pos _ (periodReachDec p q n start i) hi' Nat 1 0).trans (@if_pos _ (periodReachDec p q n start j) hj' Nat 1 0).symm
  · have hj':¬periodReach p q n start j:=fun h'=>hi' (periodReachTrans p q n start i j hj h' hrev)
    unfold periodMark
    exact (@if_neg _ (periodReachDec p q n start i) hi' Nat 1 0).trans (@if_neg _ (periodReachDec p q n start j) hj' Nat 1 0).symm
theorem periodMarkTrue (p q n start i:Nat) (h:periodMark p q n start i=1) : periodReach p q n start i := by
  letI : Decidable (periodReach p q n start i):=periodReachDec p q n start i
  by_cases e:periodReach p q n start i
  · exact e
  · have hz:=@if_neg _ (periodReachDec p q n start i) e Nat 1 0
    exact False.elim (Nat.noConfusion (hz.symm.trans h))

-- The exact negative PA formula supplied by scope_list_period_gcd_full.
abbrev PeriodCellEq (a b i j:Nat) : Prop := ∀ x:Nat,NPair (Cell a b i x → Cell a b j x) (Cell a b j x → Cell a b i x)
abbrev PeriodCellWindow (a b o n p:Nat) : Prop := ∀ i:Nat,NLt ((o+i)+p) n → PeriodCellEq a b (o+i) ((o+i)+p)
abbrev PeriodDvd (p q:Nat) : Prop := NEx (fun k=>p*k=q)
abbrev PeriodGcd (p q g:Nat) : Prop := NPair (PeriodDvd g p) (NPair (PeriodDvd g q) (∀ d:Nat,PeriodDvd d p → PeriodDvd d q → PeriodDvd d g))
abbrev PeriodFullLaw := ∀ a b o n p q g:Nat,PeriodGcd p q g → NLe ((o+p)+q) (n+g) → PeriodCellWindow a b o n p → PeriodCellWindow a b o n q → PeriodCellWindow a b o n g
theorem periodCellForward {a b i j x:Nat} (h:PeriodCellEq a b i j) (ha:Cell a b i x) : Cell a b j x := by
  intro no
  exact h x (fun f _=>f ha no)
theorem periodMarkWindow (a b n p q start s:Nat) (mark:Table a b n (periodMark p q n start)) (hs:s=p ∨ s=q) :
    PeriodCellWindow a b 0 n s := by
  intro i hi x no
  have hj:i+s<n:=by
    have ht:=(nLtIff _ _).mp hi
    rw [Nat.zero_add] at ht
    exact ht
  have hi':i<n:=Nat.lt_of_le_of_lt (Nat.le_add_right i s) hj
  have he:periodEdge p q (0+i) ((0+i)+s):=by
    cases hs with
    | inl e=>subst s;exact Or.inr (Or.inl rfl)
    | inr e=>subst s;exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have hi0:NLt (0+i) n:=by rw [Nat.zero_add];exact (nLtIff _ _).mpr hi'
  have hm:=periodMarkEdge p q n start (0+i) ((0+i)+s) ((nLtIff _ _).mp hi0) ((nLtIff _ _).mp hi) he
  apply no
  · intro h
    exact ((cellUnique h (mark (0+i) hi0)).trans hm).symm ▸ mark ((0+i)+s) hi
  · intro h
    exact ((cellUnique h (mark ((0+i)+s) hi)).trans hm.symm).symm ▸ mark (0+i) hi0
theorem periodGcdMarkPA (app:AppendLaw) (law:PeriodFullLaw) (p q n i:Nat) (hi:i+p.gcd q<n) (hlen:p+q-p.gcd q≤n) :
    periodReach p q n i (i+p.gcd q) := by
  letI : Decidable (periodReach p q n i (i+p.gcd q)):=periodReachDec p q n i (i+p.gcd q)
  apply Decidable.byContradiction
  intro no
  have hbound:p+q≤n+p.gcd q:=by
    by_cases h:p.gcd q≤p+q
    · have he:p.gcd q+(p+q-p.gcd q)=p+q:=addSub h
      exact Nat.le_trans (Nat.le_of_eq he.symm) (Nat.le_trans (Nat.add_le_add_left hlen _) (Nat.le_of_eq (Nat.add_comm _ _)))
    · exact Nat.le_trans (Nat.le_of_lt (Nat.lt_of_not_ge h)) (Nat.le_add_left _ _)
  have pg:PeriodGcd p q (p.gcd q):=(Peanlib.Compare.nGcdIff p q (p.gcd q)).mpr rfl
  apply tableExists app (periodMark p q n i) n
  intro a ha
  apply ha
  intro b mark
  have hb:NLt ((0+i)+p.gcd q) n:=by rw [Nat.zero_add];exact (nLtIff _ _).mpr hi
  have hfirst:NLt (0+i) n:=by rw [Nat.zero_add];exact (nLtIff _ _).mpr (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hi)
  have per:=law a b 0 n p q (p.gcd q) pg ((nLeIff _ _).mpr (by rw [Nat.zero_add];exact hbound)) (periodMarkWindow a b n p q i p mark (Or.inl rfl)) (periodMarkWindow a b n p q i q mark (Or.inr rfl))
  have hmark:Cell a b (0+i) 1:=by rw [Nat.zero_add];exact periodMarkStart p q n i ▸ mark i ((nLtIff _ _).mpr (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hi))
  have hf:=periodCellForward (per i hb) hmark
  have he:periodMark p q n i (i+p.gcd q)=1:=by
    rw [Nat.zero_add] at hf
    exact cellUnique (mark (i+p.gcd q) ((nLtIff _ _).mpr hi)) hf
  exact no (periodMarkTrue p q n i _ he)
-- Native arbitrary α equality follows positively from the finite arithmetic
-- relation, rather than from stability/double-negation elimination on α.
theorem periodReachReads {α:Type u} (w:List α) (p q k:Nat) (hk:k≤w.length)
    (hp:∀ i:Nat,i+p<w.length → w.rotGetOpt i=w.rotGetOpt (i+p)) (hq:∀ i:Nat,i+q<w.length → w.rotGetOpt i=w.rotGetOpt (i+q))
    (i j:Nat) (hi:i<w.length) (hj:j<w.length) (h:periodReach p q k i j) : w.rotGetOpt i=w.rotGetOpt j := by
  induction k generalizing i j with
  | zero=>
    change periodEdge p q i j at h
    cases h with
    | inl e=>exact congrArg w.rotGetOpt e
    | inr h=>cases h with
      | inl e=>exact (hp i (e.symm ▸ hj)).trans (congrArg w.rotGetOpt e)
      | inr h=>cases h with
        | inl e=>exact ((hp j (e.symm ▸ hi)).trans (congrArg w.rotGetOpt e)).symm
        | inr h=>cases h with
          | inl e=>exact (hq i (e.symm ▸ hj)).trans (congrArg w.rotGetOpt e)
          | inr e=>exact ((hq j (e.symm ▸ hi)).trans (congrArg w.rotGetOpt e)).symm
  | succ k ih=>
    have hk':k<w.length:=Nat.lt_of_succ_le hk
    have hkl:k≤w.length:=Nat.le_of_lt hk'
    cases h with
    | inl h=>exact ih hkl i j hi hj h
    | inr h=>exact (ih hkl i k hi hk' h.1).trans (ih hkl k j hk' hj h.2)
theorem periodGcdFromPA {α:Type u} (app:AppendLaw) (law:PeriodFullLaw) (p q:Nat) (w:List α) (hp:w.HasPeriod p) (hq:w.HasPeriod q) (hlen:p+q-p.gcd q≤w.length) : w.HasPeriod (p.gcd q) := by
  have shift:VecShift:=fun n i h=>(nLtIff _ _).mpr (Nat.succ_le_succ ((nLtIff _ _).mp h))
  have unshift:VecUnshift:=fun n i h=>(nLtIff _ _).mpr (Nat.le_of_succ_le_succ ((nLtIff _ _).mp h))
  have zero:VecZero:=fun n=>(nLtIff _ _).mpr (Nat.zero_lt_succ n)
  apply (periodIndexPA shift unshift zero w (p.gcd q)).mpr
  intro i hi
  have reach:=periodGcdMarkPA app law p q w.length i hi hlen
  exact periodReachReads w p q w.length (Nat.le_refl _) ((periodIndexPA shift unshift zero w p).mp hp) ((periodIndexPA shift unshift zero w q).mp hq) i (i+p.gcd q) (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hi) hi reach
end Peanlib.ScopeListSum

universe u

namespace Peanlib.ScopeListSum
theorem scopeExact_period_gcd_full_aa682e94657e5b8d : ∀ {α:Type u} {w:List α} {p q:Nat},w.HasPeriod p→w.HasPeriod q→p+q-p.gcd q≤w.length→w.HasPeriod (p.gcd q) := by
  intro α w p q hp hq hlen
  have app : AppendLaw := by
    intro a b n y no
    apply Replay.exportedNegative
    intro app _
    exact app a b n y no
  have law : PeriodFullLaw := by
    intro a b o n p q g hg hb hp hq i hi x no
    apply Replay.exportedNegative
    intro _ law
    exact law a b o n p q g hg hb hp hq i hi x no
  exact periodGcdFromPA app law p q w hp hq hlen

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_period_gcd_full_aa682e94657e5b8d

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.HasPeriod.gcd
  let proof := `Peanlib.ScopeListSum.scopeExact_period_gcd_full_aa682e94657e5b8d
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
#print axioms Peanlib.ScopeListSum.scopeExact_period_gcd_full_aa682e94657e5b8d
