import Lean.Util.CollectAxioms
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Replay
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

theorem mulAssoc (a b c : Nat) : a * b * c = a * (b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ b, Nat.mul_add, ih]

end Peanlib.Compare

namespace Peanlib.FunctionIterate
open Function
universe u v
abbrev C := (((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + (Nat.succ n1)) = (Nat.succ (n0 + n1))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 * (Nat.succ n1)) = ((n0 * n1) + n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 * n1) = (n1 * n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n1) + n2) = (n0 + (n1 + n2)))))) → ((((∀ n0 : Nat, ((n0 + 0) = n0)) → ((∀ n0 : Nat, ((n0 * 0) = 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)
theorem addComm (c:C) (a b:Nat) : a+b=b+a := Decidable.byContradiction (fun no=>c (fun h _=>no (h a b)))
theorem addSucc (c:C) (a b:Nat) : a+b.succ=(a+b).succ := Decidable.byContradiction (fun no=>c (fun _ r=>r (fun h _=>no (h a b))))
theorem mulSucc (c:C) (a b:Nat) : a*b.succ=a*b+a := Decidable.byContradiction (fun no=>c (fun _ r=>r (fun _ r=>r (fun h _=>no (h a b)))))
theorem mulComm (c:C) (a b:Nat) : a*b=b*a := Decidable.byContradiction (fun no=>c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun h _=>no (h a b))))))
theorem addAssoc (c:C) (a b d:Nat) : (a+b)+d=a+(b+d) := Decidable.byContradiction (fun no=>c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun h _=>no (h a b d)))))))
theorem addZero (c:C) (a:Nat) : a+0=a := Decidable.byContradiction (fun no=>c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun h _=>no (h a))))))))
theorem mulZero (c:C) (a:Nat) : a*0=0 := Decidable.byContradiction (fun no=>c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ h=>no (h a))))))))
end Peanlib.FunctionIterate

namespace Peanlib.FunctionIterate
open Function Peanlib.Compare
universe u
abbrev SC := (((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + (Nat.succ n1)) = (Nat.succ (n0 + n1))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 * (Nat.succ n1)) = ((n0 * n1) + n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 * n1) = (n1 * n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n1) + n2) = (n0 + (n1 + n2)))))) → ((((∀ n0 : Nat, ((n0 + 0) = n0)) → ((∀ n0 : Nat, ((n0 * 0) = 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((n1 + n2) = n0)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = 0)))))) → False)) → False) → False)) → False)

theorem baseC (c:SC) : C := fun h=>c (fun b _=>b h)

theorem itSubAddPA (c:SC) {m n:Nat} (h:n≤m) : n+(m-n)=m :=
  Decidable.byContradiction (fun no=>c (fun _ r=>r (fun law _=>no (law m n (m-n) ((nsubIff _ _ _).mpr rfl) ((nleIff _ _).mpr h)))))

theorem itSubZeroPA (c:SC) {m n:Nat} (h:m≤n) : m-n=0 :=
  Decidable.byContradiction (fun no=>c (fun _ r=>r (fun _ law=>no (law m n (m-n) ((nsubIff _ _ _).mpr rfl) ((nleIff _ _).mpr h)))))

end Peanlib.FunctionIterate

namespace Peanlib.WalkLength
open SimpleGraph SimpleGraph.Walk Peanlib.FunctionIterate
universe u
abbrev Cert := (((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + (Nat.succ n1)) = (Nat.succ (n0 + n1))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 * (Nat.succ n1)) = ((n0 * n1) + n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 * n1) = (n1 * n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n1) + n2) = (n0 + (n1 + n2)))))) → ((((∀ n0 : Nat, ((n0 + 0) = n0)) → ((∀ n0 : Nat, ((n0 * 0) = 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)
theorem addLeftStepPA (c:Cert) (a b:Nat) : a.succ+b=(a+b).succ :=
  (addComm c a.succ b).trans ((addSucc c b a).trans (congrArg Nat.succ (addComm c b a)))
theorem addLeftZeroPA (c:Cert) (a:Nat) : 0+a=a :=
  (addComm c 0 a).trans (addZero c a)
theorem walkAppendLengthPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v w:V} (p:G.Walk u v) (q:G.Walk v w) :
    (p.append q).length=p.length+q.length := by
  induction p with
  | nil=>exact (addLeftZeroPA c q.length).symm
  | cons h p ih=>
    change (p.append q).length.succ=p.length.succ+q.length
    exact (congrArg Nat.succ (ih q)).trans (addLeftStepPA c p.length q.length).symm
theorem walkReverseAuxLengthPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v w:V} (p:G.Walk u v) (q:G.Walk u w) :
    (p.reverseAux q).length=p.length+q.length := by
  induction p with
  | nil=>exact (addLeftZeroPA c q.length).symm
  | cons h p ih=>
    change (p.reverseAux (Walk.cons h.symm q)).length=p.length.succ+q.length
    exact (ih (Walk.cons h.symm q)).trans ((addSucc c p.length q.length).trans (addLeftStepPA c p.length q.length).symm)
theorem walkReverseLengthPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) :
    p.reverse.length=p.length :=
  (walkReverseAuxLengthPA c p Walk.nil).trans (addZero c p.length)
theorem walkSupportLengthPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) :
    p.support.length=p.length+1 := by
  induction p with
  | nil=>rfl
  | cons h p ih=>
    change p.support.length.succ=p.length.succ+1
    exact (congrArg Nat.succ ih).trans (addLeftStepPA c p.length 1).symm
theorem walkDartsLengthPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) :
    p.darts.length=p.length := by
  induction p with
  | nil=>rfl
  | cons h p ih=>
    change p.darts.length.succ=p.length.succ
    exact (addSucc c p.darts.length 0).symm.trans ((congrArg (fun n=>n+1) ih).trans (addSucc c p.length 0))
theorem listMapLengthPA (c:Cert) {α β:Type u} (f:α→β) (l:List α) : (l.map f).length=l.length := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    exact (addSucc c (l.map f).length 0).symm.trans ((congrArg (fun n=>n+1) ih).trans (addSucc c l.length 0))
theorem walkEdgesLengthPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) :
    p.edges.length=p.length :=
  (listMapLengthPA c SimpleGraph.Dart.edge p.darts).trans (walkDartsLengthPA c p)
end Peanlib.WalkLength

namespace Peanlib.WalkIndex
open SimpleGraph SimpleGraph.Walk Peanlib.Compare Peanlib.FunctionIterate Peanlib.WalkLength
universe u
abbrev Cert := type_of% Replay.exportedNegative
theorem subC (c:Cert) : SC := fun hn=>c (fun p _=>p hn)
theorem arithC (c:Cert) : C := baseC (subC c)
theorem minLeftPA (c:Cert) {a b:Nat} (h:a≤b) : min a b=a :=
  Decidable.byContradiction (fun no=>c (fun _ r=>r (fun law _=>no (law a b (min a b) ((nminIff _ _ _).mpr rfl) ((nleIff _ _).mpr h)))))
theorem minRightPA (c:Cert) {a b:Nat} (h:b≤a) : min a b=b :=
  Decidable.byContradiction (fun no=>c (fun _ r=>r (fun _ law=>no (law a b (min a b) ((nminIff _ _ _).mpr rfl) ((nleIff _ _).mpr h)))))
theorem minSuccPA (c:Cert) (a b:Nat) : min a.succ b.succ=(min a b).succ := by
  cases Nat.le_total a b with
  | inl h=>exact (minLeftPA c (Nat.succ_le_succ h)).trans (congrArg Nat.succ (minLeftPA c h)).symm
  | inr h=>exact (minRightPA c (Nat.succ_le_succ h)).trans (congrArg Nat.succ (minRightPA c h)).symm
theorem addCancelCF (c:Cert) (n a b:Nat) (h:n+a=n+b) : a=b := by
  induction n with
  | zero=>exact (addLeftZeroPA (arithC c) a).symm.trans (h.trans (addLeftZeroPA (arithC c) b))
  | succ n ih=>
    apply ih
    exact Nat.succ.inj ((addLeftStepPA (arithC c) n a).symm.trans (h.trans (addLeftStepPA (arithC c) n b)))
theorem subSuccPA (c:Cert) (a b:Nat) : a.succ-b.succ=a-b := by
  cases Nat.le_total a b with
  | inl h=>exact (itSubZeroPA (subC c) (Nat.succ_le_succ h)).trans (itSubZeroPA (subC c) h).symm
  | inr h=>
    apply addCancelCF c b.succ
    exact (itSubAddPA (subC c) (Nat.succ_le_succ h)).trans ((addLeftStepPA (arithC c) b (a-b)).trans (congrArg Nat.succ (itSubAddPA (subC c) h))).symm
theorem walkDropLenPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) :
    (p.drop n).length=p.length-n := by
  induction p generalizing n with
  | nil=>exact (itSubZeroPA (subC c) (Nat.zero_le n)).symm
  | cons h p ih=>
    cases n with
    | zero=>rfl
    | succ n=>exact (ih n).trans (subSuccPA c p.length n).symm
theorem walkTakeLenPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) :
    (p.take n).length=min n p.length := by
  induction p generalizing n with
  | nil=>exact (minRightPA c (Nat.zero_le n)).symm
  | cons h p ih=>
    cases n with
    | zero=>exact (minLeftPA c (Nat.zero_le _)).symm
    | succ n=>exact (congrArg Nat.succ (ih n)).trans (minSuccPA c n p.length).symm
theorem walkEndpointSubPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (i:Nat)
    (h:p.length-i=0) : p.getVert i=v := by
  induction p generalizing i with
  | nil=>rfl
  | cons adj p ih=>
    cases i with
    | zero=>nomatch h
    | succ i=>exact ih i ((subSuccPA c p.length i).symm.trans h)
theorem walkEndpointPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (i:Nat) (h:p.length≤i) : p.getVert i=v :=
  walkEndpointSubPA c p i (itSubZeroPA (subC c) h)
theorem walkAppendVertPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v w:V} (p:G.Walk u v) (q:G.Walk v w) (i:Nat) :
    (p.append q).getVert i=if i<p.length then p.getVert i else q.getVert (i-p.length) := by
  induction p generalizing i with
  | nil=>
    change q.getVert i=if i<0 then _ else q.getVert (i-0)
    rw [if_neg (Nat.not_lt_zero i)]
    rfl
  | cons h p ih=>
    cases i with
    | zero=>
      change _=if 0<p.length.succ then _ else _
      rw [if_pos (Nat.zero_lt_succ _)]
      rfl
    | succ i=>
      change (p.append q).getVert i=if i.succ<p.length.succ then p.getVert i else q.getVert (i.succ-p.length.succ)
      rw [ih q i,subSuccPA c i p.length]
      by_cases h:i<p.length
      · rw [if_pos h,if_pos (Nat.succ_lt_succ h)]
      · rw [if_neg h,if_neg (fun hh=>h (Nat.lt_of_succ_lt_succ hh))]
theorem walkDropVertPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n m:Nat) :
    (p.drop n).getVert m=p.getVert (n+m) := by
  induction p generalizing n with
  | nil=>rfl
  | cons h p ih=>
    cases n with
    | zero=>
      rw [addLeftZeroPA (arithC c) m]
      rfl
    | succ n=>
      rw [addLeftStepPA (arithC c) n m]
      exact ih n
theorem walkTakeVertPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n m:Nat) :
    (p.take n).getVert m=p.getVert (min n m) := by
  induction p generalizing n m with
  | nil=>rfl
  | cons h p ih=>
    cases n with
    | zero=>
      rw [minLeftPA c (Nat.zero_le m)]
      rfl
    | succ n=>
      cases m with
      | zero=>rw [minRightPA c (Nat.zero_le (n+1))];rfl
      | succ m=>
        rw [minSuccPA c n m]
        exact ih n m
end Peanlib.WalkIndex

namespace Peanlib.WalkSupport
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.FunctionIterate
universe u
abbrev Cert := Peanlib.WalkIndex.Cert
theorem supportBoundPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) (h:n≤p.length) :
    n<p.support.length := by
  rw [walkSupportLengthPA (arithC c) p]
  exact Nat.succ_le_succ h
theorem supportGetPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) (h:n≤p.length) :
    p.getVert n=p.support.get ⟨n,supportBoundPA c p n h⟩ := by
  induction p generalizing n with
  | nil=>
    cases n with
    | zero=>rfl
    | succ n=>exact False.elim (Nat.not_succ_le_zero n h)
  | cons adj p ih=>
    cases n with
    | zero=>rfl
    | succ n=>exact ih n (Nat.le_of_succ_le_succ h)
theorem supportReverseGetPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) (h:n<p.support.length) :
    p.support.get ⟨n,h⟩=p.getVert n := by
  rw [walkSupportLengthPA (arithC c) p] at h
  exact (supportGetPA c p n (Nat.le_of_lt_succ h)).symm
theorem getMemCF {α:Type u} (l:List α) (n:Nat) (h:n<l.length) : l.get ⟨n,h⟩∈l := by
  induction l generalizing n with
  | nil=>exact False.elim (Nat.not_lt_zero n h)
  | cons a l ih=>
    cases n with
    | zero=>exact List.Mem.head _
    | succ n=>exact List.Mem.tail _ (ih n (Nat.lt_of_succ_lt_succ h))
theorem getVertMemPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) :
    p.getVert n∈p.support := by
  cases Nat.le_total n p.length with
  | inl h=>
    rw [supportGetPA c p n h]
    exact getMemCF p.support n (supportBoundPA c p n h)
  | inr h=>
    have e:=walkEndpointPA c p n h
    have e':p.getVert p.length=v:=walkEndpointPA c p p.length (Nat.le_refl _)
    have hm:p.getVert p.length∈p.support:=(supportGetPA c p p.length (Nat.le_refl _)).symm ▸ getMemCF p.support p.length (supportBoundPA c p p.length (Nat.le_refl _))
    exact Eq.mpr (congrArg (fun x=>x∈p.support) (e.trans e'.symm)) hm
theorem getVertConsPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v w:V} (p:G.Walk v w) (h:G.Adj u v) (n:Nat) (hn:n≠0) :
    (Walk.cons h p).getVert n=p.getVert (n-1) := by
  cases n with
  | zero=>exact False.elim (hn rfl)
  | succ n=>exact congrArg p.getVert ((subSuccPA c n 0).trans (Nat.sub_zero n)).symm
theorem firstAdjCF {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (h:p.length≠0) :
    G.Adj (p.getVert 0) (p.getVert 1) := by
  cases p with
  | nil=>exact False.elim (h rfl)
  | cons e p=>cases p <;> exact e
theorem getVertAdjPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (i:Nat) (h:i<p.length) :
    G.Adj (p.getVert i) (p.getVert (i+1)) := by
  let q:=p.drop i
  have hn:q.length≠0:=by
    intro eq
    have uz:p.length-i=0:=(walkDropLenPA c p i).symm.trans eq
    have e:=itSubAddPA (subC c) (Nat.le_of_lt h)
    rw [uz,addZero (arithC c)] at e
    exact (Nat.ne_of_lt h) e
  have he:=firstAdjCF q hn
  have h0:=walkDropVertPA c p i 0
  have h1:=walkDropVertPA c p i 1
  rw [addZero (arithC c) i] at h0
  exact h0 ▸ h1 ▸ he
theorem leftAppendVertPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v w:V} (p:G.Walk u v) (q:G.Walk v w) (i:Nat) :
    (p.append q).getVert i=if i≤p.length then p.getVert i else q.getVert (i-p.length) := by
  rw [walkAppendVertPA c p q i]
  by_cases h:i<p.length
  · rw [if_pos h,if_pos (Nat.le_of_lt h)]
  · rw [if_neg h]
    by_cases h':i≤p.length
    · rw [if_pos h']
      have he:=Nat.le_antisymm h' (Nat.le_of_not_gt h)
      subst i
      rw [itSubZeroPA (subC c) (Nat.le_refl _)]
      exact (q.getVert_zero).trans (walkEndpointPA c p p.length (Nat.le_refl _)).symm
    · rw [if_neg h']
end Peanlib.WalkSupport

namespace Peanlib.WalkSupportTake
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.FunctionIterate
universe u
abbrev Cert := Peanlib.WalkIndex.Cert
theorem minLeLeftPA (c:Cert) (a b:Nat) : min a b≤a := by
  cases Nat.le_total a b with
  | inl h=>rw [minLeftPA c h]
  | inr h=>rw [minRightPA c h];exact h
theorem minLeRightPA (c:Cert) (a b:Nat) : min a b≤b := by
  cases Nat.le_total a b with
  | inl h=>rw [minLeftPA c h];exact h
  | inr h=>rw [minRightPA c h]
theorem listTakeLenPA (c:Cert) {α:Type u} (l:List α) (n:Nat) : (l.take n).length=min n l.length := by
  induction l generalizing n with
  | nil=>cases n <;> exact (minRightPA c (Nat.zero_le _)).symm
  | cons a l ih=>
    cases n with
    | zero=>exact (minLeftPA c (Nat.zero_le _)).symm
    | succ n=>exact (congrArg Nat.succ (ih n)).trans (minSuccPA c n l.length).symm
theorem listTakeGetCF {α:Type u} (l:List α) (n i:Nat) (h:i<(l.take n).length) (h':i<l.length) :
    (l.take n).get ⟨i,h⟩=l.get ⟨i,h'⟩ := by
  induction l generalizing n i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h')
  | cons a l ih=>
    cases n with
    | zero=>exact False.elim (Nat.not_lt_zero _ h)
    | succ n=>
      cases i with
      | zero=>rfl
      | succ i=>exact ih n i (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ h')
theorem listExtGetCF {α:Type u} (l r:List α) (h:l.length=r.length)
    (H:∀ i,∀ e:i<l.length,∀ e':i<r.length,l.get ⟨i,e⟩=r.get ⟨i,e'⟩) : l=r := by
  induction l generalizing r with
  | nil=>cases r with | nil=>rfl | cons b r=>nomatch h
  | cons a l ih=>
    cases r with
    | nil=>nomatch h
    | cons b r=>
      have he:a=b:=H 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      have hr:l=r:=ih r (Nat.succ.inj h) (fun i e e'=>H (i+1) (Nat.succ_lt_succ e) (Nat.succ_lt_succ e'))
      exact congrArg₂ List.cons he hr
theorem supportTakeLengthPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) :
    (p.take n).support.length=(p.support.take (n+1)).length := by
  calc
    _ = (p.take n).length+1 := walkSupportLengthPA (arithC c) _
    _ = min n p.length+1 := congrArg Nat.succ (walkTakeLenPA c p n)
    _ = min (n+1) (p.length+1) := (minSuccPA c n p.length).symm
    _ = min (n+1) p.support.length := congrArg (min (n+1)) (walkSupportLengthPA (arithC c) p).symm
    _ = _ := (listTakeLenPA c p.support (n+1)).symm
theorem supportTakePA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) :
    (p.take n).support=p.support.take (n+1) := by
  apply listExtGetCF _ _ (supportTakeLengthPA c p n)
  intro i h h'
  have hle':i<(p.take n).length+1:=Eq.mp (congrArg (fun k=>i<k) (walkSupportLengthPA (arithC c) (p.take n))) h
  have hle:i≤(p.take n).length:=Nat.le_of_lt_succ hle'
  have hm:i≤min n p.length:=walkTakeLenPA c p n ▸ hle
  have hn:i≤n:=Nat.le_trans hm (minLeLeftPA c n p.length)
  have hp:i≤p.length:=Nat.le_trans hm (minLeRightPA c n p.length)
  calc
    _ = (p.take n).getVert i := supportReverseGetPA c _ _ h
    _ = p.getVert (min n i) := walkTakeVertPA c p n i
    _ = p.getVert i := congrArg p.getVert (minRightPA c hn)
    _ = p.support.get ⟨i,supportBoundPA c p i hp⟩ := supportGetPA c p i hp
    _ = _ := (listTakeGetCF p.support (n+1) i h' (supportBoundPA c p i hp)).symm
end Peanlib.WalkSupportTake

namespace Peanlib.WalkDartIndex
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.FunctionIterate
universe u
abbrev Cert := Peanlib.WalkIndex.Cert
theorem dartsBoundPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) (h:n<p.darts.length) : n<p.length :=
  walkDartsLengthPA (arithC c) p ▸ h
theorem edgesBoundPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) (h:n<p.edges.length) : n<p.length :=
  walkEdgesLengthPA (arithC c) p ▸ h
theorem dartGetPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) (h:n<p.darts.length) :
    p.darts.get ⟨n,h⟩=⟨(p.getVert n,p.getVert (n+1)),getVertAdjPA c p n (dartsBoundPA c p n h)⟩ := by
  induction p generalizing n with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons adj p ih=>
    cases n with
    | zero=>cases p <;> rfl
    | succ n=>
      have hp:n<p.length:=Nat.lt_of_succ_lt_succ (dartsBoundPA c (Walk.cons adj p) (n+1) h)
      exact ih n ((walkDartsLengthPA (arithC c) p).symm ▸ hp)
theorem mapGetCF {α β:Type u} (f:α→β) (l:List α) (n:Nat) (h:n<(l.map f).length) (h':n<l.length) :
    (l.map f).get ⟨n,h⟩=f (l.get ⟨n,h'⟩) := by
  induction l generalizing n with
  | nil=>exact False.elim (Nat.not_lt_zero _ h')
  | cons a l ih=>
    cases n with
    | zero=>rfl
    | succ n=>exact ih n (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ h')
theorem edgeGetPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) (h:n<p.edges.length) :
    p.edges.get ⟨n,h⟩=s(p.getVert n,p.getVert (n+1)) := by
  have hd:n<p.darts.length:=(walkDartsLengthPA (arithC c) p).symm ▸ edgesBoundPA c p n h
  exact (mapGetCF SimpleGraph.Dart.edge p.darts n h hd).trans (congrArg SimpleGraph.Dart.edge (dartGetPA c p n hd))
theorem edgeDartReadPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) (h:n<p.edges.length) (h':n<p.darts.length) :
    p.edges.get ⟨n,h⟩=(p.darts.get ⟨n,h'⟩).edge :=
  (edgeGetPA c p n h).trans (congrArg SimpleGraph.Dart.edge (dartGetPA c p n h')).symm
theorem listMemIndexCF {α:Type u} {l:List α} {a:α} (h:a∈l) : ∃ n,∃ e:n<l.length,l.get ⟨n,e⟩=a := by
  induction h with
  | head l=>exact ⟨0,Nat.zero_lt_succ _,rfl⟩
  | tail b h ih=>obtain ⟨n,e,he⟩:=ih;exact ⟨n+1,Nat.succ_lt_succ e,he⟩
theorem memEdgeIndexPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v x y:V} (p:G.Walk u v) :
    s(x,y)∈p.edges↔∃ n,n<p.length∧s(p.getVert n,p.getVert (n+1))=s(x,y) := by
  constructor
  · intro h
    obtain ⟨i,hi,e⟩:=listMemIndexCF h
    exact ⟨i,edgesBoundPA c p i hi,(edgeGetPA c p i hi).symm.trans e⟩
  · intro h
    obtain ⟨i,hi,e⟩:=h
    have he:i<p.edges.length:=(walkEdgesLengthPA (arithC c) p).symm ▸ hi
    exact ((edgeGetPA c p i he).trans e) ▸ getMemCF p.edges i he
end Peanlib.WalkDartIndex

namespace Peanlib.WalkDartTake
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkSupportTake Peanlib.WalkDartIndex
universe u
abbrev Cert := Peanlib.WalkIndex.Cert
theorem dartEqCF {V:Type u} {G:SimpleGraph V} (d e:G.Dart) (h:d.fst=e.fst) (h':d.snd=e.snd) : d=e := by
  cases d with
  | mk ab adj=>
    cases e with
    | mk cd adj'=>
      cases ab
      cases cd
      cases h
      cases h'
      rfl
theorem takeVertBoundPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n i:Nat) (h:i≤(p.take n).length) :
    (p.take n).getVert i=p.getVert i := by
  have hm:i≤min n p.length:=walkTakeLenPA c p n ▸ h
  have hn:i≤n:=Nat.le_trans hm (minLeLeftPA c n p.length)
  exact (walkTakeVertPA c p n i).trans (congrArg p.getVert (minRightPA c hn))
theorem dartsTakeLengthPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) :
    (p.take n).darts.length=(p.darts.take n).length := by
  calc
    _ = (p.take n).length := walkDartsLengthPA (arithC c) _
    _ = min n p.length := walkTakeLenPA c p n
    _ = min n p.darts.length := congrArg (min n) (walkDartsLengthPA (arithC c) p).symm
    _ = _ := (listTakeLenPA c p.darts n).symm
theorem edgesTakeLengthPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) :
    (p.take n).edges.length=(p.edges.take n).length := by
  calc
    _ = (p.take n).length := walkEdgesLengthPA (arithC c) _
    _ = min n p.length := walkTakeLenPA c p n
    _ = min n p.edges.length := congrArg (min n) (walkEdgesLengthPA (arithC c) p).symm
    _ = _ := (listTakeLenPA c p.edges n).symm
theorem walkTakeIdxPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n i:Nat) (h:i<(p.take n).length) :
    i<p.length := by
  have hm:i<min n p.length:=walkTakeLenPA c p n ▸ h
  exact Nat.lt_of_lt_of_le hm (minLeRightPA c n p.length)
theorem dartsTakePA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) :
    (p.take n).darts=p.darts.take n := by
  apply listExtGetCF _ _ (dartsTakeLengthPA c p n)
  intro i h h'
  have hi:=dartsBoundPA c (p.take n) i h
  have hp:i<p.length:=walkTakeIdxPA c p n i hi
  have hd:i<p.darts.length:=(walkDartsLengthPA (arithC c) p).symm ▸ hp
  have e0:=takeVertBoundPA c p n i (Nat.le_of_lt hi)
  have e1:=takeVertBoundPA c p n (i+1) hi
  have ql:=dartGetPA c (p.take n) i h
  have qr:=dartGetPA c p i hd
  have q:=listTakeGetCF p.darts n i h' hd
  apply dartEqCF
  · exact (congrArg (fun d:G.Dart=>d.fst) ql).trans (e0.trans ((congrArg (fun d:G.Dart=>d.fst) qr).symm.trans (congrArg (fun d:G.Dart=>d.fst) q).symm))
  · exact (congrArg (fun d:G.Dart=>d.snd) ql).trans (e1.trans ((congrArg (fun d:G.Dart=>d.snd) qr).symm.trans (congrArg (fun d:G.Dart=>d.snd) q).symm))
theorem edgesTakePA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) :
    (p.take n).edges=p.edges.take n := by
  apply listExtGetCF _ _ (edgesTakeLengthPA c p n)
  intro i h h'
  have hi:=edgesBoundPA c (p.take n) i h
  have hp:i<p.length:=walkTakeIdxPA c p n i hi
  have he:i<p.edges.length:=(walkEdgesLengthPA (arithC c) p).symm ▸ hp
  have e0:=takeVertBoundPA c p n i (Nat.le_of_lt hi)
  have e1:=takeVertBoundPA c p n (i+1) hi
  calc
    _ = s((p.take n).getVert i,(p.take n).getVert (i+1)) := edgeGetPA c (p.take n) i h
    _ = s(p.getVert i,p.getVert (i+1)) := congrArg₂ (fun a b=>s(a,b)) e0 e1
    _ = p.edges.get ⟨i,he⟩ := (edgeGetPA c p i he).symm
    _ = _ := (listTakeGetCF p.edges n i h' he).symm
end Peanlib.WalkDartTake

namespace Peanlib.WalkNilIndex
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.FunctionIterate
universe u
abbrev Cert := Peanlib.WalkIndex.Cert
theorem lenNilCF {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) : p.length=0↔p.Nil := by
  cases p with
  | nil=>exact ⟨fun _=>Walk.Nil.nil,fun _=>rfl⟩
  | cons h p=>exact ⟨fun e=>(nomatch e),fun h=>(nomatch h)⟩
theorem positiveLenCF {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (h:¬p.Nil) : 1≤p.length := by
  cases p with
  | nil=>exact False.elim (h Walk.Nil.nil)
  | cons e p=>exact Nat.succ_le_succ (Nat.zero_le _)
theorem subZeroIffPA (c:Cert) (a b:Nat) : a-b=0↔a≤b := by
  refine ⟨?_,itSubZeroPA (subC c)⟩
  intro h
  cases Nat.le_total a b with
  | inl h'=>exact h'
  | inr h'=>
    have e:=itSubAddPA (subC c) h'
    rw [h,addZero (arithC c)] at e
    exact Nat.le_of_eq e.symm
theorem minZeroIffPA (c:Cert) (a b:Nat) : min a b=0↔b=0∨a=0 := by
  constructor
  · intro h
    cases Nat.le_total a b with
    | inl e=>exact Or.inr ((minLeftPA c e).symm.trans h)
    | inr e=>exact Or.inl ((minRightPA c e).symm.trans h)
  · intro h
    cases h with
    | inl h=>exact (minRightPA c (h.symm ▸ Nat.zero_le a)).trans h
    | inr h=>exact (minLeftPA c (h.symm ▸ Nat.zero_le b)).trans h
theorem nilDropPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) :
    (p.drop n).Nil↔p.length≤n :=
  (lenNilCF (p.drop n)).symm.trans ⟨fun h=>(subZeroIffPA c _ _).mp ((walkDropLenPA c p n).symm.trans h),
    fun h=>(walkDropLenPA c p n).trans ((subZeroIffPA c _ _).mpr h)⟩
theorem nilTakePA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) :
    (p.take n).Nil↔p.Nil∨n=0 := by
  constructor
  · intro h
    have e: min n p.length=0:=(walkTakeLenPA c p n).symm.trans ((lenNilCF _).mpr h)
    cases (minZeroIffPA c n p.length).mp e with
    | inl e=>exact Or.inl ((lenNilCF p).mp e)
    | inr e=>exact Or.inr e
  · intro h
    have e:p.length=0∨n=0:=match h with | .inl h=>Or.inl ((lenNilCF p).mpr h) | .inr h=>Or.inr h
    exact (lenNilCF _).mp ((walkTakeLenPA c p n).trans ((minZeroIffPA c n p.length).mpr e))
theorem subOneBoundCF (n:Nat) : n-1≤n := by
  cases n with
  | zero=>exact Nat.le_refl _
  | succ n=>exact Nat.le_succ n
theorem dropLastLenPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) :
    p.dropLast.length=p.length-1 :=
  (walkTakeLenPA c p (p.length-1)).trans (minLeftPA c (subOneBoundCF p.length))
theorem tailLenOnePA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (h:¬p.Nil) :
    p.tail.length+1=p.length :=
  (congrArg (fun z=>z+1) (walkDropLenPA c p 1)).trans ((addComm (arithC c) _ 1).trans (itSubAddPA (subC c) (positiveLenCF p h)))
theorem dropLastLenOnePA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (h:¬p.Nil) :
    p.dropLast.length+1=p.length :=
  (congrArg (fun z=>z+1) (dropLastLenPA c p)).trans ((addComm (arithC c) _ 1).trans (itSubAddPA (subC c) (positiveLenCF p h)))
end Peanlib.WalkNilIndex

namespace Peanlib.WalkEndDarts
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkDartIndex Peanlib.WalkDartTake Peanlib.WalkNilIndex Peanlib.FunctionIterate
universe u
abbrev Cert := Peanlib.WalkIndex.Cert
theorem predAddOnePA (c:Cert) (n:Nat) (h:1≤n) : n-1+1=n :=
  (addComm (arithC c) (n-1) 1).trans (itSubAddPA (subC c) h)
theorem predLtPA (c:Cert) (n:Nat) (h:1≤n) : n-1<n :=
  Eq.mp (congrArg (fun k=>n-1<k) (predAddOnePA c n h)) (Nat.lt_succ_self _)
theorem adjPenultimatePA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (h:¬p.Nil) :
    G.Adj p.penultimate v := by
  have e:=predAddOnePA c p.length (positiveLenCF p h)
  have r:=getVertAdjPA c p (p.length-1) (predLtPA c p.length (positiveLenCF p h))
  rw [e,walkEndpointPA c p p.length (Nat.le_refl _)] at r
  exact r
def firstDartCF (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (h:¬p.Nil) : G.Dart :=
  ⟨(u,p.snd),Eq.mp (congrArg (fun x=>G.Adj x p.snd) p.getVert_zero) (getVertAdjPA c p 0 (positiveLenCF p h))⟩
def lastDartCF (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (h:¬p.Nil) : G.Dart :=
  ⟨(p.penultimate,v),adjPenultimatePA c p h⟩
theorem firstDartReadPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (h:¬p.Nil) (h0:0<p.darts.length) :
    firstDartCF c p h=p.darts.get ⟨0,h0⟩ := by
  have r:=dartGetPA c p 0 h0
  apply dartEqCF
  · exact p.getVert_zero.symm.trans (congrArg (fun d:G.Dart=>d.fst) r).symm
  · exact (congrArg (fun d:G.Dart=>d.snd) r).symm
theorem lastDartReadPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (h:¬p.Nil) (h0:0<p.darts.length) :
    lastDartCF c p h=p.darts.get ⟨p.darts.length-1,predLtPA c p.darts.length h0⟩ := by
  have e:p.darts.length-1=p.length-1:=congrArg (fun n=>n-1) (walkDartsLengthPA (arithC c) p)
  have r:=dartGetPA c p (p.darts.length-1) (predLtPA c p.darts.length h0)
  apply dartEqCF
  · exact (congrArg p.getVert e).symm.trans (congrArg (fun d:G.Dart=>d.fst) r).symm
  · have he:p.darts.length-1+1=p.length:=(predAddOnePA c p.darts.length h0).trans (walkDartsLengthPA (arithC c) p)
    exact (walkEndpointPA c p p.length (Nat.le_refl _)).symm.trans ((congrArg p.getVert he).symm.trans (congrArg (fun d:G.Dart=>d.snd) r).symm)
theorem dartsPosPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (h:¬p.Nil) : 0<p.darts.length :=
  (walkDartsLengthPA (arithC c) p).symm ▸ positiveLenCF p h
theorem firstDartMemPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (h:¬p.Nil) : firstDartCF c p h∈p.darts :=
  (firstDartReadPA c p h (dartsPosPA c p h)).symm ▸ getMemCF p.darts 0 (dartsPosPA c p h)
theorem lastDartMemPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (h:¬p.Nil) : lastDartCF c p h∈p.darts :=
  (lastDartReadPA c p h (dartsPosPA c p h)).symm ▸ getMemCF p.darts (p.darts.length-1) (predLtPA c p.darts.length (dartsPosPA c p h))
end Peanlib.WalkEndDarts

universe u
open SimpleGraph SimpleGraph.Walk Peanlib.WalkIndex Peanlib.WalkDartTake Peanlib.WalkSupport Peanlib.WalkNilIndex Peanlib.WalkEndDarts

namespace Peanlib.ScopeListSum
theorem scopeExact_walk_index_f976c00369041515 : type_of% @SimpleGraph.Walk.adj_penultimate := by
  intro V G a b p h
  exact adjPenultimatePA Replay.exportedNegative p h

theorem scopeExact_walk_index_aedc662f8fa7b675 : ∀ {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b},p.support.get ⟨p.length-1,supportBoundPA Replay.exportedNegative p (p.length-1) (subOneBoundCF p.length)⟩=p.penultimate := by
  intro V G a b p
  exact (supportGetPA Replay.exportedNegative p (p.length-1) (subOneBoundCF p.length)).symm

theorem scopeExact_walk_index_9488d188d0814c8d : type_of% @SimpleGraph.Walk.support_getElem_one := by
  intro V G a b p h
  exact supportReverseGetPA Replay.exportedNegative p 1 h

theorem scopeExact_walk_index_6d4f812c97e4ee69 : ∀ {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} (h:¬p.Nil),p.snd=p.support.get ⟨1,supportBoundPA Replay.exportedNegative p 1 (positiveLenCF p h)⟩ := by
  intro V G a b p h
  exact supportGetPA Replay.exportedNegative p 1 (positiveLenCF p h)

theorem scopeExact_walk_index_1396a581e9f29388 : ∀ {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} (h:¬p.Nil) (h0:0<p.darts.length),firstDartCF Replay.exportedNegative p h=p.darts.get ⟨0,h0⟩ := by
  intro V G a b p h h0
  exact firstDartReadPA Replay.exportedNegative p h h0

theorem scopeExact_walk_index_f2a8035a5034f2dc : ∀ {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} (h:¬p.Nil) (h0:0<p.darts.length),lastDartCF Replay.exportedNegative p h=p.darts.get ⟨p.darts.length-1,predLtPA Replay.exportedNegative p.darts.length h0⟩ := by
  intro V G a b p h h0
  exact lastDartReadPA Replay.exportedNegative p h h0

theorem scopeExact_walk_index_d3f22d68db5805bc : ∀ {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} (h:¬p.Nil),firstDartCF Replay.exportedNegative p h∈p.darts := by
  intro V G a b p h
  exact firstDartMemPA Replay.exportedNegative p h

theorem scopeExact_walk_index_ea1d7f046d5a8690 : ∀ {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} (h:¬p.Nil),lastDartCF Replay.exportedNegative p h∈p.darts := by
  intro V G a b p h
  exact lastDartMemPA Replay.exportedNegative p h

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_walk_index_f976c00369041515
#print axioms Peanlib.ScopeListSum.scopeExact_walk_index_aedc662f8fa7b675
#print axioms Peanlib.ScopeListSum.scopeExact_walk_index_9488d188d0814c8d
#print axioms Peanlib.ScopeListSum.scopeExact_walk_index_6d4f812c97e4ee69
#print axioms Peanlib.ScopeListSum.scopeExact_walk_index_1396a581e9f29388
#print axioms Peanlib.ScopeListSum.scopeExact_walk_index_f2a8035a5034f2dc
#print axioms Peanlib.ScopeListSum.scopeExact_walk_index_d3f22d68db5805bc
#print axioms Peanlib.ScopeListSum.scopeExact_walk_index_ea1d7f046d5a8690

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SimpleGraph.Walk.adj_penultimate
  let proof := `Peanlib.ScopeListSum.scopeExact_walk_index_f976c00369041515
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
#print axioms Peanlib.ScopeListSum.scopeExact_walk_index_f976c00369041515

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SimpleGraph.Walk.support_getElem_length_sub_one_eq_penultimate
  let proof := `Peanlib.ScopeListSum.scopeExact_walk_index_aedc662f8fa7b675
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
#print axioms Peanlib.ScopeListSum.scopeExact_walk_index_aedc662f8fa7b675

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SimpleGraph.Walk.support_getElem_one
  let proof := `Peanlib.ScopeListSum.scopeExact_walk_index_9488d188d0814c8d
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
#print axioms Peanlib.ScopeListSum.scopeExact_walk_index_9488d188d0814c8d

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SimpleGraph.Walk.snd_eq_support_getElem_one
  let proof := `Peanlib.ScopeListSum.scopeExact_walk_index_6d4f812c97e4ee69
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
#print axioms Peanlib.ScopeListSum.scopeExact_walk_index_6d4f812c97e4ee69

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SimpleGraph.Walk.firstDart_eq
  let proof := `Peanlib.ScopeListSum.scopeExact_walk_index_1396a581e9f29388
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
#print axioms Peanlib.ScopeListSum.scopeExact_walk_index_1396a581e9f29388

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SimpleGraph.Walk.lastDart_eq
  let proof := `Peanlib.ScopeListSum.scopeExact_walk_index_f2a8035a5034f2dc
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
#print axioms Peanlib.ScopeListSum.scopeExact_walk_index_f2a8035a5034f2dc

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SimpleGraph.Walk.firstDart_mem_darts
  let proof := `Peanlib.ScopeListSum.scopeExact_walk_index_d3f22d68db5805bc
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
#print axioms Peanlib.ScopeListSum.scopeExact_walk_index_d3f22d68db5805bc

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SimpleGraph.Walk.lastDart_mem_darts
  let proof := `Peanlib.ScopeListSum.scopeExact_walk_index_ea1d7f046d5a8690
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
#print axioms Peanlib.ScopeListSum.scopeExact_walk_index_ea1d7f046d5a8690
