import Lean.Util.CollectAxioms
import Mathlib.Combinatorics.SimpleGraph.Paths
import Replay
set_option linter.unusedVariables false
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

theorem mulAssoc (a b c : Nat) : a * b * c = a * (b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ b, Nat.mul_add, ih]

end Peanlib.Compare

namespace Peanlib.FunctionIterate
open Function
universe u v
abbrev C := (((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0))))  →  ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + (Nat.succ n1)) = (Nat.succ (n0 + n1)))))  →  ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 * (Nat.succ n1)) = ((n0 * n1) + n0))))  →  ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 * n1) = (n1 * n0))))  →  ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n1) + n2) = (n0 + (n1 + n2))))))  →  ((((∀ n0 : Nat, ((n0 + 0) = n0))  →  ((∀ n0 : Nat, ((n0 * 0) = 0))  →  False))  →  False)  →  False))  →  False)  →  False))  →  False)  →  False))  →  False)  →  False))  →  False)  →  False))  →  False)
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
abbrev SC := (((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0))))  →  ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + (Nat.succ n1)) = (Nat.succ (n0 + n1)))))  →  ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 * (Nat.succ n1)) = ((n0 * n1) + n0))))  →  ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 * n1) = (n1 * n0))))  →  ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n1) + n2) = (n0 + (n1 + n2))))))  →  ((((∀ n0 : Nat, ((n0 + 0) = n0))  →  ((∀ n0 : Nat, ((n0 * 0) = 0))  →  False))  →  False)  →  False))  →  False)  →  False))  →  False)  →  False))  →  False)  →  False))  →  False)  →  False))  →  False)  →  ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n1 + n3) = n0)  →  False))  →  False)  →  ((n1 + n2) = n0))  →  ((((∀ n3 : Nat, (((n0 + n3) = n1)  →  False))  →  False)  →  (n2 = 0))  →  False))  →  False)  →  (((∀ n3 : Nat, (((n1 + n3) = n0)  →  False))  →  False)  →  ((n1 + n2) = n0))))))  →  ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n1 + n3) = n0)  →  False))  →  False)  →  ((n1 + n2) = n0))  →  ((((∀ n3 : Nat, (((n0 + n3) = n1)  →  False))  →  False)  →  (n2 = 0))  →  False))  →  False)  →  (((∀ n3 : Nat, (((n0 + n3) = n1)  →  False))  →  False)  →  (n2 = 0))))))  →  False))  →  False)  →  False))  →  False)

theorem baseC (c:SC) : C := fun h=>c (fun b _=>b h)

theorem itSubAddPA (c:SC) {m n:Nat} (h:n≤m) : n+(m-n)=m :=
  Decidable.byContradiction (fun no=>c (fun _ r=>r (fun law _=>no (law m n (m-n) ((nsubIff _ _ _).mpr rfl) ((nleIff _ _).mpr h)))))

theorem itSubZeroPA (c:SC) {m n:Nat} (h:m≤n) : m-n=0 :=
  Decidable.byContradiction (fun no=>c (fun _ r=>r (fun _ law=>no (law m n (m-n) ((nsubIff _ _ _).mpr rfl) ((nleIff _ _).mpr h)))))

end Peanlib.FunctionIterate

namespace Peanlib.WalkLength
open SimpleGraph SimpleGraph.Walk Peanlib.FunctionIterate
universe u
abbrev Cert := (((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0))))  →  ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + (Nat.succ n1)) = (Nat.succ (n0 + n1)))))  →  ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 * (Nat.succ n1)) = ((n0 * n1) + n0))))  →  ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 * n1) = (n1 * n0))))  →  ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n1) + n2) = (n0 + (n1 + n2))))))  →  ((((∀ n0 : Nat, ((n0 + 0) = n0))  →  ((∀ n0 : Nat, ((n0 * 0) = 0))  →  False))  →  False)  →  False))  →  False)  →  False))  →  False)  →  False))  →  False)  →  False))  →  False)  →  False))  →  False)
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
theorem listMapLengthPA (c:Cert) {α β:Type u} (f:α → β) (l:List α) : (l.map f).length=l.length := by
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
theorem mapGetCF {α β:Type u} (f:α → β) (l:List α) (n:Nat) (h:n<(l.map f).length) (h':n<l.length) :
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

namespace Peanlib.WalkDropLists
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkSupportTake Peanlib.WalkDartIndex Peanlib.WalkDartTake Peanlib.FunctionIterate
universe u
abbrev Cert := Peanlib.WalkIndex.Cert
theorem listDropLenPA (c:Cert) {α:Type u} (l:List α) (n:Nat) : (l.drop n).length=l.length-n := by
  induction l generalizing n with
  | nil=>cases n <;> exact (itSubZeroPA (subC c) (Nat.zero_le _)).symm
  | cons a l ih=>
    cases n with
    | zero=>rfl
    | succ n=>exact (ih n).trans (subSuccPA c l.length n).symm
theorem listDropGetPA (c:Cert) {α:Type u} (l:List α) (n i:Nat) (h:i<(l.drop n).length) (h':n+i<l.length) :
    (l.drop n).get ⟨i,h⟩=l.get ⟨n+i,h'⟩ := by
  induction l generalizing n i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h')
  | cons a l ih=>
    cases n with
    | zero=>
      have e:0+i=i:=addLeftZeroPA (arithC c) i
      change (a::l).get ⟨i,h⟩=(a::l).get ⟨0+i,h'⟩
      exact congrArg (fun j:Fin (a::l).length=>(a::l).get j) (Fin.eq_of_val_eq e.symm)
    | succ n=>
      have e:n.succ+i=(n+i).succ:=addLeftStepPA (arithC c) n i
      have hn:(n+i).succ<(a::l).length:=e ▸ h'
      have hl:n+i<l.length:=Nat.lt_of_succ_lt_succ hn
      exact (ih n i h hl).trans (by
        change (a::l).get ⟨(n+i)+1,Nat.succ_lt_succ hl⟩=(a::l).get ⟨n.succ+i,h'⟩
        apply congrArg (fun j:Fin (a::l).length=>(a::l).get j)
        apply Fin.eq_of_val_eq
        exact e.symm)
theorem leAddBoundCF (a b:Nat) : a≤a+b := by
  induction b with
  | zero=>exact Nat.le_refl _
  | succ b ih=>exact Nat.le_trans ih (Nat.le_succ _)
theorem subBySumPA (c:Cert) (a b x:Nat) (e:b+x=a) : a-b=x := by
  have h:b≤a:=e ▸ leAddBoundCF b x
  exact addCancelCF c b _ _ ((itSubAddPA (subC c) h).trans e.symm)
theorem supportDropArithPA (c:Cert) (n l:Nat) : l-n+1=(l+1)-min n l := by
  cases Nat.le_total n l with
  | inl h=>
    have he:n+(l-n+1)=l+1:=(addSucc (arithC c) n (l-n)).trans (congrArg Nat.succ (itSubAddPA (subC c) h))
    rw [minLeftPA c h]
    exact (subBySumPA c _ _ _ he).symm
  | inr h=>
    rw [minRightPA c h,itSubZeroPA (subC c) h]
    exact (subBySumPA c (l+1) l 1 rfl).symm
theorem supportDropLenPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) :
    (p.drop n).support.length=(p.support.drop (min n p.length)).length := by
  calc
    _ = (p.drop n).length+1 := walkSupportLengthPA (arithC c) _
    _ = p.length-n+1 := congrArg Nat.succ (walkDropLenPA c p n)
    _ = (p.length+1)-min n p.length := supportDropArithPA c n p.length
    _ = p.support.length-min n p.length:=congrArg (fun k=>k-min n p.length) (walkSupportLengthPA (arithC c) p).symm
    _ = _ := (listDropLenPA c p.support _).symm
theorem sumLessOfSubPA (c:Cert) (n i l:Nat) (h:i<l-n) : n+i<l := by
  have hn:n≤l:=by
    cases Nat.le_total n l with
    | inl h=>exact h
    | inr h'=>have e:=itSubZeroPA (subC c) h';rw [e] at h;exact False.elim (Nat.not_lt_zero _ h)
  have e:=itSubAddPA (subC c) hn
  have hp:n+i<n+(l-n):=Nat.add_lt_add_left h n
  exact e ▸ hp
theorem supportDropPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) :
    (p.drop n).support=p.support.drop (min n p.length) := by
  apply listExtGetCF _ _ (supportDropLenPA c p n)
  intro i h h'
  have hi:i<p.support.length-min n p.length:=listDropLenPA c p.support _ ▸ h'
  have hb:min n p.length+i<p.support.length:=sumLessOfSubPA c _ i _ hi
  have hb':min n p.length+i≤p.length:=Nat.le_of_lt_succ (Eq.mp (congrArg (fun k=>min n p.length+i<k) (walkSupportLengthPA (arithC c) p)) hb)
  have e:p.getVert (n+i)=p.getVert (min n p.length+i):=by
    cases Nat.le_total n p.length with
    | inl h=>rw [minLeftPA c h]
    | inr h=>
      rw [minRightPA c h]
      exact (walkEndpointPA c p _ (Nat.le_trans h (leAddBoundCF n i))).trans (walkEndpointPA c p _ (leAddBoundCF p.length i)).symm
  calc
    _ = (p.drop n).getVert i := supportReverseGetPA c _ _ h
    _ = p.getVert (n+i) := walkDropVertPA c p n i
    _ = p.getVert (min n p.length+i) := e
    _ = p.support.get ⟨min n p.length+i,hb⟩ := supportGetPA c p _ hb'
    _ = _ := (listDropGetPA c p.support _ i h' hb).symm
theorem dartsDropLenPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) :
    (p.drop n).darts.length=(p.darts.drop n).length := by
  calc
    _ = (p.drop n).length := walkDartsLengthPA (arithC c) _
    _ = p.length-n := walkDropLenPA c p n
    _ = p.darts.length-n := congrArg (fun x=>x-n) (walkDartsLengthPA (arithC c) p).symm
    _ = _ := (listDropLenPA c p.darts n).symm
theorem edgesDropLenPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) :
    (p.drop n).edges.length=(p.edges.drop n).length := by
  calc
    _ = (p.drop n).length := walkEdgesLengthPA (arithC c) _
    _ = p.length-n := walkDropLenPA c p n
    _ = p.edges.length-n := congrArg (fun x=>x-n) (walkEdgesLengthPA (arithC c) p).symm
    _ = _ := (listDropLenPA c p.edges n).symm
theorem dartsDropPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) :
    (p.drop n).darts=p.darts.drop n := by
  apply listExtGetCF _ _ (dartsDropLenPA c p n)
  intro i h h'
  have hi:i<p.darts.length-n:=listDropLenPA c p.darts n ▸ h'
  have hd:n+i<p.darts.length:=sumLessOfSubPA c n i _ hi
  have e0:=walkDropVertPA c p n i
  have e1:=walkDropVertPA c p n (i+1)
  have ql:=dartGetPA c (p.drop n) i h
  have qr:=dartGetPA c p (n+i) hd
  have q:=listDropGetPA c p.darts n i h' hd
  apply dartEqCF
  · exact (congrArg (fun d:G.Dart=>d.fst) ql).trans (e0.trans ((congrArg (fun d:G.Dart=>d.fst) qr).symm.trans (congrArg (fun d:G.Dart=>d.fst) q).symm))
  · exact (congrArg (fun d:G.Dart=>d.snd) ql).trans (e1.trans ((congrArg (fun d:G.Dart=>d.snd) qr).symm.trans (congrArg (fun d:G.Dart=>d.snd) q).symm))
theorem edgesDropPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) :
    (p.drop n).edges=p.edges.drop n := by
  apply listExtGetCF _ _ (edgesDropLenPA c p n)
  intro i h h'
  have hi:i<p.edges.length-n:=listDropLenPA c p.edges n ▸ h'
  have he:n+i<p.edges.length:=sumLessOfSubPA c n i _ hi
  have e0:=walkDropVertPA c p n i
  have e1:=walkDropVertPA c p n (i+1)
  calc
    _ = s((p.drop n).getVert i,(p.drop n).getVert (i+1)) := edgeGetPA c (p.drop n) i h
    _ = s(p.getVert (n+i),p.getVert (n+i+1)) := congrArg₂ (fun a b=>s(a,b)) e0 e1
    _ = p.edges.get ⟨n+i,he⟩ := (edgeGetPA c p (n+i) he).symm
    _ = _ := (listDropGetPA c p.edges n i h' he).symm
end Peanlib.WalkDropLists

namespace Peanlib.WalkAppendLists
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkSupportTake Peanlib.WalkDartIndex Peanlib.WalkDartTake Peanlib.WalkDropLists Peanlib.FunctionIterate
universe u
abbrev Cert := Peanlib.WalkIndex.Cert
theorem listAppendLengthPA (c:Cert) {α:Type u} (l r:List α) : (l++r).length=l.length+r.length := by
  induction l with
  | nil=>exact (addLeftZeroPA (arithC c) r.length).symm
  | cons a l ih=>exact (congrArg Nat.succ ih).trans (addLeftStepPA (arithC c) l.length r.length).symm
theorem listGetIndexEqCF {α:Type u} (l:List α) (i j:Nat) (h:i<l.length) (h':j<l.length) (e:i=j) :
    l.get ⟨i,h⟩=l.get ⟨j,h'⟩ :=
  congrArg (fun n:Fin l.length=>l.get n) (Fin.eq_of_val_eq e)
theorem appendReadLeftCF {α:Type u} (l r:List α) (i:Nat) (h:i<l.length) (h':i<(l++r).length) :
    (l++r).get ⟨i,h'⟩=l.get ⟨i,h⟩ := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>
    cases i with
    | zero=>rfl
    | succ i=>exact ih i (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ h')
theorem appendReadRightPA (c:Cert) {α:Type u} (l r:List α) (i:Nat) (h:i<r.length) (h':l.length+i<(l++r).length) :
    (l++r).get ⟨l.length+i,h'⟩=r.get ⟨i,h⟩ := by
  induction l with
  | nil=>
    change r.get ⟨0+i,h'⟩=r.get ⟨i,h⟩
    exact listGetIndexEqCF r _ _ h' h (addLeftZeroPA (arithC c) i)
  | cons a l ih=>
    have e:l.length.succ+i=(l.length+i).succ:=addLeftStepPA (arithC c) l.length i
    have hn:(l.length+i).succ<((a::l)++r).length:=e ▸ h'
    exact (listGetIndexEqCF ((a::l)++r) _ _ h' hn e).trans (ih (Nat.lt_of_succ_lt_succ hn))
theorem ltCancelPA (c:Cert) (n a b:Nat) (h:n+a<n+b) : a<b := by
  induction n with
  | zero=>
    exact Eq.mp (congrArg₂ (fun x y=>x<y) (addLeftZeroPA (arithC c) a) (addLeftZeroPA (arithC c) b)) h
  | succ n ih=>
    have hh:(n+a).succ<(n+b).succ:=Eq.mp (congrArg₂ (fun x y=>x<y) (addLeftStepPA (arithC c) n a) (addLeftStepPA (arithC c) n b)) h
    exact ih (Nat.lt_of_succ_lt_succ hh)
theorem dropLastTakeCF {α:Type u} (l:List α) : l.dropLast=l.take (l.length-1) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    cases l with
    | nil=>rfl
    | cons b l=>exact congrArg (List.cons a) ih
theorem supportDropLastTakePA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) :
    p.support.dropLast=p.support.take p.length := by
  rw [dropLastTakeCF,walkSupportLengthPA (arithC c) p]
  exact congrArg p.support.take ((subSuccPA c p.length 0).trans (Nat.sub_zero p.length))
theorem supportDropLastLengthPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) :
    p.support.dropLast.length=p.length := by
  rw [supportDropLastTakePA c p,listTakeLenPA c,walkSupportLengthPA (arithC c) p]
  exact minLeftPA c (Nat.le_succ _)
theorem listTransportReadCF {α:Type u} (l r:List α) (e:l=r) (i:Nat) (h:i<l.length) (h':i<r.length) :
    l.get ⟨i,h⟩=r.get ⟨i,h'⟩ := by cases e;rfl
theorem supportDropLastReadPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (i:Nat) (h:i<p.support.dropLast.length) :
    p.support.dropLast.get ⟨i,h⟩=p.getVert i := by
  have hi:i<p.length:=supportDropLastLengthPA c p ▸ h
  have ht:i<(p.support.take p.length).length:=congrArg List.length (supportDropLastTakePA c p) ▸ h
  have hs:=supportBoundPA c p i (Nat.le_of_lt hi)
  exact (listTransportReadCF _ _ (supportDropLastTakePA c p) i h ht).trans
    ((listTakeGetCF p.support p.length i ht hs).trans (supportReverseGetPA c p i hs))
theorem supportDropLastConcatPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) :
    p.support.dropLast++[v]=p.support := by
  have le:(p.support.dropLast++[v]).length=p.support.length:=
    (listAppendLengthPA c _ _).trans ((congrArg Nat.succ (supportDropLastLengthPA c p)).trans (walkSupportLengthPA (arithC c) p).symm)
  apply listExtGetCF _ _ le
  intro i h h'
  by_cases hi:i<p.length
  · have hd:i<p.support.dropLast.length:=(supportDropLastLengthPA c p).symm ▸ hi
    exact (appendReadLeftCF _ [v] i hd h).trans ((supportDropLastReadPA c p i hd).trans (supportReverseGetPA c p i h').symm)
  · have he:i=p.length:=Nat.le_antisymm (Nat.le_of_lt_succ (Eq.mp (congrArg (fun k=>i<k) (walkSupportLengthPA (arithC c) p)) h')) (Nat.le_of_not_gt hi)
    have e:p.support.dropLast.length+0=i:=(addZero (arithC c) _).trans ((supportDropLastLengthPA c p).trans he.symm)
    have hh:p.support.dropLast.length+0<(p.support.dropLast++[v]).length:=e.symm ▸ h
    exact (listGetIndexEqCF _ _ _ h hh e.symm).trans ((appendReadRightPA c _ [v] 0 (Nat.zero_lt_succ _) hh).trans
      ((walkEndpointPA c p i (Nat.le_of_eq he.symm)).symm.trans (supportReverseGetPA c p i h').symm))
theorem supportAppendDropLastPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v w:V} (p:G.Walk u v) (q:G.Walk v w) :
    (p.append q).support=p.support.dropLast++q.support := by
  have len:(p.append q).support.length=(p.support.dropLast++q.support).length:=by
    calc
      _ = (p.append q).length+1 := walkSupportLengthPA (arithC c) _
      _ = p.length+q.length+1 := congrArg Nat.succ (walkAppendLengthPA (arithC c) p q)
      _ = p.length+(q.length+1) := (addSucc (arithC c) p.length q.length).symm
      _ = p.support.dropLast.length+q.support.length := congrArg₂ Nat.add (supportDropLastLengthPA c p).symm (walkSupportLengthPA (arithC c) q).symm
      _ = _ := (listAppendLengthPA c _ _).symm
  apply listExtGetCF _ _ len
  intro i h h'
  by_cases hi:i<p.length
  · have hp:i<p.support.dropLast.length:=(supportDropLastLengthPA c p).symm ▸ hi
    have e:(p.append q).getVert i=p.getVert i:=(walkAppendVertPA c p q i).trans (if_pos hi)
    exact (supportReverseGetPA c _ _ h).trans (e.trans ((supportDropLastReadPA c p i hp).symm.trans (appendReadLeftCF _ _ i hp h').symm))
  · let k:=i-p.length
    have e:p.length+k=i:=itSubAddPA (subC c) (Nat.le_of_not_gt hi)
    have hh:i<p.support.dropLast.length+q.support.length:=listAppendLengthPA c _ _ ▸ h'
    have he:p.support.dropLast.length+k=i:=(congrArg (fun a=>a+k) (supportDropLastLengthPA c p)).trans e
    have hk:k<q.support.length:=ltCancelPA c p.support.dropLast.length k _ (he.symm ▸ hh)
    have hr:p.support.dropLast.length+k<(p.support.dropLast++q.support).length:=he.symm ▸ h'
    have er:(p.append q).getVert i=q.getVert k:=(walkAppendVertPA c p q i).trans (if_neg hi)
    calc
      _ = (p.append q).getVert i := supportReverseGetPA c _ _ h
      _ = q.getVert k := er
      _ = q.support.get ⟨k,hk⟩ := (supportReverseGetPA c q k hk).symm
      _ = (p.support.dropLast++q.support).get ⟨p.support.dropLast.length+k,hr⟩ := (appendReadRightPA c _ _ k hk hr).symm
      _ = _ := listGetIndexEqCF _ _ _ hr h' he
theorem supportHeadTailCF {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) : p.support=u::p.support.tail := by cases p <;> rfl
theorem appendAssocCF {α:Type u} (a b d:List α) : (a++b)++d=a++(b++d) := by
  induction a with
  | nil=>rfl
  | cons x a ih=>exact congrArg (List.cons x) ih
theorem supportAppendPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v w:V} (p:G.Walk u v) (q:G.Walk v w) :
    (p.append q).support=p.support++q.support.tail := by
  calc
    _ = p.support.dropLast++q.support := supportAppendDropLastPA c p q
    _ = p.support.dropLast++([v]++q.support.tail) := congrArg (List.append p.support.dropLast) (supportHeadTailCF q)
    _ = (p.support.dropLast++[v])++q.support.tail := (appendAssocCF _ _ _).symm
    _ = p.support++q.support.tail := congrArg (fun l=>l++q.support.tail) (supportDropLastConcatPA c p)
end Peanlib.WalkAppendLists

namespace Peanlib.WalkAppendDarts
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkSupportTake Peanlib.WalkDartIndex Peanlib.WalkDartTake Peanlib.WalkDropLists Peanlib.WalkAppendLists Peanlib.FunctionIterate
universe u
abbrev Cert := Peanlib.WalkIndex.Cert
theorem appendVertLeftPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} (p:G.Walk a b) (q:G.Walk b d) (i:Nat) (h:i≤p.length) :
    (p.append q).getVert i=p.getVert i :=
  (leftAppendVertPA c p q i).trans (if_pos h)
theorem appendVertRightPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} (p:G.Walk a b) (q:G.Walk b d) (i:Nat) (h:p.length≤i) :
    (p.append q).getVert i=q.getVert (i-p.length) :=
  (walkAppendVertPA c p q i).trans (if_neg (Nat.not_lt_of_ge h))
theorem subStepRightPA (c:Cert) (i l:Nat) (h:l≤i) : i+1-l=(i-l)+1 :=
  subBySumPA c (i+1) l (i-l+1) ((addSucc (arithC c) l (i-l)).trans (congrArg Nat.succ (itSubAddPA (subC c) h)))
theorem dartsAppendLenPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} (p:G.Walk a b) (q:G.Walk b d) :
    (p.append q).darts.length=(p.darts++q.darts).length := by
  calc
    _ = (p.append q).length := walkDartsLengthPA (arithC c) _
    _ = p.length+q.length := walkAppendLengthPA (arithC c) p q
    _ = p.darts.length+q.darts.length := congrArg₂ Nat.add (walkDartsLengthPA (arithC c) p).symm (walkDartsLengthPA (arithC c) q).symm
    _ = _ := (listAppendLengthPA c _ _).symm
theorem edgesAppendLenPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} (p:G.Walk a b) (q:G.Walk b d) :
    (p.append q).edges.length=(p.edges++q.edges).length := by
  calc
    _ = (p.append q).length := walkEdgesLengthPA (arithC c) _
    _ = p.length+q.length := walkAppendLengthPA (arithC c) p q
    _ = p.edges.length+q.edges.length := congrArg₂ Nat.add (walkEdgesLengthPA (arithC c) p).symm (walkEdgesLengthPA (arithC c) q).symm
    _ = _ := (listAppendLengthPA c _ _).symm
theorem dartsAppendPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} (p:G.Walk a b) (q:G.Walk b d) :
    (p.append q).darts=p.darts++q.darts := by
  apply listExtGetCF _ _ (dartsAppendLenPA c p q)
  intro i h h'
  have dl:=dartGetPA c (p.append q) i h
  by_cases hi:i<p.length
  · have hp:i<p.darts.length:=(walkDartsLengthPA (arithC c) p).symm ▸ hi
    have dr:=dartGetPA c p i hp
    have hr:=appendReadLeftCF p.darts q.darts i hp h'
    apply dartEqCF
    · exact (congrArg (fun d:G.Dart=>d.fst) dl).trans ((appendVertLeftPA c p q i (Nat.le_of_lt hi)).trans ((congrArg (fun d:G.Dart=>d.fst) dr).symm.trans (congrArg (fun d:G.Dart=>d.fst) hr).symm))
    · exact (congrArg (fun d:G.Dart=>d.snd) dl).trans ((appendVertLeftPA c p q (i+1) hi).trans ((congrArg (fun d:G.Dart=>d.snd) dr).symm.trans (congrArg (fun d:G.Dart=>d.snd) hr).symm))
  · let k:=i-p.length
    have hle:p.length≤i:=Nat.le_of_not_gt hi
    have e:p.darts.length+k=i:=(congrArg (fun a=>a+k) (walkDartsLengthPA (arithC c) p)).trans (itSubAddPA (subC c) hle)
    have hsum:i<p.darts.length+q.darts.length:=listAppendLengthPA c _ _ ▸ h'
    have hk:k<q.darts.length:=ltCancelPA c p.darts.length k _ (e.symm ▸ hsum)
    have hsum':p.darts.length+k<(p.darts++q.darts).length:=e.symm ▸ h'
    have dr:=dartGetPA c q k hk
    have hr:=(listGetIndexEqCF _ _ _ h' hsum' e.symm).trans (appendReadRightPA c p.darts q.darts k hk hsum')
    have e0:=appendVertRightPA c p q i hle
    have e1:=(appendVertRightPA c p q (i+1) (Nat.le_trans hle (Nat.le_succ _))).trans (congrArg q.getVert (subStepRightPA c i p.length hle))
    apply dartEqCF
    · exact (congrArg (fun d:G.Dart=>d.fst) dl).trans (e0.trans ((congrArg (fun d:G.Dart=>d.fst) dr).symm.trans (congrArg (fun d:G.Dart=>d.fst) hr).symm))
    · exact (congrArg (fun d:G.Dart=>d.snd) dl).trans (e1.trans ((congrArg (fun d:G.Dart=>d.snd) dr).symm.trans (congrArg (fun d:G.Dart=>d.snd) hr).symm))
theorem edgesAppendPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} (p:G.Walk a b) (q:G.Walk b d) :
    (p.append q).edges=p.edges++q.edges := by
  apply listExtGetCF _ _ (edgesAppendLenPA c p q)
  intro i h h'
  have dl:=edgeGetPA c (p.append q) i h
  by_cases hi:i<p.length
  · have hp:i<p.edges.length:=(walkEdgesLengthPA (arithC c) p).symm ▸ hi
    have dr:=edgeGetPA c p i hp
    have hr:=appendReadLeftCF p.edges q.edges i hp h'
    exact dl.trans ((congrArg₂ (fun a b=>s(a,b)) (appendVertLeftPA c p q i (Nat.le_of_lt hi)) (appendVertLeftPA c p q (i+1) hi)).trans (dr.symm.trans hr.symm))
  · let k:=i-p.length
    have hle:p.length≤i:=Nat.le_of_not_gt hi
    have e:p.edges.length+k=i:=(congrArg (fun a=>a+k) (walkEdgesLengthPA (arithC c) p)).trans (itSubAddPA (subC c) hle)
    have hsum:i<p.edges.length+q.edges.length:=listAppendLengthPA c _ _ ▸ h'
    have hk:k<q.edges.length:=ltCancelPA c p.edges.length k _ (e.symm ▸ hsum)
    have hsum':p.edges.length+k<(p.edges++q.edges).length:=e.symm ▸ h'
    have dr:=edgeGetPA c q k hk
    have hr:=(listGetIndexEqCF _ _ _ h' hsum' e.symm).trans (appendReadRightPA c p.edges q.edges k hk hsum')
    have e0:=appendVertRightPA c p q i hle
    have e1:=(appendVertRightPA c p q (i+1) (Nat.le_trans hle (Nat.le_succ _))).trans (congrArg q.getVert (subStepRightPA c i p.length hle))
    exact dl.trans ((congrArg₂ (fun a b=>s(a,b)) e0 e1).trans (dr.symm.trans hr.symm))
theorem concatAppendCF {α:Type u} (l:List α) (a:α) : l++[a]=l.concat a := by
  induction l with | nil=>rfl | cons x l ih=>exact congrArg (List.cons x) ih
end Peanlib.WalkAppendDarts

namespace Peanlib.WalkDecompose
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkSupportTake Peanlib.WalkDropLists Peanlib.WalkAppendLists Peanlib.FunctionIterate
universe u
abbrev Cert := Peanlib.WalkIndex.Cert
theorem supportHeadCF {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) : p.support.head?=some a := by cases p <;> rfl
theorem walkExtSupportPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p q:G.Walk a b) (e:p.support=q.support) : p=q := by
  have len: p.length=q.length:=Nat.succ.inj ((walkSupportLengthPA (arithC c) p).symm.trans ((congrArg List.length e).trans (walkSupportLengthPA (arithC c) q)))
  induction p with
  | nil=>
    cases q with
    | nil=>rfl
    | cons h q=>nomatch len
  | cons h p ih=>
    cases q with
    | nil=>nomatch len
    | cons h' q=>
      have et:p.support=q.support:=(List.cons.inj e).2
      have ee:=congrArg List.head? et
      rw [supportHeadCF p,supportHeadCF q] at ee
      have he:=Option.some.inj ee
      cases he
      have ep:=ih q et (Nat.succ.inj len)
      cases ep
      rfl
theorem supportCopyCF {V:Type u} {G:SimpleGraph V} {a b d e:V} (p:G.Walk a b) (h:a=d) (h':b=e) :
    (p.copy h h').support=p.support := by cases h;cases h';rfl
theorem takeAllCF {α:Type u} (l:List α) (n:Nat) (h:l.length≤n) : l.take n=l := by
  induction l generalizing n with
  | nil=>cases n <;> rfl
  | cons a l ih=>
    cases n with
    | zero=>exact False.elim (Nat.not_succ_le_zero _ h)
    | succ n=>exact congrArg (List.cons a) (ih n (Nat.le_of_succ_le_succ h))
theorem nestedTakeLeftCF {α:Type u} (l:List α) (n m:Nat) (h:m≤n) : (l.take n).take m=l.take m := by
  induction l generalizing n m with
  | nil=>cases n <;> cases m <;> rfl
  | cons a l ih=>
    cases m with
    | zero=>rfl
    | succ m=>
      cases n with
      | zero=>exact False.elim (Nat.not_succ_le_zero _ h)
      | succ n=>exact congrArg (List.cons a) (ih n m (Nat.le_of_succ_le_succ h))
theorem nestedTakePA (c:Cert) {α:Type u} (l:List α) (n m:Nat) : (l.take n).take m=l.take (min n m) := by
  cases Nat.le_total n m with
  | inl h=>
    rw [minLeftPA c h]
    apply takeAllCF
    rw [listTakeLenPA c l n]
    exact Nat.le_trans (minLeLeftPA c n l.length) h
  | inr h=>rw [minRightPA c h];exact nestedTakeLeftCF l n m h
theorem takeAllWalkPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (n:Nat) (h:p.length≤n) :
    p.take n=p.copy rfl (walkEndpointPA c p n h).symm := by
  apply walkExtSupportPA c
  rw [supportTakePA c p n,supportCopyCF]
  apply takeAllCF
  rw [walkSupportLengthPA (arithC c) p]
  exact Nat.succ_le_succ h
theorem takeTakeWalkPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (n m:Nat) :
    (p.take n).take m=(p.take (min n m)).copy rfl (walkTakeVertPA c p n m).symm := by
  apply walkExtSupportPA c
  rw [supportCopyCF,supportTakePA c (p.take n) m,supportTakePA c p n,supportTakePA c p (min n m),nestedTakePA c, minSuccPA c n m]
theorem listTakeDropCF {α:Type u} (l:List α) (n:Nat) : l.take n++l.drop n=l := by
  induction l generalizing n with
  | nil=>cases n <;> rfl
  | cons a l ih=>cases n with | zero=>rfl | succ n=>exact congrArg (List.cons a) (ih n)
theorem appendTakeDropWalkPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (n:Nat) :
    (p.take n).append (p.drop n)=p := by
  apply walkExtSupportPA c
  rw [supportAppendDropLastPA c,supportDropLastTakePA c,supportTakePA c,walkTakeLenPA c,supportDropPA c]
  have h:min n p.length≤n+1:=Nat.le_trans (minLeLeftPA c n p.length) (Nat.le_succ _)
  rw [nestedTakeLeftCF _ _ _ h]
  exact listTakeDropCF p.support (min n p.length)
theorem listDropDropPA (c:Cert) {α:Type u} (l:List α) (n m:Nat) : (l.drop n).drop m=l.drop (n+m) := by
  induction l generalizing n with
  | nil=>cases n <;> cases m <;> rfl
  | cons a l ih=>
    cases n with
    | zero=>
      rw [addLeftZeroPA (arithC c) m]
      rfl
    | succ n=>
      rw [addLeftStepPA (arithC c) n m]
      exact ih n
theorem minAddPA (c:Cert) (n m l:Nat) : min n l + min m (l-n)=min (n+m) l := by
  cases Nat.le_total n l with
  | inl h=>
    rw [minLeftPA c h]
    have e:n+(l-n)=l:=itSubAddPA (subC c) h
    cases Nat.le_total m (l-n) with
    | inl hm=>
      rw [minLeftPA c hm]
      have he:n+m≤l:=e ▸ Nat.add_le_add_left hm n
      rw [minLeftPA c he]
    | inr hm=>
      rw [minRightPA c hm,e]
      have he:l≤n+m:=e ▸ Nat.add_le_add_left hm n
      rw [minRightPA c he]
  | inr h=>
    rw [minRightPA c h,itSubZeroPA (subC c) h,minRightPA c (Nat.zero_le m),addZero (arithC c)]
    exact (minRightPA c (Nat.le_trans h (leAddBoundCF n m))).symm
theorem dropDropSupportPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (n m:Nat) :
    ((p.drop n).drop m).support=(p.drop (n+m)).support := by
  rw [supportDropPA c (p.drop n) m,supportDropPA c p n,supportDropPA c p (n+m),walkDropLenPA c,listDropDropPA c,minAddPA c]
theorem dropDropWalkPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (n m:Nat) :
    (p.drop n).drop m=(p.drop (n+m)).copy (walkDropVertPA c p n m).symm rfl := by
  apply walkExtSupportPA c
  rw [supportCopyCF]
  exact dropDropSupportPA c p n m
theorem dropAddWalkPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (n m:Nat) :
    p.drop (n+m)=((p.drop n).drop m).copy (walkDropVertPA c p n m) rfl := by
  apply walkExtSupportPA c
  rw [supportCopyCF]
  exact (dropDropSupportPA c p n m).symm
end Peanlib.WalkDecompose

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

namespace Peanlib.WalkReverse
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkSupportTake Peanlib.WalkDropLists Peanlib.WalkAppendLists Peanlib.WalkAppendDarts Peanlib.WalkDecompose Peanlib.FunctionIterate Peanlib.ScopeListSum
universe u
abbrev Cert := Peanlib.WalkIndex.Cert
theorem reverseAuxAppendCF {V:Type u} {G:SimpleGraph V} {a b d e:V} (p:G.Walk a b) (q:G.Walk a d) (r:G.Walk d e) :
    (p.reverseAux q).append r=p.reverseAux (q.append r) := by
  induction p with
  | nil=>rfl
  | cons h p ih=>exact ih (Walk.cons h.symm q)
theorem reverseConsCF {V:Type u} {G:SimpleGraph V} {a b d:V} (h:G.Adj a b) (p:G.Walk b d) :
    (Walk.cons h p).reverse=p.reverse.concat h.symm :=
  (reverseAuxAppendCF p Walk.nil (Walk.cons h.symm Walk.nil)).symm
theorem positiveSubPA (c:Cert) (a b:Nat) (h:b<a) : 1≤a-b := by
  cases e:a-b with
  | zero=>
    have ee:=itSubAddPA (subC c) (Nat.le_of_lt h)
    rw [e,addZero (arithC c)] at ee
    exact False.elim ((Nat.ne_of_lt h) ee)
  | succ n=>exact Nat.succ_le_succ (Nat.zero_le _)
theorem reverseVertPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (i:Nat) :
    p.reverse.getVert i=p.getVert (p.length-i) := by
  induction p with
  | nil=>rfl
  | cons adj p ih=>
    rw [reverseConsCF]
    change (p.reverse.append (Walk.cons adj.symm Walk.nil)).getVert i=(Walk.cons adj p).getVert (p.length+1-i)
    rw [leftAppendVertPA c,walkReverseLengthPA (arithC c)]
    by_cases h:i≤p.length
    · rw [if_pos h,ih,subStepRightPA c p.length i h]
      rfl
    · rw [if_neg h,itSubZeroPA (subC c) (Nat.lt_of_not_ge h)]
      exact walkEndpointPA c (Walk.cons adj.symm Walk.nil) _ (positiveSubPA c i p.length (Nat.lt_of_not_ge h))
theorem listReverseReadCF {α:Type u} (l:List α) (i j:Nat) (hi:i<l.reverse.length) (hj:j<l.length) (e:i+j+1=l.length) :
    l.reverse.get ⟨i,hi⟩=l.get ⟨j,hj⟩ :=
  Option.some.inj ((rotGetSome l.reverse i hi).symm.trans ((rotRevGet l i j e).trans (rotGetSome l j hj)))
theorem supportReversePA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) :
    p.reverse.support=p.support.reverse := by
  have len:p.reverse.support.length=p.support.reverse.length:=by
    calc
      _ = p.reverse.length+1 := walkSupportLengthPA (arithC c) _
      _ = p.length+1 := congrArg Nat.succ (walkReverseLengthPA (arithC c) p)
      _ = p.support.length := (walkSupportLengthPA (arithC c) p).symm
      _ = _ := (rotRevLen _).symm
  apply listExtGetCF _ _ len
  intro i hi hj
  have hp':i<p.support.length:=rotRevLen p.support ▸ hj
  have hp:i≤p.length:=Nat.le_of_lt_succ (Eq.mp (congrArg (fun k=>i<k) (walkSupportLengthPA (arithC c) p)) hp')
  let j:=p.length-i
  have e:i+j=p.length:=itSubAddPA (subC c) hp
  have e':j+i=p.length:=(addComm (arithC c) j i).trans e
  have hle:j≤p.length:=e' ▸ leAddBoundCF j i
  have hs:j<p.support.length:=supportBoundPA c p j hle
  have he:i+j+1=p.support.length:=(congrArg Nat.succ e).trans (walkSupportLengthPA (arithC c) p).symm
  calc
    _ = p.reverse.getVert i := supportReverseGetPA c _ _ hi
    _ = p.getVert j := reverseVertPA c p i
    _ = p.support.get ⟨j,hs⟩ := supportGetPA c p j hle
    _ = _ := (listReverseReadCF p.support i j hj hs he).symm
theorem reverseAppendCF {α:Type u} (l r:List α) : (l++r).reverse=r.reverse++l.reverse := by
  induction l with
  | nil=>exact (rotAppendNil _).symm
  | cons a l ih=>
    change (a::(l++r)).reverse=r.reverse++(a::l).reverse
    rw [rotReverseCons,ih,rotReverseCons,appendAssocCF]
theorem reverseTwiceCF {α:Type u} (l:List α) : l.reverse.reverse=l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>rw [rotReverseCons,reverseAppendCF,ih];rfl
theorem walkReverseTwicePA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) : p.reverse.reverse=p := by
  apply walkExtSupportPA c
  rw [supportReversePA c p.reverse,supportReversePA c p,reverseTwiceCF]
theorem reverseTailDroppedPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) :
    p.support.dropLast.reverse=p.support.reverse.tail := by
  have e:p.support.reverse=[b].reverse++p.support.dropLast.reverse:=
    (congrArg List.reverse (supportDropLastConcatPA c p).symm).trans (reverseAppendCF _ _)
  exact (congrArg List.tail e).symm
theorem walkReverseAppendPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} (p:G.Walk a b) (q:G.Walk b d) :
    (p.append q).reverse=q.reverse.append p.reverse := by
  apply walkExtSupportPA c
  rw [supportReversePA c (p.append q),supportAppendDropLastPA c p q,reverseAppendCF,supportAppendPA c q.reverse p.reverse,supportReversePA c q,supportReversePA c p,reverseTailDroppedPA c p]
theorem walkReverseConsPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} (h:G.Adj a b) (p:G.Walk b d) :
    (Walk.cons h p).reverse=p.reverse.concat h.symm := by
  apply walkExtSupportPA c
  change (Walk.cons h p).reverse.support=(p.reverse.append (Walk.cons h.symm Walk.nil)).support
  rw [supportReversePA c (Walk.cons h p),supportAppendPA c p.reverse (Walk.cons h.symm Walk.nil),supportReversePA c p]
  exact rotReverseCons a p.support
end Peanlib.WalkReverse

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

namespace Peanlib.WalkSupportRelations
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkSupportTake Peanlib.WalkDropLists Peanlib.WalkAppendLists Peanlib.WalkDartTake Peanlib.WalkEndDarts Peanlib.WalkNilIndex Peanlib.WalkAppendDarts
universe u
abbrev Cert := Peanlib.WalkIndex.Cert
theorem memAppendCF {α:Type u} (a:α) (l r:List α) : a∈l++r↔a∈l∨a∈r := by
  induction l with
  | nil=>exact ⟨Or.inr,fun h=>match h with | .inl h=>nomatch h | .inr h=>h⟩
  | cons b l ih=>
    constructor
    · intro h
      cases h with
      | head=>exact Or.inl (List.Mem.head _)
      | tail _ h=>cases ih.mp h with | inl h=>exact Or.inl (List.Mem.tail _ h) | inr h=>exact Or.inr h
    · intro h
      cases h with
      | inl h=>cases h with | head=>exact List.Mem.head _ | tail _ h=>exact List.Mem.tail _ (ih.mpr (Or.inl h))
      | inr h=>exact List.Mem.tail _ (ih.mpr (Or.inr h))
theorem tailSupportAppendPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} (p:G.Walk a b) (q:G.Walk b d) :
    (p.append q).support.tail=p.support.tail++q.support.tail := by
  rw [supportAppendPA c p q]
  cases p <;> rfl
theorem memTailSupportAppendPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} (p:G.Walk a b) (q:G.Walk b d) (x:V) :
    x∈(p.append q).support.tail↔x∈p.support.tail∨x∈q.support.tail := by
  rw [tailSupportAppendPA c p q]
  exact memAppendCF x _ _
theorem tailMemSupportCF {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (x:V) (h:x∈p.support.tail) :
    x∈p.support := by
  rw [supportHeadTailCF p]
  exact List.Mem.tail _ h
theorem supportMemHeadOrTailCF {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (x:V) (h:x∈p.support) :
    x=a∨x∈p.support.tail := by
  have hh:x∈a::p.support.tail:=supportHeadTailCF p ▸ h
  cases hh with
  | head=>exact Or.inl rfl
  | tail _ hh=>exact Or.inr hh
theorem memSupportAppendPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} (p:G.Walk a b) (q:G.Walk b d) (x:V) :
    x∈(p.append q).support↔x∈p.support∨x∈q.support := by
  rw [supportAppendPA c p q]
  constructor
  · intro h
    cases (memAppendCF x _ _).mp h with
    | inl h=>exact Or.inl h
    | inr h=>exact Or.inr (tailMemSupportCF q x h)
  · intro h
    cases h with
    | inl h=>exact (memAppendCF x _ _).mpr (Or.inl h)
    | inr h=>
      cases supportMemHeadOrTailCF q x h with
      | inl h=>
        have hb:b∈p.support:=Eq.mp (congrArg (fun x=>x∈p.support) (walkEndpointPA c p p.length (Nat.le_refl _))) (getVertMemPA c p p.length)
        exact (memAppendCF x _ _).mpr (Or.inl (h.symm ▸ hb))
      | inr h=>exact (memAppendCF x _ _).mpr (Or.inr h)
theorem supportDropLastPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (h:¬p.Nil) :
    p.dropLast.support=p.support.dropLast := by
  change (p.take (p.length-1)).support=p.support.dropLast
  rw [supportTakePA c,predAddOnePA c p.length (positiveLenCF p h)]
  exact (supportDropLastTakePA c p).symm
theorem supportTailPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (h:¬p.Nil) :
    p.tail.support=p.support.tail := by
  change (p.drop 1).support=p.support.tail
  rw [supportDropPA c,minLeftPA c (positiveLenCF p h)]
  cases p <;> rfl
theorem dartsDropLastPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) :
    p.dropLast.darts=p.darts.dropLast := by
  change (p.take (p.length-1)).darts=p.darts.dropLast
  rw [dartsTakePA c,dropLastTakeCF,walkDartsLengthPA (Peanlib.WalkIndex.arithC c) p]
theorem edgesDropLastPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) :
    p.dropLast.edges=p.edges.dropLast := by
  change (p.take (p.length-1)).edges=p.edges.dropLast
  rw [edgesTakePA c,dropLastTakeCF,walkEdgesLengthPA (Peanlib.WalkIndex.arithC c) p]
end Peanlib.WalkSupportRelations

namespace Peanlib.WalkSubwalkBase
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkSupportTake Peanlib.WalkDropLists Peanlib.WalkAppendLists Peanlib.WalkAppendDarts Peanlib.WalkDecompose Peanlib.WalkSupportRelations Peanlib.FunctionIterate
universe u
abbrev Cert := Peanlib.WalkIndex.Cert
theorem walkAppendNilPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) : p.append Walk.nil=p := by
  apply walkExtSupportPA c
  rw [supportAppendPA c]
  exact Peanlib.ScopeListSum.rotAppendNil p.support
theorem subwalkLengthPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d e:V} {p:G.Walk a b} {q:G.Walk d e} (h:p.IsSubwalk q) :
    p.length≤q.length := by
  obtain ⟨l,r,e⟩:=h
  have he:q.length=(l.length+p.length)+r.length:=(congrArg Walk.length e).trans ((walkAppendLengthPA (arithC c) _ r).trans (congrArg (fun n=>n+r.length) (walkAppendLengthPA (arithC c) l p)))
  have hh:p.length≤l.length+p.length:=(addComm (arithC c) p.length l.length) ▸ leAddBoundCF p.length l.length
  exact he.symm ▸ Nat.le_trans hh (leAddBoundCF _ r.length)
theorem subwalkTakePA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (n:Nat) :
    (p.take n).IsSubwalk p :=
  ⟨Walk.nil,p.drop n,(appendTakeDropWalkPA c p n).symm⟩
theorem subwalkDropPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (n:Nat) :
    (p.drop n).IsSubwalk p :=
  ⟨p.take n,Walk.nil,(appendTakeDropWalkPA c p n).symm.trans (walkAppendNilPA c _).symm⟩
theorem supportInfixOfSubwalkPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d e:V} {p:G.Walk a b} {q:G.Walk d e} (h:p.IsSubwalk q) :
    p.support <:+: q.support := by
  obtain ⟨l,r,eq⟩:=h
  refine ⟨l.support.dropLast,r.support.tail,?_⟩
  exact ((congrArg (fun z=>z++r.support.tail) (supportAppendDropLastPA c l p)).symm.trans (supportAppendPA c (l.append p) r).symm).trans (congrArg Walk.support eq.symm)
theorem dartsInfixOfSubwalkPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d e:V} {p:G.Walk a b} {q:G.Walk d e} (h:p.IsSubwalk q) :
    p.darts <:+: q.darts := by
  obtain ⟨l,r,eq⟩:=h
  refine ⟨l.darts,r.darts,?_⟩
  exact ((congrArg (fun z=>z++r.darts) (dartsAppendPA c l p)).symm.trans (dartsAppendPA c (l.append p) r).symm).trans (congrArg Walk.darts eq.symm)
theorem edgesInfixOfSubwalkPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d e:V} {p:G.Walk a b} {q:G.Walk d e} (h:p.IsSubwalk q) :
    p.edges <:+: q.edges := by
  obtain ⟨l,r,eq⟩:=h
  refine ⟨l.edges,r.edges,?_⟩
  exact ((congrArg (fun z=>z++r.edges) (edgesAppendPA c l p)).symm.trans (edgesAppendPA c (l.append p) r).symm).trans (congrArg Walk.edges eq.symm)
theorem infixSubsetCF {α:Type u} {l r:List α} (h:l<:+:r) (a:α) (ha:a∈l) : a∈r := by
  obtain ⟨p,q,e⟩:=h
  exact e ▸ (memAppendCF a (p++l) q).mpr (Or.inl ((memAppendCF a p l).mpr (Or.inr ha)))
theorem supportSubsetSubwalkPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d e:V} {p:G.Walk a b} {q:G.Walk d e}
    (h:p.IsSubwalk q) (a':V) (ha:a'∈p.support) : a'∈q.support :=
  infixSubsetCF (supportInfixOfSubwalkPA c h) a' ha
theorem edgesSubsetSubwalkPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d e:V} {p:G.Walk a b} {q:G.Walk d e}
    (h:p.IsSubwalk q) (a':Sym2 V) (ha:a'∈p.edges) : a'∈q.edges :=
  infixSubsetCF (edgesInfixOfSubwalkPA c h) a' ha
theorem dartsSubsetSubwalkPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d e:V} {p:G.Walk a b} {q:G.Walk d e}
    (h:p.IsSubwalk q) (a':G.Dart) (ha:a'∈p.darts) : a'∈q.darts :=
  infixSubsetCF (dartsInfixOfSubwalkPA c h) a' ha
end Peanlib.WalkSubwalkBase

namespace Peanlib.WalkSubwalkInfix
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkSupportTake Peanlib.WalkDropLists Peanlib.WalkAppendLists Peanlib.WalkDecompose Peanlib.WalkSubwalkBase Peanlib.FunctionIterate
universe u
abbrev Cert := Peanlib.WalkIndex.Cert
theorem infixGetPA (c:Cert) {α:Type u} (s l t:List α) (i:Nat) (h:i<l.length) :
    ∃ hb:s.length+i<(s++l++t).length,(s++l++t).get ⟨s.length+i,hb⟩=l.get ⟨i,h⟩ := by
  have h0:s.length+i<(s++l).length:=(listAppendLengthPA c s l).symm ▸ Nat.add_lt_add_left h s.length
  have h1:(s++l).length≤(s++l++t).length:=(listAppendLengthPA c (s++l) t).symm ▸ leAddBoundCF (s++l).length t.length
  have hb:=Nat.lt_of_lt_of_le h0 h1
  exact ⟨hb,(appendReadLeftCF (s++l) t _ h0 hb).trans (appendReadRightPA c s l i h h0)⟩
theorem infixVertPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d e:V} (p:G.Walk a b) (q:G.Walk d e) (s t:List V)
    (h:s++p.support++t=q.support) (i:Nat) (hi:i≤p.length) : q.getVert (s.length+i)=p.getVert i := by
  have hp:=supportBoundPA c p i hi
  obtain ⟨h',r⟩:=infixGetPA c s p.support t i hp
  have hq:s.length+i<q.support.length:=congrArg List.length h ▸ h'
  exact (supportReverseGetPA c q _ hq).symm.trans ((listTransportReadCF q.support _ h.symm _ hq h').trans (r.trans (supportReverseGetPA c p i hp)))
theorem infixEndBoundPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d e:V} (p:G.Walk a b) (q:G.Walk d e) (s t:List V)
    (h:s++p.support++t=q.support) : s.length+p.length≤q.length := by
  obtain ⟨hb,_⟩:=infixGetPA c s p.support t p.length (supportBoundPA c p p.length (Nat.le_refl _))
  have hh:s.length+p.length<q.support.length:=congrArg List.length h ▸ hb
  have e':s.length+p.length<q.length+1:=Eq.mp (congrArg (fun k=>s.length+p.length<k) (walkSupportLengthPA (arithC c) q)) hh
  exact Nat.le_of_lt_succ e'
theorem copyLengthCF {V:Type u} {G:SimpleGraph V} {a b d e:V} (p:G.Walk a b) (h:a=d) (h':b=e) : (p.copy h h').length=p.length := by cases h;cases h';rfl
theorem takeAppendBoundaryCF {α:Type u} (l r:List α) : (l++r).take l.length=l := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih
theorem dropAppendBoundaryCF {α:Type u} (l r:List α) : (l++r).drop l.length=r := by induction l with | nil=>rfl | cons a l ih=>exact ih
theorem subwalkOfSupportInfixPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d e:V} (p:G.Walk a b) (q:G.Walk d e)
    (h:p.support<:+:q.support) : p.IsSubwalk q := by
  obtain ⟨s,t,eq⟩:=h
  have hend:s.length+p.length≤q.length:=infixEndBoundPA c p q s t eq
  have hs:s.length≤q.length:=Nat.le_trans (leAddBoundCF s.length p.length) hend
  have ea:q.getVert s.length=a:=(infixVertPA c p q s t eq 0 (Nat.zero_le _)).trans p.getVert_zero
  have eb:q.getVert (s.length+p.length)=b:=(infixVertPA c p q s t eq p.length (Nat.le_refl _)).trans (walkEndpointPA c p p.length (Nat.le_refl _))
  let l:G.Walk d a:=(q.take s.length).copy rfl ea
  let r:G.Walk b e:=(q.drop (s.length+p.length)).copy eb rfl
  have hl:l.length=s.length:=(copyLengthCF (q.take s.length) rfl ea).trans ((walkTakeLenPA c q s.length).trans (minLeftPA c hs))
  have hls:l.support=q.support.take (s.length+1):=(supportCopyCF (q.take s.length) rfl ea).trans (supportTakePA c q s.length)
  have hlt:l.support.dropLast=s:=by
    calc
      _ = l.support.take l.length := supportDropLastTakePA c l
      _ = (q.support.take (s.length+1)).take s.length := congrArg₂ (fun l n=>l.take n) hls hl
      _ = q.support.take s.length := nestedTakeLeftCF q.support (s.length+1) s.length (Nat.le_succ _)
      _ = (s++p.support++t).take s.length := congrArg (fun l=>l.take s.length) eq.symm
      _ = (s++(p.support++t)).take s.length := congrArg (fun l=>l.take s.length) (appendAssocCF s p.support t)
      _ = s := takeAppendBoundaryCF s _
  have hrs:r.support=q.support.drop (s.length+p.length):=(supportCopyCF (q.drop (s.length+p.length)) eb rfl).trans ((supportDropPA c q _).trans (congrArg q.support.drop (minLeftPA c hend)))
  have hrt:r.support.tail=t:=by
    calc
      _ = (q.support.drop (s.length+p.length)).tail := congrArg List.tail hrs
      _ = (q.support.drop (s.length+p.length)).drop 1 := by cases (q.support.drop (s.length+p.length)) <;> rfl
      _ = q.support.drop (s.length+p.length+1) := listDropDropPA c q.support _ 1
      _ = q.support.drop (s++p.support).length := congrArg q.support.drop ((addSucc (arithC c) s.length p.length).symm.trans ((congrArg (Nat.add s.length) (walkSupportLengthPA (arithC c) p).symm).trans (listAppendLengthPA c s p.support).symm))
      _ = (s++p.support++t).drop (s++p.support).length := congrArg (fun l=>l.drop (s++p.support).length) eq.symm
      _ = t := dropAppendBoundaryCF _ _
  refine ⟨l,r,?_⟩
  apply walkExtSupportPA c
  rw [supportAppendPA c (l.append p) r,supportAppendDropLastPA c l p,hlt,hrt]
  exact eq.symm
theorem subwalkSupportIffPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d e:V} (p:G.Walk a b) (q:G.Walk d e) :
    p.IsSubwalk q↔p.support<:+:q.support :=
  ⟨supportInfixOfSubwalkPA c,subwalkOfSupportInfixPA c p q⟩
theorem singletonInfixCF {α:Type u} (a:α) (l:List α) : [a]<:+:l↔a∈l := by
  constructor
  · intro h
    exact infixSubsetCF h a (List.Mem.head [])
  · intro h
    induction h with
    | head l=>exact ⟨[],l,rfl⟩
    | tail b h ih=>
      obtain ⟨s,t,e⟩:=ih
      exact ⟨b::s,t,congrArg (List.cons b) e⟩
theorem nilSubwalkMemPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} (p:G.Walk a b) :
    (Walk.nil:G.Walk d d).IsSubwalk p↔d∈p.support :=
  (subwalkSupportIffPA c (Walk.nil:G.Walk d d) p).trans (singletonInfixCF d p.support)
theorem listEqOfInfixEqLenPA (c:Cert) {α:Type u} (l r:List α) (h:l<:+:r) (hlen:l.length=r.length) : l=r := by
  obtain ⟨s,t,e⟩:=h
  have h0:(s.length+l.length)+t.length=l.length:=
    (congrArg (fun n=>n+t.length) (listAppendLengthPA c s l)).symm.trans ((listAppendLengthPA c (s++l) t).symm.trans ((congrArg List.length e).trans hlen.symm))
  have h1:l.length+(s.length+t.length)=l.length+0:=
    (addAssoc (arithC c) l.length s.length t.length).symm.trans ((congrArg (fun k=>k+t.length) (addComm (arithC c) l.length s.length)).trans h0)
  have hn:s.length+t.length=0:=addCancelCF c l.length _ _ h1
  cases s with
  | nil=>
    cases t with
    | nil=>exact (Peanlib.ScopeListSum.rotAppendNil l).symm.trans e
    | cons a t=>nomatch (addLeftZeroPA (arithC c) _).symm.trans hn
  | cons a s=>
    have hz:s.length.succ≤s.length.succ+t.length:=leAddBoundCF _ _
    exact False.elim (Nat.not_succ_le_zero _ (hn ▸ hz))
theorem subwalkAntisymmPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p q:G.Walk a b) (h:p.IsSubwalk q) (h':q.IsSubwalk p) :
    p=q := by
  have e:p.length=q.length:=Nat.le_antisymm (subwalkLengthPA c h) (subwalkLengthPA c h')
  have he:p.support.length=q.support.length:=(walkSupportLengthPA (arithC c) p).trans ((congrArg Nat.succ e).trans (walkSupportLengthPA (arithC c) q).symm)
  exact walkExtSupportPA c p q (listEqOfInfixEqLenPA c _ _ (supportInfixOfSubwalkPA c h) he)
end Peanlib.WalkSubwalkInfix

set_option linter.auxLemma false
namespace Peanlib.WalkConstruct
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkDartIndex Peanlib.WalkDartTake Peanlib.WalkAppendLists Peanlib.WalkDecompose Peanlib.WalkDropLists Peanlib.FunctionIterate
universe u
abbrev Cert := Peanlib.WalkIndex.Cert
theorem chainTailCF {α:Type u} {R:α → α → Prop} {a b:α} {l:List α} (h:List.IsChain R (a::b::l)) :
    List.IsChain R (b::l) := by cases h;assumption
def supportM {V:Type u} {G:SimpleGraph V} (l:List V) :=
  ∀ (hne:l≠[]) (hchain:List.IsChain G.Adj l),G.Walk (l.head hne) (l.getLast hne)
def supportStep {V:Type u} {G:SimpleGraph V} (l:List V) :
    List.below (motive:=@supportM V G) l → supportM (G:=G) l :=
  fun f hne hc=>
    SimpleGraph.Walk.ofSupport.match_1 (motive:=fun l hne hc=>List.below (motive:=@supportM V G) l → G.Walk (l.head hne) (l.getLast hne)) l hne hc
      (fun a _ _ _=>Walk.nil)
      (fun a b l _ hchain f=>Walk.cons hchain.rel (f.1 (List.cons_ne_nil b l) (chainTailCF hchain))) f
def ofSupportCF {V:Type u} {G:SimpleGraph V} (l:List V) (hne:l≠[]) (hchain:List.IsChain G.Adj l) :
    G.Walk (l.head hne) (l.getLast hne) :=
  List.brecOn (motive:=@supportM V G) l supportStep hne hchain
def dartsM {V:Type u} {G:SimpleGraph V} (l:List G.Dart) :=
  ∀ (hne:l≠[]) (hchain:List.IsChain G.DartAdj l),G.Walk (l.head hne).fst (l.getLast hne).snd
def dartsStep {V:Type u} {G:SimpleGraph V} (l:List G.Dart) :
    List.below (motive:=@dartsM V G) l → dartsM (G:=G) l :=
  fun f hne hc=>
    SimpleGraph.Walk.ofDarts.match_1 (motive:=fun l hne hc=>List.below (motive:=@dartsM V G) l → G.Walk (l.head hne).fst (l.getLast hne).snd) l hne hc
      (fun a _ _ _=>Walk.cons a.adj Walk.nil)
      (fun a b l _ hchain f=>Walk.cons (hchain.rel ▸ a.adj) (f.1 (List.cons_ne_nil b l) (chainTailCF hchain))) f
def ofDartsCF {V:Type u} {G:SimpleGraph V} (l:List G.Dart) (hne:l≠[]) (hchain:List.IsChain G.DartAdj l) :
    G.Walk (l.head hne).fst (l.getLast hne).snd :=
  List.brecOn (motive:=@dartsM V G) l dartsStep hne hchain
theorem constructSupportPA (c:Cert) {V:Type u} {G:SimpleGraph V} (l:List V) (hne:l≠[]) (hc:List.IsChain G.Adj l) :
    (ofSupportCF (G:=G) l hne hc).support=l := by
  induction l with
  | nil=>exact False.elim (hne rfl)
  | cons a l ih=>
    cases l with
    | nil=>rfl
    | cons b l=>exact congrArg (List.cons a) (ih (List.cons_ne_nil b l) (chainTailCF hc))
theorem constructSupportLengthPA (c:Cert) {V:Type u} {G:SimpleGraph V} (l:List V) (hne:l≠[]) (hc:List.IsChain G.Adj l) :
    (ofSupportCF (G:=G) l hne hc).length=l.length-1 := by
  let p:=ofSupportCF (G:=G) l hne hc
  have e:p.length+1=l.length:=(walkSupportLengthPA (arithC c) p).symm.trans (congrArg List.length (constructSupportPA c l hne hc))
  have e':1+p.length=l.length:=(addComm (arithC c) 1 p.length).trans e
  exact (subBySumPA c l.length 1 p.length e').symm
theorem constructDartsPA (c:Cert) {V:Type u} {G:SimpleGraph V} (l:List G.Dart) (hne:l≠[]) (hc:List.IsChain G.DartAdj l) :
    (ofDartsCF (G:=G) l hne hc).darts=l := by
  induction l with
  | nil=>exact False.elim (hne rfl)
  | cons a l ih=>
    cases l with
    | nil=>cases a with | mk ab adj=>cases ab; rfl
    | cons b l=>
      have eq:a.snd=b.fst:=hc.rel
      have e: (⟨(a.fst,b.fst),eq▸a.adj⟩:G.Dart)=a:=by
        exact dartEqCF _ _ rfl eq.symm
      change _::(ofDartsCF (b::l) (List.cons_ne_nil b l) (chainTailCF hc)).darts=a::b::l
      exact (congrArg (fun d=>d::(ofDartsCF (b::l) (List.cons_ne_nil b l) (chainTailCF hc)).darts) e).trans (congrArg (List.cons a) (ih (List.cons_ne_nil b l) (chainTailCF hc)))
theorem constructDartsLengthPA (c:Cert) {V:Type u} {G:SimpleGraph V} (l:List G.Dart) (hne:l≠[]) (hc:List.IsChain G.DartAdj l) :
    (ofDartsCF (G:=G) l hne hc).length=l.length :=
  (walkDartsLengthPA (arithC c) _).symm.trans (congrArg List.length (constructDartsPA c l hne hc))
end Peanlib.WalkConstruct

namespace Peanlib.WalkConstructIndex
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkConstruct Peanlib.WalkSupport Peanlib.WalkSupportTake Peanlib.WalkDartTake Peanlib.WalkAppendLists Peanlib.WalkDecompose Peanlib.FunctionIterate
universe u
abbrev Cert := Peanlib.WalkIndex.Cert
theorem supportConstructTallyPA (c:Cert) {V:Type u} {G:SimpleGraph V} (l:List V) (hne:l≠[]) (hc:List.IsChain G.Adj l) :
    (ofSupportCF (G:=G) l hne hc).length+1=l.length := by
  induction l with
  | nil=>exact False.elim (hne rfl)
  | cons a l ih=>
    cases l with
    | nil=>rfl
    | cons b l=>
      exact congrArg Nat.succ (ih (List.cons_ne_nil b l) (chainTailCF hc))
theorem supportConstructReadPA (c:Cert) {V:Type u} {G:SimpleGraph V} (l:List V) (hne:l≠[]) (hc:List.IsChain G.Adj l)
    (i:Nat) (h:i<(ofSupportCF (G:=G) l hne hc).support.length) (h':i<l.length) :
    (ofSupportCF (G:=G) l hne hc).support.get ⟨i,h⟩=l.get ⟨i,h'⟩ := by
  induction l generalizing i with
  | nil=>exact False.elim (hne rfl)
  | cons a l ih=>
    cases l with
    | nil=>
      cases i with
      | zero=>rfl
      | succ i=>exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ h'))
    | cons b l=>
      cases i with
      | zero=>rfl
      | succ i=>exact ih (List.cons_ne_nil b l) (chainTailCF hc) i (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ h')
theorem supportConstructExactPA (c:Cert) {V:Type u} {G:SimpleGraph V} (l:List V) (hne:l≠[]) (hc:List.IsChain G.Adj l) :
    (ofSupportCF (G:=G) l hne hc).support=l :=
  listExtGetCF _ _ ((walkSupportLengthPA (arithC c) _).trans (supportConstructTallyPA c l hne hc)) (supportConstructReadPA c l hne hc)
theorem dartsConstructTallyPA (c:Cert) {V:Type u} {G:SimpleGraph V} (l:List G.Dart) (hne:l≠[]) (hc:List.IsChain G.DartAdj l) :
    (ofDartsCF (G:=G) l hne hc).length=l.length := by
  induction l with
  | nil=>exact False.elim (hne rfl)
  | cons a l ih=>
    cases l with
    | nil=>rfl
    | cons b l=>exact congrArg Nat.succ (ih (List.cons_ne_nil b l) (chainTailCF hc))
theorem dartsConstructReadPA (c:Cert) {V:Type u} {G:SimpleGraph V} (l:List G.Dart) (hne:l≠[]) (hc:List.IsChain G.DartAdj l)
    (i:Nat) (h:i<(ofDartsCF (G:=G) l hne hc).darts.length) (h':i<l.length) :
    (ofDartsCF (G:=G) l hne hc).darts.get ⟨i,h⟩=l.get ⟨i,h'⟩ := by
  induction l generalizing i with
  | nil=>exact False.elim (hne rfl)
  | cons a l ih=>
    cases l with
    | nil=>
      cases i with
      | zero=>exact dartEqCF _ _ rfl rfl
      | succ i=>exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ h'))
    | cons b l=>
      cases i with
      | zero=>exact dartEqCF _ _ rfl hc.rel.symm
      | succ i=>exact ih (List.cons_ne_nil b l) (chainTailCF hc) i (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ h')
theorem dartsConstructExactPA (c:Cert) {V:Type u} {G:SimpleGraph V} (l:List G.Dart) (hne:l≠[]) (hc:List.IsChain G.DartAdj l) :
    (ofDartsCF (G:=G) l hne hc).darts=l :=
  listExtGetCF _ _ ((walkDartsLengthPA (arithC c) _).trans (dartsConstructTallyPA c l hne hc)) (dartsConstructReadPA c l hne hc)
theorem edgesConstructExactPA (c:Cert) {V:Type u} {G:SimpleGraph V} (l:List G.Dart) (hne:l≠[]) (hc:List.IsChain G.DartAdj l) :
    (ofDartsCF (G:=G) l hne hc).edges=l.map Dart.edge :=
  congrArg (List.map Dart.edge) (dartsConstructExactPA c l hne hc)
end Peanlib.WalkConstructIndex

namespace Peanlib.WalkConstructInverse
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkConstruct Peanlib.WalkConstructIndex Peanlib.WalkSupport Peanlib.WalkDecompose Peanlib.FunctionIterate
universe u
abbrev Cert := Peanlib.WalkIndex.Cert
theorem supportNonNilCF {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) : p.support≠[] := by
  cases p <;> intro e <;> cases e
theorem supportChainCF {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) : List.IsChain G.Adj p.support := by
  induction p with
  | nil=>exact List.IsChain.singleton _
  | cons h p ih=>
    cases p with
    | nil=>exact List.IsChain.cons_cons h (List.IsChain.singleton _)
    | cons h' p=>exact List.IsChain.cons_cons h ih
theorem supportHeadCF {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) :
    p.support.head (supportNonNilCF p)=a := by cases p <;> rfl
theorem supportLastCF {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) :
    p.support.getLast (supportNonNilCF p)=b := by
  induction p with
  | nil=>rfl
  | cons h p ih=>cases p <;> exact ih
def fromSupportCF {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) :=
  ofSupportCF p.support (supportNonNilCF p) (supportChainCF p)
def supportCopyCF' {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) :=
  p.copy (supportHeadCF p).symm (supportLastCF p).symm
theorem supportRoundtripPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) :
    fromSupportCF p=supportCopyCF' p :=
  walkExtSupportPA c _ _ ((supportConstructExactPA c p.support (supportNonNilCF p) (supportChainCF p)).trans
    (supportCopyCF p (supportHeadCF p).symm (supportLastCF p).symm).symm)
theorem dartsNonNilCF {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (hp:¬p.Nil) :
    p.darts≠[] := by
  cases p with
  | nil=>exact False.elim (hp Walk.Nil.nil)
  | cons h p=>intro e;cases e
theorem dartsChainCF {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) : List.IsChain G.DartAdj p.darts := by
  induction p with
  | nil=>exact List.IsChain.nil
  | cons h p ih=>
    cases p with
    | nil=>exact List.IsChain.singleton _
    | cons h' p=>exact List.IsChain.cons_cons rfl ih
theorem dartsHeadCF {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (hp:¬p.Nil) :
    (p.darts.head (dartsNonNilCF p hp)).fst=a := by
  cases p with
  | nil=>exact False.elim (hp Walk.Nil.nil)
  | cons h p=>rfl
theorem dartsLastCF {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (hp:¬p.Nil) :
    (p.darts.getLast (dartsNonNilCF p hp)).snd=b := by
  induction p with
  | nil=>exact False.elim (hp Walk.Nil.nil)
  | cons h p ih=>
    cases p with
    | nil=>rfl
    | cons h' p=>exact ih (fun h=>by cases h)
def fromDartsCF {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (hp:¬p.Nil) :=
  ofDartsCF p.darts (dartsNonNilCF p hp) (dartsChainCF p)
def dartsCopyCF' {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (hp:¬p.Nil) :=
  p.copy (dartsHeadCF p hp).symm (dartsLastCF p hp).symm
theorem copyDartsCF {V:Type u} {G:SimpleGraph V} {a b d e:V} (p:G.Walk a b) (ha:a=d) (hb:b=e) :
    (p.copy ha hb).darts=p.darts := by cases ha;cases hb;rfl
theorem walkExtDartsPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p q:G.Walk a b) (e:p.darts=q.darts) : p=q := by
  have len:p.length=q.length:=(walkDartsLengthPA (arithC c) p).symm.trans ((congrArg List.length e).trans (walkDartsLengthPA (arithC c) q))
  induction p with
  | nil=>cases q with | nil=>rfl | cons h q=>nomatch len
  | cons h p ih=>
    cases q with
    | nil=>nomatch len
    | cons h' q=>
      have ep: p.darts=q.darts := (List.cons.inj e).2
      have he:=congrArg (fun (d:G.Dart)=>d.toProd.2) (List.cons.inj e).1
      cases he
      have eq:=ih q ep (Nat.succ.inj len)
      cases eq
      rfl
theorem dartsRoundtripPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (hp:¬p.Nil) :
    fromDartsCF p hp=dartsCopyCF' p hp :=
  walkExtDartsPA c _ _ ((dartsConstructExactPA c p.darts (dartsNonNilCF p hp) (dartsChainCF p)).trans
    (copyDartsCF p (dartsHeadCF p hp).symm (dartsLastCF p hp).symm).symm)
end Peanlib.WalkConstructInverse

namespace Peanlib.WalkBasicFinite
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkSupportTake Peanlib.WalkDropLists Peanlib.WalkAppendLists Peanlib.WalkEndDarts Peanlib.WalkNilIndex Peanlib.WalkSupportRelations Peanlib.WalkDecompose Peanlib.WalkConstructInverse
universe u
abbrev Cert := Peanlib.WalkIndex.Cert
theorem walkZeroEndpointPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} (h:p.length=0) : a=b :=
  p.getVert_zero.symm.trans (walkEndpointPA c p 0 (Eq.mpr (congrArg (fun n=>n≤0) h) (Nat.le_refl 0)))
theorem walkOneAdjPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} (h:p.length=1) : G.Adj a b := by
  have h0:0<p.length:=Eq.mpr (congrArg (fun n=>0<n) h) (Nat.zero_lt_succ _)
  have he:=getVertAdjPA c p 0 h0
  have e0:p.getVert 0=a:=p.getVert_zero
  have e1:p.getVert 1=b:=walkEndpointPA c p 1 (Eq.mpr (congrArg (fun n=>n≤1) h) (Nat.le_refl 1))
  exact Eq.mp (congrArg (G.Adj a) e1) (Eq.mp (congrArg (fun x=>G.Adj x (p.getVert 1)) e0) he)
theorem walkExistsZeroPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} : (∃ p:G.Walk a b,p.length=0)↔a=b :=
  ⟨fun ⟨p,h⟩=>walkZeroEndpointPA c h,fun e=>by cases e;exact ⟨Walk.nil,rfl⟩⟩
theorem walkExistsOnePA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} : (∃ p:G.Walk a b,p.length=1)↔G.Adj a b :=
  ⟨fun ⟨p,h⟩=>walkOneAdjPA c h,fun h=>⟨Walk.cons h Walk.nil,rfl⟩⟩
theorem walkExtIndexPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} {p q:G.Walk a b} (h:p.length=q.length)
    (he:∀ n,n≤p.length → p.getVert n=q.getVert n) : p=q := by
  apply walkExtSupportPA c
  apply listExtGetCF _ _ ((walkSupportLengthPA (arithC c) p).trans ((congrArg (fun n=>n+1) h).trans (walkSupportLengthPA (arithC c) q).symm))
  intro i hi hj
  have hp:i≤p.length:=Nat.le_of_lt_succ (Eq.mp (congrArg (fun n=>i<n) (walkSupportLengthPA (arithC c) p)) hi)
  exact (supportReverseGetPA c p i hi).trans ((he i hp).trans (supportReverseGetPA c q i hj).symm)
theorem noLengthShorterPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p q:G.Walk a b) (e:∀ i,p.getVert i=q.getVert i) :
    ¬p.length<q.length := by
  intro h
  have ha:=getVertAdjPA c q p.length h
  have e1:q.getVert p.length=b:=(e p.length).symm.trans (walkEndpointPA c p p.length (Nat.le_refl _))
  have e2:q.getVert (p.length+1)=b:=(e (p.length+1)).symm.trans (walkEndpointPA c p _ (Nat.le_succ _))
  exact G.loopless.irrefl b (Eq.mp (congrArg (G.Adj b) e2) (Eq.mp (congrArg (fun x=>G.Adj x (q.getVert (p.length+1))) e1) ha))
theorem walkExtAllPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} {p q:G.Walk a b} (e:∀ i,p.getVert i=q.getVert i) : p=q :=
  walkExtIndexPA c (Nat.le_antisymm (Nat.le_of_not_lt (noLengthShorterPA c q p (fun i=>(e i).symm))) (Nat.le_of_not_lt (noLengthShorterPA c p q e))) (fun i _=>e i)
theorem smallClassCF (n:Nat) (h:n≤1) : n=0∨n=1 := by
  cases n with
  | zero=>exact Or.inl rfl
  | succ n=>cases n with
    | zero=>exact Or.inr rfl
    | succ n=>exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ h))
theorem walkShortUniquePA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} {p q:G.Walk a b} (hp:p.length≤1) (hq:q.length≤1) : p=q := by
  have hlen:p.length=q.length:=by
    cases smallClassCF p.length hp with
    | inl ep=>
      cases smallClassCF q.length hq with
      | inl eq=>exact ep.trans eq.symm
      | inr eq=>
        have e:=walkZeroEndpointPA c ep
        exact False.elim (G.loopless.irrefl a (Eq.mpr (congrArg (G.Adj a) e) (walkOneAdjPA c eq)))
    | inr ep=>
      cases smallClassCF q.length hq with
      | inl eq=>
        have e:=walkZeroEndpointPA c eq
        exact False.elim (G.loopless.irrefl a (Eq.mpr (congrArg (G.Adj a) e) (walkOneAdjPA c ep)))
      | inr eq=>exact ep.trans eq.symm
  apply walkExtIndexPA c hlen
  intro i hi
  cases smallClassCF i (Nat.le_trans hi hp) with
  | inl eq=>cases eq;exact p.getVert_zero.trans q.getVert_zero.symm
  | inr eq=>cases eq;exact (walkEndpointPA c p 1 hp).trans (walkEndpointPA c q 1 hq).symm
theorem walkSupportNonNilPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) : p.support≠[] := by
  intro e
  exact Nat.noConfusion ((walkSupportLengthPA (arithC c) p).symm.trans (congrArg List.length e))
theorem listLengthZeroCF {α:Type u} (l:List α) (h:l.length=0) : l=[] := by cases l with | nil=>rfl | cons a l=>cases h
theorem walkNilSupportPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} : p.Nil↔p.support=[a] :=
  ⟨fun h=>by cases h;rfl,fun e=>(lenNilCF p).mp (Nat.succ.inj ((walkSupportLengthPA (arithC c) p).symm.trans (congrArg List.length e)))⟩
theorem walkDartsEmptyPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} : p.darts=[]↔p.Nil :=
  ⟨fun e=>(lenNilCF p).mp ((walkDartsLengthPA (arithC c) p).symm.trans (congrArg List.length e)),fun h=>by cases h;rfl⟩
theorem walkEdgesEmptyPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} : p.edges=[]↔p.Nil :=
  ⟨fun e=>(lenNilCF p).mp ((walkEdgesLengthPA (arithC c) p).symm.trans (congrArg List.length e)),fun h=>by cases h;rfl⟩
theorem walkExistsNilPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} : (∃ p:G.Walk a b,p.Nil)↔a=b :=
  ⟨fun ⟨p,h⟩=>walkZeroEndpointPA c ((lenNilCF p).mpr h),fun e=>by cases e;exact ⟨Walk.nil,Walk.Nil.nil⟩⟩
theorem walkStartMemPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) : a∈p.support :=
  Eq.mp (congrArg (fun v=>v∈p.support) p.getVert_zero) (getVertMemPA c p 0)
theorem walkEndMemPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) : b∈p.support :=
  Eq.mp (congrArg (fun v=>v∈p.support) (walkEndpointPA c p p.length (Nat.le_refl _))) (getVertMemPA c p p.length)
theorem walkEndTailMemPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} (h:¬p.Nil) : b∈p.support.tail :=
  Eq.mp (congrArg (fun l=>b∈l) (supportTailPA c p h)) (walkEndMemPA c p.tail)
theorem walkSndTailMemPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} (h:¬p.Nil) : p.snd∈p.support.tail :=
  Eq.mp (congrArg (fun l=>p.snd∈l) (supportTailPA c p h)) (walkStartMemPA c p.tail)
theorem walkPenultimateDropMemPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} (h:¬p.Nil) :
    p.penultimate∈p.support.dropLast :=
  Eq.mp (congrArg (fun l=>p.penultimate∈l) (supportDropLastPA c p h)) (walkEndMemPA c p.dropLast)
end Peanlib.WalkBasicFinite

namespace Peanlib.WalkMapFinite
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkSupportTake Peanlib.WalkDartIndex Peanlib.WalkDartTake Peanlib.WalkDropLists Peanlib.WalkAppendLists Peanlib.WalkDecompose Peanlib.WalkReverse Peanlib.WalkNilIndex Peanlib.FunctionIterate Peanlib.ScopeListSum
universe u v w
abbrev Cert := Peanlib.WalkIndex.Cert
theorem listMapLenPA (c:Cert) {α:Type u} {β:Type v} (f:α → β) (l:List α) : (l.map f).length=l.length := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact (addSucc (arithC c) (l.map f).length 0).symm.trans ((congrArg (fun z=>z+1) ih).trans (addSucc (arithC c) l.length 0))
theorem listMapGetCF {α:Type u} {β:Type v} (f:α → β) (l:List α) (i:Nat) (h:i<(l.map f).length) (h':i<l.length) :
    (l.map f).get ⟨i,h⟩=f (l.get ⟨i,h'⟩) := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h')
  | cons a l ih=>cases i with | zero=>rfl | succ i=>exact ih i (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ h')
theorem walkMapLenPA (c:Cert) {V:Type u} {W:Type v} {G:SimpleGraph V} {H:SimpleGraph W} (f:G →g H) {a b:V} (p:G.Walk a b) :
    (p.map f).length=p.length := by
  induction p with
  | nil=>rfl
  | cons h p ih=>
    exact (addSucc (arithC c) (p.map f).length 0).symm.trans ((congrArg (fun z=>z+1) ih).trans (addSucc (arithC c) p.length 0))
theorem mapVertBoundCF {V:Type u} {W:Type v} {G:SimpleGraph V} {H:SimpleGraph W} (f:G →g H) {a b:V} (p:G.Walk a b) (i:Nat) (h:i≤p.length) :
    (p.map f).getVert i=f (p.getVert i) := by
  induction p generalizing i with
  | nil=>rfl
  | cons h p ih=>
    cases i with
    | zero=>rfl
    | succ i=>exact ih i (Nat.le_of_succ_le_succ h)
theorem mapVertPA (c:Cert) {V:Type u} {W:Type v} {G:SimpleGraph V} {H:SimpleGraph W} (f:G →g H) {a b:V} (p:G.Walk a b) (i:Nat) :
    (p.map f).getVert i=f (p.getVert i) := by
  cases Nat.le_total i p.length with
  | inl h=>exact mapVertBoundCF f p i h
  | inr h=>
    have hm:(p.map f).length≤i:=(walkMapLenPA c f p).symm ▸ h
    exact (walkEndpointPA c (p.map f) i hm).trans (congrArg (fun x=>f x) (walkEndpointPA c p i h)).symm
theorem supportMapPA (c:Cert) {V:Type u} {W:Type v} {G:SimpleGraph V} {H:SimpleGraph W} (f:G →g H) {a b:V} (p:G.Walk a b) :
    (p.map f).support=p.support.map f := by
  have len:(p.map f).support.length=(p.support.map f).length:=
    (walkSupportLengthPA (arithC c) _).trans ((congrArg Nat.succ (walkMapLenPA c f p)).trans ((walkSupportLengthPA (arithC c) p).symm.trans (listMapLenPA c f p.support).symm))
  apply listExtGetCF _ _ len
  intro i hi hm
  have hp:i<p.support.length:=listMapLenPA c f p.support ▸ hm
  calc
    _ = (p.map f).getVert i := supportReverseGetPA c _ _ hi
    _ = f (p.getVert i) := mapVertPA c f p i
    _ = f (p.support.get ⟨i,hp⟩) := congrArg (fun x=>f x) (supportReverseGetPA c p i hp).symm
    _ = _ := (listMapGetCF (fun x=>f x) p.support i hm hp).symm
theorem nilMapPA (c:Cert) {V:Type u} {W:Type v} {G:SimpleGraph V} {H:SimpleGraph W} (f:G →g H) {a b:V} (p:G.Walk a b) :
    (p.map f).Nil↔p.Nil := by
  have he:(p.map f).length=0↔p.length=0:=⟨fun h=>(walkMapLenPA c f p).symm.trans h,fun h=>(walkMapLenPA c f p).trans h⟩
  exact (lenNilCF (p.map f)).symm.trans (he.trans (lenNilCF p))
theorem mapAppendCF {α:Type u} {β:Type v} (f:α → β) (l r:List α) : (l++r).map f=l.map f++r.map f := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons (f a)) ih
theorem mapTailCF {α:Type u} {β:Type v} (f:α → β) (l:List α) : (l.map f).tail=l.tail.map f := by cases l <;> rfl
theorem mapIdCF {α:Type u} (l:List α) : l.map id=l := by induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih
theorem mapCompCF {α:Type u} {β:Type v} {γ:Type w} (f:α → β) (g:β → γ) (l:List α) :
    (l.map f).map g=l.map (fun a=>g (f a)) := by induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons (g (f a))) ih
theorem mapReverseCF {α:Type u} {β:Type v} (f:α → β) (l:List α) : l.reverse.map f=(l.map f).reverse := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    rw [rotReverseCons,mapAppendCF,ih]
    exact (rotReverseCons (f a) (l.map f)).symm
theorem walkMapAppendPA (c:Cert) {V:Type u} {W:Type v} {G:SimpleGraph V} {H:SimpleGraph W} (f:G →g H) {a b d:V} (p:G.Walk a b) (q:G.Walk b d) :
    (p.append q).map f=(p.map f).append (q.map f) := by
  apply walkExtSupportPA c
  rw [supportMapPA c f (p.append q),supportAppendPA c p q,supportAppendPA c (p.map f) (q.map f),supportMapPA c f p,supportMapPA c f q,mapAppendCF,mapTailCF]
theorem walkMapReversePA (c:Cert) {V:Type u} {W:Type v} {G:SimpleGraph V} {H:SimpleGraph W} (f:G →g H) {a b:V} (p:G.Walk a b) :
    (p.map f).reverse=p.reverse.map f := by
  apply walkExtSupportPA c
  rw [supportReversePA c (p.map f),supportMapPA c f p,supportMapPA c f p.reverse,supportReversePA c p]
  exact (mapReverseCF f p.support).symm
theorem walkMapIdPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) :
    p.map Hom.id=p := by
  apply walkExtSupportPA c
  rw [supportMapPA c Hom.id p]
  exact mapIdCF p.support
theorem walkMapCompPA (c:Cert) {V:Type u} {W:Type v} {X:Type w} {G:SimpleGraph V} {H:SimpleGraph W} {J:SimpleGraph X}
    (f:G →g H) (g:H →g J) {a b:V} (p:G.Walk a b) :
    (p.map f).map g=p.map (g.comp f) := by
  apply walkExtSupportPA c
  exact (supportMapPA c g (p.map f)).trans ((congrArg (List.map g) (supportMapPA c f p)).trans ((mapCompCF f g p.support).trans (supportMapPA c (g.comp f) p).symm))
theorem listMapInjectiveCF {α:Type u} {β:Type v} (f:α → β) (hf:Function.Injective f) (l r:List α) (h:l.map f=r.map f) :
    l=r := by
  induction l generalizing r with
  | nil=>cases r with | nil=>rfl | cons a r=>nomatch h
  | cons a l ih=>
    cases r with
    | nil=>nomatch h
    | cons b r=>exact congrArg₂ List.cons (hf (List.cons.inj h).1) (ih r (List.cons.inj h).2)
theorem walkMapInjectivePA (c:Cert) {V:Type u} {W:Type v} {G:SimpleGraph V} {H:SimpleGraph W} (f:G →g H) (hf:Function.Injective f) {a b:V}
    (p q:G.Walk a b) (h:p.map f=q.map f) : p=q := by
  have hs:=congrArg Walk.support h
  rw [supportMapPA c f p,supportMapPA c f q] at hs
  exact walkExtSupportPA c p q (listMapInjectiveCF f hf _ _ hs)
theorem dartsMapPA (c:Cert) {V:Type u} {W:Type v} {G:SimpleGraph V} {H:SimpleGraph W} (f:G →g H) {a b:V} (p:G.Walk a b) :
    (p.map f).darts=p.darts.map f.mapDart := by
  have len:(p.map f).darts.length=(p.darts.map f.mapDart).length:=
    (walkDartsLengthPA (arithC c) _).trans ((walkMapLenPA c f p).trans ((walkDartsLengthPA (arithC c) p).symm.trans (listMapLenPA c f.mapDart p.darts).symm))
  apply listExtGetCF _ _ len
  intro i hl hr
  have hd:i<p.darts.length:=listMapLenPA c f.mapDart p.darts ▸ hr
  have e:=dartGetPA c (p.map f) i hl
  have r:=dartGetPA c p i hd
  have q:=listMapGetCF f.mapDart p.darts i hr hd
  apply dartEqCF
  · exact (congrArg (fun d:H.Dart=>d.fst) e).trans ((mapVertPA c f p i).trans ((congrArg (fun d:G.Dart=>f d.fst) r).symm.trans (congrArg (fun d:H.Dart=>d.fst) q).symm))
  · exact (congrArg (fun d:H.Dart=>d.snd) e).trans ((mapVertPA c f p (i+1)).trans ((congrArg (fun d:G.Dart=>f d.snd) r).symm.trans (congrArg (fun d:H.Dart=>d.snd) q).symm))
end Peanlib.WalkMapFinite

namespace Peanlib.WalkMapFurther
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkSupportTake Peanlib.WalkDartIndex Peanlib.WalkDartTake Peanlib.WalkDecompose Peanlib.WalkMapFinite Peanlib.WalkNilIndex
universe u v
abbrev Cert := Peanlib.WalkIndex.Cert
theorem mapLeSupportPA (c:Cert) {V:Type u} {G H:SimpleGraph V} (h:G≤H) {a b:V} (p:G.Walk a b) :
    (p.mapLe h).support=p.support :=
  (supportMapPA c (Hom.ofLE h) p).trans (mapIdCF p.support)
theorem mapLeEdgesPA (c:Cert) {V:Type u} {G H:SimpleGraph V} (h:G≤H) {a b:V} (p:G.Walk a b) :
    (p.mapLe h).edges=p.edges := by
  apply listExtGetCF _ _ ((walkEdgesLengthPA (arithC c) _).trans ((walkMapLenPA c (Hom.ofLE h) p).trans (walkEdgesLengthPA (arithC c) p).symm))
  intro i hi hj
  have e1:(p.mapLe h).getVert i=p.getVert i:=mapVertPA c (Hom.ofLE h) p i
  have e2:(p.mapLe h).getVert (i+1)=p.getVert (i+1):=mapVertPA c (Hom.ofLE h) p (i+1)
  exact (edgeGetPA c _ i hi).trans ((congrArg (fun x=>s(x,(p.mapLe h).getVert (i+1))) e1).trans ((congrArg (fun x=>s(p.getVert i,x)) e2).trans (edgeGetPA c p i hj).symm))
theorem mapLeEdgeSetPA (c:Cert) {V:Type u} {G H:SimpleGraph V} (h:G≤H) {a b:V} (p:G.Walk a b) :
    (p.mapLe h).edgeSet=p.edgeSet :=
  congrArg (fun l:List (Sym2 V)=>{e:Sym2 V| e∈l}) (mapLeEdgesPA c h p)
theorem mapCopyPA (c:Cert) {V:Type u} {W:Type v} {G:SimpleGraph V} {H:SimpleGraph W} (f:G →g H) {a b d e:V} (p:G.Walk a b) (ha:a=d) (hb:b=e) :
    (p.copy ha hb).map f=(p.map f).copy (congrArg f ha) (congrArg f hb) := by
  apply walkExtSupportPA c
  calc
    _=(p.copy ha hb).support.map f:=supportMapPA c f _
    _=p.support.map f:=congrArg (List.map f) (supportCopyCF p ha hb)
    _=(p.map f).support:=(supportMapPA c f p).symm
    _=_:=(supportCopyCF _ _ _).symm
theorem mapEqOfEqPA (c:Cert) {V:Type u} {W:Type v} {G:SimpleGraph V} {H:SimpleGraph W} {a b:V} (p:G.Walk a b) {f:G →g H} (g:G →g H) (e:f=g) :
    p.map f=(p.map g).copy (congrArg (fun k=>k a) e.symm) (congrArg (fun k=>k b) e.symm) := by
  apply walkExtSupportPA c
  calc
    _=p.support.map f:=supportMapPA c f p
    _=p.support.map g:=congrArg (fun k:G →g H=>p.support.map k) e
    _=(p.map g).support:=(supportMapPA c g p).symm
    _=_:=(supportCopyCF _ _ _).symm
theorem mapEqNilPA (c:Cert) {V:Type u} {W:Type v} {G:SimpleGraph V} {H:SimpleGraph W} (f:G →g H) {a:V} {p:G.Walk a a} :
    p.map f=Walk.nil↔p=Walk.nil := by
  constructor
  · intro e
    have hn:(p.map f).Nil:=e.symm ▸ Walk.Nil.nil
    have hnp: p.Nil:=(nilMapPA c f p).mp hn
    cases hnp;rfl
  · intro e;cases e;rfl
end Peanlib.WalkMapFurther

universe u v
open SimpleGraph SimpleGraph.Walk Peanlib.WalkMapFurther Peanlib.WalkMapFinite

open SimpleGraph SimpleGraph.Walk Peanlib.WalkBasicFinite Peanlib.WalkConstructInverse Peanlib.WalkDecompose

set_option linter.deprecated false
namespace Peanlib.WalkPathFinite
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkSupportTake Peanlib.WalkDartTake Peanlib.WalkDropLists Peanlib.WalkAppendLists Peanlib.WalkAppendDarts Peanlib.WalkDecompose Peanlib.WalkSupportRelations Peanlib.WalkSubwalkBase Peanlib.WalkSubwalkInfix Peanlib.FunctionIterate
abbrev Cert := Peanlib.WalkIndex.Cert
theorem nodupAppendCF {α:Type u} (l r:List α) :
    (l++r).Nodup↔l.Nodup∧r.Nodup∧l.Disjoint r := by
  induction l with
  | nil=>exact ⟨fun h=>⟨List.Pairwise.nil,h,fun _ h _=>nomatch h⟩,fun h=>h.2.1⟩
  | cons a l ih=>
    constructor
    · intro h
      cases h with
      | cons hh ht=>
        obtain ⟨hl,hr,d⟩:=ih.mp ht
        refine ⟨List.Pairwise.cons (fun b hb=>hh b ((memAppendCF b l r).mpr (Or.inl hb))) hl,hr,?_⟩
        intro b hb hr'
        cases hb with
        | head=>exact hh a ((memAppendCF a l r).mpr (Or.inr hr')) rfl
        | tail _ hb=>exact d hb hr'
    · intro h
      have d:List.Disjoint l r:=fun _ hl hr=>h.2.2 (List.Mem.tail a hl) hr
      cases h.1 with
      | cons hh hl=>
        apply List.Pairwise.cons _ (ih.mpr ⟨hl,h.2.1,d⟩)
        intro b hb eq
        cases (memAppendCF b l r).mp hb with
        | inl hb=>exact hh b hb eq
        | inr hb=>cases eq;exact h.2.2 (List.Mem.head _) hb
theorem nodupTakeCF {α:Type u} (l:List α) (n:Nat) (h:l.Nodup) : (l.take n).Nodup :=
  ((nodupAppendCF _ _).mp (listTakeDropCF l n ▸ h)).1
theorem nodupDropCF {α:Type u} (l:List α) (n:Nat) (h:l.Nodup) : (l.drop n).Nodup :=
  ((nodupAppendCF _ _).mp (listTakeDropCF l n ▸ h)).2.1
theorem nodupInfixCF {α:Type u} {l r:List α} (h:l<:+:r) (hn:r.Nodup) : l.Nodup := by
  obtain ⟨a,b,e⟩:=h
  have ht:(a++l++b).Nodup:=e ▸ hn
  exact ((nodupAppendCF a l).mp ((nodupAppendCF (a++l) b).mp ht).1).2.1
theorem trailAppendPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} (p:G.Walk a b) (q:G.Walk b d) :
    (p.append q).IsTrail↔p.IsTrail∧q.IsTrail∧p.edges.Disjoint q.edges := by
  have H:=nodupAppendCF p.edges q.edges
  constructor
  · intro h
    obtain ⟨hp,hq,hd⟩:=H.mp (Eq.mp (congrArg List.Nodup (edgesAppendPA c p q)) h.edges_nodup)
    exact ⟨⟨hp⟩,⟨hq⟩,hd⟩
  · intro h
    exact ⟨Eq.mpr (congrArg List.Nodup (edgesAppendPA c p q)) (H.mpr ⟨h.1.edges_nodup,h.2.1.edges_nodup,h.2.2⟩)⟩
theorem pathAppendLeftPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} (p:G.Walk a b) (q:G.Walk b d) (h:(p.append q).IsPath) : p.IsPath :=
  ⟨(trailAppendPA c p q).mp h.isTrail |>.1,
    ((nodupAppendCF _ _).mp (Eq.mp (congrArg List.Nodup (supportAppendPA c p q)) h.support_nodup)).1⟩
theorem pathAppendRightPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} (p:G.Walk a b) (q:G.Walk b d) (h:(p.append q).IsPath) : q.IsPath :=
  ⟨(trailAppendPA c p q).mp h.isTrail |>.2.1,
    ((nodupAppendCF _ _).mp (Eq.mp (congrArg List.Nodup (supportAppendDropLastPA c p q)) h.support_nodup)).2.1⟩
theorem trailSubwalkPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d e:V} {p:G.Walk a b} {q:G.Walk d e}
    (h:p.IsSubwalk q) (hq:q.IsTrail) : p.IsTrail :=
  ⟨nodupInfixCF (edgesInfixOfSubwalkPA c h) hq.edges_nodup⟩
theorem pathSubwalkPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d e:V} {p:G.Walk a b} {q:G.Walk d e}
    (h:p.IsSubwalk q) (hq:q.IsPath) : p.IsPath :=
  ⟨trailSubwalkPA c h hq.isTrail,nodupInfixCF (supportInfixOfSubwalkPA c h) hq.support_nodup⟩
theorem pathTakePA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} (h:p.IsPath) (n:Nat) : (p.take n).IsPath :=
  pathSubwalkPA c (subwalkTakePA c p n) h
theorem pathDropPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} (h:p.IsPath) (n:Nat) : (p.drop n).IsPath :=
  pathSubwalkPA c (subwalkDropPA c p n) h
theorem pathNestedTakePA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} {n k:Nat} (h:(p.take k).IsPath) (hle:n≤k) : (p.take n).IsPath := by
  have he:((p.take k).take n).edges=(p.take n).edges:=
    (edgesTakePA c _ _).trans ((congrArg (fun l=>l.take n) (edgesTakePA c p k)).trans ((nestedTakeLeftCF p.edges k n hle).trans (edgesTakePA c p n).symm))
  have hs:((p.take k).take n).support=(p.take n).support:=
    (supportTakePA c _ _).trans ((congrArg (fun l=>l.take (n+1)) (supportTakePA c p k)).trans ((nestedTakeLeftCF p.support (k+1) (n+1) (Nat.succ_le_succ hle)).trans (supportTakePA c p n).symm))
  have H:=pathTakePA c h n
  exact ⟨⟨Eq.mp (congrArg List.Nodup he) H.isTrail.edges_nodup⟩,Eq.mp (congrArg List.Nodup hs) H.support_nodup⟩
end Peanlib.WalkPathFinite

namespace Peanlib.WalkPredicates
open SimpleGraph SimpleGraph.Walk Peanlib.WalkIndex Peanlib.WalkMapFinite Peanlib.WalkMapFurther Peanlib.WalkPathFinite
abbrev Cert := Peanlib.WalkIndex.Cert

theorem trailMapLePA (c:Cert) {V:Type u} {G H:SimpleGraph V} (h:G≤H) {a b:V} {p:G.Walk a b} :
    (p.mapLe h).IsTrail↔p.IsTrail :=
  ⟨fun t=>⟨Eq.mp (congrArg List.Nodup (mapLeEdgesPA c h p)) t.edges_nodup⟩,
    fun t=>⟨Eq.mpr (congrArg List.Nodup (mapLeEdgesPA c h p)) t.edges_nodup⟩⟩

theorem pathMapLePA (c:Cert) {V:Type u} {G H:SimpleGraph V} (h:G≤H) {a b:V} {p:G.Walk a b} :
    (p.mapLe h).IsPath↔p.IsPath :=
  ⟨fun t=>⟨(trailMapLePA c h).mp t.isTrail,Eq.mp (congrArg List.Nodup (mapLeSupportPA c h p)) t.support_nodup⟩,
    fun t=>⟨(trailMapLePA c h).mpr t.isTrail,Eq.mpr (congrArg List.Nodup (mapLeSupportPA c h p)) t.support_nodup⟩⟩

theorem circuitMapLePA (c:Cert) {V:Type u} {G H:SimpleGraph V} (h:G≤H) {a:V} {p:G.Walk a a} :
    (p.mapLe h).IsCircuit↔p.IsCircuit :=
  ⟨fun t=>⟨(trailMapLePA c h).mp t.isTrail,fun e=>t.ne_nil ((mapEqNilPA c (Hom.ofLE h)).mpr e)⟩,
    fun t=>⟨(trailMapLePA c h).mpr t.isTrail,fun e=>t.ne_nil ((mapEqNilPA c (Hom.ofLE h)).mp e)⟩⟩

theorem cycleMapLePA (c:Cert) {V:Type u} {G H:SimpleGraph V} (h:G≤H) {a:V} {p:G.Walk a a} :
    (p.mapLe h).IsCycle↔p.IsCycle :=
  ⟨fun t=>⟨(circuitMapLePA c h).mp t.isCircuit,Eq.mp (congrArg (fun l:List V=>l.tail.Nodup) (mapLeSupportPA c h p)) t.support_nodup⟩,
    fun t=>⟨(circuitMapLePA c h).mpr t.isCircuit,Eq.mpr (congrArg (fun l:List V=>l.tail.Nodup) (mapLeSupportPA c h p)) t.support_nodup⟩⟩

theorem trailConsPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} (h:G.Adj a b) (p:G.Walk b d) :
    (Walk.cons h p).IsTrail↔p.IsTrail∧Sym2.mk a b∉p.edges := by
  have e:=trailAppendPA c h.toWalk p
  constructor
  · intro ht
    obtain ⟨_,hp,hd⟩:=e.mp ht
    exact ⟨hp,fun hm=>hd (List.Mem.head []) hm⟩
  · rintro ⟨hp,hn⟩
    apply e.mpr
    refine ⟨⟨List.Pairwise.cons (fun _ h=>nomatch h) List.Pairwise.nil⟩,hp,?_⟩
    intro x hx he
    cases hx with
    | head=>exact hn he
    | tail _ h=>nomatch h

theorem pathConsTailPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} {h:G.Adj a b} {p:G.Walk b d}
    (hp:(Walk.cons h p).IsPath) : p.IsPath :=
  pathAppendRightPA c h.toWalk p hp
end Peanlib.WalkPredicates

open Peanlib.WalkPredicates

namespace Peanlib.ScopeListSum
theorem scopeExact_walk_pred_ee137f773399503d : type_of% @SimpleGraph.Walk.isTrail_mapLe := by
  intro V G H h a b p
  exact trailMapLePA Replay.exportedNegative h

theorem scopeExact_walk_pred_f118cab37c8f37ad : type_of% @SimpleGraph.Walk.mapLe_isTrail := by
  intro V G H h a b p
  exact trailMapLePA Replay.exportedNegative h

theorem scopeExact_walk_pred_cb942ac85ec7aeda : type_of% @SimpleGraph.Walk.IsTrail.of_mapLe := by
  intro V G H h a b p hp
  exact (trailMapLePA Replay.exportedNegative h).mp hp

theorem scopeExact_walk_pred_dc21e41d6390d7ce : type_of% @SimpleGraph.Walk.IsTrail.mapLe := by
  intro V G H h a b p hp
  exact (trailMapLePA Replay.exportedNegative h).mpr hp

theorem scopeExact_walk_pred_bc11fbe446655d9f : type_of% @SimpleGraph.Walk.isPath_mapLe := by
  intro V G H h a b p
  exact pathMapLePA Replay.exportedNegative h

theorem scopeExact_walk_pred_ab0d0f5ae7284233 : type_of% @SimpleGraph.Walk.mapLe_isPath := by
  intro V G H h a b p
  exact pathMapLePA Replay.exportedNegative h

theorem scopeExact_walk_pred_b5d0340920083f6e : type_of% @SimpleGraph.Walk.IsPath.of_mapLe := by
  intro V G H h a b p hp
  exact (pathMapLePA Replay.exportedNegative h).mp hp

theorem scopeExact_walk_pred_4e739de029f56033 : type_of% @SimpleGraph.Walk.IsPath.mapLe := by
  intro V G H h a b p hp
  exact (pathMapLePA Replay.exportedNegative h).mpr hp

theorem scopeExact_walk_pred_e5995f8eb210940e : type_of% @SimpleGraph.Walk.isCircuit_mapLe := by
  intro V G H h a p
  exact circuitMapLePA Replay.exportedNegative h

theorem scopeExact_walk_pred_969b507422419f36 : type_of% @SimpleGraph.Walk.IsCircuit.of_mapLe := by
  intro V G H h a p hp
  exact (circuitMapLePA Replay.exportedNegative h).mp hp

theorem scopeExact_walk_pred_db76f0ee1e001f8c : type_of% @SimpleGraph.Walk.IsCircuit.mapLe := by
  intro V G H h a p hp
  exact (circuitMapLePA Replay.exportedNegative h).mpr hp

theorem scopeExact_walk_pred_5a6ca823bc9cc948 : type_of% @SimpleGraph.Walk.isCycle_mapLe := by
  intro V G H h a p
  exact cycleMapLePA Replay.exportedNegative h

theorem scopeExact_walk_pred_8e23d22a1d0d2603 : type_of% @SimpleGraph.Walk.mapLe_isCycle := by
  intro V G H h a p
  exact cycleMapLePA Replay.exportedNegative h

theorem scopeExact_walk_pred_0357c4ef05c2ae25 : type_of% @SimpleGraph.Walk.IsCycle.of_mapLe := by
  intro V G H h a p hp
  exact (cycleMapLePA Replay.exportedNegative h).mp hp

theorem scopeExact_walk_pred_28829248f9b2495f : type_of% @SimpleGraph.Walk.IsCycle.mapLe := by
  intro V G H h a p hp
  exact (cycleMapLePA Replay.exportedNegative h).mpr hp

theorem scopeExact_walk_pred_223055f2fade24c1 : type_of% @SimpleGraph.Walk.isTrail_cons := by
  intro V G a b d h p
  exact trailConsPA Replay.exportedNegative h p

theorem scopeExact_walk_pred_db341eaf022ae8e5 : type_of% @SimpleGraph.Walk.IsTrail.of_cons := by
  intro V G a b d h p hp
  exact ((trailConsPA Replay.exportedNegative h p).mp hp).1

theorem scopeExact_walk_pred_65a112d17be3820d : type_of% @SimpleGraph.Walk.IsTrail.cons := by
  intro V G a b d p hp h hn
  exact (trailConsPA Replay.exportedNegative h p).mpr ⟨hp,hn⟩

theorem scopeExact_walk_pred_1304dbe0623f0b74 : type_of% @SimpleGraph.Walk.IsPath.of_cons := by
  intro V G a b d h p hp
  exact pathConsTailPA Replay.exportedNegative hp

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_walk_pred_ee137f773399503d
#print axioms Peanlib.ScopeListSum.scopeExact_walk_pred_f118cab37c8f37ad
#print axioms Peanlib.ScopeListSum.scopeExact_walk_pred_cb942ac85ec7aeda
#print axioms Peanlib.ScopeListSum.scopeExact_walk_pred_dc21e41d6390d7ce
#print axioms Peanlib.ScopeListSum.scopeExact_walk_pred_bc11fbe446655d9f
#print axioms Peanlib.ScopeListSum.scopeExact_walk_pred_ab0d0f5ae7284233
#print axioms Peanlib.ScopeListSum.scopeExact_walk_pred_b5d0340920083f6e
#print axioms Peanlib.ScopeListSum.scopeExact_walk_pred_4e739de029f56033
#print axioms Peanlib.ScopeListSum.scopeExact_walk_pred_e5995f8eb210940e
#print axioms Peanlib.ScopeListSum.scopeExact_walk_pred_969b507422419f36
#print axioms Peanlib.ScopeListSum.scopeExact_walk_pred_db76f0ee1e001f8c
#print axioms Peanlib.ScopeListSum.scopeExact_walk_pred_5a6ca823bc9cc948
#print axioms Peanlib.ScopeListSum.scopeExact_walk_pred_8e23d22a1d0d2603
#print axioms Peanlib.ScopeListSum.scopeExact_walk_pred_0357c4ef05c2ae25
#print axioms Peanlib.ScopeListSum.scopeExact_walk_pred_28829248f9b2495f
#print axioms Peanlib.ScopeListSum.scopeExact_walk_pred_223055f2fade24c1
#print axioms Peanlib.ScopeListSum.scopeExact_walk_pred_db341eaf022ae8e5
#print axioms Peanlib.ScopeListSum.scopeExact_walk_pred_65a112d17be3820d
#print axioms Peanlib.ScopeListSum.scopeExact_walk_pred_1304dbe0623f0b74

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SimpleGraph.Walk.isTrail_mapLe
  let proof := `Peanlib.ScopeListSum.scopeExact_walk_pred_ee137f773399503d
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
#print axioms Peanlib.ScopeListSum.scopeExact_walk_pred_ee137f773399503d

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SimpleGraph.Walk.mapLe_isTrail
  let proof := `Peanlib.ScopeListSum.scopeExact_walk_pred_f118cab37c8f37ad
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
#print axioms Peanlib.ScopeListSum.scopeExact_walk_pred_f118cab37c8f37ad

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SimpleGraph.Walk.IsTrail.of_mapLe
  let proof := `Peanlib.ScopeListSum.scopeExact_walk_pred_cb942ac85ec7aeda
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
#print axioms Peanlib.ScopeListSum.scopeExact_walk_pred_cb942ac85ec7aeda

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SimpleGraph.Walk.IsTrail.mapLe
  let proof := `Peanlib.ScopeListSum.scopeExact_walk_pred_dc21e41d6390d7ce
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
#print axioms Peanlib.ScopeListSum.scopeExact_walk_pred_dc21e41d6390d7ce

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SimpleGraph.Walk.isPath_mapLe
  let proof := `Peanlib.ScopeListSum.scopeExact_walk_pred_bc11fbe446655d9f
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
#print axioms Peanlib.ScopeListSum.scopeExact_walk_pred_bc11fbe446655d9f

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SimpleGraph.Walk.mapLe_isPath
  let proof := `Peanlib.ScopeListSum.scopeExact_walk_pred_ab0d0f5ae7284233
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
#print axioms Peanlib.ScopeListSum.scopeExact_walk_pred_ab0d0f5ae7284233

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SimpleGraph.Walk.IsPath.of_mapLe
  let proof := `Peanlib.ScopeListSum.scopeExact_walk_pred_b5d0340920083f6e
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
#print axioms Peanlib.ScopeListSum.scopeExact_walk_pred_b5d0340920083f6e

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SimpleGraph.Walk.IsPath.mapLe
  let proof := `Peanlib.ScopeListSum.scopeExact_walk_pred_4e739de029f56033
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
#print axioms Peanlib.ScopeListSum.scopeExact_walk_pred_4e739de029f56033

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SimpleGraph.Walk.isCircuit_mapLe
  let proof := `Peanlib.ScopeListSum.scopeExact_walk_pred_e5995f8eb210940e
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
#print axioms Peanlib.ScopeListSum.scopeExact_walk_pred_e5995f8eb210940e

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SimpleGraph.Walk.IsCircuit.of_mapLe
  let proof := `Peanlib.ScopeListSum.scopeExact_walk_pred_969b507422419f36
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
#print axioms Peanlib.ScopeListSum.scopeExact_walk_pred_969b507422419f36

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SimpleGraph.Walk.IsCircuit.mapLe
  let proof := `Peanlib.ScopeListSum.scopeExact_walk_pred_db76f0ee1e001f8c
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
#print axioms Peanlib.ScopeListSum.scopeExact_walk_pred_db76f0ee1e001f8c

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SimpleGraph.Walk.isCycle_mapLe
  let proof := `Peanlib.ScopeListSum.scopeExact_walk_pred_5a6ca823bc9cc948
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
#print axioms Peanlib.ScopeListSum.scopeExact_walk_pred_5a6ca823bc9cc948

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SimpleGraph.Walk.mapLe_isCycle
  let proof := `Peanlib.ScopeListSum.scopeExact_walk_pred_8e23d22a1d0d2603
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
#print axioms Peanlib.ScopeListSum.scopeExact_walk_pred_8e23d22a1d0d2603

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SimpleGraph.Walk.IsCycle.of_mapLe
  let proof := `Peanlib.ScopeListSum.scopeExact_walk_pred_0357c4ef05c2ae25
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
#print axioms Peanlib.ScopeListSum.scopeExact_walk_pred_0357c4ef05c2ae25

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SimpleGraph.Walk.IsCycle.mapLe
  let proof := `Peanlib.ScopeListSum.scopeExact_walk_pred_28829248f9b2495f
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
#print axioms Peanlib.ScopeListSum.scopeExact_walk_pred_28829248f9b2495f

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SimpleGraph.Walk.isTrail_cons
  let proof := `Peanlib.ScopeListSum.scopeExact_walk_pred_223055f2fade24c1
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
#print axioms Peanlib.ScopeListSum.scopeExact_walk_pred_223055f2fade24c1

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SimpleGraph.Walk.IsTrail.of_cons
  let proof := `Peanlib.ScopeListSum.scopeExact_walk_pred_db341eaf022ae8e5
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
#print axioms Peanlib.ScopeListSum.scopeExact_walk_pred_db341eaf022ae8e5

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SimpleGraph.Walk.IsTrail.cons
  let proof := `Peanlib.ScopeListSum.scopeExact_walk_pred_65a112d17be3820d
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
#print axioms Peanlib.ScopeListSum.scopeExact_walk_pred_65a112d17be3820d

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SimpleGraph.Walk.IsPath.of_cons
  let proof := `Peanlib.ScopeListSum.scopeExact_walk_pred_1304dbe0623f0b74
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
#print axioms Peanlib.ScopeListSum.scopeExact_walk_pred_1304dbe0623f0b74
