import Lean.Util.CollectAxioms
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Replay
set_option linter.unusedVariables false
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

namespace Peanlib.ScopeListSum
universe u
abbrev NEx (P : Nat → Prop) := (∀ x, P x → False) → False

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

abbrev VecShift := ∀ n i,NLt i n→NLt (i+1) (n+1)

abbrev VecUnshift := ∀ n i,NLt (i+1) (n+1)→NLt i n

abbrev VecZero := ∀ n,NLt 0 (n+1)

abbrev SortStrict := ∀ i j:Nat,NLe i j→(i=j→False)→NLt i j

abbrev SortTrans := ∀ i j k:Nat,NLt i j→NLt j k→NLt i k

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

def _root_.List.rotGetOpt {α:Type u} : List α→Nat→Option α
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
-- Clean Fin.cons recursor reused from the prior finite structural tuple proof.
namespace Peanlib.FinTupleCons

def zeroAt (n:Nat) : Fin (n+1) := ⟨0,Nat.succ_pos n⟩
abbrev NatMot {n:Nat} (C:Fin (n+1)→Sort u) (i:Nat) := (hi:i<n+1)→C ⟨i,hi⟩
abbrev NatBelow {n:Nat} (C:Fin (n+1)→Sort u) (i:Nat) := Nat.below (motive:=NatMot C) i
def goBody {n:Nat} {C:Fin (n+1)→Sort u} (zero:C (zeroAt n)) (step:∀ i:Fin n,C i.castSucc→C i.succ)
    (i:Nat) (f:NatBelow C i) (hi:i<n+1) : C ⟨i,hi⟩ :=
  Nat.casesOn (motive:=fun i=>(hi:i<n+1)→NatBelow C i→C ⟨i,hi⟩) i
    (fun h _=>Eq.mpr (congrArg C (Fin.eq_of_val_eq (show (⟨0,h⟩:Fin (n+1)).val=(zeroAt n).val from rfl))) zero)
    (fun j h below=>step ⟨j,Nat.lt_of_succ_lt_succ h⟩ (below.1 (Nat.lt_trans (Nat.lt_succ_self j) h))) hi f
def goCF {n:Nat} {C:Fin (n+1)→Sort u} (zero:C (zeroAt n)) (step:∀ i:Fin n,C i.castSucc→C i.succ)
    (i:Nat) (hi:i<n+1) : C ⟨i,hi⟩ := Nat.brecOn (motive:=NatMot C) i (goBody zero step) hi
def inductionCF {n:Nat} {C:Fin (n+1)→Sort u} (zero:C (zeroAt n)) (step:∀ i:Fin n,C i.castSucc→C i.succ)
    (i:Fin (n+1)) : C i := Fin.casesOn (motive:=C) i (fun v hv=>goCF zero step v hv)
def consCF {n:Nat} {α:Fin (n+1)→Sort u} (x:α (zeroAt n)) (p:∀ i:Fin n,α i.succ) (i:Fin (n+1)) : α i :=
  inductionCF x (fun j _=>p j) i

end Peanlib.FinTupleCons


namespace Peanlib.MatrixDetSmall
open Peanlib.ScopeListSum
universe u
abbrev Cert := type_of% Replay.exportedNegative
abbrev NP (P Q:Prop) := (P→Q→False)→False
def invBit (a b:Nat) : Nat := if b<a then 1 else 0
def sumInv2 (a b:Nat) := 0+invBit a b
def sumInv3 (a b d:Nat) := (0+invBit a b)+invBit a d+invBit b d
def parityTwo (a b:Nat) := sumInv2 a b % 2
def parityThree (a b d:Nat) := sumInv3 a b d % 2
def pSign (r:Nat) : Int := if r=0 then Int.ofNat 1 else Int.negSucc 0
def signTwo (a b:Nat) : Int := pSign (parityTwo a b)
def signThree (a b d:Nat) : Int := pSign (parityThree a b d)
theorem invBitGraph (a b:Nat) : NP (NLt b a→invBit a b=1) (NLe a b→invBit a b=0) := by
  intro reject
  apply reject
  · intro h
    exact if_pos ((nLtIff _ _).mp h)
  · intro h
    exact if_neg (Nat.not_lt_of_ge ((nLeIff _ _).mp h))
theorem parityGraph (n:Nat) : NP (NLt (n%2) 2) (2*(n/2)+n%2=n) := by
  intro reject
  exact reject ((nLtIff _ _).mpr (Nat.mod_lt _ (by decide))) (Peanlib.Compare.splitNat (by decide) n)
theorem parityEmptyPA (c:Cert) : (0:Nat)%2=0 :=
  Decidable.byContradiction (fun no=>c (fun law _=>no (law (0/2) (0%2) (parityGraph 0))))
theorem onlyIndexPA (c:Cert) (i:Nat) (h:i<1) : i=0 :=
  Decidable.byContradiction (fun no=>c (fun _ rest=>rest (fun law _=>no (law i ((nLtIff _ _).mpr h)))))
theorem parityClassTwoPA (c:Cert) (a b:Nat) (ha:a<2) (hb:b<2) (hab:a≠b) :
    (a=0∧b=1∧parityTwo a b=0)∨(a=1∧b=0∧parityTwo a b=1) := by
  apply Decidable.byContradiction
  intro no
  apply c
  intro _ rest;apply rest
  intro _ rest;apply rest
  intro law _
  apply law a b (invBit a b) (sumInv2 a b/2) (sumInv2 a b%2) ((nLtIff _ _).mpr ha) ((nLtIff _ _).mpr hb) hab (invBitGraph a b) (parityGraph (sumInv2 a b))
  intro reject
  apply reject
  · intro row
    exact row (fun e0 q0=>q0 (fun e1 er=>no (Or.inl ⟨e0,e1,er⟩)))
  · intro row
    exact row (fun e0 q0=>q0 (fun e1 er=>no (Or.inr (⟨e0,e1,er⟩))))
theorem parityTwo01PA (c:Cert) : parityTwo 0 1=0 := by
  rcases parityClassTwoPA c 0 1 (by decide) (by decide) (by decide) with h|h
  · exact h.2.2
  · exact False.elim ((by decide : (0:Nat)≠1) h.1)
theorem parityTwo10PA (c:Cert) : parityTwo 1 0=1 := by
  rcases parityClassTwoPA c 1 0 (by decide) (by decide) (by decide) with h|h
  · exact False.elim ((by decide : (1:Nat)≠0) h.1)
  · exact h.2.2
theorem parityClassThreePA (c:Cert) (a b d:Nat) (ha:a<3) (hb:b<3) (hd:d<3) (hab:a≠b) (had:a≠d) (hbd:b≠d) :
    (a=0∧b=1∧d=2∧parityThree a b d=0)∨(a=0∧b=2∧d=1∧parityThree a b d=1)∨(a=1∧b=0∧d=2∧parityThree a b d=1)∨(a=1∧b=2∧d=0∧parityThree a b d=0)∨(a=2∧b=0∧d=1∧parityThree a b d=0)∨(a=2∧b=1∧d=0∧parityThree a b d=1) := by
  apply Decidable.byContradiction
  intro no
  apply c
  intro _ rest;apply rest
  intro _ rest;apply rest
  intro _ law
  apply law a b d (invBit a b) (invBit a d) (invBit b d) (sumInv3 a b d/2) (sumInv3 a b d%2) ((nLtIff _ _).mpr ha) ((nLtIff _ _).mpr hb) ((nLtIff _ _).mpr hd) hab had hbd (invBitGraph a b) (invBitGraph a d) (invBitGraph b d) (parityGraph (sumInv3 a b d))
  intro reject
  apply reject
  · intro row
    exact row (fun e0 q0=>q0 (fun e1 q1=>q1 (fun e2 er=>no (Or.inl ⟨e0,e1,e2,er⟩))))
  · intro reject
    apply reject
    · intro row
      exact row (fun e0 q0=>q0 (fun e1 q1=>q1 (fun e2 er=>no (Or.inr (Or.inl ⟨e0,e1,e2,er⟩)))))
    · intro reject
      apply reject
      · intro row
        exact row (fun e0 q0=>q0 (fun e1 q1=>q1 (fun e2 er=>no (Or.inr (Or.inr (Or.inl ⟨e0,e1,e2,er⟩))))))
      · intro reject
        apply reject
        · intro row
          exact row (fun e0 q0=>q0 (fun e1 q1=>q1 (fun e2 er=>no (Or.inr (Or.inr (Or.inr (Or.inl ⟨e0,e1,e2,er⟩)))))))
        · intro reject
          apply reject
          · intro row
            exact row (fun e0 q0=>q0 (fun e1 q1=>q1 (fun e2 er=>no (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e0,e1,e2,er⟩))))))))
          · intro row
            exact row (fun e0 q0=>q0 (fun e1 q1=>q1 (fun e2 er=>no (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨e0,e1,e2,er⟩)))))))))
theorem parityThree012PA (c:Cert) : parityThree 0 1 2=0 := by
  rcases parityClassThreePA c 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact h.2.2.2
  · exact False.elim ((by decide : (1:Nat)≠2) h.2.1)
  · exact False.elim ((by decide : (0:Nat)≠1) h.1)
  · exact False.elim ((by decide : (0:Nat)≠1) h.1)
  · exact False.elim ((by decide : (0:Nat)≠2) h.1)
  · exact False.elim ((by decide : (0:Nat)≠2) h.1)
theorem parityThree021PA (c:Cert) : parityThree 0 2 1=1 := by
  rcases parityClassThreePA c 0 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact False.elim ((by decide : (2:Nat)≠1) h.2.1)
  · exact h.2.2.2
  · exact False.elim ((by decide : (0:Nat)≠1) h.1)
  · exact False.elim ((by decide : (0:Nat)≠1) h.1)
  · exact False.elim ((by decide : (0:Nat)≠2) h.1)
  · exact False.elim ((by decide : (0:Nat)≠2) h.1)
theorem parityThree102PA (c:Cert) : parityThree 1 0 2=1 := by
  rcases parityClassThreePA c 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact False.elim ((by decide : (1:Nat)≠0) h.1)
  · exact False.elim ((by decide : (1:Nat)≠0) h.1)
  · exact h.2.2.2
  · exact False.elim ((by decide : (0:Nat)≠2) h.2.1)
  · exact False.elim ((by decide : (1:Nat)≠2) h.1)
  · exact False.elim ((by decide : (1:Nat)≠2) h.1)
theorem parityThree120PA (c:Cert) : parityThree 1 2 0=0 := by
  rcases parityClassThreePA c 1 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact False.elim ((by decide : (1:Nat)≠0) h.1)
  · exact False.elim ((by decide : (1:Nat)≠0) h.1)
  · exact False.elim ((by decide : (2:Nat)≠0) h.2.1)
  · exact h.2.2.2
  · exact False.elim ((by decide : (1:Nat)≠2) h.1)
  · exact False.elim ((by decide : (1:Nat)≠2) h.1)
theorem parityThree201PA (c:Cert) : parityThree 2 0 1=0 := by
  rcases parityClassThreePA c 2 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact False.elim ((by decide : (2:Nat)≠0) h.1)
  · exact False.elim ((by decide : (2:Nat)≠0) h.1)
  · exact False.elim ((by decide : (2:Nat)≠1) h.1)
  · exact False.elim ((by decide : (2:Nat)≠1) h.1)
  · exact h.2.2.2
  · exact False.elim ((by decide : (0:Nat)≠1) h.2.1)
theorem parityThree210PA (c:Cert) : parityThree 2 1 0=1 := by
  rcases parityClassThreePA c 2 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact False.elim ((by decide : (2:Nat)≠0) h.1)
  · exact False.elim ((by decide : (2:Nat)≠0) h.1)
  · exact False.elim ((by decide : (2:Nat)≠1) h.1)
  · exact False.elim ((by decide : (2:Nat)≠1) h.1)
  · exact False.elim ((by decide : (1:Nat)≠0) h.2.1)
  · exact h.2.2.2

def f0 (n:Nat) : Fin (n+1) := ⟨0,Nat.succ_pos _⟩
def f1 (n:Nat) : Fin (n+2) := (f0 n).succ
def f2 (n:Nat) : Fin (n+3) := (f0 n).succ.succ
def detZeroCF {R:Type u} [CommRing R] (_:Matrix (Fin 0) (Fin 0) R) : R :=
  pSign (0%2) • (1:R)+0
def detOneCF {R:Type u} [CommRing R] (A:Matrix (Fin 1) (Fin 1) R) : R :=
  pSign (0%2) • (A (f0 0) (f0 0)*1)+0
def d2Term {R:Type u} [CommRing R] (A:Matrix (Fin 2) (Fin 2) R) (a b:Fin 2) : R :=
  A a (f0 1)*(A b (f1 0)*1)
def detTwoCF {R:Type u} [CommRing R] (A:Matrix (Fin 2) (Fin 2) R) : R :=
  signTwo 0 1 • d2Term A (f0 1) (f1 0)+(signTwo 1 0 • d2Term A (f1 0) (f0 1)+0)
def d3Term {R:Type u} [CommRing R] (A:Matrix (Fin 3) (Fin 3) R) (a b d:Fin 3) : R :=
  A a (f0 2)*(A b (f1 1)*(A d (f2 0)*1))
def detThreeCF {R:Type u} [CommRing R] (A:Matrix (Fin 3) (Fin 3) R) : R :=
  signThree 0 1 2 • d3Term A (f0 2) (f1 1) (f2 0)+
  (signThree 0 2 1 • d3Term A (f0 2) (f2 0) (f1 1)+
  (signThree 1 0 2 • d3Term A (f1 1) (f0 2) (f2 0)+
  (signThree 1 2 0 • d3Term A (f1 1) (f2 0) (f0 2)+
  (signThree 2 1 0 • d3Term A (f2 0) (f1 1) (f0 2)+
   (signThree 2 0 1 • d3Term A (f2 0) (f0 2) (f1 1)+0)))))
scoped instance (priority := 2000) cleanNeg {R:Type u} [inst:CommRing R] : Neg R :=
  @SubNegMonoid.toNeg R (@AddGroup.toSubNegMonoid R (@AddGroupWithOne.toAddGroup R (@Ring.toAddGroupWithOne R (@CommRing.toRing R inst))))
scoped instance (priority := 2000) cleanSub {R:Type u} [inst:CommRing R] : Sub R :=
  @SubNegMonoid.toSub R (@AddGroup.toSubNegMonoid R (@AddGroupWithOne.toAddGroup R (@Ring.toAddGroupWithOne R (@CommRing.toRing R inst))))
theorem oneZCF {R:Type u} [CommRing R] (x:R) : Int.ofNat 1 • x=x := one_zsmul _ 
theorem negOneZCF {R:Type u} [CommRing R] (x:R) : Int.negSucc 0 • x= -x := Eq.trans (SubNegMonoid.zsmul_neg' 0 x) (congrArg Neg.neg (oneZCF x))
theorem detZeroPA (c:Cert) {R:Type u} [CommRing R] (A:Matrix (Fin 0) (Fin 0) R) : detZeroCF A=1 := by
  have e:pSign (0%2)=Int.ofNat 1:=congrArg pSign (parityEmptyPA c)
  rw [detZeroCF,e,oneZCF,add_zero]
theorem detOnePA (c:Cert) {R:Type u} [CommRing R] (A:Matrix (Fin 1) (Fin 1) R) :
    detOneCF A=A (f0 0) (f0 0) := by
  have e:pSign (0%2)=Int.ofNat 1:=congrArg pSign (parityEmptyPA c)
  rw [detOneCF,e,oneZCF,mul_one,add_zero]
theorem detTwoPA (c:Cert) {R:Type u} [CommRing R] (A:Matrix (Fin 2) (Fin 2) R) :
    detTwoCF A=A (f0 1) (f0 1)*A (f1 0) (f1 0)-A (f0 1) (f1 0)*A (f1 0) (f0 1) := by
  have e1:signTwo 0 1=Int.ofNat 1:=congrArg pSign (parityTwo01PA c)
  have e2:signTwo 1 0=Int.negSucc 0:=congrArg pSign (parityTwo10PA c)
  rw [detTwoCF,e1,e2,oneZCF,negOneZCF,add_zero]
  rw [d2Term,d2Term,mul_one,mul_one,sub_eq_add_neg]
  exact congrArg (fun x:R=>A (f0 1) (f0 1)*A (f1 0) (f1 0)+ -x)
    (mul_comm (A (f1 0) (f0 1)) (A (f0 1) (f1 0)))
theorem detThreePA (c:Cert) {R:Type u} [CommRing R] (A:Matrix (Fin 3) (Fin 3) R) :
    detThreeCF A=A (f0 2) (f0 2)*A (f1 1) (f1 1)*A (f2 0) (f2 0)
      -A (f0 2) (f0 2)*A (f1 1) (f2 0)*A (f2 0) (f1 1)
      -A (f0 2) (f1 1)*A (f1 1) (f0 2)*A (f2 0) (f2 0)
      +A (f0 2) (f1 1)*A (f1 1) (f2 0)*A (f2 0) (f0 2)
      +A (f0 2) (f2 0)*A (f1 1) (f0 2)*A (f2 0) (f1 1)
      -A (f0 2) (f2 0)*A (f1 1) (f1 1)*A (f2 0) (f0 2) := by
  have e1:signThree 0 1 2=Int.ofNat 1:=congrArg pSign (parityThree012PA c)
  have e2:signThree 0 2 1=Int.negSucc 0:=congrArg pSign (parityThree021PA c)
  have e3:signThree 1 0 2=Int.negSucc 0:=congrArg pSign (parityThree102PA c)
  have e4:signThree 1 2 0=Int.ofNat 1:=congrArg pSign (parityThree120PA c)
  have e5:signThree 2 1 0=Int.negSucc 0:=congrArg pSign (parityThree210PA c)
  have e6:signThree 2 0 1=Int.ofNat 1:=congrArg pSign (parityThree201PA c)
  rw [detThreeCF,e1,e2,e3,e4,e5,e6]
  rw [oneZCF,negOneZCF,negOneZCF,oneZCF,negOneZCF,oneZCF,add_zero]
  have t1:d3Term A (f0 2) (f1 1) (f2 0)=A (f0 2) (f0 2)*A (f1 1) (f1 1)*A (f2 0) (f2 0) := by
    rw [d3Term,mul_one,mul_assoc]
  have t2:d3Term A (f0 2) (f2 0) (f1 1)=A (f0 2) (f0 2)*A (f1 1) (f2 0)*A (f2 0) (f1 1) := by
    rw [d3Term,mul_one,mul_assoc,mul_comm (A (f2 0) (f1 1)) (A (f1 1) (f2 0))]
  have t3:d3Term A (f1 1) (f0 2) (f2 0)=A (f0 2) (f1 1)*A (f1 1) (f0 2)*A (f2 0) (f2 0) := by
    rw [d3Term,mul_one,←mul_assoc,mul_comm (A (f1 1) (f0 2)) (A (f0 2) (f1 1))]
  have t4:d3Term A (f1 1) (f2 0) (f0 2)=A (f0 2) (f2 0)*A (f1 1) (f0 2)*A (f2 0) (f1 1) := by
    rw [d3Term,mul_one,←mul_assoc,mul_comm (A (f1 1) (f0 2)*A (f2 0) (f1 1)) (A (f0 2) (f2 0)),mul_assoc]
  have t5:d3Term A (f2 0) (f1 1) (f0 2)=A (f0 2) (f2 0)*A (f1 1) (f1 1)*A (f2 0) (f0 2) := by
    rw [d3Term,mul_one,mul_comm (A (f2 0) (f0 2)) _,mul_comm (A (f1 1) (f1 1)) (A (f0 2) (f2 0))]
  have t6:d3Term A (f2 0) (f0 2) (f1 1)=A (f0 2) (f1 1)*A (f1 1) (f2 0)*A (f2 0) (f0 2) := by
    rw [d3Term,mul_one,mul_comm (A (f2 0) (f0 2)) _]
  rw [t1,t2,t3,t4,t5,t6,sub_eq_add_neg,sub_eq_add_neg,sub_eq_add_neg]
  generalize A (f0 2) (f0 2)*A (f1 1) (f1 1)*A (f2 0) (f2 0)=x
  generalize -(A (f0 2) (f0 2)*A (f1 1) (f2 0)*A (f2 0) (f1 1))=y
  generalize -(A (f0 2) (f1 1)*A (f1 1) (f0 2)*A (f2 0) (f2 0))=z
  generalize A (f0 2) (f2 0)*A (f1 1) (f0 2)*A (f2 0) (f1 1)=w
  generalize -(A (f0 2) (f2 0)*A (f1 1) (f1 1)*A (f2 0) (f0 2))=v
  generalize A (f0 2) (f1 1)*A (f1 1) (f2 0)*A (f2 0) (f0 2)=u
  rw [←add_assoc,←add_assoc,←add_assoc,←add_assoc]
  let t:=x+y+z
  change ((t+w)+v)+u=((t+u)+w)+v
  calc
    ((t+w)+v)+u = ((t+w)+u)+v := by rw [add_assoc (t+w),add_comm v u,←add_assoc (t+w)]
    _ = ((t+u)+w)+v := by rw [add_assoc t,add_comm w u,←add_assoc t]

def vecConsCF {R:Type u} {n:Nat} (x:R) (v:Fin n→R) : Fin (n+1)→R := Peanlib.FinTupleCons.consCF (α:=fun _=>R) x v
def vecEmptyCF {R:Type u}:Fin 0→R := fun i=>False.elim (Nat.not_lt_zero _ i.isLt)
def matOneCF {R:Type u} (a:R) : Matrix (Fin 1) (Fin 1) R := vecConsCF (vecConsCF a vecEmptyCF) vecEmptyCF
def vecTwoCF {R:Type u} (a b:R) : Fin 2→R := vecConsCF a (vecConsCF b vecEmptyCF)
def matTwoCF {R:Type u} (a b d e:R) : Matrix (Fin 2) (Fin 2) R := vecTwoCF (vecTwoCF a b) (vecTwoCF d e)
theorem detOneLiteralPA (c:Cert) {R:Type u} [CommRing R] (a:R) : detOneCF (matOneCF a)=a := detOnePA c _
theorem detTwoLiteralPA (c:Cert) {R:Type u} [CommRing R] (a b d e:R) : detTwoCF (matTwoCF a b d e)=a*e-b*d := detTwoPA c _
end Peanlib.MatrixDetSmall

universe u
open Peanlib.MatrixDetSmall
open scoped Peanlib.MatrixDetSmall

namespace Peanlib.ScopeListSum
theorem scopeExact_matrix_det_e464c6551134707a : ∀ {R:Type u} [CommRing R] {A:Matrix (Fin 0) (Fin 0) R},detZeroCF A=1 := by
  intro R inst A
  exact detZeroPA Replay.exportedNegative A

theorem scopeExact_matrix_det_9724b394d090dd97 : ∀ {R:Type u} [CommRing R] (A:Matrix (Fin 1) (Fin 1) R),detOneCF A=A (f0 0) (f0 0) := by
  intro R inst A
  exact detOnePA Replay.exportedNegative A

theorem scopeExact_matrix_det_f089b41f131b5b94 : ∀ {R:Type u} [CommRing R] (a:R),detOneCF (matOneCF a)=a := by
  intro R inst a
  exact detOneLiteralPA Replay.exportedNegative a

theorem scopeExact_matrix_det_0e03023767b1e0ed : ∀ {R:Type u} [CommRing R] (A:Matrix (Fin 2) (Fin 2) R),detTwoCF A=A (f0 1) (f0 1)*A (f1 0) (f1 0)-A (f0 1) (f1 0)*A (f1 0) (f0 1) := by
  intro R inst A
  exact detTwoPA Replay.exportedNegative A

theorem scopeExact_matrix_det_badaf72efa365a85 : ∀ {R:Type u} [CommRing R] (a b d e:R),detTwoCF (matTwoCF a b d e)=a*e-b*d := by
  intro R inst a b d e
  exact detTwoLiteralPA Replay.exportedNegative a b d e

theorem scopeExact_matrix_det_21b73139dced01a9 : ∀ {R:Type u} [CommRing R] (A:Matrix (Fin 3) (Fin 3) R),detThreeCF A=A (f0 2) (f0 2)*A (f1 1) (f1 1)*A (f2 0) (f2 0)
      -A (f0 2) (f0 2)*A (f1 1) (f2 0)*A (f2 0) (f1 1)
      -A (f0 2) (f1 1)*A (f1 1) (f0 2)*A (f2 0) (f2 0)
      +A (f0 2) (f1 1)*A (f1 1) (f2 0)*A (f2 0) (f0 2)
      +A (f0 2) (f2 0)*A (f1 1) (f0 2)*A (f2 0) (f1 1)
      -A (f0 2) (f2 0)*A (f1 1) (f1 1)*A (f2 0) (f0 2) := by
  intro R inst A
  exact detThreePA Replay.exportedNegative A

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_matrix_det_e464c6551134707a
#print axioms Peanlib.ScopeListSum.scopeExact_matrix_det_9724b394d090dd97
#print axioms Peanlib.ScopeListSum.scopeExact_matrix_det_f089b41f131b5b94
#print axioms Peanlib.ScopeListSum.scopeExact_matrix_det_0e03023767b1e0ed
#print axioms Peanlib.ScopeListSum.scopeExact_matrix_det_badaf72efa365a85
#print axioms Peanlib.ScopeListSum.scopeExact_matrix_det_21b73139dced01a9

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Matrix.det_fin_zero
  let proof := `Peanlib.ScopeListSum.scopeExact_matrix_det_e464c6551134707a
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
#print axioms Peanlib.ScopeListSum.scopeExact_matrix_det_e464c6551134707a

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Matrix.det_fin_one
  let proof := `Peanlib.ScopeListSum.scopeExact_matrix_det_9724b394d090dd97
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
#print axioms Peanlib.ScopeListSum.scopeExact_matrix_det_9724b394d090dd97

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Matrix.det_fin_one_of
  let proof := `Peanlib.ScopeListSum.scopeExact_matrix_det_f089b41f131b5b94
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
#print axioms Peanlib.ScopeListSum.scopeExact_matrix_det_f089b41f131b5b94

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Matrix.det_fin_two
  let proof := `Peanlib.ScopeListSum.scopeExact_matrix_det_0e03023767b1e0ed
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
#print axioms Peanlib.ScopeListSum.scopeExact_matrix_det_0e03023767b1e0ed

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Matrix.det_fin_two_of
  let proof := `Peanlib.ScopeListSum.scopeExact_matrix_det_badaf72efa365a85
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
#print axioms Peanlib.ScopeListSum.scopeExact_matrix_det_badaf72efa365a85

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Matrix.det_fin_three
  let proof := `Peanlib.ScopeListSum.scopeExact_matrix_det_21b73139dced01a9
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
#print axioms Peanlib.ScopeListSum.scopeExact_matrix_det_21b73139dced01a9
