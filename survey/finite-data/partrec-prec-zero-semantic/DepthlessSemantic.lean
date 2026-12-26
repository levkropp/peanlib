import Lean.Util.CollectAxioms
import Replay
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Bits
set_option linter.unusedVariables false
set_option linter.defProp false
set_option linter.auxLemma false
local instance (priority := 2000) : HPow Nat Nat Nat := ⟨Nat.pow⟩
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
theorem tableExists (append : AppendLaw) (f : Nat → Nat) (n : Nat) :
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

def readNat : List Nat → Nat → Nat
  | [], _ => 0
  | x::_, 0 => x
  | _::l, i+1 => readNat l i

theorem readNatMem (l : List Nat) (i : Nat) (h : i<l.length) : readNat l i ∈ l := by
  induction l generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih =>
    cases i with
    | zero => exact .head l
    | succ i => exact .tail a (ih i (Nat.lt_of_succ_lt_succ h))

def scan (l : List Nat) (v : Nat) : Nat → Nat
  | 0 => v
  | i+1 => scan l v i + readNat l i

theorem scanCons (a : Nat) (l : List Nat) (v i : Nat) : scan (a::l) v (i+1) = scan l (v+a) i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (fun t => t+readNat l i) ih

def sumNat (l : List Nat) : Nat := l.foldr Nat.add 0

theorem scanEnd (l : List Nat) (v : Nat) : scan l v l.length = v+sumNat l := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih => exact (scanCons a l v l.length).trans ((ih (v+a)).trans (Nat.add_assoc v a (sumNat l)))

def constScan (a : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => constScan a i+a

theorem constScanEnd (a n : Nat) : constScan a n=sumNat (List.replicate n a) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (fun t => t+a) ih).trans (Nat.add_comm _ _)
end Peanlib.ScopeListSum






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
      | zero => exact ⟨Nat.lt_succ_self _,fun _ => Nat.le_refl _,fun e => Nat.noConfusion e⟩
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


end Peanlib.Compare

namespace Peanlib.PairView
open Peanlib.Compare
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

def cleanPair (a b : Nat) : Nat := if a<b then b*b+a else a*a+a+b

def cleanUnpair (n : Nat) : Nat × Nat :=
  let s := Nat.sqrt n
  if n-s*s<s then (n-s*s,s) else (s,n-s*s-s)

def PairPA (a b n : Nat) : Prop := nPair (nle a.succ b → n=b*b+a) (nle b a → n=a*a+a+b)

def UnpairCodePA (n a b s r : Nat) : Prop :=
  nPair (nPair (nle (s*s) n) (nle n.succ (s.succ*s.succ)))
    (nPair (s*s+r=n)
      (nPair (nle r.succ s → nPair (a=r) (b=s))
        (nle s r → nPair (a=s) (s+b=r))))

theorem pairGraph (a b : Nat) : PairPA a b (cleanPair a b) := by
  unfold PairPA
  intro no; apply no
  · intro h; unfold cleanPair; rw [if_pos ((nltIff _ _).mp h)]
  · intro h; unfold cleanPair; rw [if_neg (Nat.not_lt_of_ge ((nleIff _ _).mp h))]

theorem unpairCode (n : Nat) : UnpairCodePA n (cleanUnpair n).1 (cleanUnpair n).2 (Nat.sqrt n) (n-Nat.sqrt n*Nat.sqrt n) := by
  let s := Nat.sqrt n
  let r := n-s*s
  unfold UnpairCodePA
  intro no; apply no ((nSqrtIff n s).mpr rfl)
  intro no; apply no (addSub (rootCorrect n).1)
  intro no; apply no
  · intro H
    have hr := (nltIff r s).mp H
    intro no; apply no
    · change (if r<s then (r,s) else (s,r-s)).1=r; rw [if_pos hr]
    · change (if r<s then (r,s) else (s,r-s)).2=s; rw [if_pos hr]
  · intro H
    have hr := (nleIff s r).mp H
    intro no; apply no
    · change (if r<s then (r,s) else (s,r-s)).1=s;rw [if_neg (Nat.not_lt_of_ge hr)]
    · change s+(if r<s then (r,s) else (s,r-s)).2=r;rw [if_neg (Nat.not_lt_of_ge hr)];exact addSub hr
end Peanlib.PairView

namespace Peanlib.ListEncodeGraph
open Peanlib.PairView Peanlib.Compare
universe u v
abbrev LEInv := ∀ a b n c d s r:Nat, PairPA a b n → UnpairCodePA n c d s r → nPair (c=a) (d=b)
abbrev LERecode := ∀ n a b s r k:Nat, UnpairCodePA n a b s r → PairPA a b k → k=n
abbrev LEUnpairBounds := ∀ n a b s r:Nat, UnpairCodePA n a b s r → nPair (nle a n) (nPair (nle b n) (nPair (nle (a+b) n) (nPair (¬n=0 → nle a.succ n) (n=0 → nPair (a=0) (b=0)))))
abbrev LEPairBounds := ∀ a b n:Nat, PairPA a b n → nPair (nle a n) (nPair (nle b n) (nle (a+b) n))
abbrev LECert := nPair LEInv (nPair LERecode (nPair LEUnpairBounds LEPairBounds))
theorem leUnpairPairPA (c:LECert) (a b:Nat) : cleanUnpair (cleanPair a b)=(a,b) := by
  let n:=cleanPair a b
  let p:=cleanUnpair n
  have h:nPair (p.1=a) (p.2=b):=fun no=>c (fun law _=>law a b n p.1 p.2 (Nat.sqrt n) (n-Nat.sqrt n*Nat.sqrt n) (pairGraph a b) (unpairCode n) no)
  exact Prod.ext (Decidable.byContradiction (fun no=>h (fun e _=>no e))) (Decidable.byContradiction (fun no=>h (fun _ e=>no e)))
theorem lePairUnpairPA (c:LECert) (n:Nat) : cleanPair (cleanUnpair n).1 (cleanUnpair n).2=n := by
  apply Decidable.byContradiction
  intro no
  exact c (fun _ rest=>rest (fun law _=>no (law n (cleanUnpair n).1 (cleanUnpair n).2 (Nat.sqrt n) (n-Nat.sqrt n*Nat.sqrt n) (cleanPair (cleanUnpair n).1 (cleanUnpair n).2) (unpairCode n) (pairGraph _ _))))
theorem leUnpairRightPA (c:LECert) (n:Nat) : (cleanUnpair n).2≤n := (nleIff _ _).mp (fun no=>c (fun _ rest=>rest (fun _ rest=>rest (fun law _=>law n (cleanUnpair n).1 (cleanUnpair n).2 (Nat.sqrt n) (n-Nat.sqrt n*Nat.sqrt n) (unpairCode n) (fun _ re=>re (fun r _=>r no))))))
theorem lePairRightPA (c:LECert) (a b:Nat) : b≤cleanPair a b := (nleIff _ _).mp (fun no=>c (fun _ rest=>rest (fun _ rest=>rest (fun _ law=>law a b (cleanPair a b) (pairGraph a b) (fun _ re=>re (fun r _=>r no))))))

end Peanlib.ListEncodeGraph
namespace Peanlib.ScopeListSum
open Peanlib.Compare
theorem digitDecrease {b n : Nat} (hb : 2 ≤ b) (hn : 0<n) : n/b<n := by
  apply Nat.lt_of_not_ge
  intro h
  have bp : 0<b := Nat.lt_of_lt_of_le (by decide : 0<2) hb
  have split := splitNat bp n
  have qle : n+n ≤ n/b+n/b := Nat.add_le_add h h
  have dle : n/b+n/b ≤ b*(n/b) := by
    have a := Nat.mul_le_mul_right (n/b) hb
    rw [show 2*(n/b)=(n/b)+(n/b) from (Nat.succ_mul 1 _).trans (congrArg (fun x=>x+n/b) (Nat.one_mul _))] at a
    exact a
  have rle : b*(n/b) ≤ n := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq split)
  have bad := Nat.le_trans (Nat.le_trans qle dle) rle
  exact Nat.not_lt_of_ge bad ((Nat.add_zero n) ▸ Nat.add_lt_add_left hn n)
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

abbrev NatPS := PSigma (fun _ : Nat => Nat)

def bitPairMeasure (p : NatPS) : Nat := PSigma.casesOn p (fun n _=>n)

def cleanBitwiseStep (f : Bool→Bool→Bool) (p : NatPS)
    (rec : (q : NatPS) → InvImage (fun x y : Nat=>x<y) bitPairMeasure q p → Nat) : Nat :=
  PSigma.casesOn (motive := fun p : NatPS => ((q : NatPS) → InvImage (fun x y : Nat=>x<y) bitPairMeasure q p → Nat)→Nat) p
    (fun n m r =>
      if h : n=0 then
        if _h' : f false true=true then m else 0
      else if _h' : m=0 then
        if _h'' : f true false=true then n else 0
      else
        let n' := n/2
        let m' := m/2
        let b1 := n%2=1
        let b2 := m%2=1
        let val := r ⟨n',m'⟩ (digitDecrease (Nat.le_refl 2) (Nat.pos_of_ne_zero h))
        if _h'' : f (decide b1) (decide b2)=true then val+val+1 else val+val) rec

def cleanNatBitwise (f : Bool→Bool→Bool) (n m : Nat) : Nat :=
  WellFounded.Nat.fix bitPairMeasure (cleanBitwiseStep f) ⟨n,m⟩

def cleanLand (n m : Nat) : Nat := cleanNatBitwise and n m

end Peanlib.ScopeListSum

namespace Peanlib.BitView
open Peanlib.Compare
theorem codeBound (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
theorem codeEq (a b : Bool) : (a = b) ↔ (a.toNat = b.toNat) := by
  cases a <;> cases b <;> constructor <;> intro h <;> first | rfl | cases h
theorem codeNot (b : Bool) : (!b).toNat = 1-b.toNat := by cases b <;> rfl
theorem codeAnd (a b : Bool) : (a && b).toNat = a.toNat*b.toNat := by cases a <;> cases b <;> rfl
theorem codeOr (a b : Bool) : (a || b).toNat = max a.toNat b.toNat := by cases a <;> cases b <;> rfl
theorem codeXor (a b : Bool) : (Bool.xor a b).toNat = (a.toNat+b.toNat)%2 := by cases a <;> cases b <;> rfl
theorem codeBit (b : Bool) (n : Nat) : Nat.bit b n = 2*n+b.toNat := by cases b <;> rfl
theorem codeDiv2 (n : Nat) : Nat.div2 n = n/2 := rfl

theorem shiftLeftPow (n k : Nat) : n <<< k = n * Nat.pow 2 k := by
  induction k generalizing n with
  | zero => exact (Nat.mul_one n).symm
  | succ k ih =>
    change (2*n) <<< k = n * (Nat.pow 2 k * 2)
    rw [ih]
    rw [Nat.mul_comm 2 n,mulAssoc n 2 (Nat.pow 2 k),Nat.mul_comm 2 (Nat.pow 2 k)]

theorem divDivPositive (n a b : Nat) (ha : 0<a) (hb : 0<b) :
    (n/a)/b = n/(a*b) := by
  let q := n/a/b
  let r := a*((n/a)%b)+n%a
  have rb : r < a*b := by
    unfold r
    have h := Nat.add_lt_add_left (Nat.mod_lt n ha) (a*((n/a)%b))
    have h' : a*((n/a)%b)+a ≤ a*b := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left a (Nat.mod_lt (n/a) hb)
    exact Nat.lt_of_lt_of_le h h'
  have E : (a*b)*q+r=n := calc
    (a*b)*q+r = a*(b*q+(n/a)%b)+n%a := by
      unfold q r
      rw [Nat.mul_add,mulAssoc,Nat.add_assoc]
    _ = a*(n/a)+n%a := congrArg (fun t=>a*t+n%a) (splitNat hb (n/a))
    _ = n := splitNat ha n
  have hpos : 0<a*b := Nat.mul_pos ha hb
  exact (splitUnique rb (Nat.mod_lt n hpos) (E.trans (splitNat hpos n).symm)).1

theorem divOneClean (n : Nat) : n/1=n := by
  have h := splitNat (Nat.succ_pos 0) n
  have mr : n%1=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.mod_lt n (Nat.succ_pos 0)))
  rw [Nat.one_mul,mr,Nat.add_zero] at h
  exact h

theorem shiftRightPow (n k : Nat) : n >>> k = n / Nat.pow 2 k := by
  induction k with
  | zero => exact (divOneClean n).symm
  | succ k ih =>
    change (n >>> k)/2 = n / (Nat.pow 2 k * 2)
    rw [ih]
    exact divDivPositive n (Nat.pow 2 k) 2 (Nat.pow_pos (by decide)) (by decide)

theorem cleanLandGoOneCode (a fuel:Nat) (h:Peanlib.ScopeListSum.bitPairMeasure ⟨1,a⟩<fuel) :
    WellFounded.Nat.fix.go Peanlib.ScopeListSum.bitPairMeasure (Peanlib.ScopeListSum.cleanBitwiseStep and) fuel ⟨1,a⟩ h =
    if a%2=1 then 1 else 0 := by
  cases fuel with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ fuel =>
    cases fuel with
    | zero => exact False.elim (Nat.lt_irrefl 1 h)
    | succ fuel =>
      cases a with
      | zero => rfl
      | succ a =>
        change (if decide ((a+1)%2=1)=true then 1 else 0)=if (a+1)%2=1 then 1 else 0
        by_cases e : (a+1)%2=1
        · rw [if_pos e,decide_eq_true e];rfl
        · rw [if_neg e,decide_eq_false e];rfl

theorem cleanLandOneCode (a:Nat) : Peanlib.ScopeListSum.cleanLand 1 a=if a%2=1 then 1 else 0 := by
  unfold Peanlib.ScopeListSum.cleanLand Peanlib.ScopeListSum.cleanNatBitwise WellFounded.Nat.fix
  exact cleanLandGoOneCode a _ _

def cleanTestBit (n i : Nat) : Bool := Peanlib.ScopeListSum.cleanLand 1 (n>>>i) != 0
def cleanBodd (n : Nat) : Bool := cleanTestBit n 0

theorem parityCases (n : Nat) : n%2=0 ∨ n%2=1 := by
  have h := Nat.mod_lt n (by decide : 0<2)
  cases e : n%2 with
  | zero => exact Or.inl rfl
  | succ k =>
    cases k with
    | zero => exact Or.inr rfl
    | succ k =>
      have bad : k.succ.succ < 2 := by simpa only [e] using h
      exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))) bad)

theorem codeTestBit (n i : Nat) : (cleanTestBit n i).toNat = (n/Nat.pow 2 i)%2 := by
  unfold cleanTestBit
  rw [cleanLandOneCode,shiftRightPow]
  cases parityCases (n/Nat.pow 2 i) with
  | inl h => rw [h]; rfl
  | inr h => rw [h]; rfl

theorem codeBodd (n : Nat) : (cleanBodd n).toNat = n%2 := by
  unfold cleanBodd
  rw [codeTestBit]
  change (n/1)%2=n%2
  rw [divOneClean]

theorem fillFalse (n k : Nat) : Nat.shiftLeft' false n k = n * Nat.pow 2 k := by
  induction k with
  | zero => exact (Nat.mul_one n).symm
  | succ k ih =>
    change Nat.bit false (Nat.shiftLeft' false n k) = n * (Nat.pow 2 k * 2)
    rw [codeBit,ih]
    change 2 * (n*Nat.pow 2 k) + 0 = n*(Nat.pow 2 k*2)
    rw [Nat.add_zero,Nat.mul_comm 2,mulAssoc]

theorem fillTrue (n k : Nat) : Nat.shiftLeft' true n k + 1 = (n+1)*Nat.pow 2 k := by
  induction k with
  | zero => exact (Nat.mul_one (n+1)).symm
  | succ k ih =>
    change Nat.bit true (Nat.shiftLeft' true n k) + 1 = (n+1)*(Nat.pow 2 k*2)
    rw [codeBit]
    change 2 * Nat.shiftLeft' true n k + 1 + 1 = (n+1)*(Nat.pow 2 k*2)
    rw [Nat.add_assoc]
    change 2 * Nat.shiftLeft' true n k + 2 = (n+1)*(Nat.pow 2 k*2)
    rw [← Nat.mul_succ]
    change 2 * (Nat.shiftLeft' true n k+1) = (n+1)*(Nat.pow 2 k*2)
    rw [ih,Nat.mul_comm 2,mulAssoc]

theorem codeFill (b : Bool) (n k : Nat) : Nat.shiftLeft' b n k = (n+b.toNat)*Nat.pow 2 k-b.toNat := by
  cases b with
  | false =>
    change Nat.shiftLeft' false n k=(n+0)*Nat.pow 2 k-0
    rw [Nat.add_zero,Nat.sub_zero,fillFalse]
  | true =>
    change Nat.shiftLeft' true n k=(n+1)*Nat.pow 2 k-1
    exact readSub ((Nat.add_comm 1 _).trans (fillTrue n k))

theorem codeShiftRight (n k : Nat) : Nat.shiftRight n k = n / Nat.pow 2 k := shiftRightPow n k
theorem codeShiftLeft (n k : Nat) : Nat.shiftLeft n k = n * Nat.pow 2 k := shiftLeftPow n k
end Peanlib.BitView



namespace Peanlib.PartrecDecode
open Peanlib.Compare Peanlib.PairView Peanlib.BitView Peanlib.ListEncodeGraph
open Nat.Partrec.Code
abbrev nlt (a b:Nat) := nle a.succ b
abbrev D2 (n q r:Nat) := nPair (nlt r 2) (2*q+r=n)
abbrev node (n:Nat) := n+4
abbrev tagA (m:Nat) := 2*(2*m)+4
abbrev tagB (m:Nat) := 2*(2*m+1)+4
abbrev tagC (m:Nat) := 2*(2*m)+1+4
abbrev tagD (m:Nat) := 2*(2*m+1)+1+4
abbrev Flds (n m a b r s:Nat) :=
  nPair (nlt m (node n)) (nPair (nlt a (node n)) (nPair (nlt b (node n))
    (nPair (r=0→s=0→node n=tagA m) (nPair (r=0→s=1→node n=tagB m)
      (nPair (r=1→s=0→node n=tagC m) (r=1→s=1→node n=tagD m))))))
abbrev FieldsLaw := ∀ n q m r s a b:Nat,D2 n q r→D2 q m s→PairPA a b m→Flds n m a b r s
abbrev FrameG (i z:Nat) :=
  nPair (nlt i 4→z=0) (nle 4 i→
    nEx fun n=>nEx fun q=>nEx fun m=>nEx fun x=>nEx fun y=>nEx fun a=>nEx fun b=>
      nPair (n+4=i) (nPair (D2 n q x) (nPair (D2 q m y)
        (nPair (PairPA a b m) (nPair (PairPA q m z)
          (nPair (nlt m i) (nPair (nlt a i) (nlt b i))))))))
abbrev FrameTotal := ∀ i,nEx (FrameG i)
abbrev DagTotal := ∀ n,nEx fun a=>nEx fun b=>∀ i x,nlt i n→nCell a b i x→FrameG i x
abbrev Cert := nPair LECert (nPair FieldsLaw (nPair FrameTotal DagTotal))


theorem splitTwo (n:Nat) : D2 n (n/2) (n%2) := by
  intro f
  exact f ((nltIff _ _).mpr (Nat.mod_lt n (by decide))) (splitNat (by decide) n)

def payload (n:Nat) := n.div2.div2
def child1 (n:Nat) := (Nat.unpair (payload n)).1
def child2 (n:Nat) := (Nat.unpair (payload n)).2

theorem pairReceipt (c:Cert) : LECert := fun no=>c (fun pair _=> pair no)

theorem pairExact (c:Cert) (n:Nat) : Nat.pair (child1 n) (child2 n)=payload n :=
  lePairUnpairPA (pairReceipt c) (payload n)

theorem fieldsPA (c:Cert) (n:Nat) : Flds n (payload n) (child1 n) (child2 n) (n%2) ((n/2)%2) := by
  intro reject
  apply c
  intro pair rest
  apply rest
  intro fields other
  have pg:PairPA (child1 n) (child2 n) (payload n) :=
    (pairExact c n) ▸ pairGraph (child1 n) (child2 n)
  exact fields n (n/2) (payload n) (n%2) ((n/2)%2) (child1 n) (child2 n)
    (splitTwo n) (splitTwo (n/2)) pg reject

theorem payloadBound (c:Cert) (n:Nat) : payload n<node n :=
  (nltIff _ _).mp (fun no=>fieldsPA c n (fun h _=>h no))
theorem firstBound (c:Cert) (n:Nat) : child1 n<node n :=
  (nltIff _ _).mp (fun no=>fieldsPA c n (fun _ rest=>rest (fun h _=>h no)))
theorem secondBound (c:Cert) (n:Nat) : child2 n<node n :=
  (nltIff _ _).mp (fun no=>fieldsPA c n (fun _ rest=>rest (fun _ rem=>rem (fun h _=>h no))))

theorem modFalse (n:Nat) (h:cleanBodd n=false) : n%2=0 :=
  (codeBodd n).symm.trans (congrArg Bool.toNat h)
theorem modTrue (n:Nat) (h:cleanBodd n=true) : n%2=1 :=
  (codeBodd n).symm.trans (congrArg Bool.toNat h)
theorem tagAP (c:Cert) (n:Nat) (h:cleanBodd n=false) (g:cleanBodd n.div2=false) : tagA (payload n)=node n := by
  apply Decidable.byContradiction
  intro no
  apply fieldsPA c n
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro law other
  exact no (law (modFalse n h) (modFalse n.div2 g)).symm
theorem tagBP (c:Cert) (n:Nat) (h:cleanBodd n=false) (g:cleanBodd n.div2=true) : tagB (payload n)=node n := by
  apply Decidable.byContradiction
  intro no
  apply fieldsPA c n
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro law other
  exact no (law (modFalse n h) (modTrue n.div2 g)).symm
theorem tagCP (c:Cert) (n:Nat) (h:cleanBodd n=true) (g:cleanBodd n.div2=false) : tagC (payload n)=node n := by
  apply Decidable.byContradiction
  intro no
  apply fieldsPA c n
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro law other
  exact no (law (modTrue n h) (modFalse n.div2 g)).symm
theorem tagDP (c:Cert) (n:Nat) (h:cleanBodd n=true) (g:cleanBodd n.div2=true) : tagD (payload n)=node n := by
  apply Decidable.byContradiction
  intro no
  apply fieldsPA c n
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro _ law
  exact no (law (modTrue n h) (modTrue n.div2 g)).symm

abbrev Rec (n:Nat) := ∀ k:Nat, InvImage (fun x y=>x<y) (fun x:Nat=>x) k n→Nat.Partrec.Code

def decodeStepCF (c:Cert) (n:Nat) (rec:Rec n) : Nat.Partrec.Code :=
  (match (motive:=(n:Nat)→Rec n→Nat.Partrec.Code) n with
   | 0=>fun _=>.zero
   | 1=>fun _=>.succ
   | 2=>fun _=>.left
   | 3=>fun _=>.right
   | n+4=>fun r=>
     match cleanBodd n, cleanBodd n.div2 with
     | false,false=>.pair (r (child1 n) (firstBound c n)) (r (child2 n) (secondBound c n))
     | false,true=>.comp (r (child1 n) (firstBound c n)) (r (child2 n) (secondBound c n))
     | true,false=>.prec (r (child1 n) (firstBound c n)) (r (child2 n) (secondBound c n))
     | true,true=>.rfind' (r (payload n) (payloadBound c n))) rec

noncomputable def decodeCF (c:Cert) (n:Nat) : Nat.Partrec.Code :=
  WellFounded.Nat.fix (fun x:Nat=>x) (decodeStepCF c) n

theorem encodeFuelPA (c:Cert) (fuel:Nat) : ∀ n (hn:n<fuel),
    encodeCode (WellFounded.Nat.fix.go (fun x:Nat=>x) (decodeStepCF c) fuel n hn)=n := by
  induction fuel with
  | zero=>intro n hn; exact False.elim (Nat.not_lt_zero _ hn)
  | succ f ih=>
    intro n hn
    cases n with
    | zero=>rfl
    | succ n=>
      cases n with
      | zero=>rfl
      | succ n=>
        cases n with
        | zero=>rfl
        | succ n=>
          cases n with
          | zero=>rfl
          | succ n=>
            have h1:child1 n<f:=Nat.lt_of_lt_of_le (firstBound c n) (Nat.le_of_lt_succ hn)
            have h2:child2 n<f:=Nat.lt_of_lt_of_le (secondBound c n) (Nat.le_of_lt_succ hn)
            have hm:payload n<f:=Nat.lt_of_lt_of_le (payloadBound c n) (Nat.le_of_lt_succ hn)
            let v1:=WellFounded.Nat.fix.go (fun x:Nat=>x) (decodeStepCF c) f (child1 n) h1
            let v2:=WellFounded.Nat.fix.go (fun x:Nat=>x) (decodeStepCF c) f (child2 n) h2
            let vm:=WellFounded.Nat.fix.go (fun x:Nat=>x) (decodeStepCF c) f (payload n) hm
            change encodeCode (match cleanBodd n,cleanBodd n.div2 with
              | false,false=>.pair v1 v2
              | false,true=>.comp v1 v2
              | true,false=>.prec v1 v2
              | true,true=>.rfind' vm)=node n
            cases e:cleanBodd n <;> cases g:cleanBodd n.div2
            · change 2*(2*Nat.pair (encodeCode v1) (encodeCode v2))+4=node n
              rw [show encodeCode v1=child1 n from ih _ _,show encodeCode v2=child2 n from ih _ _,pairExact c n]
              exact tagAP c n e g
            · change 2*(2*Nat.pair (encodeCode v1) (encodeCode v2)+1)+4=node n
              rw [show encodeCode v1=child1 n from ih _ _,show encodeCode v2=child2 n from ih _ _,pairExact c n]
              exact tagBP c n e g
            · change 2*(2*Nat.pair (encodeCode v1) (encodeCode v2))+1+4=node n
              rw [show encodeCode v1=child1 n from ih _ _,show encodeCode v2=child2 n from ih _ _,pairExact c n]
              exact tagCP c n e g
            · change 2*(2*encodeCode vm+1)+1+4=node n
              rw [show encodeCode vm=payload n from ih _ _]
              exact tagDP c n e g

theorem encodeDecodePA (c:Cert) (n:Nat) : encodeCode (decodeCF c n)=n :=
  encodeFuelPA c _ n _
end Peanlib.PartrecDecode

namespace Peanlib.PartrecDecode
open Peanlib.Compare Peanlib.PairView Peanlib.BitView Peanlib.ListEncodeGraph
open Nat.Partrec.Code
def tagOffset (p:Nat) (r s:Bool) := 2*(2*p+s.toNat)+r.toNat

theorem tagParts (p:Nat) (r s:Bool) :
    payload (tagOffset p r s)=p ∧ cleanBodd (tagOffset p r s)=r ∧ cleanBodd (tagOffset p r s).div2=s := by
  let n:=tagOffset p r s
  let m:=2*p+s.toNat
  have e1 := splitUnique (Nat.lt_succ_of_le (codeBound r)) (Nat.mod_lt n (by decide:0<2)) (splitNat (by decide) n).symm
  have e2 := splitUnique (Nat.lt_succ_of_le (codeBound s)) (Nat.mod_lt m (by decide:0<2)) (splitNat (by decide) m).symm
  have q1:n.div2=m := e1.1.symm
  have q2:m.div2=p := e2.1.symm
  exact ⟨(congrArg Nat.div2 q1).trans q2,
    (codeEq _ _).mpr ((codeBodd n).trans e1.2.symm),
    (codeEq _ _).mpr ((codeBodd n.div2).trans ((congrArg (·%2) q1).trans e2.2.symm))⟩

theorem tagChildren (c:Cert) (a b:Nat) (r s:Bool) :
    child1 (tagOffset (Nat.pair a b) r s)=a ∧ child2 (tagOffset (Nat.pair a b) r s)=b := by
  have ep:payload (tagOffset (Nat.pair a b) r s)=Nat.pair a b := (tagParts (Nat.pair a b) r s).1
  have eq : Nat.unpair (Nat.pair a b)=(a,b) := leUnpairPairPA (pairReceipt c) a b
  exact ⟨(congrArg (fun t=>(Nat.unpair t).1) ep).trans (congrArg Prod.fst eq),
    (congrArg (fun t=>(Nat.unpair t).2) ep).trans (congrArg Prod.snd eq)⟩

abbrev Go (c:Cert) (fuel n:Nat) (h:n<fuel) :=
  WellFounded.Nat.fix.go (fun x:Nat=>x) (decodeStepCF c) fuel n h

theorem goInput (c:Cert) {f a b:Nat} (e:a=b) (ha:a<f) (hb:b<f) :
    Go c f a ha=Go c f b hb := by cases e; rfl

theorem goTag (c:Cert) (f n:Nat) (h:n+4<f+1) :
    Go c (f+1) (n+4) h =
      (match cleanBodd n,cleanBodd n.div2 with
      | false,false=>.pair (Go c f (child1 n) (Nat.lt_of_lt_of_le (firstBound c n) (Nat.le_of_lt_succ h)))
          (Go c f (child2 n) (Nat.lt_of_lt_of_le (secondBound c n) (Nat.le_of_lt_succ h)))
      | false,true=>.comp (Go c f (child1 n) (Nat.lt_of_lt_of_le (firstBound c n) (Nat.le_of_lt_succ h)))
          (Go c f (child2 n) (Nat.lt_of_lt_of_le (secondBound c n) (Nat.le_of_lt_succ h)))
      | true,false=>.prec (Go c f (child1 n) (Nat.lt_of_lt_of_le (firstBound c n) (Nat.le_of_lt_succ h)))
          (Go c f (child2 n) (Nat.lt_of_lt_of_le (secondBound c n) (Nat.le_of_lt_succ h)))
      | true,true=>.rfind' (Go c f (payload n) (Nat.lt_of_lt_of_le (payloadBound c n) (Nat.le_of_lt_succ h)))) := rfl

theorem childrenGo (c:Cert) (a b:Nat.Partrec.Code) (r s:Bool) (f:Nat)
    (h:tagOffset (Nat.pair (encodeCode a) (encodeCode b)) r s+4<f+1)
    (ia:∀ f ha,Go c f (encodeCode a) ha=a) (ib:∀ f hb,Go c f (encodeCode b) hb=b) :
    Go c f (child1 (tagOffset (Nat.pair (encodeCode a) (encodeCode b)) r s))
        (Nat.lt_of_lt_of_le (firstBound c _) (Nat.le_of_lt_succ h))=a ∧
    Go c f (child2 (tagOffset (Nat.pair (encodeCode a) (encodeCode b)) r s))
        (Nat.lt_of_lt_of_le (secondBound c _) (Nat.le_of_lt_succ h))=b := by
  let n:=tagOffset (Nat.pair (encodeCode a) (encodeCode b)) r s
  have h1:child1 n<f := Nat.lt_of_lt_of_le (firstBound c n) (Nat.le_of_lt_succ h)
  have h2:child2 n<f := Nat.lt_of_lt_of_le (secondBound c n) (Nat.le_of_lt_succ h)
  have ce:=tagChildren c (encodeCode a) (encodeCode b) r s
  exact ⟨(goInput c ce.1 h1 (ce.1 ▸ h1)).trans (ia _ _),
    (goInput c ce.2 h2 (ce.2 ▸ h2)).trans (ib _ _)⟩

theorem decodeFuelEncode (c:Cert) (a:Nat.Partrec.Code) : ∀ f h,Go c f (encodeCode a) h=a := by
  induction a with
  | zero=>intro f h;cases f with | zero=>exact False.elim (Nat.not_lt_zero _ h) | succ f=>rfl
  | succ=>intro f h;cases f with | zero=>exact False.elim (Nat.not_lt_zero _ h) | succ f=>rfl
  | left=>intro f h;cases f with | zero=>exact False.elim (Nat.not_lt_zero _ h) | succ f=>rfl
  | right=>intro f h;cases f with | zero=>exact False.elim (Nat.not_lt_zero _ h) | succ f=>rfl
  | pair a b ia ib=>
    intro f h
    cases f with
    | zero=>exact False.elim (Nat.not_lt_zero _ h)
    | succ f=>
      let p:=Nat.pair (encodeCode a) (encodeCode b)
      let n:=tagOffset p false false
      change Go c (f+1) (n+4) h=.pair a b
      have bits:=tagParts p false false
      have ec:=childrenGo c a b false false f h ia ib
      rw [goTag c f n h,bits.2.1,bits.2.2]
      exact congrArg₂ Nat.Partrec.Code.pair ec.1 ec.2
  | comp a b ia ib=>
    intro f h
    cases f with
    | zero=>exact False.elim (Nat.not_lt_zero _ h)
    | succ f=>
      let p:=Nat.pair (encodeCode a) (encodeCode b)
      let n:=tagOffset p false true
      change Go c (f+1) (n+4) h=.comp a b
      have bits:=tagParts p false true
      have ec:=childrenGo c a b false true f h ia ib
      rw [goTag c f n h,bits.2.1,bits.2.2]
      exact congrArg₂ Nat.Partrec.Code.comp ec.1 ec.2
  | prec a b ia ib=>
    intro f h
    cases f with
    | zero=>exact False.elim (Nat.not_lt_zero _ h)
    | succ f=>
      let p:=Nat.pair (encodeCode a) (encodeCode b)
      let n:=tagOffset p true false
      change Go c (f+1) (n+4) h=.prec a b
      have bits:=tagParts p true false
      have ec:=childrenGo c a b true false f h ia ib
      rw [goTag c f n h,bits.2.1,bits.2.2]
      exact congrArg₂ Nat.Partrec.Code.prec ec.1 ec.2
  | rfind' a ia=>
    intro f h
    cases f with
    | zero=>exact False.elim (Nat.not_lt_zero _ h)
    | succ f=>
      let p:=encodeCode a
      let n:=tagOffset p true true
      change Go c (f+1) (n+4) h=.rfind' a
      have bits:=tagParts p true true
      have hm:payload n<f:=Nat.lt_of_lt_of_le (payloadBound c n) (Nat.le_of_lt_succ h)
      rw [goTag c f n h,bits.2.1,bits.2.2]
      exact congrArg Nat.Partrec.Code.rfind' ((goInput c bits.1 hm (bits.1 ▸ hm)).trans (ia _ _))

theorem decodeEncodePA (c:Cert) (a:Nat.Partrec.Code) : decodeCF c (encodeCode a)=a :=
  decodeFuelEncode c a _ _

theorem encodeInjPA (c:Cert) : Function.Injective encodeCode :=
  fun a b h=>(decodeEncodePA c a).symm.trans ((congrArg (decodeCF c) h).trans (decodeEncodePA c b))
end Peanlib.PartrecDecode

namespace Peanlib.PartrecEval
open Nat.Partrec.Code
set_option linter.auxLemma false
abbrev P := PSigma (fun _ : Nat => Nat.Partrec.Code)
def pairPS (p:P) : Nat×Nat.Partrec.Code := PSigma.casesOn p fun a b=>(a,b)
abbrev Rel := (invImage pairPS (Prod.instWellFoundedRelation (α:=Nat) (β:=Nat.Partrec.Code))).1
abbrev Rec (p:P) := ∀ q:P,Rel q p→Nat→Option Nat

theorem sizeLeftPair (a b:Nat.Partrec.Code) : sizeOf a<sizeOf (Nat.Partrec.Code.pair a b) := by
  change sizeOf a<1+sizeOf a+sizeOf b
  exact Nat.lt_of_lt_of_le ((Nat.add_comm 1 (sizeOf a)).symm ▸ Nat.lt_succ_self (sizeOf a)) (Nat.le_add_right _ _)
theorem sizeRightPair (a b:Nat.Partrec.Code) : sizeOf b<sizeOf (Nat.Partrec.Code.pair a b) := by
  change sizeOf b<1+sizeOf a+sizeOf b
  calc
    sizeOf b = 0+sizeOf b := (Nat.zero_add _).symm
    _ < (1+sizeOf a)+sizeOf b := Nat.add_lt_add_right (Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_add_right 1 (sizeOf a))) _
theorem sizeLeftComp (a b:Nat.Partrec.Code) : sizeOf a<sizeOf (Nat.Partrec.Code.comp a b) := sizeLeftPair a b
theorem sizeRightComp (a b:Nat.Partrec.Code) : sizeOf b<sizeOf (Nat.Partrec.Code.comp a b) := sizeRightPair a b
theorem sizeLeftPrec (a b:Nat.Partrec.Code) : sizeOf a<sizeOf (Nat.Partrec.Code.prec a b) := sizeLeftPair a b
theorem sizeRightPrec (a b:Nat.Partrec.Code) : sizeOf b<sizeOf (Nat.Partrec.Code.prec a b) := sizeRightPair a b
theorem sizeRfind (a:Nat.Partrec.Code) : sizeOf a<sizeOf (Nat.Partrec.Code.rfind' a) := by
  change sizeOf a<1+sizeOf a
  exact (Nat.add_comm 1 (sizeOf a)).symm ▸ Nat.lt_succ_self (sizeOf a)

theorem pairL (k:Nat) (a b:Nat.Partrec.Code) : Rel ⟨k+1,a⟩ ⟨k+1,.pair a b⟩ := Prod.Lex.right _ (sizeLeftPair a b)
theorem pairR (k:Nat) (a b:Nat.Partrec.Code) : Rel ⟨k+1,b⟩ ⟨k+1,.pair a b⟩ := Prod.Lex.right _ (sizeRightPair a b)
theorem compL (k:Nat) (a b:Nat.Partrec.Code) : Rel ⟨k+1,a⟩ ⟨k+1,.comp a b⟩ := Prod.Lex.right _ (sizeLeftComp a b)
theorem compR (k:Nat) (a b:Nat.Partrec.Code) : Rel ⟨k+1,b⟩ ⟨k+1,.comp a b⟩ := Prod.Lex.right _ (sizeRightComp a b)
theorem precL (k:Nat) (a b:Nat.Partrec.Code) : Rel ⟨k+1,a⟩ ⟨k+1,.prec a b⟩ := Prod.Lex.right _ (sizeLeftPrec a b)
theorem precR (k:Nat) (a b:Nat.Partrec.Code) : Rel ⟨k+1,b⟩ ⟨k+1,.prec a b⟩ := Prod.Lex.right _ (sizeRightPrec a b)
theorem rfindL (k:Nat) (a:Nat.Partrec.Code) : Rel ⟨k+1,a⟩ ⟨k+1,.rfind' a⟩ := Prod.Lex.right _ (sizeRfind a)
theorem prevFuel (k:Nat) (a:Nat.Partrec.Code) : Rel ⟨k,a⟩ ⟨k+1,a⟩ := Prod.Lex.left _ _ (Nat.lt_succ_self k)

def evalStepCF (p:P) (rr:Rec p) : Nat→Option Nat :=
  PSigma.casesOn (motive:=fun p=>Rec p→Nat→Option Nat) p
    (fun k c r=>
      (match (motive:=(k:Nat)→(c:Nat.Partrec.Code)→Rec ⟨k,c⟩→Nat→Option Nat) k,c with
      | 0,_ => fun _ _=>none
      | k+1,.zero=>fun _ n=>do guard (n≤k); pure 0
      | k+1,.succ=>fun _ n=>do guard (n≤k); pure n.succ
      | k+1,.left=>fun _ n=>do guard (n≤k); pure (Nat.unpair n).1
      | k+1,.right=>fun _ n=>do guard (n≤k); pure (Nat.unpair n).2
      | k+1,.pair a b=>fun x n=>do
         guard (n≤k)
         Nat.pair <$> x ⟨k+1,a⟩ (pairL k a b) n <*> x ⟨k+1,b⟩ (pairR k a b) n
      | k+1,.comp a b=>fun x n=>do
         guard (n≤k)
         let y←x ⟨k+1,b⟩ (compR k a b) n
         x ⟨k+1,a⟩ (compL k a b) y
      | k+1,.prec a b=>fun x n=>do
         guard (n≤k)
         Nat.unpaired (fun u m=>Nat.casesOn m (x ⟨k+1,a⟩ (precL k a b) u) (fun y=>do
          let i←x ⟨k,.prec a b⟩ (prevFuel k (.prec a b)) (Nat.pair u y)
          x ⟨k+1,b⟩ (precR k a b) (Nat.pair u (Nat.pair y i)))) n
      | k+1,.rfind' a=>fun x n=>do
         guard (n≤k)
         Nat.unpaired (fun u m=>do
           let y←x ⟨k+1,a⟩ (rfindL k a) (Nat.pair u m)
           if h:y=0 then pure m else x ⟨k,.rfind' a⟩ (prevFuel k (.rfind' a)) (Nat.pair u (m+1))) n) r)
    rr

noncomputable def evalCF (k:Nat) (c:Nat.Partrec.Code) : Nat→Option Nat :=
  Nat.Partrec.Code.evaln._unary._proof_1.fix evalStepCF ⟨k,c⟩

theorem evalStepEq (k:Nat) (c:Nat.Partrec.Code) :
    evalCF k c=evalStepCF ⟨k,c⟩ (fun p _=>evalCF p.1 p.2) := by
  exact WellFounded.fix_eq _ _ _
end Peanlib.PartrecEval

namespace Peanlib.PartrecEval
open Nat.Partrec.Code
abbrev Code := Nat.Partrec.Code
abbrev UnpairPair := ∀ a b:Nat,Nat.unpair (Nat.pair a b)=(a,b)
abbrev PairUnpair := ∀ n:Nat,Nat.pair (Nat.unpair n).1 (Nat.unpair n).2=n

inductive Exec : Nat→Code→Nat→Nat→Prop
  | zero {k n} (h:n≤k) : Exec (k+1) .zero n 0
  | succ {k n} (h:n≤k) : Exec (k+1) .succ n (n+1)
  | left {k n a b} (h:n≤k) (p:Nat.pair a b=n) : Exec (k+1) .left n a
  | right {k n a b} (h:n≤k) (p:Nat.pair a b=n) : Exec (k+1) .right n b
  | pair {k n a b y z} (h:n≤k) (f:Exec (k+1) a n y) (g:Exec (k+1) b n z) :
      Exec (k+1) (.pair a b) n (Nat.pair y z)
  | comp {k n a b y x} (h:n≤k) (g:Exec (k+1) b n y) (f:Exec (k+1) a y x) :
      Exec (k+1) (.comp a b) n x
  | prec0 {k n a b u x} (h:n≤k) (p:Nat.pair u 0=n) (f:Exec (k+1) a u x) :
      Exec (k+1) (.prec a b) n x
  | precS {k n a b u m y x} (h:n≤k) (p:Nat.pair u (m+1)=n)
      (prev:Exec k (.prec a b) (Nat.pair u m) y) (next:Exec (k+1) b (Nat.pair u (Nat.pair m y)) x) :
      Exec (k+1) (.prec a b) n x
  | find0 {k n a u m} (h:n≤k) (p:Nat.pair u m=n) (f:Exec (k+1) a n 0) :
      Exec (k+1) (.rfind' a) n m
  | findS {k n a u m y x} (h:n≤k) (p:Nat.pair u m=n) (f:Exec (k+1) a n y) (hy:y≠0)
      (next:Exec k (.rfind' a) (Nat.pair u (m+1)) x) : Exec (k+1) (.rfind' a) n x

theorem guardEq (p:Prop) [Decidable p] (o:Option Nat) :
    (do guard p; o)=(if p then o else none) := by
  change ((if p then some () else none).bind (fun _=>o))=_
  by_cases hp:p
  · rw [if_pos hp,if_pos hp];rfl
  · rw [if_neg hp,if_neg hp];rfl

theorem guardRead {p:Prop} [Decidable p] {o:Option Nat} {x:Nat} (h:(do guard p; o)=some x) : p ∧ o=some x := by
  rw [guardEq] at h
  by_cases hp:p
  · exact ⟨hp,(if_pos hp : (if p then o else none)=o).symm.trans h⟩
  · rw [if_neg hp] at h
    cases h

theorem guardWrite {p:Prop} [Decidable p] {o:Option Nat} {x:Nat} (hp:p) (h:o=some x) :
    (do guard p; o)=some x := (guardEq p o).trans ((if_pos hp).trans h)

theorem bindRead {o:Option Nat} {f:Nat→Option Nat} {x:Nat} (h:o.bind f=some x) :
    ∃ y,o=some y ∧ f y=some x := by
  cases o with
  | none=>cases h
  | some y=> exact ⟨y,rfl,h⟩

theorem pairRead {a b:Option Nat} {x:Nat} (h:Nat.pair <$> a <*> b=some x) :
    ∃ u v,a=some u ∧ b=some v ∧ Nat.pair u v=x := by
  cases a with
  | none=>cases h
  | some u=>
    cases b with
    | none=>cases h
    | some v=>exact ⟨u,v,rfl,rfl,Option.some.inj h⟩

theorem execSound (pairInv:UnpairPair) (unpairInv:PairUnpair) {k c n x} (h:Exec k c n x) :
    evalCF k c n=some x := by
  induction h with
  | zero hn=>rw [evalStepEq]; exact guardWrite hn rfl
  | succ hn=>rw [evalStepEq]; exact guardWrite hn rfl
  | @left k n a b hn p=>
    rw [evalStepEq]
    apply guardWrite hn
    change some (Nat.unpair n).1=some a
    rw [←p,pairInv]
  | @right k n a b hn p=>
    rw [evalStepEq]
    apply guardWrite hn
    change some (Nat.unpair n).2=some b
    rw [←p,pairInv]
  | @pair k n a b y z hn f g hf hg=>
    rw [evalStepEq]
    apply guardWrite hn
    change Nat.pair <$> evalCF (k+1) a n <*> evalCF (k+1) b n=some (Nat.pair y z)
    rw [hf,hg]
    rfl
  | @comp k n a b y x hn g f hg hf=>
    rw [evalStepEq]
    apply guardWrite hn
    change (evalCF (k+1) b n).bind (fun u=>evalCF (k+1) a u)=some x
    rw [hg]
    exact hf
  | @prec0 k n a b u x hn p f hf=>
    rw [evalStepEq]
    apply guardWrite hn
    unfold Nat.unpaired
    rw [←p,pairInv]
    exact hf
  | @precS k n a b u m y x hn p prev next hp hg=>
    rw [evalStepEq]
    apply guardWrite hn
    unfold Nat.unpaired
    rw [←p,pairInv]
    change (evalCF k (.prec a b) (Nat.pair u m)).bind (fun i=>evalCF (k+1) b (Nat.pair u (Nat.pair m i)))=some x
    rw [hp]
    exact hg
  | @find0 k n a u m hn p f hf=>
    rw [evalStepEq]
    apply guardWrite hn
    unfold Nat.unpaired
    rw [←p,pairInv]
    change (evalCF (k+1) a (Nat.pair u m)).bind (fun y=>if h:y=0 then some m else evalCF k (.rfind' a) (Nat.pair u (m+1)))=some m
    rw [p,hf]
    rfl
  | @findS k n a u m y x hn p f hy g hf hg=>
    rw [evalStepEq]
    apply guardWrite hn
    unfold Nat.unpaired
    rw [←p,pairInv]
    change (evalCF (k+1) a (Nat.pair u m)).bind (fun y=>if h:y=0 then some m else evalCF k (.rfind' a) (Nat.pair u (m+1)))=some x
    rw [p,hf]
    change (if _ : y=0 then some m else evalCF k (.rfind' a) (Nat.pair u (m+1)))=some x
    rw [dif_neg hy]
    exact hg

theorem execComplete (pairInv:UnpairPair) (unpairInv:PairUnpair) :
    ∀ p:P,∀ n x,evalCF p.1 p.2 n=some x→Exec p.1 p.2 n x := by
  intro p
  induction p using Nat.Partrec.Code.evaln._unary._proof_1.induction with
  | h p ih=>
    rcases p with ⟨f,c⟩
    intro n x h
    cases f with
    | zero=>rw [evalStepEq] at h;cases h
    | succ k=>
      rw [evalStepEq] at h
      cases c with
      | zero=>
        let ⟨hn,e⟩:=guardRead h
        cases e
        exact Exec.zero hn
      | succ=>
        let ⟨hn,e⟩:=guardRead h
        cases e
        exact Exec.succ hn
      | left=>
        let ⟨hn,e⟩:=guardRead h
        cases e
        exact Exec.left hn (unpairInv n)
      | right=>
        let ⟨hn,e⟩:=guardRead h
        cases e
        exact Exec.right hn (unpairInv n)
      | pair a b=>
        obtain ⟨hn,e⟩:=guardRead h
        obtain ⟨u,v,eu,ev,ep⟩:=pairRead e
        cases ep
        exact Exec.pair hn (ih ⟨k+1,a⟩ (pairL k a b) n u eu) (ih ⟨k+1,b⟩ (pairR k a b) n v ev)
      | comp a b=>
        obtain ⟨hn,e⟩:=guardRead h
        obtain ⟨u,eu,ev⟩:=bindRead e
        exact Exec.comp hn (ih ⟨k+1,b⟩ (compR k a b) n u eu) (ih ⟨k+1,a⟩ (compL k a b) u x ev)
      | prec a b=>
        obtain ⟨hn,e⟩:=guardRead h
        unfold Nat.unpaired at e
        let u:=(Nat.unpair n).1
        let m:=(Nat.unpair n).2
        have ep:Nat.pair u m=n:=unpairInv n
        change (Nat.casesOn m (evalCF (k+1) a u) (fun y=>do
          let i←evalCF k (.prec a b) (Nat.pair u y)
          evalCF (k+1) b (Nat.pair u (Nat.pair y i))))=some x at e
        cases em:m with
        | zero=>
          rw [em] at ep e
          exact Exec.prec0 hn ep (ih ⟨k+1,a⟩ (precL k a b) u x e)
        | succ m=>
          rw [em] at ep e
          obtain ⟨v,ev,ex⟩:=bindRead e
          exact Exec.precS hn ep (ih ⟨k,.prec a b⟩ (prevFuel k _) (Nat.pair u m) v ev)
            (ih ⟨k+1,b⟩ (precR k a b) (Nat.pair u (Nat.pair m v)) x ex)
      | rfind' a=>
        obtain ⟨hn,e⟩:=guardRead h
        unfold Nat.unpaired at e
        let u:=(Nat.unpair n).1
        let m:=(Nat.unpair n).2
        have ep:Nat.pair u m=n:=unpairInv n
        change ((evalCF (k+1) a (Nat.pair u m)).bind (fun y=>if h:y=0 then some m
          else evalCF k (.rfind' a) (Nat.pair u (m+1))))=some x at e
        rw [ep] at e
        obtain ⟨y,ey,ex⟩:=bindRead e
        by_cases hy:y=0
        · rw [dif_pos hy] at ex
          have ex':m=x:=Option.some.inj ex
          rw [←ex']
          exact Exec.find0 hn ep (ih ⟨k+1,a⟩ (rfindL k a) n 0 (hy ▸ ey))
        · rw [dif_neg hy] at ex
          exact Exec.findS hn ep (ih ⟨k+1,a⟩ (rfindL k a) n y ey) hy
            (ih ⟨k,.rfind' a⟩ (prevFuel k _) (Nat.pair u (m+1)) x ex)
end Peanlib.PartrecEval

namespace Peanlib.PartrecEval
open Nat.Partrec.Code
structure Row where
  spent:Nat
  code:Nat
  input:Nat
  out:Nat

def mkRow (d:Nat) (c:Code) (n x:Nat) : Row := ⟨d,encodeCode c,n,x⟩
abbrev tagA (p:Nat) := 2*(2*p)+4
abbrev tagB (p:Nat) := 2*(2*p+1)+4
abbrev tagC (p:Nat) := 2*(2*p)+1+4
abbrev tagD (p:Nat) := 2*(2*p+1)+1+4

inductive RuleN (Seen:Row→Prop) : Row→Prop
  | zero {d n}: RuleN Seen ⟨d,0,n,0⟩
  | succ {d n}: RuleN Seen ⟨d,1,n,n+1⟩
  | left {d a b}: RuleN Seen ⟨d,2,Nat.pair a b,a⟩
  | right {d a b}: RuleN Seen ⟨d,3,Nat.pair a b,b⟩
  | pair {d a b n y z}: Seen ⟨d,a,n,y⟩→Seen ⟨d,b,n,z⟩→RuleN Seen ⟨d,tagA (Nat.pair a b),n,Nat.pair y z⟩
  | comp {d a b n y x}: Seen ⟨d,b,n,y⟩→Seen ⟨d,a,y,x⟩→RuleN Seen ⟨d,tagB (Nat.pair a b),n,x⟩
  | prec0 {d a b u x}: Seen ⟨d,a,u,x⟩→RuleN Seen ⟨d,tagC (Nat.pair a b),Nat.pair u 0,x⟩
  | precS {d a b u m y x}: Seen ⟨d+1,tagC (Nat.pair a b),Nat.pair u m,y⟩→
      Seen ⟨d,b,Nat.pair u (Nat.pair m y),x⟩→RuleN Seen ⟨d,tagC (Nat.pair a b),Nat.pair u (m+1),x⟩
  | find0 {d a u m}: Seen ⟨d,a,Nat.pair u m,0⟩→RuleN Seen ⟨d,tagD a,Nat.pair u m,m⟩
  | findS {d a u m y x}: Seen ⟨d,a,Nat.pair u m,y⟩→y≠0→Seen ⟨d+1,tagD a,Nat.pair u (m+1),x⟩→
      RuleN Seen ⟨d,tagD a,Nat.pair u m,x⟩

theorem RuleN.mapSeen {P Q:Row→Prop} (map:∀ r,P r→Q r) {r:Row} (h:RuleN P r) : RuleN Q r := by
  cases h with
  | zero=>exact .zero
  | succ=>exact .succ
  | left=>exact .left
  | right=>exact .right
  | pair f g=>exact .pair (map _ f) (map _ g)
  | comp g f=>exact .comp (map _ g) (map _ f)
  | prec0 f=>exact .prec0 (map _ f)
  | precS f g=>exact .precS (map _ f) (map _ g)
  | find0 f=>exact .find0 (map _ f)
  | findS f h g=>exact .findS (map _ f) h (map _ g)

inductive WT (K:Nat) : List Row→Prop
  | nil : WT K []
  | snoc {l:List Row} {r:Row} : WT K l → (r.input+r.spent<K) → RuleN (fun x=>x∈l) r→WT K (l++[r])

theorem appendNil (l:List Row) : l++[]=l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg (List.cons a) ih

theorem appendAssoc (l r t:List Row) : (l++r)++t=l++(r++t) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg (List.cons a) ih

theorem lengthAppend (l r:List Row) : (l++r).length=l.length+r.length := by
  induction l with
  | nil=>exact (Nat.zero_add _).symm
  | cons a l ih=>exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

theorem WT.append {K:Nat} {l r:List Row} (a:WT K l) (b:WT K r) : WT K (l++r) := by
  induction b with
  | nil=>exact (appendNil l).symm ▸ a
  | @snoc t row ht hg rule ih=>
    rw [←appendAssoc]
    exact .snoc ih hg (rule.mapSeen (fun x h=>List.mem_append_right l h))

theorem lastMem (l:List Row) (r:Row) : r∈l++[r] := List.mem_append_right l (List.Mem.head [])
theorem guardFrom {K k n d:Nat} (hn:n≤k) (he:k+1+d=K) : n+d<K :=
  he ▸ Nat.add_lt_add_right (Nat.lt_succ_of_le hn) d
theorem shiftFuel {K k d:Nat} (he:k+1+d=K) : k+(d+1)=K :=
  (Nat.add_succ k d).trans ((Nat.succ_add k d).symm.trans he)

theorem traceFromExec {f:Nat} {c:Code} {n x:Nat} (h:Exec f c n x) :
    ∀ K d:Nat, f+d=K→∃ l:List Row,WT K (l++[mkRow d c n x]) := by
  induction h with
  | @zero k n hn=>
    intro K d he
    exact ⟨[],WT.snoc .nil (guardFrom hn he) .zero⟩
  | @succ k n hn=>
    intro K d he
    exact ⟨[],WT.snoc .nil (guardFrom hn he) .succ⟩
  | @left k n a b hn p=>
    intro K d he
    exact ⟨[],WT.snoc .nil (guardFrom hn he) (p ▸ RuleN.left)⟩
  | @right k n a b hn p=>
    intro K d he
    exact ⟨[],WT.snoc .nil (guardFrom hn he) (p ▸ RuleN.right)⟩
  | @pair k n a b y z hn f g hf hg=>
    intro K d he
    obtain ⟨l,hl⟩:=hf K d he
    obtain ⟨r,hr⟩:=hg K d he
    refine ⟨(l++[mkRow d a n y])++(r++[mkRow d b n z]),WT.snoc (hl.append hr) (guardFrom hn he) ?_⟩
    exact .pair (List.mem_append_left _ (lastMem _ _)) (List.mem_append_right _ (lastMem _ _))
  | @comp k n a b y x hn g f hg hf=>
    intro K d he
    obtain ⟨l,hl⟩:=hg K d he
    obtain ⟨r,hr⟩:=hf K d he
    refine ⟨(l++[mkRow d b n y])++(r++[mkRow d a y x]),WT.snoc (hl.append hr) (guardFrom hn he) ?_⟩
    exact .comp (List.mem_append_left _ (lastMem _ _)) (List.mem_append_right _ (lastMem _ _))
  | @prec0 k n a b u x hn p f hf=>
    intro K d he
    obtain ⟨l,hl⟩:=hf K d he
    refine ⟨l++[mkRow d a u x],WT.snoc hl (guardFrom hn he) ?_⟩
    exact p ▸ RuleN.prec0 (lastMem _ _)
  | @precS k n a b u m y x hn p prev next hp hg=>
    intro K d he
    obtain ⟨l,hl⟩:=hp K (d+1) (shiftFuel he)
    obtain ⟨r,hr⟩:=hg K d he
    refine ⟨(l++[mkRow (d+1) (.prec a b) (Nat.pair u m) y])++(r++[mkRow d b (Nat.pair u (Nat.pair m y)) x]),WT.snoc (hl.append hr) (guardFrom hn he) ?_⟩
    exact p ▸ RuleN.precS (List.mem_append_left _ (lastMem _ _)) (List.mem_append_right _ (lastMem _ _))
  | @find0 k n a u m hn p f hf=>
    intro K d he
    obtain ⟨l,hl⟩:=hf K d he
    refine ⟨l++[mkRow d a n 0],WT.snoc hl (guardFrom hn he) ?_⟩
    have e:mkRow d a n 0=⟨d,encodeCode a,Nat.pair u m,0⟩ := congrArg (fun z=>mkRow d a z 0) p.symm
    have seen:⟨d,encodeCode a,Nat.pair u m,0⟩∈l++[mkRow d a n 0] :=
      Eq.mp (congrArg (fun rr=>rr∈l++[mkRow d a n 0]) e) (lastMem l (mkRow d a n 0))
    exact Eq.mp (congrArg (fun nn=>RuleN (fun rr=>rr∈l++[mkRow d a n 0]) ⟨d,tagD (encodeCode a),nn,m⟩) p) (RuleN.find0 seen)
  | @findS k n a u m y x hn p f hy g hf hg=>
    intro K d he
    obtain ⟨l,hl⟩:=hf K d he
    obtain ⟨r,hr⟩:=hg K (d+1) (shiftFuel he)
    refine ⟨(l++[mkRow d a n y])++(r++[mkRow (d+1) (.rfind' a) (Nat.pair u (m+1)) x]),WT.snoc (hl.append hr) (guardFrom hn he) ?_⟩
    have e:mkRow d a n y=⟨d,encodeCode a,Nat.pair u m,y⟩ := congrArg (fun z=>mkRow d a z y) p.symm
    let rows:=(l++[mkRow d a n y])++(r++[mkRow (d+1) (.rfind' a) (Nat.pair u (m+1)) x])
    have seen:⟨d,encodeCode a,Nat.pair u m,y⟩∈rows :=
      Eq.mp (congrArg (fun rr=>rr∈rows) e) (List.mem_append_left _ (lastMem l (mkRow d a n y)))
    have seen2:mkRow (d+1) (.rfind' a) (Nat.pair u (m+1)) x∈rows := List.mem_append_right _ (lastMem _ _)
    exact Eq.mp (congrArg (fun nn=>RuleN (fun rr=>rr∈rows) ⟨d,tagD (encodeCode a),nn,x⟩) p) (RuleN.findS seen hy seen2)
def Earlier (l:List Row) (i:Nat) (r:Row) : Prop :=
  ∃ j:Nat,j<i ∧ ∃ hj:j<l.length,l[j]'hj=r

theorem indexOfMem {r:Row} {l:List Row} (h:r∈l) : ∃ i:Nat,∃ hi:i<l.length,l[i]'hi=r := by
  induction h with
  | head t=>exact ⟨0,Nat.succ_pos _,rfl⟩
  | tail x h ih=>
    obtain ⟨i,hi,e⟩:=ih
    exact ⟨i+1,Nat.succ_lt_succ hi,e⟩

theorem lenAppendBound (l t:List Row) {i:Nat} (hi:i<l.length) : i<(l++t).length := by
  rw [lengthAppend]
  exact Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)

theorem readAppendLeft (l t:List Row) (i:Nat) (hi:i<l.length) :
    (l++t)[i]'(lenAppendBound l t hi)=l[i]'hi := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>
    cases i with
    | zero=>rfl
    | succ i=>exact ih i (Nat.lt_of_succ_lt_succ hi)

theorem readSnocEnd (l:List Row) (r:Row) (h:l.length<(l++[r]).length) :
    (l++[r])[l.length]'h=r := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    exact ih (Nat.lt_of_succ_lt_succ h)

theorem earlierAppend (l t:List Row) (i:Nat) (r:Row) (h:Earlier l i r) :
    Earlier (l++t) i r := by
  obtain ⟨j,hj,hl,e⟩:=h
  exact ⟨j,hj,lenAppendBound l t hl,(readAppendLeft l t j hl).trans e⟩

theorem WT.info {K:Nat} {l:List Row} (wt:WT K l) (i:Nat) (hi:i<l.length) :
    (l[i]'hi).input + (l[i]'hi).spent<K ∧ RuleN (Earlier l i) (l[i]'hi) := by
  induction wt generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | @snoc l r old bound rule ih=>
    by_cases e:i<l.length
    · have eq:(l++[r])[i]'hi=l[i]'e:=readAppendLeft l [r] i e
      rw [eq]
      have oldInfo:=ih i e
      exact ⟨oldInfo.1,oldInfo.2.mapSeen (earlierAppend l [r] i)⟩
    · have leq:i<l.length+1 := by rw [lengthAppend] at hi; exact hi
      have ie:i=l.length:=Nat.le_antisymm (Nat.le_of_lt_succ leq) (Nat.le_of_not_gt e)
      subst i
      rw [readSnocEnd l r hi]
      refine ⟨bound,rule.mapSeen ?_⟩
      intro row mem
      obtain ⟨j,jl,eq⟩:=indexOfMem mem
      exact ⟨j,jl,lenAppendBound l [r] jl,(readAppendLeft l [r] j jl).trans eq⟩
end Peanlib.PartrecEval

namespace Peanlib.PartrecEval
open Peanlib.ScopeListSum Peanlib.PairView
structure Tables where
  a0:Nat
  b0:Nat
  a1:Nat
  b1:Nat
  a2:Nat
  b2:Nat
  a3:Nat
  b3:Nat
abbrev NodeG (T:Tables) (i:Nat) (r:Row) :=
  NPair (Cell T.a0 T.b0 i r.spent) (NPair (Cell T.a1 T.b1 i r.code)
    (NPair (Cell T.a2 T.b2 i r.input) (Cell T.a3 T.b3 i r.out)))
abbrev ChildG (T:Tables) (i:Nat) (r:Row) := NEx fun j=>NPair (NLt j i) (NodeG T j r)
abbrev OrN (P Q:Prop) := (P→False)→Q

abbrev G0 (T:Tables) (i d c n x:Nat) := NPair (c=0) (x=0)
abbrev G1 (T:Tables) (i d c n x:Nat) := NPair (c=1) (x=n+1)
abbrev G2 (T:Tables) (i d c n x:Nat) := NEx fun a=>NEx fun b=>NPair (c=2) (NPair (PairPA a b n) (x=a))
abbrev G3 (T:Tables) (i d c n x:Nat) := NEx fun a=>NEx fun b=>NPair (c=3) (NPair (PairPA a b n) (x=b))
abbrev G4 (T:Tables) (i d c n x:Nat) := NEx fun a=>NEx fun b=>NEx fun p=>NEx fun y=>NEx fun z=>NPair (PairPA a b p) (NPair (c=tagA p) (NPair (ChildG T i ⟨d,a,n,y⟩) (NPair (ChildG T i ⟨d,b,n,z⟩) (PairPA y z x))))
abbrev G5 (T:Tables) (i d c n x:Nat) := NEx fun a=>NEx fun b=>NEx fun p=>NEx fun y=>NPair (PairPA a b p) (NPair (c=tagB p) (NPair (ChildG T i ⟨d,b,n,y⟩) (ChildG T i ⟨d,a,y,x⟩)))
abbrev G6 (T:Tables) (i d c n x:Nat) := NEx fun a=>NEx fun b=>NEx fun p=>NEx fun u=>NPair (PairPA a b p) (NPair (c=tagC p) (NPair (PairPA u 0 n) (ChildG T i ⟨d,a,u,x⟩)))
abbrev G7 (T:Tables) (i d c n x:Nat) := NEx fun a=>NEx fun b=>NEx fun p=>NEx fun u=>NEx fun m=>NEx fun o=>NEx fun y=>NEx fun t=>NEx fun z=>NPair (PairPA a b p) (NPair (c=tagC p) (NPair (PairPA u (m+1) n) (NPair (PairPA u m o) (NPair (ChildG T i ⟨d+1,c,o,y⟩) (NPair (PairPA m y t) (NPair (PairPA u t z) (ChildG T i ⟨d,b,z,x⟩)))))))
abbrev G8 (T:Tables) (i d c n x:Nat) := NEx fun a=>NEx fun u=>NEx fun m=>NPair (c=tagD a) (NPair (PairPA u m n) (NPair (ChildG T i ⟨d,a,n,0⟩) (x=m)))
abbrev G9 (T:Tables) (i d c n x:Nat) := NEx fun a=>NEx fun u=>NEx fun m=>NEx fun y=>NEx fun o=>NPair (c=tagD a) (NPair (PairPA u m n) (NPair (ChildG T i ⟨d,a,n,y⟩) (NPair (y=0→False) (NPair (PairPA u (m+1) o) (ChildG T i ⟨d+1,c,o,x⟩)))))
abbrev RulesG (T:Tables) (i:Nat) (r:Row) := OrN (G0 T i r.spent r.code r.input r.out) (OrN (G1 T i r.spent r.code r.input r.out) (OrN (G2 T i r.spent r.code r.input r.out) (OrN (G3 T i r.spent r.code r.input r.out) (OrN (G4 T i r.spent r.code r.input r.out) (OrN (G5 T i r.spent r.code r.input r.out) (OrN (G6 T i r.spent r.code r.input r.out) (OrN (G7 T i r.spent r.code r.input r.out) (OrN (G8 T i r.spent r.code r.input r.out) (G9 T i r.spent r.code r.input r.out)))))))))
abbrev LawG (T:Tables) (L K:Nat) := ∀ i d c n x, NLe i L→NodeG T i ⟨d,c,n,x⟩→
  NPair (NLt (n+d) K) (RulesG T i ⟨d,c,n,x⟩)
abbrev TraceG (K c n x:Nat) :=
  NEx fun a0=>NEx fun b0=>NEx fun a1=>NEx fun b1=>NEx fun a2=>NEx fun b2=>NEx fun a3=>NEx fun b3=>NEx fun L=>
    NPair (NodeG ⟨a0,b0,a1,b1,a2,b2,a3,b3⟩ L ⟨0,c,n,x⟩) (LawG ⟨a0,b0,a1,b1,a2,b2,a3,b3⟩ L K)

def np {P Q:Prop} (p:P) (q:Q) : NPair P Q := fun no=>no p q
def ne {P:Nat→Prop} (a:Nat) (p:P a) : NEx P := fun no=> no a p
def ol {P Q:Prop} (p:P) : OrN P Q := fun no=>False.elim (no p)
def orr {P Q:Prop} (q:Q) : OrN P Q := fun _=>q

theorem ruleToGraph {Seen:Row→Prop} (T:Tables) (i:Nat) (map:∀ r,Seen r→ChildG T i r) {r:Row} (h:RuleN Seen r) : RulesG T i r := by
  cases h with
  | @zero d n=>exact ol (np rfl rfl)
  | @succ d n=>exact orr (ol (np rfl rfl))
  | @left d a b=>exact orr (orr (ol (ne a (ne b (np rfl (np (pairGraph a b) rfl))))))
  | @right d a b=>exact orr (orr (orr (ol (ne a (ne b (np rfl (np (pairGraph a b) rfl)))))))
  | @pair d a b n y z f g=>exact orr (orr (orr (orr (ol (ne a (ne b (ne (Nat.pair a b) (ne y (ne z (np (pairGraph a b) (np rfl (np (map _ f) (np (map _ g) (pairGraph y z))))))))))))))
  | @comp d a b n y x g f=>exact orr (orr (orr (orr (orr (ol (ne a (ne b (ne (Nat.pair a b) (ne y (np (pairGraph a b) (np rfl (np (map _ g) (map _ f)))))))))))))
  | @prec0 d a b u x f=>exact orr (orr (orr (orr (orr (orr (ol (ne a (ne b (ne (Nat.pair a b) (ne u (np (pairGraph a b) (np rfl (np (pairGraph u 0) (map _ f))))))))))))))
  | @precS d a b u m y x f g=>exact orr (orr (orr (orr (orr (orr (orr (ol (ne a (ne b (ne (Nat.pair a b) (ne u (ne m (ne (Nat.pair u m) (ne y (ne (Nat.pair m y) (ne (Nat.pair u (Nat.pair m y)) (np (pairGraph a b) (np rfl (np (pairGraph u (m+1)) (np (pairGraph u m) (np (map _ f) (np (pairGraph m y) (np (pairGraph u (Nat.pair m y)) (map _ g))))))))))))))))))))))))
  | @find0 d a u m f=>exact orr (orr (orr (orr (orr (orr (orr (orr (ol (ne a (ne u (ne m (np rfl (np (pairGraph u m) (np (map _ f) rfl))))))))))))))
  | @findS d a u m y x f h g=>exact orr (orr (orr (orr (orr (orr (orr (orr (orr (ne a (ne u (ne m (ne y (ne (Nat.pair u (m+1)) (np rfl (np (pairGraph u m) (np (map _ f) (np h (np (pairGraph u (m+1)) (map _ g)))))))))))))))))))
end Peanlib.PartrecEval

namespace Peanlib.PartrecEval
open Peanlib.ScopeListSum Peanlib.PairView Nat.Partrec.Code

def readField (field:Row→Nat) (l:List Row) (i:Nat) : Nat :=
  if h:i<l.length then field (l[i]'h) else 0

theorem fieldRead (field:Row→Nat) (l:List Row) (i:Nat) (h:i<l.length) :
    readField field l i=field (l[i]'h) := dif_pos h

abbrev RowTables (T:Tables) (l:List Row) :=
    Table T.a0 T.b0 l.length (readField Row.spent l) ∧
    Table T.a1 T.b1 l.length (readField Row.code l) ∧
    Table T.a2 T.b2 l.length (readField Row.input l) ∧
    Table T.a3 T.b3 l.length (readField Row.out l)

theorem nodeAt {T:Tables} {l:List Row} (tb:RowTables T l) (i:Nat) (hi:i<l.length) :
    NodeG T i (l[i]'hi) :=
  np (Eq.mp (congrArg (Cell T.a0 T.b0 i) (fieldRead Row.spent l i hi)) (tb.1 i ((nLtIff _ _).mpr hi)))
    (np (Eq.mp (congrArg (Cell T.a1 T.b1 i) (fieldRead Row.code l i hi)) (tb.2.1 i ((nLtIff _ _).mpr hi)))
      (np (Eq.mp (congrArg (Cell T.a2 T.b2 i) (fieldRead Row.input l i hi)) (tb.2.2.1 i ((nLtIff _ _).mpr hi)))
        (Eq.mp (congrArg (Cell T.a3 T.b3 i) (fieldRead Row.out l i hi)) (tb.2.2.2 i ((nLtIff _ _).mpr hi)))))

theorem rowEq (r s:Row) (e0:r.spent=s.spent) (e1:r.code=s.code) (e2:r.input=s.input) (e3:r.out=s.out) : r=s := by
  cases r
  cases s
  cases e0;cases e1;cases e2;cases e3;rfl

theorem nodeUnique {T:Tables} {i:Nat} {r s:Row} (a:NodeG T i r) (b:NodeG T i s) : r=s := by
  apply rowEq
  · exact Decidable.byContradiction (fun no=>a (fun x _=>b (fun y _=>no (cellUnique x y))))
  · exact Decidable.byContradiction (fun no=>a (fun _ x=>b (fun _ y=>x (fun a _=>y (fun b _=>no (cellUnique a b))))))
  · exact Decidable.byContradiction (fun no=>a (fun _ x=>b (fun _ y=>x (fun _ a=>y (fun _ b=>a (fun a _=>b (fun b _=>no (cellUnique a b))))))))
  · exact Decidable.byContradiction (fun no=>a (fun _ x=>b (fun _ y=>x (fun _ a=>y (fun _ b=>a (fun _ a=>b (fun _ b=>no (cellUnique a b))))))))

theorem earlierGraph {T:Tables} {l:List Row} (tb:RowTables T l) (i:Nat) (r:Row) (h:Earlier l i r) : ChildG T i r := by
  obtain ⟨j,hj,hl,e⟩:=h
  exact ne j (np ((nLtIff _ _).mpr hj) (e ▸ nodeAt tb j hl))

theorem lawOfRows {T:Tables} {K:Nat} {l:List Row} {root:Row}
    (wt:WT K (l++[root])) (tb:RowTables T (l++[root])) : LawG T l.length K := by
  intro i d c n x hi node
  have il:i<(l++[root]).length := by
    rw [lengthAppend]
    exact Nat.lt_succ_of_le ((nLeIff _ _).mp hi)
  let rr:=(l++[root])[i]'il
  have eq: (⟨d,c,n,x⟩:Row)=rr := nodeUnique node (nodeAt tb i il)
  have info:=wt.info i il
  have valid:NPair (NLt (rr.input+rr.spent) K) (RulesG T i rr) :=
    np ((nLtIff _ _).mpr info.1) (ruleToGraph T i (earlierGraph tb i) info.2)
  exact Eq.mpr (congrArg (fun r=>NPair (NLt (r.input+r.spent) K) (RulesG T i r)) eq) valid

theorem traceOfRows (app:AppendLaw) {K c n x:Nat} (l:List Row)
    (wt:WT K (l++[⟨0,c,n,x⟩])) : TraceG K c n x := by
  let root:Row:=⟨0,c,n,x⟩
  let rows:=l++[root]
  intro deny
  apply tableExists app (readField Row.spent rows) rows.length
  intro a0 ha0
  apply ha0
  intro b0 t0
  apply tableExists app (readField Row.code rows) rows.length
  intro a1 ha1
  apply ha1
  intro b1 t1
  apply tableExists app (readField Row.input rows) rows.length
  intro a2 ha2
  apply ha2
  intro b2 t2
  apply tableExists app (readField Row.out rows) rows.length
  intro a3 ha3
  apply ha3
  intro b3 t3
  let T:Tables:=⟨a0,b0,a1,b1,a2,b2,a3,b3⟩
  have tb:RowTables T rows:=⟨t0,t1,t2,t3⟩
  have hi:l.length<rows.length := by
    unfold rows;rw [lengthAppend];exact Nat.lt_succ_self _
  have nr:NodeG T l.length root := (readSnocEnd l root hi) ▸ nodeAt tb l.length hi
  have law:=lawOfRows wt tb
  exact deny a0 (ne b0 (ne a1 (ne b1 (ne a2 (ne b2 (ne a3 (ne b3 (ne l.length (np nr law)))))))))

theorem traceOfExec (app:AppendLaw) {k:Nat} {a:Code} {n x:Nat} (h:Exec k a n x) :
    TraceG k (encodeCode a) n x := by
  obtain ⟨l,h⟩:=traceFromExec h k 0 (Nat.add_zero k)
  exact traceOfRows app l h
end Peanlib.PartrecEval

namespace Peanlib.PartrecEval
open Peanlib.ScopeListSum Peanlib.ListEncodeGraph Nat.Partrec.Code
abbrev BoundLaw := ∀ k c n x,TraceG k c n x→NLt n k
abbrev MonoLaw := ∀ k h c n x,NLe k h→TraceG k c n x→TraceG h c n x
abbrev Combined := NPair Peanlib.PartrecDecode.Cert (NPair AppendLaw (NPair BoundLaw MonoLaw))

theorem decoderCert (c:Combined) : Peanlib.PartrecDecode.Cert := fun no=>c (fun d _=>d no)
theorem appendCert (c:Combined) : AppendLaw := by
  intro a b n y no
  apply c
  intro _ rest
  apply rest
  intro app _
  exact app a b n y no
theorem pairInv (c:Combined) : UnpairPair := leUnpairPairPA (Peanlib.PartrecDecode.pairReceipt (decoderCert c))
theorem unpairInv (c:Combined) : PairUnpair := lePairUnpairPA (Peanlib.PartrecDecode.pairReceipt (decoderCert c))

theorem evalTrace (c:Combined) {k:Nat} {a:Code} {n x:Nat} (h:evalCF k a n=some x) : TraceG k (encodeCode a) n x :=
  traceOfExec (appendCert c) (execComplete (pairInv c) (unpairInv c) ⟨k,a⟩ n x h)

theorem boundPA (c:Combined) {k:Nat} {a:Code} {n x:Nat} (h:evalCF k a n=some x) : n<k := by
  apply Decidable.byContradiction
  intro deny
  apply c
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro law _
  exact deny ((nLtIff _ _).mp (law k (encodeCode a) n x (evalTrace c h)))

theorem traceMono (c:Combined) {k h a n x:Nat} (leq:k≤h) (trace:TraceG k a n x) : TraceG h a n x := by
  intro deny
  apply c
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro _ law
  exact law k h a n x ((nLeIff _ _).mpr leq) trace deny
end Peanlib.PartrecEval

namespace Peanlib.PartrecEval
open Peanlib.ScopeListSum Peanlib.PairView

theorem readPairG {a b p:Nat} (g:PairPA a b p) : p=Nat.pair a b := by
  apply Decidable.byContradiction
  intro deny
  apply g
  intro low high
  by_cases h:a<b
  · exact deny ((low ((nLtIff _ _).mpr h)).trans (show Nat.pair a b=b*b+a from if_pos h).symm)
  · exact deny ((high ((nLeIff _ _).mpr (Nat.le_of_not_gt h))).trans (show Nat.pair a b=a*a+a+b from if_neg h).symm)

theorem rulesElim {Seen:Row→Prop} (T:Tables) (i:Nat) (r:Row)
    (h:RulesG T i r) (map:∀ row,ChildG T i row→Seen row) (deny:RuleN Seen r→False) : False := by
  rcases r with ⟨d,c,n,x⟩
  have no0 : G0 T i d c n x→False := by
    intro h
    apply h
    intro hc hx
    subst c
    subst x
    exact deny RuleN.zero
  have no1 : G1 T i d c n x→False := by
    intro h
    apply h
    intro hc hx
    subst c
    subst x
    exact deny RuleN.succ
  have no2 : G2 T i d c n x→False := by
    intro h
    apply h
    intro a h
    apply h
    intro b h
    apply h
    intro hc h
    apply h
    intro p hx
    subst c
    have en:=readPairG p
    subst n
    subst x
    exact deny RuleN.left
  have no3 : G3 T i d c n x→False := by
    intro h
    apply h
    intro a h
    apply h
    intro b h
    apply h
    intro hc h
    apply h
    intro p hx
    subst c
    have en:=readPairG p
    subst n
    subst x
    exact deny RuleN.right
  have no4 : G4 T i d c n x→False := by
    intro h
    apply h
    intro a h
    apply h
    intro b h
    apply h
    intro p h
    apply h
    intro y h
    apply h
    intro z h
    apply h
    intro hp h
    apply h
    intro hc h
    apply h
    intro f h
    apply h
    intro g hx
    have ep:=readPairG hp
    subst p
    subst c
    have ex:=readPairG hx
    subst x
    exact deny (RuleN.pair (map _ f) (map _ g))
  have no5 : G5 T i d c n x→False := by
    intro h
    apply h
    intro a h
    apply h
    intro b h
    apply h
    intro p h
    apply h
    intro y h
    apply h
    intro hp h
    apply h
    intro hc h
    apply h
    intro g f
    have ep:=readPairG hp
    subst p
    subst c
    exact deny (RuleN.comp (map _ g) (map _ f))
  have no6 : G6 T i d c n x→False := by
    intro h
    apply h
    intro a h
    apply h
    intro b h
    apply h
    intro p h
    apply h
    intro u h
    apply h
    intro hp h
    apply h
    intro hc h
    apply h
    intro hn f
    have ep:=readPairG hp
    subst p
    subst c
    have en:=readPairG hn
    subst n
    exact deny (RuleN.prec0 (map _ f))
  have no7 : G7 T i d c n x→False := by
    intro h
    apply h
    intro a h
    apply h
    intro b h
    apply h
    intro p h
    apply h
    intro u h
    apply h
    intro m h
    apply h
    intro o h
    apply h
    intro y h
    apply h
    intro t h
    apply h
    intro z h
    apply h
    intro hp h
    apply h
    intro hc h
    apply h
    intro hn h
    apply h
    intro ho h
    apply h
    intro f h
    apply h
    intro ht h
    apply h
    intro hz g
    have ep:=readPairG hp
    subst p
    subst c
    have en:=readPairG hn
    subst n
    have eo:=readPairG ho
    subst o
    have et:=readPairG ht
    subst t
    have ez:=readPairG hz
    subst z
    exact deny (RuleN.precS (map _ f) (map _ g))
  have no8 : G8 T i d c n x→False := by
    intro h
    apply h
    intro a h
    apply h
    intro u h
    apply h
    intro m h
    apply h
    intro hc h
    apply h
    intro hn h
    apply h
    intro f hx
    subst c
    have en:=readPairG hn
    subst n
    subst x
    exact deny (RuleN.find0 (map _ f))
  have no9 : G9 T i d c n x→False := by
    intro h
    apply h
    intro a h
    apply h
    intro u h
    apply h
    intro m h
    apply h
    intro y h
    apply h
    intro o h
    apply h
    intro hc h
    apply h
    intro hn h
    apply h
    intro f h
    apply h
    intro hy h
    apply h
    intro ho g
    subst c
    have en:=readPairG hn
    subst n
    have eo:=readPairG ho
    subst o
    exact deny (RuleN.findS (map _ f) hy (map _ g))
  exact no9 (h no0 no1 no2 no3 no4 no5 no6 no7 no8)
end Peanlib.PartrecEval

namespace Peanlib.PartrecEval
open Peanlib.ScopeListSum Peanlib.PartrecDecode Nat.Partrec.Code

theorem decodeZero (d:Peanlib.PartrecDecode.Cert) : decodeCF d 0=.zero := decodeEncodePA d .zero
theorem decodeSucc (d:Peanlib.PartrecDecode.Cert) : decodeCF d 1=.succ := decodeEncodePA d .succ
theorem decodeLeft (d:Peanlib.PartrecDecode.Cert) : decodeCF d 2=.left := decodeEncodePA d .left
theorem decodeRight (d:Peanlib.PartrecDecode.Cert) : decodeCF d 3=.right := decodeEncodePA d .right

theorem decodeA (d:Peanlib.PartrecDecode.Cert) (a b:Nat) :
    decodeCF d (tagA (Nat.pair a b))=.pair (decodeCF d a) (decodeCF d b) := by
  have e:encodeCode (.pair (decodeCF d a) (decodeCF d b))=tagA (Nat.pair a b) := by
    change 2*(2*Nat.pair (encodeCode (decodeCF d a)) (encodeCode (decodeCF d b)))+4=_
    rw [encodeDecodePA,encodeDecodePA]
  exact e ▸ decodeEncodePA d (.pair (decodeCF d a) (decodeCF d b))
theorem decodeB (d:Peanlib.PartrecDecode.Cert) (a b:Nat) :
    decodeCF d (tagB (Nat.pair a b))=.comp (decodeCF d a) (decodeCF d b) := by
  have e:encodeCode (.comp (decodeCF d a) (decodeCF d b))=tagB (Nat.pair a b) := by
    change 2*(2*Nat.pair (encodeCode (decodeCF d a)) (encodeCode (decodeCF d b))+1)+4=_
    rw [encodeDecodePA,encodeDecodePA]
  exact e ▸ decodeEncodePA d (.comp (decodeCF d a) (decodeCF d b))
theorem decodeC (d:Peanlib.PartrecDecode.Cert) (a b:Nat) :
    decodeCF d (tagC (Nat.pair a b))=.prec (decodeCF d a) (decodeCF d b) := by
  have e:encodeCode (.prec (decodeCF d a) (decodeCF d b))=tagC (Nat.pair a b) := by
    change 2*(2*Nat.pair (encodeCode (decodeCF d a)) (encodeCode (decodeCF d b)))+1+4=_
    rw [encodeDecodePA,encodeDecodePA]
  exact e ▸ decodeEncodePA d (.prec (decodeCF d a) (decodeCF d b))
theorem decodeD (d:Peanlib.PartrecDecode.Cert) (a:Nat) :
    decodeCF d (tagD a)=.rfind' (decodeCF d a) := by
  have e:encodeCode (.rfind' (decodeCF d a))=tagD a := by
    change 2*(2*encodeCode (decodeCF d a)+1)+1+4=_
    rw [encodeDecodePA]
  exact e ▸ decodeEncodePA d (.rfind' (decodeCF d a))

theorem fuelSplit {K d n:Nat} (h:n+d<K) : ∃ k, K-d=k+1 ∧ K-(d+1)=k ∧ n≤k := by
  have dl:d≤K:=Nat.le_trans (Nat.le_add_left d n) (Nat.le_of_lt h)
  have eq:d+(K-d)=K:=Peanlib.Compare.addSub dl
  have nlt:n<K-d := Nat.lt_of_not_ge (fun bad=>Nat.not_lt_of_ge (by
    have a:=Nat.add_le_add_left bad d
    rw [eq,Nat.add_comm d n] at a
    exact a) h)
  cases e:K-d with
  | zero=>rw [e] at nlt; exact False.elim (Nat.not_lt_zero _ nlt)
  | succ k=>
    rw [e] at nlt
    have e2:d+(k+1)=K:=e ▸ eq
    have e3:(d+1)+k=K:=(Nat.succ_add d k).trans ((Nat.add_succ d k).symm.trans e2)
    exact ⟨k,rfl,(Peanlib.ScopeListSum.readSub e3).symm,Nat.le_of_lt_succ nlt⟩

abbrev SeenEval (dc:Peanlib.PartrecDecode.Cert) (K:Nat) (r:Row) :=
  evalCF (K-r.spent) (decodeCF dc r.code) r.input=some r.out

theorem execChild (dc:Peanlib.PartrecDecode.Cert) {f n x:Nat} {a:Code} (h:evalCF f a n=some x) : Exec f a n x :=
  execComplete (Peanlib.ListEncodeGraph.leUnpairPairPA (pairReceipt dc))
    (Peanlib.ListEncodeGraph.lePairUnpairPA (pairReceipt dc)) ⟨f,a⟩ n x h

theorem ruleTree (dc:Peanlib.PartrecDecode.Cert) (K:Nat) {r:Row} {k:Nat}
    (h:RuleN (SeenEval dc K) r) (fuel:K-r.spent=k+1) (prev:K-(r.spent+1)=k) (guard:r.input≤k) :
    Exec (k+1) (decodeCF dc r.code) r.input r.out := by
  cases h with
  | zero=>rw [decodeZero];exact Exec.zero guard
  | succ=>rw [decodeSucc];exact Exec.succ guard
  | left=>rw [decodeLeft];exact Exec.left guard rfl
  | right=>rw [decodeRight];exact Exec.right guard rfl
  | @pair d a b n y z f g=>
    rw [decodeA]
    change evalCF (K-d) (decodeCF dc a) n=some y at f
    change evalCF (K-d) (decodeCF dc b) n=some z at g
    change K-d=k+1 at fuel
    rw [fuel] at f g
    exact Exec.pair guard (execChild dc f) (execChild dc g)
  | @comp d a b n y x g f=>
    rw [decodeB]
    change evalCF (K-d) (decodeCF dc b) n=some y at g
    change evalCF (K-d) (decodeCF dc a) y=some x at f
    change K-d=k+1 at fuel
    rw [fuel] at f g
    exact Exec.comp guard (execChild dc g) (execChild dc f)
  | @prec0 d a b u x f=>
    rw [decodeC]
    change evalCF (K-d) (decodeCF dc a) u=some x at f
    change K-d=k+1 at fuel
    rw [fuel] at f
    exact Exec.prec0 guard rfl (execChild dc f)
  | @precS d a b u m y x f g=>
    rw [decodeC]
    change evalCF (K-(d+1)) (decodeCF dc (tagC (Nat.pair a b))) (Nat.pair u m)=some y at f
    change evalCF (K-d) (decodeCF dc b) (Nat.pair u (Nat.pair m y))=some x at g
    change K-d=k+1 at fuel
    change K-(d+1)=k at prev
    rw [prev,decodeC] at f
    rw [fuel] at g
    exact Exec.precS guard rfl (execChild dc f) (execChild dc g)
  | @find0 d a u m f=>
    rw [decodeD]
    change evalCF (K-d) (decodeCF dc a) (Nat.pair u m)=some 0 at f
    change K-d=k+1 at fuel
    rw [fuel] at f
    exact Exec.find0 guard rfl (execChild dc f)
  | @findS d a u m y x f hy g=>
    rw [decodeD]
    change evalCF (K-d) (decodeCF dc a) (Nat.pair u m)=some y at f
    change evalCF (K-(d+1)) (decodeCF dc (tagD a)) (Nat.pair u (m+1))=some x at g
    change K-d=k+1 at fuel
    change K-(d+1)=k at prev
    rw [fuel] at f
    rw [prev,decodeD] at g
    exact Exec.findS guard rfl (execChild dc f) hy (execChild dc g)

theorem ruleEval (dc:Peanlib.PartrecDecode.Cert) (K:Nat) {r:Row}
    (bound:r.input+r.spent<K) (h:RuleN (SeenEval dc K) r) : SeenEval dc K r := by
  obtain ⟨k,fuel,prev,guard⟩:=fuelSplit bound
  unfold SeenEval
  rw [fuel]
  exact execSound (Peanlib.ListEncodeGraph.leUnpairPairPA (pairReceipt dc))
    (Peanlib.ListEncodeGraph.lePairUnpairPA (pairReceipt dc)) (ruleTree dc K h fuel prev guard)
end Peanlib.PartrecEval

namespace Peanlib.PartrecEval
open Peanlib.ScopeListSum Peanlib.PartrecDecode

theorem traceRead (dc:Peanlib.PartrecDecode.Cert) {K c n x:Nat} (h:TraceG K c n x) :
    evalCF K (decodeCF dc c) n=some x := by
  apply Decidable.byContradiction
  intro deny
  apply h
  intro a0 ha0
  apply ha0
  intro b0 hb0
  apply hb0
  intro a1 ha1
  apply ha1
  intro b1 hb1
  apply hb1
  intro a2 ha2
  apply ha2
  intro b2 hb2
  apply hb2
  intro a3 ha3
  apply ha3
  intro b3 hb3
  apply hb3
  intro L hL
  apply hL
  intro root law
  let T:Tables:=⟨a0,b0,a1,b1,a2,b2,a3,b3⟩
  have reach (i:Nat) (hi:i≤L) (row:Row) (node:NodeG T i row) : SeenEval dc K row := by
    induction i using Nat.strongRecOn generalizing row with
    | ind i ih=>
      apply Decidable.byContradiction
      intro bad
      have rowLaw:=law i row.spent row.code row.input row.out ((nLeIff _ _).mpr hi) node
      apply rowLaw
      intro guard rules
      have childRead (r:Row) (ch:ChildG T i r) : SeenEval dc K r := by
        apply Decidable.byContradiction
        intro no
        apply ch
        intro j hj
        apply hj
        intro lt child
        have hjlt := (nLtIff _ _).mp lt
        exact no (ih j hjlt (Nat.le_trans (Nat.le_of_lt hjlt) hi) r child)
      exact rulesElim T i row rules childRead (fun rule=>bad (ruleEval dc K ((nLtIff _ _).mp guard) rule))
  have eq:=reach L (Nat.le_refl _) ⟨0,c,n,x⟩ root
  change evalCF (K-0) (decodeCF dc c) n=some x at eq
  exact deny ((congrArg (fun f=>evalCF f (decodeCF dc c) n) (Nat.sub_zero K)) ▸ eq)
end Peanlib.PartrecEval

namespace Peanlib.PartrecEval
open Peanlib.PartrecDecode Nat.Partrec.Code

theorem traceIff (c:Combined) {k:Nat} {a:Code} {n x:Nat} :
    TraceG k (encodeCode a) n x ↔ evalCF k a n=some x := by
  constructor
  · intro h
    have e:=traceRead (decoderCert c) h
    rw [decodeEncodePA] at e
    exact e
  · exact evalTrace c

theorem monoPA (c:Combined) {k h:Nat} {a:Code} {n x:Nat} (leq:k≤h) (p:evalCF k a n=some x) :
    evalCF h a n=some x :=
  (traceIff c).mp (traceMono c leq ((traceIff c).mpr p))
end Peanlib.PartrecEval

open Peanlib.PartrecEval Nat.Partrec.Code

namespace Peanlib.PartrecEval
open Nat.Partrec.Code
theorem pairNative (a b:Code) (n x:Nat) :
    x∈eval (.pair a b) n ↔ ∃ y,y∈eval a n ∧ ∃ z,z∈eval b n ∧ Nat.pair y z=x := by
  change x∈(Part.map Nat.pair (eval a n)).bind (fun f=>Part.map f (eval b n)) ↔ _
  constructor
  · intro h
    obtain ⟨f,hf,hx⟩:=Part.mem_bind_iff.mp h
    obtain ⟨y,hy,rfl⟩:=Part.mem_map_iff _ |>.mp hf
    obtain ⟨z,hz,rfl⟩:=Part.mem_map_iff _ |>.mp hx
    exact ⟨y,hy,z,hz,rfl⟩
  · rintro ⟨y,hy,z,hz,rfl⟩
    exact Part.mem_bind (Part.mem_map Nat.pair hy) (Part.mem_map (Nat.pair y) hz)

theorem compNative (a b:Code) (n x:Nat) :
    x∈eval (.comp a b) n ↔ ∃ y,y∈eval b n ∧ x∈eval a y := by
  change x∈(eval b n).bind (eval a) ↔ _
  exact Part.mem_bind_iff

theorem findNative (pi:UnpairPair) (a:Code) (u m x:Nat) :
    x∈eval (.rfind' a) (Nat.pair u m) ↔ ∃ j,(0∈eval a (Nat.pair u (j+m)) ∧
      (∀ {i},i<j→∃ z,z∈eval a (Nat.pair u (i+m)) ∧ z≠0)) ∧ j+m=x := by
  rw [eval,Nat.unpaired,pi]
  change x∈Part.map (fun j=>j+m) (Nat.rfind fun i=>Part.map (fun z=>decide (z=0)) (eval a (Nat.pair u (i+m)))) ↔ _
  constructor
  · intro h
    obtain ⟨j,hj,he⟩:=Part.mem_map_iff _ |>.mp h
    obtain ⟨hit,prior⟩:=Nat.mem_rfind.mp hj
    obtain ⟨z,hz,ze⟩:=Part.mem_map_iff _ |>.mp hit
    have z0:z=0:=of_decide_eq_true ze
    subst z
    refine ⟨j,⟨hz,?_⟩,he⟩
    intro i hi
    obtain ⟨w,hw,we⟩:=Part.mem_map_iff _ |>.mp (prior hi)
    exact ⟨w,hw,of_decide_eq_false we⟩
  · rintro ⟨j,⟨hit,prior⟩,rfl⟩
    apply Part.mem_map
    apply Nat.mem_rfind.mpr
    refine ⟨?_,?_⟩
    · exact Part.mem_map (fun z=>decide (z=0)) hit
    · intro i hi
      obtain ⟨z,hz,hz0⟩:=prior hi
      have h:=Part.mem_map (fun z=>decide (z=0)) hz
      rwa [decide_eq_false hz0] at h
end Peanlib.PartrecEval
namespace Peanlib.PartrecEval
open Nat.Partrec.Code
theorem precZeroMembership (pi:UnpairPair) (a b:Code) (u x:Nat) : x∈eval (.prec a b) (Nat.pair u 0) ↔ x∈eval a u := by
  have e:eval (.prec a b) (Nat.pair u 0)=eval a u := by
    rw [eval,Nat.unpaired,pi,Nat.rec_zero]
  exact e ▸ Iff.rfl

theorem precSuccMembership (pi:UnpairPair) (a b:Code) (u m x:Nat) : x∈eval (.prec a b) (Nat.pair u (m+1)) ↔ ∃ y,y∈eval (.prec a b) (Nat.pair u m)∧x∈eval b (Nat.pair u (Nat.pair m y)) := by
  have e:eval (.prec a b) (Nat.pair u (m+1))=(eval (.prec a b) (Nat.pair u m)).bind (fun y=>eval b (Nat.pair u (Nat.pair m y))) := by
    simp only [eval,Nat.unpaired,pi,Part.bind_eq_bind]
  exact e ▸ Part.mem_bind_iff

theorem nativeSoundTree (pi:UnpairPair) {k c n x} (h:Exec k c n x) : x ∈ eval c n := by
  induction h with
  | zero hn=>change 0 ∈ Part.some 0;exact Part.mem_some _
  | succ hn=>simp [eval]
  | left hn p=>rw [←p]; simp [eval,pi]
  | right hn p=>rw [←p]; simp [eval,pi]
  | pair hn f g hf hg=>
      apply (pairNative _ _ _ _).mpr
      exact ⟨_,hf,_,hg,rfl⟩
  | comp hn f g hf hg=>
      exact (compNative _ _ _ _).mpr ⟨_,hf,hg⟩
  | prec0 hn p f hf=>rw [←p];exact (precZeroMembership pi _ _ _ _).mpr hf
  | precS hn p f g hf hg=>rw [←p];exact (precSuccMembership pi _ _ _ _ _).mpr ⟨_,hf,hg⟩
  | @find0 k n a u m hn p f hf=>
    rw [←p] at hf ⊢
    apply (findNative pi _ _ _ _).mpr
    refine ⟨0,⟨?_,?_⟩,by simp⟩
    · simpa using hf
    · intro i hi
      exact (Nat.not_lt_zero _ hi).elim
  | @findS k n a u m y x hn p f hy next hf hg=>
    rw [←p] at hf ⊢
    apply (findNative pi _ _ _ _).mp at hg;apply (findNative pi _ _ _ _).mpr
    obtain ⟨j,⟨hj,hprev⟩,he⟩:=hg
    refine ⟨j+1,⟨?_,?_⟩,by omega⟩
    · simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hj
    · intro i hi
      cases i with
      | zero=>exact ⟨y,by simpa using hf,hy⟩
      | succ i=>obtain ⟨z,hz,hz0⟩:=hprev (Nat.lt_of_succ_lt_succ hi)
                exact ⟨z,by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hz,hz0⟩
end Peanlib.PartrecEval
namespace Peanlib.PartrecEval
open Nat.Partrec.Code
theorem liftExec (cert:Combined) {k h:Nat} {a:Code} {n x:Nat} (leq:k≤h) (t:Exec k a n x) : Exec h a n x :=
  execComplete (pairInv cert) (unpairInv cert) ⟨h,a⟩ n x (monoPA cert leq (execSound (pairInv cert) (unpairInv cert) t))

theorem nativeCompleteTree (cert:Combined) {c:Code} {n x:Nat} (h:x∈eval c n) : ∃ k,Exec k c n x := by
  induction c generalizing n x with
  | zero =>
    have e:x=0:=by simpa [eval,pure,PFun.pure] using h
    subst x
    exact ⟨n+1,Exec.zero (Nat.le_refl _)⟩
  | succ =>
    have e:x=n+1:=by simpa [eval,pure,PFun.pure] using h
    subst x
    exact ⟨n+1,Exec.succ (Nat.le_refl _)⟩
  | left =>
    have e:x=(Nat.unpair n).1:=by simpa [eval,pure,PFun.pure] using h
    subst x
    exact ⟨n+1,Exec.left (Nat.le_refl _) (unpairInv cert n)⟩
  | right =>
    have e:x=(Nat.unpair n).2:=by simpa [eval,pure,PFun.pure] using h
    subst x
    exact ⟨n+1,Exec.right (Nat.le_refl _) (unpairInv cert n)⟩
  | pair a b ia ib =>
    apply (pairNative _ _ _ _).mp at h
    obtain ⟨y,hy,z,hz,rfl⟩:=h
    obtain ⟨k,f⟩:=ia hy
    obtain ⟨l,g⟩:=ib hz
    exact ⟨k+l+n+1,Exec.pair (by omega) (liftExec cert (by omega) f) (liftExec cert (by omega) g)⟩
  | comp a b ia ib =>
    apply (compNative _ _ _ _).mp at h
    obtain ⟨y,hy,hx⟩:=h
    obtain ⟨k,f⟩:=ib hy
    obtain ⟨l,g⟩:=ia hx
    exact ⟨k+l+n+1,Exec.comp (by omega) (liftExec cert (by omega) f) (liftExec cert (by omega) g)⟩
  | prec a b ia ib =>
    have aux (u m x:Nat) (hx:x∈eval (.prec a b) (Nat.pair u m)) : ∃ k,Exec k (.prec a b) (Nat.pair u m) x := by
      induction m generalizing x with
      | zero=>
        have hx:=(precZeroMembership (pairInv cert) a b u x).mp hx
        obtain ⟨k,f⟩:=ia hx
        exact ⟨k+Nat.pair u 0+1,Exec.prec0 (by omega) rfl (liftExec cert (by omega) f)⟩
      | succ m ih=>
        obtain ⟨y,hy,hx⟩:=(precSuccMembership (pairInv cert) a b u m x).mp hx
        obtain ⟨k,f⟩:=ih y hy
        obtain ⟨l,g⟩:=ib hx
        exact ⟨k+l+Nat.pair u (m+1)+1,Exec.precS (by omega) rfl (liftExec cert (by omega) f) (liftExec cert (by omega) g)⟩
    rw [←unpairInv cert n] at h ⊢
    exact aux _ _ _ h
  | rfind' a ia =>
    have aux (u j m:Nat)
      (hit:0∈eval a (Nat.pair u (j+m)))
      (prior:∀ {i},i<j→∃ z,z∈eval a (Nat.pair u (i+m)) ∧ z≠0) :
      ∃ k,Exec k (.rfind' a) (Nat.pair u m) (j+m) := by
      induction j generalizing m with
      | zero=>
        simp only [Nat.zero_add] at hit ⊢
        obtain ⟨k,f⟩:=ia hit
        exact ⟨k+Nat.pair u m+1,Exec.find0 (by omega) rfl (liftExec cert (by omega) f)⟩
      | succ j ih=>
        obtain ⟨z,hz,hz0⟩:=prior (Nat.zero_lt_succ j)
        simp only [Nat.zero_add] at hz
        obtain ⟨k,f⟩:=ia hz
        have shifted : 0∈eval a (Nat.pair u (j+(m+1))) := by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hit
        have before {i:Nat} (hi:i<j) : ∃ z,z∈eval a (Nat.pair u (i+(m+1))) ∧ z≠0 := by
          simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using prior (Nat.succ_lt_succ hi)
        obtain ⟨l,g⟩:=ih (m+1) shifted before
        have e:j+(m+1)=j+1+m:=by omega
        rw [←e]
        exact ⟨k+l+Nat.pair u m+1,Exec.findS (by omega) rfl (liftExec cert (by omega) f) hz0 (liftExec cert (by omega) g)⟩
    rw [←unpairInv cert n] at h ⊢
    apply (findNative (pairInv cert) _ _ _ _).mp at h
    obtain ⟨j,⟨hit,prior⟩,rfl⟩:=h
    have hit' : 0 ∈ eval a (Nat.pair (Nat.unpair n).1 (j+(Nat.unpair n).2)) := by simpa using hit
    have prior' {i:Nat} (hi:i<j) : ∃ z,z∈eval a (Nat.pair (Nat.unpair n).1 (i+(Nat.unpair n).2)) ∧ z≠0 := by simpa using prior hi
    exact aux _ j _ hit' prior'
end Peanlib.PartrecEval

namespace Peanlib.PartrecEval
open Peanlib.ScopeListSum Peanlib.PairView Nat.Partrec.Code
structure DTables where
  a1:Nat
  b1:Nat
  a2:Nat
  b2:Nat
  a3:Nat
  b3:Nat
abbrev DNode (T:DTables) (i:Nat) (r:Row) := NPair (Cell T.a1 T.b1 i r.code) (NPair (Cell T.a2 T.b2 i r.input) (Cell T.a3 T.b3 i r.out))
abbrev DChild (T:DTables) (i:Nat) (r:Row) := NEx fun j=>NPair (NLt j i) (DNode T j r)
abbrev DG0 (T:DTables) (i d c n x:Nat) := NPair (c=0) (x=0)
abbrev DG1 (T:DTables) (i d c n x:Nat) := NPair (c=1) (x=n+1)
abbrev DG2 (T:DTables) (i d c n x:Nat) := NEx fun a=>NEx fun b=>NPair (c=2) (NPair (PairPA a b n) (x=a))
abbrev DG3 (T:DTables) (i d c n x:Nat) := NEx fun a=>NEx fun b=>NPair (c=3) (NPair (PairPA a b n) (x=b))
abbrev DG4 (T:DTables) (i d c n x:Nat) := NEx fun a=>NEx fun b=>NEx fun p=>NEx fun y=>NEx fun z=>NPair (PairPA a b p) (NPair (c=tagA p) (NPair (DChild T i ⟨d,a,n,y⟩) (NPair (DChild T i ⟨d,b,n,z⟩) (PairPA y z x))))
abbrev DG5 (T:DTables) (i d c n x:Nat) := NEx fun a=>NEx fun b=>NEx fun p=>NEx fun y=>NPair (PairPA a b p) (NPair (c=tagB p) (NPair (DChild T i ⟨d,b,n,y⟩) (DChild T i ⟨d,a,y,x⟩)))
abbrev DG6 (T:DTables) (i d c n x:Nat) := NEx fun a=>NEx fun b=>NEx fun p=>NEx fun u=>NPair (PairPA a b p) (NPair (c=tagC p) (NPair (PairPA u 0 n) (DChild T i ⟨d,a,u,x⟩)))
abbrev DG7 (T:DTables) (i d c n x:Nat) := NEx fun a=>NEx fun b=>NEx fun p=>NEx fun u=>NEx fun m=>NEx fun o=>NEx fun y=>NEx fun t=>NEx fun z=>NPair (PairPA a b p) (NPair (c=tagC p) (NPair (PairPA u (m+1) n) (NPair (PairPA u m o) (NPair (DChild T i ⟨d+1,c,o,y⟩) (NPair (PairPA m y t) (NPair (PairPA u t z) (DChild T i ⟨d,b,z,x⟩)))))))
abbrev DG8 (T:DTables) (i d c n x:Nat) := NEx fun a=>NEx fun u=>NEx fun m=>NPair (c=tagD a) (NPair (PairPA u m n) (NPair (DChild T i ⟨d,a,n,0⟩) (x=m)))
abbrev DG9 (T:DTables) (i d c n x:Nat) := NEx fun a=>NEx fun u=>NEx fun m=>NEx fun y=>NEx fun o=>NPair (c=tagD a) (NPair (PairPA u m n) (NPair (DChild T i ⟨d,a,n,y⟩) (NPair (y=0→False) (NPair (PairPA u (m+1) o) (DChild T i ⟨d+1,c,o,x⟩)))))
abbrev DRules (T:DTables) (i:Nat) (r:Row) := OrN (DG0 T i r.spent r.code r.input r.out) (OrN (DG1 T i r.spent r.code r.input r.out) (OrN (DG2 T i r.spent r.code r.input r.out) (OrN (DG3 T i r.spent r.code r.input r.out) (OrN (DG4 T i r.spent r.code r.input r.out) (OrN (DG5 T i r.spent r.code r.input r.out) (OrN (DG6 T i r.spent r.code r.input r.out) (OrN (DG7 T i r.spent r.code r.input r.out) (OrN (DG8 T i r.spent r.code r.input r.out) (DG9 T i r.spent r.code r.input r.out)))))))))

abbrev DLaw (T:DTables) (L:Nat) := ∀ i c n x,NLe i L→ DNode T i ⟨0,c,n,x⟩→ DRules T i ⟨0,c,n,x⟩
abbrev DEval (c n x:Nat) := NEx fun a1=>NEx fun b1=>NEx fun a2=>NEx fun b2=>NEx fun a3=>NEx fun b3=>NEx fun L=>NPair (DNode ⟨a1,b1,a2,b2,a3,b3⟩ L ⟨0,c,n,x⟩) (DLaw ⟨a1,b1,a2,b2,a3,b3⟩ L)
theorem dRuleToGraph {Seen:Row→Prop} (T:DTables) (i:Nat) (map:∀ r,Seen r→DChild T i r) {r:Row} (h:RuleN Seen r) : DRules T i r := by
  cases h with
  | @zero d n=>exact ol (np rfl rfl)
  | @succ d n=>exact orr (ol (np rfl rfl))
  | @left d a b=>exact orr (orr (ol (ne a (ne b (np rfl (np (pairGraph a b) rfl))))))
  | @right d a b=>exact orr (orr (orr (ol (ne a (ne b (np rfl (np (pairGraph a b) rfl)))))))
  | @pair d a b n y z f g=>exact orr (orr (orr (orr (ol (ne a (ne b (ne (Nat.pair a b) (ne y (ne z (np (pairGraph a b) (np rfl (np (map _ f) (np (map _ g) (pairGraph y z))))))))))))))
  | @comp d a b n y x g f=>exact orr (orr (orr (orr (orr (ol (ne a (ne b (ne (Nat.pair a b) (ne y (np (pairGraph a b) (np rfl (np (map _ g) (map _ f)))))))))))))
  | @prec0 d a b u x f=>exact orr (orr (orr (orr (orr (orr (ol (ne a (ne b (ne (Nat.pair a b) (ne u (np (pairGraph a b) (np rfl (np (pairGraph u 0) (map _ f))))))))))))))
  | @precS d a b u m y x f g=>exact orr (orr (orr (orr (orr (orr (orr (ol (ne a (ne b (ne (Nat.pair a b) (ne u (ne m (ne (Nat.pair u m) (ne y (ne (Nat.pair m y) (ne (Nat.pair u (Nat.pair m y)) (np (pairGraph a b) (np rfl (np (pairGraph u (m+1)) (np (pairGraph u m) (np (map _ f) (np (pairGraph m y) (np (pairGraph u (Nat.pair m y)) (map _ g))))))))))))))))))))))))
  | @find0 d a u m f=>exact orr (orr (orr (orr (orr (orr (orr (orr (ol (ne a (ne u (ne m (np rfl (np (pairGraph u m) (np (map _ f) rfl))))))))))))))
  | @findS d a u m y x f h g=>exact orr (orr (orr (orr (orr (orr (orr (orr (orr (ne a (ne u (ne m (ne y (ne (Nat.pair u (m+1)) (np rfl (np (pairGraph u m) (np (map _ f) (np h (np (pairGraph u (m+1)) (map _ g)))))))))))))))))))
theorem dRulesElim {Seen:Row→Prop} (T:DTables) (i:Nat) (r:Row)
    (h:DRules T i r) (map:∀ row,DChild T i row→Seen row) (deny:RuleN Seen r→False) : False := by
  rcases r with ⟨d,c,n,x⟩
  have no0 : DG0 T i d c n x→False := by
    intro h
    apply h
    intro hc hx
    subst c
    subst x
    exact deny RuleN.zero
  have no1 : DG1 T i d c n x→False := by
    intro h
    apply h
    intro hc hx
    subst c
    subst x
    exact deny RuleN.succ
  have no2 : DG2 T i d c n x→False := by
    intro h
    apply h
    intro a h
    apply h
    intro b h
    apply h
    intro hc h
    apply h
    intro p hx
    subst c
    have en:=readPairG p
    subst n
    subst x
    exact deny RuleN.left
  have no3 : DG3 T i d c n x→False := by
    intro h
    apply h
    intro a h
    apply h
    intro b h
    apply h
    intro hc h
    apply h
    intro p hx
    subst c
    have en:=readPairG p
    subst n
    subst x
    exact deny RuleN.right
  have no4 : DG4 T i d c n x→False := by
    intro h
    apply h
    intro a h
    apply h
    intro b h
    apply h
    intro p h
    apply h
    intro y h
    apply h
    intro z h
    apply h
    intro hp h
    apply h
    intro hc h
    apply h
    intro f h
    apply h
    intro g hx
    have ep:=readPairG hp
    subst p
    subst c
    have ex:=readPairG hx
    subst x
    exact deny (RuleN.pair (map _ f) (map _ g))
  have no5 : DG5 T i d c n x→False := by
    intro h
    apply h
    intro a h
    apply h
    intro b h
    apply h
    intro p h
    apply h
    intro y h
    apply h
    intro hp h
    apply h
    intro hc h
    apply h
    intro g f
    have ep:=readPairG hp
    subst p
    subst c
    exact deny (RuleN.comp (map _ g) (map _ f))
  have no6 : DG6 T i d c n x→False := by
    intro h
    apply h
    intro a h
    apply h
    intro b h
    apply h
    intro p h
    apply h
    intro u h
    apply h
    intro hp h
    apply h
    intro hc h
    apply h
    intro hn f
    have ep:=readPairG hp
    subst p
    subst c
    have en:=readPairG hn
    subst n
    exact deny (RuleN.prec0 (map _ f))
  have no7 : DG7 T i d c n x→False := by
    intro h
    apply h
    intro a h
    apply h
    intro b h
    apply h
    intro p h
    apply h
    intro u h
    apply h
    intro m h
    apply h
    intro o h
    apply h
    intro y h
    apply h
    intro t h
    apply h
    intro z h
    apply h
    intro hp h
    apply h
    intro hc h
    apply h
    intro hn h
    apply h
    intro ho h
    apply h
    intro f h
    apply h
    intro ht h
    apply h
    intro hz g
    have ep:=readPairG hp
    subst p
    subst c
    have en:=readPairG hn
    subst n
    have eo:=readPairG ho
    subst o
    have et:=readPairG ht
    subst t
    have ez:=readPairG hz
    subst z
    exact deny (RuleN.precS (map _ f) (map _ g))
  have no8 : DG8 T i d c n x→False := by
    intro h
    apply h
    intro a h
    apply h
    intro u h
    apply h
    intro m h
    apply h
    intro hc h
    apply h
    intro hn h
    apply h
    intro f hx
    subst c
    have en:=readPairG hn
    subst n
    subst x
    exact deny (RuleN.find0 (map _ f))
  have no9 : DG9 T i d c n x→False := by
    intro h
    apply h
    intro a h
    apply h
    intro u h
    apply h
    intro m h
    apply h
    intro y h
    apply h
    intro o h
    apply h
    intro hc h
    apply h
    intro hn h
    apply h
    intro f h
    apply h
    intro hy h
    apply h
    intro ho g
    subst c
    have en:=readPairG hn
    subst n
    have eo:=readPairG ho
    subst o
    exact deny (RuleN.findS (map _ f) hy (map _ g))
  exact no9 (h no0 no1 no2 no3 no4 no5 no6 no7 no8)
end Peanlib.PartrecEval

namespace Peanlib.PartrecEval
open Peanlib.ScopeListSum Peanlib.PartrecDecode Nat.Partrec.Code

abbrev DRowTables (T:DTables) (l:List Row) := Table T.a1 T.b1 l.length (readField Row.code l) ∧ Table T.a2 T.b2 l.length (readField Row.input l) ∧ Table T.a3 T.b3 l.length (readField Row.out l)

theorem dNodeAt {T:DTables} {l:List Row} (tb:DRowTables T l) (i:Nat) (hi:i<l.length) : DNode T i (l[i]'hi) :=
  np (Eq.mp (congrArg (Cell T.a1 T.b1 i) (fieldRead Row.code l i hi)) (tb.1 i ((nLtIff _ _).mpr hi)))
    (np (Eq.mp (congrArg (Cell T.a2 T.b2 i) (fieldRead Row.input l i hi)) (tb.2.1 i ((nLtIff _ _).mpr hi)))
      (Eq.mp (congrArg (Cell T.a3 T.b3 i) (fieldRead Row.out l i hi)) (tb.2.2 i ((nLtIff _ _).mpr hi))))

theorem dNodeFields {T:DTables} {i:Nat} {r q:Row} (a:DNode T i r) (b:DNode T i q) : r.code=q.code ∧ r.input=q.input ∧ r.out=q.out := by
  constructor
  · exact Decidable.byContradiction (fun no=>a (fun x _=>b (fun y _=>no (cellUnique x y))))
  constructor
  · exact Decidable.byContradiction (fun no=>a (fun _ x=>b (fun _ y=>x (fun u _=>y (fun v _=>no (cellUnique u v))))))
  · exact Decidable.byContradiction (fun no=>a (fun _ x=>b (fun _ y=>x (fun _ u=>y (fun _ v=>no (cellUnique u v))))))

theorem dEarlierGraph {T:DTables} {l:List Row} (tb:DRowTables T l) (i:Nat) (r:Row) (h:Earlier l i r) : DChild T i r := by
  obtain ⟨j,hj,hl,e⟩:=h
  exact ne j (np ((nLtIff _ _).mpr hj) (e ▸ dNodeAt tb j hl))

theorem dLawOfRows {T:DTables} {K:Nat} {l:List Row} {root:Row} (wt:WT K (l++[root])) (tb:DRowTables T (l++[root])) : DLaw T l.length := by
  intro i c n x hi node
  have il:i<(l++[root]).length := by rw [lengthAppend]; exact Nat.lt_succ_of_le ((nLeIff _ _).mp hi)
  let rr:=(l++[root])[i]'il
  have fields:=dNodeFields node (dNodeAt tb i il)
  have eq:(⟨rr.spent,c,n,x⟩:Row)=rr:=rowEq _ _ rfl fields.1 fields.2.1 fields.2.2
  have valid:=dRuleToGraph T i (dEarlierGraph tb i) (wt.info i il).2
  change DRules T i ⟨rr.spent,c,n,x⟩
  exact Eq.mpr (congrArg (DRules T i) eq) valid

theorem dTraceOfRows (app:AppendLaw) {K c n x:Nat} (l:List Row) (wt:WT K (l++[⟨0,c,n,x⟩])) : DEval c n x := by
  let root:Row:=⟨0,c,n,x⟩
  let rows:=l++[root]
  intro deny
  apply tableExists app (readField Row.code rows) rows.length
  intro a1 ha1;apply ha1;intro b1 t1
  apply tableExists app (readField Row.input rows) rows.length
  intro a2 ha2;apply ha2;intro b2 t2
  apply tableExists app (readField Row.out rows) rows.length
  intro a3 ha3;apply ha3;intro b3 t3
  let T:DTables:=⟨a1,b1,a2,b2,a3,b3⟩
  have tb:DRowTables T rows:=⟨t1,t2,t3⟩
  have hi:l.length<rows.length:=by unfold rows;rw [lengthAppend];exact Nat.lt_succ_self _
  have nr:DNode T l.length root:=(readSnocEnd l root hi) ▸ dNodeAt tb l.length hi
  exact deny a1 (ne b1 (ne a2 (ne b2 (ne a3 (ne b3 (ne l.length (np nr (dLawOfRows wt tb))))))))

theorem dTraceOfExec (app:AppendLaw) {k:Nat} {a:Code} {n x:Nat} (h:Exec k a n x) : DEval (encodeCode a) n x := by
  obtain ⟨l,h⟩:=traceFromExec h k 0 (Nat.add_zero k)
  exact dTraceOfRows app l h

abbrev SeenPart (dc:Peanlib.PartrecDecode.Cert) (r:Row) := r.out∈eval (decodeCF dc r.code) r.input

theorem partRule (cert:Combined) {r:Row} (h:RuleN (SeenPart (decoderCert cert)) r) : SeenPart (decoderCert cert) r := by
  let dc:=decoderCert cert
  cases h with
  | zero=>simp [SeenPart,decodeZero,eval,pure,PFun.pure]
  | succ=>simp [SeenPart,decodeSucc,eval]
  | left=>simp [SeenPart,decodeLeft,eval,pairInv cert]
  | right=>simp [SeenPart,decodeRight,eval,pairInv cert]
  | @pair d a b n y z f g=>
    change Nat.pair y z∈eval (decodeCF dc (tagA (Nat.pair a b))) n
    rw [decodeA]
    exact (pairNative _ _ _ _).mpr ⟨y,f,z,g,rfl⟩
  | @comp d a b n y x g f=>
    change x∈eval (decodeCF dc (tagB (Nat.pair a b))) n
    rw [decodeB]
    exact (compNative _ _ _ _).mpr ⟨y,g,f⟩
  | @prec0 d a b u x f=>
    change x∈eval (decodeCF dc (tagC (Nat.pair a b))) (Nat.pair u 0)
    rw [decodeC]
    exact (precZeroMembership (pairInv cert) _ _ u x).mpr f
  | @precS d a b u m y x f g=>
    change x∈eval (decodeCF dc (tagC (Nat.pair a b))) (Nat.pair u (m+1))
    rw [decodeC]
    have hf:y∈eval (.prec (decodeCF dc a) (decodeCF dc b)) (Nat.pair u m) := by simpa only [SeenPart,decodeC] using f
    exact (precSuccMembership (pairInv cert) _ _ u m x).mpr ⟨y,hf,g⟩
  | @find0 d a u m f=>
    change m∈eval (decodeCF dc (tagD a)) (Nat.pair u m)
    rw [decodeD]
    apply (findNative (pairInv cert) _ _ _ _).mpr
    refine ⟨0,⟨?_,?_⟩,by simp⟩
    · simpa [SeenPart] using f
    · intro i hi;exact (Nat.not_lt_zero _ hi).elim
  | @findS d a u m y x f hy g=>
    change x∈eval (decodeCF dc (tagD a)) (Nat.pair u m)
    rw [decodeD]
    have hg:x∈eval (.rfind' (decodeCF dc a)) (Nat.pair u (m+1)):=by simpa only [SeenPart,decodeD] using g
    obtain ⟨j,⟨hj,hprev⟩,he⟩:=(findNative (pairInv cert) _ _ _ _).mp hg
    apply (findNative (pairInv cert) _ _ _ _).mpr
    refine ⟨j+1,⟨?_,?_⟩,by omega⟩
    · simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hj
    · intro i hi
      cases i with
      | zero=>exact ⟨y,by simpa [SeenPart] using f,hy⟩
      | succ i=>obtain ⟨z,hz,hz0⟩:=hprev (Nat.lt_of_succ_lt_succ hi);exact ⟨z,by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hz,hz0⟩

theorem dTraceRead (cert:Combined) {c n x:Nat} (h:DEval c n x) : x∈eval (decodeCF (decoderCert cert) c) n := by
  apply Classical.byContradiction;intro deny
  apply h
  intro a1 ha1;apply ha1;intro b1 hb1;apply hb1
  intro a2 ha2;apply ha2;intro b2 hb2;apply hb2
  intro a3 ha3;apply ha3;intro b3 hb3;apply hb3
  intro L hL;apply hL;intro root law
  let T:DTables:=⟨a1,b1,a2,b2,a3,b3⟩
  have reach (i:Nat) (hi:i≤L) (row:Row) (node:DNode T i row) : SeenPart (decoderCert cert) row := by
    induction i using Nat.strongRecOn generalizing row with
    | ind i ih=>
      apply Classical.byContradiction;intro bad
      have rules:=law i row.code row.input row.out ((nLeIff _ _).mpr hi) node
      have childRead (r:Row) (ch:DChild T i r) : SeenPart (decoderCert cert) r := by
        apply Classical.byContradiction;intro no
        apply ch;intro j hj;apply hj;intro lt child
        have hjlt:=(nLtIff _ _).mp lt
        exact no (ih j hjlt (Nat.le_trans (Nat.le_of_lt hjlt) hi) r child)
      exact dRulesElim T i row rules childRead (fun rule=>bad (partRule cert rule))
  exact deny (reach L (Nat.le_refl _) ⟨0,c,n,x⟩ root)

theorem depthlessNative (cert:Combined) {c:Code} {n x:Nat} : DEval (encodeCode c) n x ↔ x∈eval c n := by
  constructor
  · intro h;have e:=dTraceRead cert h;rw [decodeEncodePA (decoderCert cert)] at e;exact e
  · intro h;obtain ⟨k,t⟩:=nativeCompleteTree cert h;exact dTraceOfExec (appendCert cert) t
end Peanlib.PartrecEval

namespace Peanlib.PartrecEval
open Peanlib.ScopeListSum Peanlib.PairView Peanlib.PartrecDecode Nat.Partrec.Code

abbrev RawPrecZero := ∀ cf cg:Code,∀ u:Nat,eval (.prec cf cg) (Nat.pair u 0)=eval cf u
abbrev PrecZeroLaw := ∀ a b p u n x:Nat,PairPA a b p→PairPA u 0 n→(DEval (tagC p) n x↔DEval a u x)

theorem oldCert : Combined := fun deny=>Replay.exportedNegative (fun old _=>old deny)

theorem codedTarget : PrecZeroLaw := by
  intro a b p u n x hp hn
  constructor
  · intro h deny
    apply Replay.exportedNegative
    intro _ rest;apply rest;intro _ law
    exact law a b p u n x hp hn (fun f _=>f h deny)
  · intro h deny
    apply Replay.exportedNegative
    intro _ rest;apply rest;intro _ law
    exact law a b p u n x hp hn (fun _ f=>f h deny)

theorem rawToCoded (raw:RawPrecZero) : PrecZeroLaw := by
  intro a b p u n x hp hn
  let dc:=decoderCert oldCert
  let cf:=decodeCF dc a
  let cg:=decodeCF dc b
  have ep:p=Nat.pair a b:=readPairG hp
  have en:n=Nat.pair u 0:=readPairG hn
  have ec:encodeCode (.prec cf cg)=tagC p:=by
    change tagC (Nat.pair (encodeCode cf) (encodeCode cg))=tagC p
    rw [show encodeCode cf=a from encodeDecodePA dc a,show encodeCode cg=b from encodeDecodePA dc b,←ep]
  have ea:encodeCode cf=a:=encodeDecodePA dc a
  have h1:DEval (tagC p) n x↔x∈eval (.prec cf cg) (Nat.pair u 0) := by
    simpa only [ec,en] using (depthlessNative oldCert (c:=.prec cf cg) (n:=Nat.pair u 0) (x:=x))
  have h2:DEval a u x↔x∈eval cf u:=by simpa only [ea] using (depthlessNative oldCert (c:=cf) (n:=u) (x:=x))
  exact h1.trans ((show x∈eval (.prec cf cg) (Nat.pair u 0)↔x∈eval cf u by rw [raw cf cg u]).trans h2.symm)

theorem codedToRaw (coded:PrecZeroLaw) : RawPrecZero := by
  intro cf cg u
  apply Part.ext
  intro x
  have h1:=depthlessNative oldCert (c:=.prec cf cg) (n:=Nat.pair u 0) (x:=x)
  have h2:=depthlessNative oldCert (c:=cf) (n:=u) (x:=x)
  have hp:PairPA (encodeCode cf) (encodeCode cg) (Nat.pair (encodeCode cf) (encodeCode cg)):=pairGraph _ _
  have hn:PairPA u 0 (Nat.pair u 0):=pairGraph _ _
  exact h1.symm.trans ((coded (encodeCode cf) (encodeCode cg) _ u _ x hp hn).trans h2)

theorem closedSemanticEquivalence : RawPrecZero ↔ PrecZeroLaw := ⟨rawToCoded,codedToRaw⟩
end Peanlib.PartrecEval
#print axioms Peanlib.PartrecEval.codedTarget
#print axioms Peanlib.PartrecEval.closedSemanticEquivalence
