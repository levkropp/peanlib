import Lean.Util.CollectAxioms
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Mathlib.Data.Nat.Size
import Mathlib.Data.Num.Bitwise
import Mathlib.Data.Num.Lemmas
import Mathlib.Data.Num.ZNum
import Replay
set_option linter.unusedVariables false
set_option maxHeartbeats 0
set_option maxRecDepth 4096

/-! Choice-free semantics for binary positive/nonnegative numbers.
    These are interpretation theorems only; no Mathlib exact-port credit
    is awarded merely for reconstructing this host bridge. -/
namespace Peanlib.BinaryNat

def pVal (n : PosNum) : Nat := castPosNum n
def nVal : Num → Nat
  | .zero => 0
  | .pos p => pVal p

theorem pSucc (a : PosNum) : pVal (PosNum.succ a) = pVal a+1 := by
  induction a with
  | one => rfl
  | bit0 a => rfl
  | bit1 a ih =>
    change pVal (PosNum.succ a)+pVal (PosNum.succ a) = (pVal a+pVal a+1)+1
    rw [ih, Nat.add_add_add_comm (pVal a) 1 (pVal a) 1]

private theorem shuffle11 (a b : Nat) :
    (a+b+1)+(a+b+1) = (a+a+1)+(b+b+1) := by
  calc
    _ = ((a+b)+(a+b))+(1+1) := Nat.add_add_add_comm _ _ _ _
    _ = (a+a)+(b+b)+(1+1) :=
      congrArg (fun z => z+(1+1)) (Nat.add_add_add_comm a b a b)
    _ = _ := (Nat.add_add_add_comm (a+a) 1 (b+b) 1).symm

theorem pAdd : ∀ a b : PosNum, pVal (a+b)=pVal a+pVal b
  | .one,b => (pSucc b).trans (Nat.add_comm _ _)
  | .bit0 a,.one => pSucc (.bit0 a)
  | .bit1 a,.one => pSucc (.bit1 a)
  | .bit0 a,.bit0 b => by
    change pVal (a+b)+pVal (a+b) = (pVal a+pVal a)+(pVal b+pVal b)
    rw [pAdd a b,Nat.add_add_add_comm]
  | .bit0 a,.bit1 b => by
    change (pVal (a+b)+pVal (a+b))+1=(pVal a+pVal a)+(pVal b+pVal b+1)
    rw [pAdd a b,Nat.add_add_add_comm]
    exact Nat.add_assoc _ _ _
  | .bit1 a,.bit0 b => by
    change (pVal (a+b)+pVal (a+b))+1=(pVal a+pVal a+1)+(pVal b+pVal b)
    rw [pAdd a b,Nat.add_add_add_comm,Nat.add_right_comm (pVal a+pVal a) (pVal b+pVal b) 1]
  | .bit1 a,.bit1 b => by
    change pVal (PosNum.succ (a+b))+pVal (PosNum.succ (a+b))=
      (pVal a+pVal a+1)+(pVal b+pVal b+1)
    rw [pSucc,pAdd a b]
    exact shuffle11 _ _

theorem pMul (a : PosNum) : ∀ b, pVal (a*b)=pVal a*pVal b
  | .one => (Nat.mul_one _).symm
  | .bit0 b => by
    change pVal (a*b)+pVal (a*b) = pVal a*(pVal b+pVal b)
    rw [pMul a b,Nat.mul_add]
  | .bit1 b => by
    change pVal (PosNum.bit0 (a*b)+a) = pVal a*(pVal b+pVal b+1)
    rw [pAdd]
    change (pVal (a*b)+pVal (a*b))+pVal a = pVal a*(pVal b+pVal b+1)
    rw [pMul a b,Nat.mul_add (pVal a) (pVal b+pVal b) 1,Nat.mul_add,Nat.mul_one]

theorem pPositive : ∀ a : PosNum, 0 < pVal a
  | .one => Nat.zero_lt_one
  | .bit0 a => Nat.add_pos_left (pPositive a) _
  | .bit1 _ => Nat.succ_pos _

/-- Double-injectivity by common predecessor cancellation. -/
theorem doubleInj : ∀ a b : Nat, a+a=b+b → a=b := by
  intro a
  induction a with
  | zero =>
    intro b h
    cases b with
    | zero => rfl
    | succ b =>
      change 0=Nat.succ b+Nat.succ b at h
      rw [Nat.succ_add,Nat.add_succ] at h
      exact False.elim (Nat.noConfusion h)
  | succ a ih =>
    intro b h
    cases b with
    | zero =>
      change Nat.succ a+Nat.succ a=0 at h
      rw [Nat.succ_add,Nat.add_succ] at h
      exact False.elim (Nat.noConfusion h)
    | succ b =>
      rw [Nat.succ_add,Nat.add_succ,Nat.succ_add,Nat.add_succ] at h
      exact congrArg Nat.succ (ih b (Nat.succ.inj (Nat.succ.inj h)))

theorem doubleNotOdd : ∀ a b : Nat, a+a ≠ b+b+1 := by
  intro a
  induction a with
  | zero =>
    intro b h
    change 0=Nat.succ (b+b) at h
    exact Nat.noConfusion h
  | succ a ih =>
    intro b h
    cases b with
    | zero =>
      change Nat.succ a+Nat.succ a=1 at h
      rw [Nat.succ_add,Nat.add_succ] at h
      exact Nat.noConfusion (Nat.succ.inj h)
    | succ b =>
      change Nat.succ a+Nat.succ a=Nat.succ (Nat.succ b+Nat.succ b) at h
      rw [Nat.succ_add,Nat.add_succ,Nat.succ_add,Nat.add_succ] at h
      exact ih b (Nat.succ.inj (Nat.succ.inj h))

theorem pInj : ∀ a b : PosNum, pVal a=pVal b → a=b
  | .one,.one,_ => rfl
  | .one,.bit0 b,h => by
    have H : 2≤pVal b+pVal b := Nat.add_le_add (pPositive b) (pPositive b)
    change 1=pVal b+pVal b at h
    exact False.elim (Nat.not_succ_le_self 1 (Nat.le_trans H (Nat.le_of_eq h.symm)))
  | .one,.bit1 b,h => by
    change 1=Nat.succ (pVal b+pVal b) at h
    have H : 2≤pVal b+pVal b := Nat.add_le_add (pPositive b) (pPositive b)
    exact False.elim (Nat.not_succ_le_self 1 (Nat.le_trans (Nat.le_succ_of_le H) (Nat.le_of_eq h.symm)))
  | .bit0 a,.one,h => by
    have H : 2≤pVal a+pVal a := Nat.add_le_add (pPositive a) (pPositive a)
    change pVal a+pVal a=1 at h
    exact False.elim (Nat.not_succ_le_self 1 (Nat.le_trans H (Nat.le_of_eq h)))
  | .bit1 a,.one,h => by
    change Nat.succ (pVal a+pVal a)=1 at h
    have H : 2≤pVal a+pVal a := Nat.add_le_add (pPositive a) (pPositive a)
    exact False.elim (Nat.not_succ_le_self 1 (Nat.le_trans (Nat.le_succ_of_le H) (Nat.le_of_eq h)))
  | .bit0 a,.bit0 b,h => congrArg PosNum.bit0 (pInj a b (doubleInj _ _ h))
  | .bit1 a,.bit1 b,h => congrArg PosNum.bit1 (pInj a b (doubleInj _ _ (Nat.succ.inj h)))
  | .bit0 a,.bit1 b,h => False.elim (doubleNotOdd (pVal a) (pVal b) h)
  | .bit1 a,.bit0 b,h => False.elim (doubleNotOdd (pVal b) (pVal a) h.symm)

theorem nSucc' (a : Num) : pVal (Num.succ' a)=nVal a+1 := by
  cases a with
  | zero => rfl
  | pos p => exact pSucc p

theorem nSucc (a : Num) : nVal (Num.succ a)=nVal a+1 := nSucc' a

theorem nAdd (a b : Num) : nVal (Num.add a b)=nVal a+nVal b := by
  cases a with
  | zero => exact (Nat.zero_add _).symm
  | pos a =>
    cases b with
    | zero => rfl
    | pos b => exact pAdd a b

theorem nMul (a b : Num) : nVal (Num.mul a b)=nVal a*nVal b := by
  cases a with
  | zero => exact (Nat.zero_mul _).symm
  | pos a =>
    cases b with
    | zero => rfl
    | pos b => exact pMul a b

theorem nInj (a b : Num) (h : nVal a=nVal b) : a=b := by
  cases a with
  | zero =>
    cases b with
    | zero => rfl
    | pos b =>
      have H := pPositive b
      change 0=pVal b at h
      exact False.elim (Nat.not_lt_zero 0 (h.symm ▸ H))
  | pos a =>
    cases b with
    | zero =>
      have H := pPositive a
      change pVal a=0 at h
      exact False.elim (Nat.not_lt_zero 0 (h ▸ H))
    | pos b => exact congrArg Num.pos (pInj a b h)

theorem pBit0 (a : PosNum) : pVal (PosNum.bit0 a)=pVal a+pVal a := rfl
theorem pBit1 (a : PosNum) : pVal (PosNum.bit1 a)=pVal a+pVal a+1 := rfl
theorem nBit0 (a : Num) : nVal (Num.bit0 a)=nVal a+nVal a := by cases a <;> rfl
theorem nBit1 (a : Num) : nVal (Num.bit1 a)=nVal a+nVal a+1 := by cases a <;> rfl

theorem pCastNumVal : ∀ n : PosNum, nVal (@castPosNum Num _ _ n)=pVal n
  | .one => rfl
  | .bit0 p => by
    change nVal (Num.add (@castPosNum Num _ _ p) (@castPosNum Num _ _ p)) = pVal p+pVal p
    rw [nAdd,pCastNumVal p]
  | .bit1 p => by
    change nVal (Num.add (Num.add (@castPosNum Num _ _ p) (@castPosNum Num _ _ p)) 1) = pVal p+pVal p+1
    rw [nAdd,nAdd,pCastNumVal p]
    rfl

theorem nCastCorrect (n : Num) : @castNum Nat Nat.instOne instAddNat ⟨0⟩ n = nVal n := by
  cases n <;> rfl

end Peanlib.BinaryNat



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
  pure ()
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

namespace Peanlib.CheckedBinaryCompare
open Peanlib.ScopeListSum
def cleanHasNotBit (m n:Nat) : Prop := cleanLand 1 (Nat.shiftRight m n) ≠ 1
theorem notBit11 : cleanHasNotBit 1 1 := by intro h; change 0=1 at h; exact Nat.noConfusion h
theorem notBit12 : cleanHasNotBit 1 2 := by intro h; change 0=1 at h; exact Nat.noConfusion h
theorem notBit60 : cleanHasNotBit 6 0 := by intro h; change 0=1 at h; exact Nat.noConfusion h
noncomputable def pSparse {motive : PosNum→Sort u} (x:PosNum) (one:motive .one) :
 ((h:cleanHasNotBit 1 (PosNum.ctorIdx x))→motive x)→motive x :=
 PosNum.rec (motive := fun t=>((h:cleanHasNotBit 1 (PosNum.ctorIdx t))→motive t)→motive t)
   (fun _=>one) (fun a _ e=>e notBit11) (fun a _ e=>e notBit12) x
noncomputable def nSparse {motive:Num→Sort u} (x:Num) (zero:motive .zero) :
 ((h:cleanHasNotBit 1 (Num.ctorIdx x))→motive x)→motive x :=
 Num.rec (motive := fun t=>((h:cleanHasNotBit 1 (Num.ctorIdx t))→motive t)→motive t)
   (fun _=>zero) (fun a e=>e notBit11) x
noncomputable def zSparse {motive:ZNum→Sort u} (x:ZNum) (pos:∀ a,motive (.pos a)) (neg:∀ a,motive (.neg a)) :
 ((h:cleanHasNotBit 6 (ZNum.ctorIdx x))→motive x)→motive x :=
 ZNum.rec (motive := fun t=>((h:cleanHasNotBit 6 (ZNum.ctorIdx t))→motive t)→motive t)
   (fun e=>e notBit60) (fun a _=>pos a) (fun a _=>neg a) x
abbrev PB (x:PosNum) := @PosNum.below.{1} (fun _=>PosNum→Ordering) x
noncomputable def pStep (x:PosNum) (f:PB x) (y:PosNum) : Ordering :=
 (PosNum.casesOn (motive := fun x=>PB x→Ordering) x
   (pSparse (motive:=fun _=>PB .one→Ordering) y (fun _=>Ordering.eq) (fun _ _=>Ordering.lt))
   (fun a=>PosNum.casesOn (motive:=fun _=>PB (.bit1 a)→Ordering) y
     (fun _=>Ordering.gt) (fun b h=>h.1 b) (fun b h=>Ordering.casesOn (h.1 b) .lt .gt .gt))
   (fun a=>PosNum.casesOn (motive:=fun _=>PB (.bit0 a)→Ordering) y
     (fun _=>Ordering.gt) (fun b h=>Ordering.casesOn (h.1 b) .lt .lt .gt) (fun b h=>h.1 b))) f
noncomputable def pCmpClean (x y:PosNum) : Ordering :=
 @PosNum.brecOn.{1} (fun _=>PosNum→Ordering) x pStep y
noncomputable def nCmpClean (x y:Num) : Ordering :=
 Num.casesOn (motive:=fun _=>Ordering) x (nSparse (motive:=fun _=>Ordering) y Ordering.eq (fun _=>Ordering.lt))
   (fun a=>Num.casesOn (motive:=fun _=>Ordering) y Ordering.gt (fun b=>pCmpClean a b))
noncomputable def zCmpClean (x y:ZNum) : Ordering :=
 ZNum.casesOn (motive:=fun _=>Ordering) x (ZNum.casesOn (motive:=fun _=>Ordering) y Ordering.eq (fun _=>Ordering.lt) (fun _=>Ordering.gt))
   (fun a=>zSparse (motive:=fun _=>Ordering) y (fun b=>pCmpClean a b) (fun _=>Ordering.gt) (fun _=>Ordering.gt))
   (fun a=>zSparse (motive:=fun _=>Ordering) y (fun _=>Ordering.lt) (fun b=>pCmpClean b a) (fun _=>Ordering.lt))
abbrev pLt (a b:PosNum) := pCmpClean a b=.lt
abbrev pLe (a b:PosNum) := ¬pLt b a
abbrev nLt (a b:Num) := nCmpClean a b=.lt
abbrev nLe (a b:Num) := ¬nLt b a
abbrev zLt (a b:ZNum) := zCmpClean a b=.lt
abbrev zLe (a b:ZNum) := ¬zLt b a
end Peanlib.CheckedBinaryCompare
open Lean Meta Elab Command
run_cmd liftTermElabM do
 let env ← getEnv
 for (r,c) in [(``PosNum.cmp,``Peanlib.CheckedBinaryCompare.pCmpClean),(``Num.cmp,``Peanlib.CheckedBinaryCompare.nCmpClean), (``ZNum.cmp,``Peanlib.CheckedBinaryCompare.zCmpClean)] do
  let .ok true := Kernel.isDefEq env {} (mkConst r) (mkConst c) | throwError "comparator mismatch {r}"
  pure ()
/- Axiom-free algebra for the difference of two naturals. The endpoint is
   Lean's Int with its usual addition, multiplication, order and natAbs. -/
namespace Peanlib.CheckedQuad.Difference
set_option backward.match.sparseCases false

abbrev value := Int.subNatNat

theorem pos (a : Nat) : value a 0 = Int.ofNat a :=
  Int.subNatNat_of_sub_eq_zero (Nat.zero_sub a)

theorem neg (a : Nat) : value 0 (a+1) = Int.negSucc a :=
  Int.subNatNat_of_sub_eq_succ rfl

theorem negative (a : Nat) : value 0 a = Int.negOfNat a := by
  cases a with
  | zero => rfl
  | succ n => exact neg n

theorem as_sub (a b : Nat) : value a b = (a : Int) - (b : Int) := by
  cases b with
  | zero => exact pos a
  | succ _ => rfl

theorem cancel (a b : Nat) : value (a+1) (b+1) = value a b := by
  unfold value Int.subNatNat
  rw [Nat.succ_sub_succ, Nat.succ_sub_succ]

theorem cancel_right (a b c : Nat) : value (a+c) (b+c) = value a b := by
  induction c with
  | zero => rfl
  | succ c ih => exact (cancel (a+c) (b+c)).trans ih

private theorem balance {P : Nat → Nat → Prop}
    (positive : ∀ a, P a 0) (negative : ∀ b, P 0 (b+1))
    (step : ∀ a b, P a b → P (a+1) (b+1)) : ∀ a b, P a b := by
  intro a
  induction a with
  | zero => intro b; cases b with
    | zero => exact positive 0
    | succ b => exact negative b
  | succ a ih => intro b; cases b with
    | zero => exact positive _
    | succ b => exact step _ _ (ih b)

theorem flip : ∀ a b, value b a = -value a b := by
  refine balance ?_ ?_ ?_
  · intro a
    rw [pos,negative]
    rfl
  · intro b
    rw [pos,neg]
    rfl
  · intro a b h
    rw [cancel,cancel,h]

private theorem addNat (c : Nat) : ∀ a b,
    value (a+c) b = value a b + Int.ofNat c := by
  refine balance ?_ ?_ ?_
  · intro a
    rw [pos,pos]
    rfl
  · intro b
    rw [neg,Nat.zero_add]
    rfl
  · intro a b h
    rw [Nat.succ_add,cancel,cancel,h]

private theorem subSucc (d : Nat) : ∀ a b,
    value a (b+(d+1)) = value a b + Int.negSucc d := by
  refine balance ?_ ?_ ?_
  · intro a
    rw [pos,Nat.zero_add]
    rfl
  · intro b
    rw [neg,Nat.succ_add,neg]
    rfl
  · intro a b h
    rw [Nat.succ_add,cancel,cancel,h]

theorem add (a b : Nat) : ∀ c d,
    value (a+c) (b+d) = value a b + value c d := by
  refine balance ?_ ?_ ?_
  · intro c
    rw [pos]
    exact addNat c a b
  · intro d
    rw [neg]
    exact subSucc d a b
  · intro c d h
    rw [Nat.add_succ,Nat.add_succ,cancel,cancel,h]

theorem scale (k : Nat) : ∀ a b,
    value (a*k) (b*k) = value a b * Int.ofNat k := by
  refine balance ?_ ?_ ?_
  · intro a
    rw [Nat.zero_mul,pos,pos]
    rfl
  · intro b
    rw [Nat.zero_mul,neg,negative]
    rfl
  · intro a b h
    rw [Nat.succ_mul,Nat.succ_mul,cancel_right,cancel,h]

private theorem mulNeg (d : Nat) : ∀ a b,
    value (b*(d+1)) (a*(d+1)) = value a b * Int.negSucc d := by
  refine balance ?_ ?_ ?_
  · intro a
    rw [Nat.zero_mul,pos,negative]
    rfl
  · intro b
    rw [Nat.zero_mul,neg,pos]
    rfl
  · intro a b h
    rw [Nat.succ_mul,Nat.succ_mul,cancel_right,cancel,h]

theorem mul (a b : Nat) : ∀ c d,
    value (a*c + b*d) (b*c + a*d) = value a b * value c d := by
  refine balance ?_ ?_ ?_
  · intro c
    rw [pos,Nat.mul_zero,Nat.mul_zero]
    exact scale c a b
  · intro d
    rw [neg,Nat.mul_zero,Nat.mul_zero,Nat.zero_add,Nat.zero_add]
    exact mulNeg d a b
  · intro c d h
    rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_succ,Nat.mul_succ,
      Nat.add_add_add_comm (a*c) a, Nat.add_add_add_comm (b*c) b,
      Nat.add_comm b a,cancel_right,cancel,h]

theorem nonneg : ∀ a b, (value a b).NonNeg ↔ b ≤ a := by
  refine balance ?_ ?_ ?_
  · intro a
    rw [pos]
    exact ⟨fun _ => Nat.zero_le _,fun _ => Int.NonNeg.mk a⟩
  · intro b
    rw [neg]
    exact ⟨(fun h => nomatch h),fun h => False.elim (Nat.not_succ_le_zero _ h)⟩
  · intro a b h
    rw [cancel]
    exact h.trans Nat.succ_le_succ_iff.symm

theorem le (a b c d : Nat) : value a b ≤ value c d ↔ a+d ≤ b+c := by
  change (value c d + -value a b).NonNeg ↔ _
  rw [← flip,← add,Nat.add_comm d a,Nat.add_comm c b]
  exact nonneg _ _

theorem eq (a b c d : Nat) : value a b = value c d ↔ a+d = b+c := by
  constructor
  · intro h
    have h₀ : value a b ≤ value a b := (le a b a b).mpr (Nat.le_of_eq (Nat.add_comm _ _))
    have hl : value a b ≤ value c d := h ▸ h₀
    have hr : value c d ≤ value a b := h ▸ h₀
    apply Nat.le_antisymm ((le _ _ _ _).mp hl)
    rw [Nat.add_comm b c,Nat.add_comm a d]
    exact (le _ _ _ _).mp hr
  · intro h
    have e := congrArg (fun u => value u (b+d)) h
    change value (a+d) (b+d) = value (b+c) (b+d) at e
    rw [cancel_right, Nat.add_comm b c, Nat.add_comm b d, cancel_right] at e
    exact e

theorem abs_le (r : Nat) : ∀ a b,
    (value a b).natAbs ≤ r ↔ a ≤ b+r ∧ b ≤ a+r := by
  refine balance ?_ ?_ ?_
  · intro a
    rw [pos,Nat.zero_add]
    exact ⟨fun h => ⟨h,Nat.zero_le _⟩,fun h => h.1⟩
  · intro b
    rw [neg,Nat.zero_add]
    exact ⟨fun h => ⟨Nat.zero_le _,h⟩,fun h => h.2⟩
  · intro a b h
    rw [cancel,Nat.succ_add,Nat.succ_add]
    exact h.trans (and_congr Nat.succ_le_succ_iff.symm Nat.succ_le_succ_iff.symm)

theorem abs_scale (x : Int) (t : Nat) : (x * (t : Int)).natAbs = x.natAbs * t := by
  cases x with
  | ofNat a => rfl
  | negSucc a =>
    change (-Int.ofNat ((a+1)*t)).natAbs = (a+1)*t
    exact Int.natAbs_neg _

end Peanlib.CheckedQuad.Difference
namespace Peanlib.CheckedBinaryCompare
open Peanlib.BinaryNat Peanlib.Compare
structure CmpCert : Prop where
 strictBits : ∀ (a b e f:Nat),nle a.succ b→nle e 1→nle f 1→nle (a+a+e).succ (b+b+f)
 equalBits : ∀ (a b e f:Nat),a=b→nle e.succ f→nle (a+a+e).succ (b+b+f)
 positiveBit : ∀ (a e:Nat),nle 1 a→nle 2 (a+a+e)
 noBack : ∀ a b:Nat,nle a.succ b→¬nle b.succ a
 noEq : ∀ a b:Nat,nle a.succ b→a≠b
 leIff : ∀ a b:Nat,nPair (nle a b→¬nle b.succ a) (¬nle b.succ a→nle a b)
theorem bitLt (C:CmpCert) {a b:Nat} (h:a<b) (e f:Nat) (he:e≤1) (hf:f≤1) : a+a+e<b+b+f :=
 (nltIff _ _).mp (C.strictBits a b e f ((nltIff _ _).mpr h) ((nleIff _ _).mpr he) ((nleIff _ _).mpr hf))
theorem bitEqLt (C:CmpCert) {a b:Nat} (h:a=b) : a+a<b+b+1 :=
 (nltIff _ _).mp (C.equalBits a b 0 1 h ((nltIff _ _).mpr (Nat.succ_pos 0)))
theorem bitPos (C:CmpCert) (a:PosNum) (e:Nat) : 1<pVal a+pVal a+e :=
 (nltIff _ _).mp (C.positiveBit (pVal a) e ((nltIff _ _).mpr (pPositive a)))
theorem noBackCF (C:CmpCert) {a b:Nat} (h:a<b) : ¬b<a :=
 fun k=>C.noBack a b ((nltIff _ _).mpr h) ((nltIff _ _).mpr k)
theorem noEqCF (C:CmpCert) {a b:Nat} (h:a<b) : a≠b := C.noEq a b ((nltIff _ _).mpr h)
theorem natLeCF (C:CmpCert) (a b:Nat) : a≤b↔¬b<a := by
 have h: (a≤b→¬b<a) ∧ (¬b<a→a≤b) :=
   (nAndIff (imp_congr (nleIff _ _) (imp_congr (nltIff _ _) Iff.rfl)) (imp_congr (imp_congr (nltIff _ _) Iff.rfl) (nleIff _ _))).mp (C.leIff a b)
 exact ⟨h.1,h.2⟩
abbrev pSound (a b:PosNum) : Prop := Ordering.casesOn (pCmpClean a b) (pVal a<pVal b) (a=b) (pVal b<pVal a)
theorem pCmp (C:CmpCert) : ∀ a b:PosNum,pSound a b
 | .one,.one => rfl
 | .one,.bit0 b => bitPos C b 0
 | .one,.bit1 b => bitPos C b 1
 | .bit0 a,.one => bitPos C a 0
 | .bit1 a,.one => bitPos C a 1
 | .bit0 a,.bit0 b => by
   have h:=pCmp C a b
   unfold pSound at h ⊢
   change Ordering.casesOn (pCmpClean a b) (pVal (.bit0 a)<pVal (.bit0 b)) (PosNum.bit0 a=PosNum.bit0 b) (pVal (.bit0 b)<pVal (.bit0 a))
   cases e:pCmpClean a b with
   | lt => rw [e] at h; exact bitLt C h 0 0 (Nat.zero_le _) (Nat.zero_le _)
   | eq => rw [e] at h; exact congrArg PosNum.bit0 h
   | gt => rw [e] at h; exact bitLt C h 0 0 (Nat.zero_le _) (Nat.zero_le _)
 | .bit0 a,.bit1 b => by
   have h:=pCmp C a b
   unfold pSound at h ⊢
   change Ordering.casesOn (Ordering.casesOn (pCmpClean a b) Ordering.lt Ordering.lt Ordering.gt) (pVal (.bit0 a)<pVal (.bit1 b)) (PosNum.bit0 a=PosNum.bit1 b) (pVal (.bit1 b)<pVal (.bit0 a))
   cases e:pCmpClean a b with
   | lt => rw [e] at h; exact bitLt C h 0 1 (Nat.zero_le _) (Nat.le_refl _)
   | eq => rw [e] at h; exact bitEqLt C (congrArg pVal h)
   | gt => rw [e] at h; exact bitLt C h 1 0 (Nat.le_refl _) (Nat.zero_le _)
 | .bit1 a,.bit0 b => by
   have h:=pCmp C a b
   unfold pSound at h ⊢
   change Ordering.casesOn (Ordering.casesOn (pCmpClean a b) Ordering.lt Ordering.gt Ordering.gt) (pVal (.bit1 a)<pVal (.bit0 b)) (PosNum.bit1 a=PosNum.bit0 b) (pVal (.bit0 b)<pVal (.bit1 a))
   cases e:pCmpClean a b with
   | lt => rw [e] at h; exact bitLt C h 1 0 (Nat.le_refl _) (Nat.zero_le _)
   | eq => rw [e] at h; exact bitEqLt C (congrArg pVal h.symm)
   | gt => rw [e] at h; exact bitLt C h 0 1 (Nat.zero_le _) (Nat.le_refl _)
 | .bit1 a,.bit1 b => by
   have h:=pCmp C a b
   unfold pSound at h ⊢
   change Ordering.casesOn (pCmpClean a b) (pVal (.bit1 a)<pVal (.bit1 b)) (PosNum.bit1 a=PosNum.bit1 b) (pVal (.bit1 b)<pVal (.bit1 a))
   cases e:pCmpClean a b with
   | lt => rw [e] at h; exact bitLt C h 1 1 (Nat.le_refl _) (Nat.le_refl _)
   | eq => rw [e] at h; exact congrArg PosNum.bit1 h
   | gt => rw [e] at h; exact bitLt C h 1 1 (Nat.le_refl _) (Nat.le_refl _)
abbrev nSound (a b:Num) : Prop := Ordering.casesOn (nCmpClean a b) (nVal a<nVal b) (a=b) (nVal b<nVal a)
theorem nCmp (C:CmpCert) (a b:Num) : nSound a b := by
 cases a with
 | zero =>
   cases b with
   | zero => rfl
   | pos b => exact pPositive b
 | pos a =>
   cases b with
   | zero => exact pPositive a
   | pos b =>
     have h:=pCmp C a b
     unfold pSound at h
     change Ordering.casesOn (pCmpClean a b) (pVal a<pVal b) (Num.pos a=Num.pos b) (pVal b<pVal a)
     cases e:pCmpClean a b with
     | lt => rw [e] at h; exact h
     | eq => rw [e] at h; exact congrArg Num.pos h
     | gt => rw [e] at h; exact h
abbrev soundNat (a b:Nat) (o:Ordering) : Prop := Ordering.casesOn o (a<b) (a=b) (b<a)
theorem pCmpNat (C:CmpCert) (a b:PosNum) : soundNat (pVal a) (pVal b) (pCmpClean a b) := by
 have h:=pCmp C a b
 unfold pSound at h
 unfold soundNat
 cases e:pCmpClean a b with
 | lt => rw [e] at h; exact h
 | eq => rw [e] at h; exact congrArg pVal h
 | gt => rw [e] at h; exact h
theorem nCmpNat (C:CmpCert) (a b:Num) : soundNat (nVal a) (nVal b) (nCmpClean a b) := by
 have h:=nCmp C a b
 unfold nSound at h
 unfold soundNat
 cases e:nCmpClean a b with
 | lt => rw [e] at h; exact h
 | eq => rw [e] at h; exact congrArg nVal h
 | gt => rw [e] at h; exact h
theorem ordLt (C:CmpCert) {a b:Nat} (o:Ordering) (h:soundNat a b o) : a<b↔o=.lt := by
 cases o with
 | lt => exact ⟨fun _=>rfl,fun _=>h⟩
 | eq =>
   exact ⟨fun p=>False.elim (noEqCF C p h),fun e=>False.elim (Ordering.noConfusion e)⟩
 | gt =>
   exact ⟨fun p=>False.elim (noBackCF C h p),fun e=>False.elim (Ordering.noConfusion e)⟩
theorem ordEq (C:CmpCert) {a b:Nat} (o:Ordering) (h:soundNat a b o) : o=.eq↔a=b := by
 cases o with
 | lt => exact ⟨fun e=>False.elim (Ordering.noConfusion e),fun e=>False.elim (noEqCF C h e)⟩
 | eq => exact ⟨fun _=>h,fun _=>rfl⟩
 | gt => exact ⟨fun e=>False.elim (Ordering.noConfusion e),fun e=>False.elim (noEqCF C h e.symm)⟩
theorem ordSwap (C:CmpCert) {a b:Nat} (o q:Ordering) (h:soundNat a b o) (k:soundNat b a q) : o.swap=q := by
 cases o with
 | lt =>
   cases q with
   | lt => exact False.elim (noBackCF C h k)
   | eq => exact False.elim (noEqCF C h k.symm)
   | gt => rfl
 | eq =>
   cases q with
   | lt => exact False.elim (noEqCF C k h.symm)
   | eq => rfl
   | gt => exact False.elim (noEqCF C k h)
 | gt =>
   cases q with
   | lt => rfl
   | eq => exact False.elim (noEqCF C h k)
   | gt => exact False.elim (noBackCF C k h)
theorem pLtCF (C:CmpCert) (a b:PosNum) : pVal a<pVal b↔pLt a b :=
 ordLt C (pCmpClean a b) (pCmpNat C a b)
theorem pLeCF (C:CmpCert) (a b:PosNum) : pVal a≤pVal b↔pLe a b := by
 refine (natLeCF C _ _).trans ?_
 exact ⟨fun h k=>h ((pLtCF C b a).mpr k),fun h k=>h ((pLtCF C b a).mp k)⟩
theorem pEqCF (C:CmpCert) (a b:PosNum) : pCmpClean a b=.eq↔a=b :=
 (ordEq C (pCmpClean a b) (pCmpNat C a b)).trans ⟨pInj a b,congrArg pVal⟩
theorem pSwapCF (C:CmpCert) (a b:PosNum) : (pCmpClean a b).swap=pCmpClean b a :=
 ordSwap C _ _ (pCmpNat C a b) (pCmpNat C b a)
theorem nLtCF (C:CmpCert) (a b:Num) : nVal a<nVal b↔nLt a b :=
 ordLt C (nCmpClean a b) (nCmpNat C a b)
theorem nLeCF (C:CmpCert) (a b:Num) : nVal a≤nVal b↔nLe a b := by
 refine (natLeCF C _ _).trans ?_
 exact ⟨fun h k=>h ((nLtCF C b a).mpr k),fun h k=>h ((nLtCF C b a).mp k)⟩
theorem nEqCF (C:CmpCert) (a b:Num) : nCmpClean a b=.eq↔a=b :=
 (ordEq C (nCmpClean a b) (nCmpNat C a b)).trans ⟨nInj a b,congrArg nVal⟩
theorem nSwapCF (C:CmpCert) (a b:Num) : (nCmpClean a b).swap=nCmpClean b a :=
 ordSwap C _ _ (nCmpNat C a b) (nCmpNat C b a)
theorem swapNotLt (o:Ordering) : o.swap≠.lt↔o≠.gt := by
 cases o with
 | lt => exact ⟨fun _ h=>Ordering.noConfusion h,fun _ h=>Ordering.noConfusion h⟩
 | eq => exact ⟨fun _ h=>Ordering.noConfusion h,fun _ h=>Ordering.noConfusion h⟩
 | gt => exact ⟨fun h _=>h rfl,fun h _=>h rfl⟩
theorem pLeCmpCF (C:CmpCert) (a b:PosNum) : pLe a b↔pCmpClean a b≠.gt := by
 change (pCmpClean b a≠.lt)↔_
 rw [← pSwapCF C a b]
 exact swapNotLt _
theorem nLeCmpCF (C:CmpCert) (a b:Num) : nLe a b↔nCmpClean a b≠.gt := by
 change (nCmpClean b a≠.lt)↔_
 rw [← nSwapCF C a b]
 exact swapNotLt _

def pInt (p:PosNum) : Int := @castPosNum Int ⟨Int.ofNat 1⟩ ⟨Int.add⟩ p
def zInt (z:ZNum) : Int := @castZNum Int ⟨Int.ofNat 0⟩ ⟨Int.ofNat 1⟩ ⟨Int.add⟩ ⟨Int.neg⟩ z
def zP : ZNum→Nat
 | .zero => 0
 | .pos p => pVal p
 | .neg _ => 0
def zN : ZNum→Nat
 | .zero => 0
 | .pos _ => 0
 | .neg p => pVal p
theorem pIntVal : ∀ a:PosNum,pInt a=Int.ofNat (pVal a)
 | .one => rfl
 | .bit0 a => by
   change pInt a+pInt a=Int.ofNat (pVal a+pVal a)
   rw [pIntVal a]; rfl
 | .bit1 a => by
   change pInt a+pInt a+1=Int.ofNat (pVal a+pVal a+1)
   rw [pIntVal a]; rfl
open Peanlib.CheckedQuad.Difference
theorem zIntVal (z:ZNum) : zInt z=value (zP z) (zN z) := by
 cases z with
 | zero => rfl
 | pos p =>
   change pInt p=value (pVal p) 0
   exact (pIntVal p).trans (pos _).symm
 | neg p =>
   change -pInt p=value 0 (pVal p)
   rw [pIntVal]
   exact (negative _).symm
theorem zIntLe (x y:ZNum) : zInt x≤zInt y↔zP x+zN y≤zN x+zP y := by
 rw [zIntVal,zIntVal]
 exact Peanlib.CheckedQuad.Difference.le _ _ _ _
theorem zIntLt (x y:ZNum) : zInt x<zInt y↔zP x+zN y<zN x+zP y := by
 rw [zIntVal,zIntVal]
 change value (zP x) (zN x)+1≤value (zP y) (zN y) ↔ _
 change value (zP x) (zN x)+Int.ofNat 1≤value (zP y) (zN y) ↔ _
 rw [← pos 1,← Peanlib.CheckedQuad.Difference.add]
 have h:=Peanlib.CheckedQuad.Difference.le (zP x+1) (zN x+0) (zP y) (zN y)
 rw [Nat.add_zero,Nat.add_right_comm (zP x) 1 (zN y)] at h
 exact h
abbrev zSound (a b:ZNum) : Prop := Ordering.casesOn (zCmpClean a b) (zInt a<zInt b) (a=b) (zInt b<zInt a)
theorem zCmp (C:CmpCert) (a b:ZNum) : zSound a b := by
 cases a with
 | zero =>
   cases b with
   | zero => rfl
   | pos b =>
     change zInt .zero<zInt (.pos b)
     apply (zIntLt _ _).mpr
     change 0<0+pVal b
     rw [Nat.zero_add]; exact pPositive b
   | neg b =>
     change zInt (.neg b)<zInt .zero
     apply (zIntLt _ _).mpr
     change 0<pVal b
     exact pPositive b
 | pos a =>
   cases b with
   | zero =>
     change zInt .zero<zInt (.pos a)
     apply (zIntLt _ _).mpr
     change 0<0+pVal a
     rw [Nat.zero_add]; exact pPositive a
   | pos b =>
     have h:=pCmp C a b
     unfold pSound at h
     change Ordering.casesOn (pCmpClean a b) (zInt (.pos a)<zInt (.pos b)) (ZNum.pos a=ZNum.pos b) (zInt (.pos b)<zInt (.pos a))
     cases e:pCmpClean a b with
     | lt =>
       rw [e] at h
       apply (zIntLt _ _).mpr
       change pVal a<0+pVal b
       rw [Nat.zero_add]; exact h
     | eq => rw [e] at h; exact congrArg ZNum.pos h
     | gt =>
       rw [e] at h
       apply (zIntLt _ _).mpr
       change pVal b<0+pVal a
       rw [Nat.zero_add]; exact h
   | neg b =>
     change zInt (.neg b)<zInt (.pos a)
     apply (zIntLt _ _).mpr
     change 0<pVal b+pVal a
     exact Nat.lt_of_lt_of_le (pPositive b) (Nat.le_add_right _ _)
 | neg a =>
   cases b with
   | zero =>
     change zInt (.neg a)<zInt .zero
     apply (zIntLt _ _).mpr
     change 0<pVal a
     exact pPositive a
   | pos b =>
     change zInt (.neg a)<zInt (.pos b)
     apply (zIntLt _ _).mpr
     change 0<pVal a+pVal b
     exact Nat.lt_of_lt_of_le (pPositive a) (Nat.le_add_right _ _)
   | neg b =>
     have h:=pCmp C b a
     unfold pSound at h
     change Ordering.casesOn (pCmpClean b a) (zInt (.neg a)<zInt (.neg b)) (ZNum.neg a=ZNum.neg b) (zInt (.neg b)<zInt (.neg a))
     cases e:pCmpClean b a with
     | lt =>
       rw [e] at h
       apply (zIntLt _ _).mpr
       change 0+pVal b<pVal a
       rw [Nat.zero_add]; exact h
     | eq => rw [e] at h; exact congrArg ZNum.neg h.symm
     | gt =>
       rw [e] at h
       apply (zIntLt _ _).mpr
       change 0+pVal a<pVal b
       rw [Nat.zero_add]; exact h
theorem zCmpNat (C:CmpCert) (a b:ZNum) : soundNat (zP a+zN b) (zN a+zP b) (zCmpClean a b) := by
 have h:=zCmp C a b
 unfold zSound at h
 unfold soundNat
 cases e:zCmpClean a b with
 | lt => rw [e] at h; exact (zIntLt _ _).mp h
 | eq =>
   rw [e] at h
   rw [h]
   exact Nat.add_comm _ _
 | gt =>
   rw [e] at h
   have q: zP b+zN a<zN b+zP a := (zIntLt _ _).mp h
   change zN a+zP b<zP a+zN b
   rw [Nat.add_comm (zN a),Nat.add_comm (zP a)]
   exact q
theorem zLtCF (C:CmpCert) (a b:ZNum) : zInt a<zInt b↔zLt a b :=
 (zIntLt a b).trans (ordLt C _ (zCmpNat C a b))
theorem zLeCF (C:CmpCert) (a b:ZNum) : zInt a≤zInt b↔zLe a b := by
 refine (zIntLe a b).trans ((natLeCF C _ _).trans ?_)
 constructor
 · intro h k
   have q:= (zIntLt b a).mp ((zLtCF C b a).mpr k)
   exact h (by rw [Nat.add_comm (zN a),Nat.add_comm (zP a)]; exact q)
 · intro h q
   apply h
   apply (zLtCF C b a).mp
   apply (zIntLt b a).mpr
   rw [Nat.add_comm (zP b),Nat.add_comm (zN b)]
   exact q
end Peanlib.CheckedBinaryCompare

namespace Peanlib.CheckedBinaryDiv
open Peanlib.BinaryNat Peanlib.Compare
abbrev nSub (a b c:Nat) := nPair (nle b a→b+c=a) (nle a b→c=0)
abbrev nDiv (a d q r:Nat) := nPair (nle r.succ d) (d*q+r=a)
abbrev nEx (P:Nat→Prop) := (∀ x,P x→False)→False
abbrev nMod (m a b:Nat) := nEx fun u=>nEx fun v=>a+m*u=b+m*v
structure BinaryCert : Prop where
 shift : ∀ (a b p n e f P N:Nat),a+n=b+p→(p+p+e)+N=(n+n+f)+P→(a+a+e)+N=(b+b+f)+P
 subPositive : ∀ (a b p:Nat),b+p=a→nSub a b p
 subNegative : ∀ (a b n:Nat),a+n=b→nSub a b 0
 auxSmall : ∀ (a d q r:Nat),r+d*(q+q)=a→nle r.succ d→nDiv a d (q+q) r
 auxLarge : ∀ (a d q r t:Nat),r+d*(q+q)=a→nle r.succ (2*d)→d+t=r→nDiv a d (q+q).succ t
 append : ∀ (a d q r e:Nat),nle r.succ d→d*q+r=a→nle e 1→nPair (a+a+e=(r+r+e)+d*(q+q)) (nle (r+r+e).succ (2*d))
 total : ∀ (a d:Nat),nle 1 d→nEx fun q=>nEx fun r=>nDiv a d q r
 unique : ∀ (a d q r p z:Nat),nDiv a d q r→nDiv a d p z→nPair (q=p) (r=z)
 predCancel : ∀ (a b:Nat),a+1=b+1→a=b
 dvdMod : ∀ (d a:Nat),nPair (nMod d a 0→nDvd d a) (nDvd d a→nMod d a 0)
 quotZero : ∀ a:Nat,nQuot a 0 0
 remZero : ∀ a:Nat,nRem a 0 a
 predInverse : ∀ a p:Nat,nSub a 1 p→nle 1 a→p+1=a
def zP : ZNum→Nat
 | .zero => 0
 | .pos p => pVal p
 | .neg _ => 0
def zN : ZNum→Nat
 | .zero => 0
 | .pos _ => 0
 | .neg p => pVal p
theorem pPred : ∀ a : PosNum, nVal (PosNum.pred' a)+1=pVal a
  | .one => rfl
  | .bit0 a => by
    have h := pPred a
    unfold PosNum.pred'
    cases he : PosNum.pred' a with
    | zero =>
      rw [he] at h
      change 1=pVal a at h
      change pVal PosNum.one+1=pVal a+pVal a
      rw [←h]
      rfl
    | pos b =>
      rw [he] at h
      change pVal b+1=pVal a at h
      change (pVal b+pVal b+1)+1=pVal a+pVal a
      rw [←h]
      exact Nat.add_add_add_comm (pVal b) (pVal b) 1 1
  | .bit1 a => rfl
theorem toZP (a:Num) : zP a.toZNum=nVal a := by cases a <;> rfl
theorem toZN (a:Num) : zN a.toZNum=0 := by cases a <;> rfl
theorem toZNegP (a:Num) : zP a.toZNumNeg=0 := by cases a <;> rfl
theorem toZNegN (a:Num) : zN a.toZNumNeg=nVal a := by cases a <;> rfl
theorem shift0 (z:ZNum) : (zP z+zP z+0)+zN z.bit0=(zN z+zN z+0)+zP z.bit0 := by
 cases z with
 | zero => rfl
 | pos p =>
   change pVal p+pVal p=0+(pVal p+pVal p)
   exact (Nat.zero_add _).symm
 | neg p =>
   change 0+(pVal p+pVal p)=pVal p+pVal p
   exact Nat.zero_add _
theorem shift1 (z:ZNum) : (zP z+zP z+1)+zN z.bit1=(zN z+zN z+0)+zP z.bit1 := by
 cases z with
 | zero => rfl
 | pos p =>
   change pVal p+pVal p+1=0+(pVal p+pVal p+1)
   exact (Nat.zero_add _).symm
 | neg p =>
   have h:=pPred p
   change 1+pVal (Num.casesOn (PosNum.pred' p) 1 PosNum.bit1)=pVal p+pVal p
   cases e:PosNum.pred' p with
   | zero =>
     rw [e] at h
     change 1=pVal p at h
     change 1+1=pVal p+pVal p
     rw [←h]
   | pos q =>
     rw [e] at h
     change pVal q+1=pVal p at h
     change 1+(pVal q+pVal q+1)=pVal p+pVal p
     rw [←h]
     calc
      1+(pVal q+pVal q+1) = (pVal q+pVal q+1)+1 := Nat.add_comm _ _
      _ = (pVal q+pVal q)+(1+1) := Nat.add_assoc _ _ _
      _ = (pVal q+1)+(pVal q+1) := Nat.add_add_add_comm _ _ _ _
theorem shiftM1 (z:ZNum) : (zP z+zP z+0)+zN z.bitm1=(zN z+zN z+1)+zP z.bitm1 := by
 cases z with
 | zero => rfl
 | neg p =>
   change 0+(pVal p+pVal p+1)=pVal p+pVal p+1
   exact Nat.zero_add _
 | pos p =>
   have h:=pPred p
   change pVal p+pVal p=1+pVal (Num.casesOn (PosNum.pred' p) 1 PosNum.bit1)
   cases e:PosNum.pred' p with
   | zero =>
     rw [e] at h
     change 1=pVal p at h
     change pVal p+pVal p=1+1
     rw [←h]
   | pos q =>
     rw [e] at h
     change pVal q+1=pVal p at h
     change pVal p+pVal p=1+(pVal q+pVal q+1)
     rw [←h]
     calc
      (pVal q+1)+(pVal q+1)=(pVal q+pVal q)+(1+1) := Nat.add_add_add_comm _ _ _ _
      _ = (pVal q+pVal q+1)+1 := (Nat.add_assoc _ _ _).symm
      _ = 1+(pVal q+pVal q+1) := Nat.add_comm _ _
theorem subOne (a:PosNum) : a.sub' .one=(PosNum.pred' a).toZNum := by cases a <;> rfl
theorem pSubBal (C:BinaryCert) : ∀ a b:PosNum,pVal a+zN (a.sub' b)=pVal b+zP (a.sub' b)
 | a,.one => by
   rw [subOne]
   change pVal a+zN (PosNum.pred' a).toZNum=1+zP (PosNum.pred' a).toZNum
   rw [toZN,toZP,Nat.add_zero,Nat.add_comm 1]
   exact (pPred a).symm
 | .one,.bit0 b => by
   change 1+zN (PosNum.pred' (.bit0 b)).toZNumNeg=pVal (.bit0 b)+zP (PosNum.pred' (.bit0 b)).toZNumNeg
   rw [toZNegN,toZNegP,Nat.add_zero,Nat.add_comm 1]
   exact pPred (.bit0 b)
 | .one,.bit1 b => by
   change 1+zN (PosNum.pred' (.bit1 b)).toZNumNeg=pVal (.bit1 b)+zP (PosNum.pred' (.bit1 b)).toZNumNeg
   rw [toZNegN,toZNegP,Nat.add_zero,Nat.add_comm 1]
   exact pPred (.bit1 b)
 | .bit0 a,.bit0 b => C.shift (pVal a) (pVal b) (zP (a.sub' b)) (zN (a.sub' b)) 0 0 _ _ (pSubBal C a b) (shift0 _)
 | .bit0 a,.bit1 b => C.shift (pVal a) (pVal b) (zP (a.sub' b)) (zN (a.sub' b)) 0 1 _ _ (pSubBal C a b) (shiftM1 _)
 | .bit1 a,.bit0 b => C.shift (pVal a) (pVal b) (zP (a.sub' b)) (zN (a.sub' b)) 1 0 _ _ (pSubBal C a b) (shift1 _)
 | .bit1 a,.bit1 b => by
   have h:=C.shift (pVal a) (pVal b) (zP (a.sub' b)) (zN (a.sub' b)) 0 0 _ _ (pSubBal C a b) (shift0 _)
   change (pVal a+pVal a+1)+zN (a.sub' b).bit0=(pVal b+pVal b+1)+zP (a.sub' b).bit0
   rw [Nat.add_right_comm (pVal a+pVal a) 1,Nat.add_right_comm (pVal b+pVal b) 1]
   exact congrArg (·+1) h
theorem nSubBal (C:BinaryCert) (a b:Num) : nVal a+zN (a.sub' b)=nVal b+zP (a.sub' b) := by
 cases a with
 | zero =>
   cases b with
   | zero => rfl
   | pos b => exact (Nat.zero_add _).trans (Nat.add_zero _).symm
 | pos a =>
   cases b with
   | zero => exact (Nat.add_zero _).trans (Nat.zero_add _).symm
   | pos b => exact pSubBal C a b
def cleanHasNotBit (m n:Nat) : Prop := Peanlib.ScopeListSum.cleanLand 1 (Nat.shiftRight m n) ≠ 1
theorem zeroNotBit : cleanHasNotBit 2 0 := by
 intro h; change 0=1 at h; exact Nat.noConfusion h
theorem negNotBit (p:PosNum) : cleanHasNotBit 2 (ZNum.ctorIdx (.neg p)) := by
 intro h; change 0=1 at h; exact Nat.noConfusion h
noncomputable def ofZClean (z:ZNum) : Num :=
 (ZNum.rec (motive := fun t => (cleanHasNotBit 2 (ZNum.ctorIdx t) → Num) → Num)
    (fun e => e zeroNotBit)
    (fun p _=>.pos p)
    (fun p e=>e (negNotBit p))
    z) (fun _=>.zero)
noncomputable def subClean (a b:Num) : Num := ofZClean (a.sub' b)
theorem subCF (C:BinaryCert) (a b:Num) : nVal (subClean a b)=nVal a-nVal b := by
 have h:=nSubBal C a b
 unfold subClean
 cases e:a.sub' b with
 | zero =>
   rw [e] at h
   have h' : nVal a=nVal b := h
   exact (nsubIff _ _ _).mp (C.subPositive _ _ 0 h'.symm)
 | pos p =>
   rw [e] at h
   exact (nsubIff _ _ _).mp (C.subPositive _ _ (pVal p) h.symm)
 | neg p =>
   rw [e] at h
   exact (nsubIff _ _ _).mp (C.subNegative _ _ (pVal p) h)
theorem nDivIff (a d q r:Nat) : nDiv a d q r ↔ r<d ∧ d*q+r=a :=
  nAndIff (nltIff _ _) Iff.rfl
theorem auxCF (C:BinaryCert) (n d:PosNum) (q r:Num) (h:nVal r+pVal d*(nVal q+nVal q)=pVal n) (hr:nVal r<2*pVal d) :
    nVal (PosNum.divModAux d q r).2+pVal d*nVal (PosNum.divModAux d q r).1=pVal n ∧ nVal (PosNum.divModAux d q r).2<pVal d := by
 have sb:=nSubBal C r (.pos d)
 unfold PosNum.divModAux
 cases e:r.sub' (.pos d) with
 | zero =>
   rw [e] at sb
   have h':pVal d+0=nVal r := sb.symm
   have div: nDiv (pVal n) (pVal d) (nVal q+nVal q).succ 0 := C.auxLarge _ _ _ _ 0 h ((nltIff _ _).mpr hr) h'
   have di:0<pVal d ∧ pVal d*(nVal q+nVal q).succ+0=pVal n := (nDivIff _ _ _ _).mp div
   change nVal Num.zero+pVal d*nVal (Num.bit1 q)=pVal n ∧ nVal Num.zero<pVal d
   rw [nBit1]
   exact ⟨(Nat.add_comm _ _).trans di.2,di.1⟩
 | pos p =>
   rw [e] at sb
   have h':pVal d+pVal p=nVal r := sb.symm
   have div:=C.auxLarge (pVal n) (pVal d) (nVal q) (nVal r) (pVal p) h ((nltIff _ _).mpr hr) h'
   have di: pVal p<pVal d ∧ pVal d*(nVal q+nVal q).succ+pVal p=pVal n := (nDivIff _ _ _ _).mp div
   change pVal p+pVal d*nVal (Num.bit1 q)=pVal n ∧ pVal p<pVal d
   rw [nBit1]
   exact ⟨(Nat.add_comm _ _).trans di.2,di.1⟩
 | neg p =>
   rw [e] at sb
   have he:nVal r+pVal p=pVal d := sb
   have rlt:nVal r<pVal d := by rw [←he]; exact Nat.add_le_add_left (pPositive p) _
   have div:=C.auxSmall (pVal n) (pVal d) (nVal q) (nVal r) h ((nltIff _ _).mpr rlt)
   have di:nVal r<pVal d ∧ pVal d*(nVal q+nVal q)+nVal r=pVal n := (nDivIff _ _ _ _).mp div
   change nVal r+pVal d*nVal (Num.bit0 q)=pVal n ∧ nVal r<pVal d
   rw [nBit0]
   exact ⟨(Nat.add_comm _ _).trans di.2,di.1⟩
theorem divRec (C:BinaryCert) (d:PosNum) : ∀ n:PosNum,nDiv (pVal n) (pVal d) (nVal (PosNum.divMod d n).1) (nVal (PosNum.divMod d n).2)
 | .one => by
   have hr:1<2*pVal d := by
     have h:=Nat.mul_le_mul_left 2 (pPositive d)
     rw [Nat.mul_one] at h
     exact h
   have h0 : nVal (Num.pos PosNum.one)+pVal d*(nVal Num.zero+nVal Num.zero)=pVal PosNum.one := by
     change 1+pVal d*0=1
     rw [Nat.mul_zero]
   have a:=auxCF C .one d .zero (.pos .one) h0 hr
   change nDiv _ _ (nVal (PosNum.divModAux d .zero (.pos .one)).1) (nVal (PosNum.divModAux d .zero (.pos .one)).2)
   exact (nDivIff _ _ _ _).mpr ⟨a.2,(Nat.add_comm _ _).trans a.1⟩
 | .bit0 n => by
   have ih:=divRec C d n
   unfold PosNum.divMod
   cases e:PosNum.divMod d n with
   | mk q r =>
     rw [e] at ih
     have h: nVal r<pVal d ∧ pVal d*nVal q+nVal r=pVal n := (nDivIff _ _ _ _).mp ih
     have a:=C.append (pVal n) (pVal d) (nVal q) (nVal r) 0 ((nltIff _ _).mpr h.1) h.2 ((nleIff _ _).mpr (Nat.zero_le 1))
     have aa : pVal n+pVal n+0=nVal r+nVal r+0+pVal d*(nVal q+nVal q) ∧ nVal r+nVal r+0<2*pVal d :=
       (nAndIff Iff.rfl (nltIff _ _)).mp a
     have ff:=auxCF C (.bit0 n) d q (Num.bit0 r)
       (by rw [nBit0]; exact aa.1.symm) (by rw [nBit0]; exact aa.2)
     exact (nDivIff _ _ _ _).mpr ⟨ff.2,(Nat.add_comm _ _).trans ff.1⟩
 | .bit1 n => by
   have ih:=divRec C d n
   unfold PosNum.divMod
   cases e:PosNum.divMod d n with
   | mk q r =>
     rw [e] at ih
     have h: nVal r<pVal d ∧ pVal d*nVal q+nVal r=pVal n := (nDivIff _ _ _ _).mp ih
     have a:=C.append (pVal n) (pVal d) (nVal q) (nVal r) 1 ((nltIff _ _).mpr h.1) h.2 ((nleIff _ _).mpr (Nat.le_refl 1))
     have aa : pVal n+pVal n+1=nVal r+nVal r+1+pVal d*(nVal q+nVal q) ∧ nVal r+nVal r+1<2*pVal d :=
       (nAndIff Iff.rfl (nltIff _ _)).mp a
     have ff:=auxCF C (.bit1 n) d q (Num.bit1 r)
       (by rw [nBit1]; exact aa.1.symm) (by rw [nBit1]; exact aa.2)
     exact (nDivIff _ _ _ _).mpr ⟨ff.2,(Nat.add_comm _ _).trans ff.1⟩
theorem divModCF (C:BinaryCert) (d n:PosNum) : pVal n/pVal d=nVal (PosNum.divMod d n).1 ∧ pVal n%pVal d=nVal (PosNum.divMod d n).2 := by
 have hpos:=pPositive d
 have h : nDiv (pVal n) (pVal d) (pVal n/pVal d) (pVal n%pVal d) := (nDivIff _ _ _ _).mpr ⟨Nat.mod_lt _ hpos, splitNat hpos _⟩
 exact (nAndIff Iff.rfl Iff.rfl).mp (C.unique _ _ _ _ _ _ h (divRec C d n))

def numDivClean : Num→Num→Num
 | .zero,_ => .zero
 | .pos _,.zero => .zero
 | .pos n,.pos d => PosNum.div' n d
def numModClean : Num→Num→Num
 | .zero,_ => .zero
 | .pos n,.zero => .pos n
 | .pos n,.pos d => PosNum.mod' n d
theorem zeroSplit (C:BinaryCert) (d:Nat) (hp:0<d) : 0/d=0 ∧ 0%d=0 := by
 have h0:nDiv 0 d 0 0 := (nDivIff _ _ _ _).mpr ⟨hp,by rw [Nat.mul_zero]⟩
 have hx:nDiv 0 d (0/d) (0%d) := (nDivIff _ _ _ _).mpr ⟨Nat.mod_lt 0 hp,splitNat hp 0⟩
 exact (nAndIff Iff.rfl Iff.rfl).mp (C.unique _ _ _ _ _ _ hx h0)
theorem numDivCF (C:BinaryCert) (a b:Num) : nVal (numDivClean a b)=nVal a/nVal b := by
 cases a with
 | zero =>
   cases b with
   | zero => exact (ndivIff _ _ _).mp (C.quotZero 0)
   | pos b => exact (zeroSplit C (pVal b) (pPositive b)).1.symm
 | pos a =>
   cases b with
   | zero => exact (ndivIff _ _ _).mp (C.quotZero (pVal a))
   | pos b => exact (divModCF C b a).1.symm
theorem numModCF (C:BinaryCert) (a b:Num) : nVal (numModClean a b)=nVal a%nVal b := by
 cases a with
 | zero =>
   cases b with
   | zero => exact (nmodIff _ _ _).mp (C.remZero 0)
   | pos b => exact (zeroSplit C (pVal b) (pPositive b)).2.symm
 | pos a =>
   cases b with
   | zero => exact (nmodIff _ _ _).mp (C.remZero (pVal a))
   | pos b => exact (divModCF C b a).2.symm
theorem predValue (C:BinaryCert) (a:PosNum) : nVal (PosNum.pred' a)=Nat.pred (pVal a) := by
 have h := C.subPositive (pVal a) 1 (nVal (PosNum.pred' a)) ((Nat.add_comm _ _).trans (pPred a))
 have e := (nsubIff _ _ _).mp h
 have eqP (n:Nat):n-1=Nat.pred n := by cases n <;> rfl
 exact e.trans (eqP _)
theorem predSuccCF (C:BinaryCert) (a:Num) : PosNum.pred' (Num.succ' a)=a := by
 apply nInj
 exact C.predCancel _ _ ((pPred (Num.succ' a)).trans (nSucc' a))
theorem succPredCF (C:BinaryCert) (a:PosNum) : Num.succ' (PosNum.pred' a)=a := by
 apply pInj
 exact (nSucc' _).trans (C.predInverse (pVal a) (nVal (PosNum.pred' a)) (C.subPositive _ 1 _ ((Nat.add_comm _ _).trans (pPred a))) ((nltIff _ _).mpr (pPositive a)))
theorem numPredCF (C:BinaryCert) (a:Num) : nVal (Num.pred a)=Nat.pred (nVal a) := by
 cases a with
 | zero => rfl
 | pos a => exact predValue C a
theorem numPpredCF (C:BinaryCert) (a:Num) : Option.map nVal (Num.ppred a)=Nat.ppred (nVal a) := by
 cases a with
 | zero => rfl
 | pos a =>
   have h:=predValue C a
   have hp:=C.predInverse (pVal a) (nVal (PosNum.pred' a)) (C.subPositive _ 1 _ ((Nat.add_comm _ _).trans (pPred a))) ((nltIff _ _).mpr (pPositive a))
   change some (nVal a.pred')=Nat.ppred (pVal a)
   rw [← hp]
   rfl
theorem numValSurj (a:Nat) : ∃ n:Num,nVal n=a := by
 induction a with
 | zero => exact ⟨.zero,rfl⟩
 | succ a ih =>
   obtain ⟨n,h⟩ := ih
   exact ⟨n.succ,(nSucc n).trans (congrArg (·+1) h)⟩
abbrev numDvd (a b:Num) := ∃ k:Num,b=Num.mul a k
theorem numDvdIff (a b:Num) : numDvd a b ↔ nVal a∣nVal b := by
 constructor
 · intro h
   obtain ⟨k,h⟩ := h
   exact ⟨nVal k,(congrArg nVal h).trans (nMul a k)⟩
 · intro h
   obtain ⟨k,h⟩ := h
   obtain ⟨q,hq⟩ := numValSurj k
   exact ⟨q,nInj _ _ (h.trans ((congrArg (nVal a*·) hq.symm).trans (nMul a q).symm))⟩
theorem dvdModCF (C:BinaryCert) (a b:Num) : numDvd a b ↔ numModClean b a=.zero := by
 let m:=nVal a
 let n:=nVal b
 have h : (sameMod m n 0→m∣n) ∧ (m∣n→sameMod m n 0) :=
   (nAndIff (imp_congr (nModEqIff _ _ _) (nDvdIff _ _)) (imp_congr (nDvdIff _ _) (nModEqIff _ _ _))).mp (C.dvdMod m n)
 have hz:0%m=0 := by
   cases m with
   | zero => rfl
   | succ m => exact (zeroSplit C _ (Nat.succ_pos _)).2
 have eqv : m∣n ↔ n%m=0 :=
   ⟨fun hd=>(h.2 hd).trans hz,fun he=>h.1 (he.trans hz.symm)⟩
 refine (numDvdIff a b).trans (eqv.trans ?_)
 constructor
 · intro e; apply nInj; exact (numModCF C b a).trans e
 · intro e; exact (numModCF C b a).symm.trans (congrArg nVal e)

theorem numDivZeroCF (C:BinaryCert) (a:Num) : numDivClean a .zero=.zero :=
 nInj _ _ ((numDivCF C a .zero).trans ((ndivIff _ _ _).mp (C.quotZero (nVal a))).symm)
theorem numModZeroCF (C:BinaryCert) (a:Num) : numModClean a .zero=a :=
 nInj _ _ ((numModCF C a .zero).trans ((nmodIff _ _ _).mp (C.remZero (nVal a))).symm)
end Peanlib.CheckedBinaryDiv


namespace Peanlib.ScopeListSum
open Peanlib.Compare
def logFuel : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,n => bif Nat.ble 2 n then (logFuel k (n/2)).succ else 0

theorem logFuelCongr (f g n : Nat) (hf : n≤f) (hg : n≤g) : logFuel f n=logFuel g n := by
  induction f generalizing g n with
  | zero =>
    cases n with
    | zero => cases g <;> rfl
    | succ n => exact False.elim (Nat.not_succ_le_zero _ hf)
  | succ f ih =>
    cases g with
    | zero =>
      cases n with
      | zero => rfl
      | succ n => exact False.elim (Nat.not_succ_le_zero _ hg)
    | succ g =>
      cases n with
      | zero => rfl
      | succ n =>
        cases n with
        | zero => rfl
        | succ n =>
          have qlt := digitDecrease (Nat.le_refl 2) (Nat.succ_pos n.succ)
          exact congrArg Nat.succ (ih g ((n+2)/2) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le qlt hf)) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le qlt hg)))

theorem logFuelCore (f n : Nat) :
    logFuel f n = Nat.rec (motive:=fun _=>Nat→Nat) (fun _=>0) (fun _ ih n=>Bool.rec 0 (ih (n/2)).succ (Nat.ble 2 n)) f n := by
  induction f generalizing n with
  | zero => rfl
  | succ f ih =>
    change (bif Nat.ble 2 n then (logFuel f (n/2)).succ else 0) =
      Bool.rec 0 ((Nat.rec (motive:=fun _=>Nat→Nat) (fun _=>0) (fun _ ih n=>Bool.rec 0 (ih (n/2)).succ (Nat.ble 2 n)) f (n/2)).succ) (Nat.ble 2 n)
    rw [ih]
    cases Nat.ble 2 n <;> rfl

theorem logFuelEq (n : Nat) : logFuel n n=Nat.log2 n := logFuelCore n n

theorem log2TwoStepClean (n : Nat) : Nat.log2 (n+2)=Nat.log2 ((n+2)/2)+1 := by
  have qlt := digitDecrease (Nat.le_refl 2) (Nat.succ_pos n.succ)
  have eqf := logFuelCongr (n+1) ((n+2)/2) ((n+2)/2) (Nat.le_of_lt_succ qlt) (Nat.le_refl _)
  exact (logFuelEq (n+2)).symm.trans (congrArg Nat.succ (eqf.trans (logFuelEq ((n+2)/2))))

def bitMeasure (n : Nat) : Nat := if n=0 then 0 else n.log2.succ

theorem bitMeasureDecrease (n : Nat) (h : n≠0) : bitMeasure (n>>>1)<bitMeasure n := by
  cases n with
  | zero => exact False.elim (h rfl)
  | succ n =>
    cases n with
    | zero => decide
    | succ n =>
      have hs : n+2≠0 := fun h=>by cases h
      have log := log2TwoStepClean n
      change bitMeasure ((n+2)/2)<bitMeasure (n+2)
      unfold bitMeasure
      rw [if_neg hs,log]
      by_cases q : (n+2)/2=0
      · rw [if_pos q]; exact Nat.zero_lt_succ _
      · rw [if_neg q]; exact Nat.lt_succ_self _


end Peanlib.ScopeListSum

namespace Peanlib.BitView
open Peanlib.ScopeListSum
def cleanSizeStep (n : Nat) (rec : (q : Nat) → InvImage (fun a b : Nat => a < b) bitMeasure q n → Nat) : Nat :=
  if h : n = 0 then 0 else (rec (n>>>1) (bitMeasureDecrease n h)).succ

def cleanSize (n : Nat) : Nat := WellFounded.Nat.fix bitMeasure cleanSizeStep n

theorem measureStep (n : Nat) (hn : n ≠ 0) : (bitMeasure (n>>>1)).succ = bitMeasure n := by
  cases n with
  | zero => exact False.elim (hn rfl)
  | succ n =>
    cases n with
    | zero => rfl
    | succ n =>
      have hs : n+2 ≠ 0 := fun h => by cases h
      have log := log2TwoStepClean n
      have hq : (n+2)/2 ≠ 0 := by
        intro eq
        have e := Peanlib.Compare.splitNat (Nat.succ_pos 1) (n+2)
        rw [eq,Nat.mul_zero,Nat.zero_add] at e
        have bad : n+2 < 2 := by rw [← e]; exact Nat.mod_lt (n+2) (Nat.succ_pos 1)
        exact Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n))) bad
      change (bitMeasure ((n+2)/2)).succ = bitMeasure (n+2)
      unfold bitMeasure
      rw [if_neg hs,if_neg hq,log]

theorem cleanSizeGo (f n : Nat) (h : bitMeasure n < f) :
    WellFounded.Nat.fix.go bitMeasure cleanSizeStep f n h = bitMeasure n := by
  induction f generalizing n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ f ih =>
    by_cases hn : n=0
    · subst n
      rfl
    · change (if h' : n=0 then 0 else
        (WellFounded.Nat.fix.go bitMeasure cleanSizeStep f (n>>>1)
          (Nat.lt_of_lt_of_le (bitMeasureDecrease n h') (Nat.le_of_lt_succ h))).succ) = bitMeasure n
      rw [dif_neg hn]
      rw [ih]
      exact measureStep n hn

theorem codeSize (n : Nat) : cleanSize n = bitMeasure n :=
  cleanSizeGo _ n _
end Peanlib.BitView

namespace Peanlib.CheckedBinaryGcd
open Peanlib.BinaryNat Peanlib.Compare Peanlib.CheckedBinaryDiv Peanlib.CheckedBinaryCompare Peanlib.BitView Peanlib.ScopeListSum
abbrev cellMod (b i:Nat) := (i.succ*b).succ
abbrev nCell (a b i x:Nat) := nPair (nle x.succ (cellMod b i)) (nEx fun q=>a=q*cellMod b i+x)
theorem oneCell {a b i x y:Nat} (p:nCell a b i x) (q:nCell a b i y):x=y := by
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
 have e:cellMod b i*u+x=cellMod b i*v+y := by
   rw [Nat.mul_comm (cellMod b i) u,Nat.mul_comm (cellMod b i) v]
   exact eu.symm.trans ev
 exact ne (splitUnique ((nltIff _ _).mp hx) ((nltIff _ _).mp hy) e).2
abbrev nPow (b n z:Nat) :=
 nEx fun a=>nEx fun stride=>nPair (nCell a stride 0 1)
   (nPair (∀ i x,nle i.succ n→nCell a stride i x→nCell a stride i.succ (x*b)) (nCell a stride n z))
theorem readPow {b n z:Nat} (trace:nPow b n z) : z=Nat.pow b n := by
 apply Decidable.byContradiction
 intro bad
 apply trace
 intro a row
 apply row
 intro stride cells
 apply cells
 intro first rest
 apply rest
 intro advance last
 have atIndex (i:Nat) (hi:i≤n) : nCell a stride i (Nat.pow b i) := by
   induction i with
   | zero => exact first
   | succ i ih => exact advance i _ ((nltIff i n).mpr hi) (ih (Nat.le_of_lt hi))
 exact bad (oneCell last (atIndex n (Nat.le_refl n)))
theorem realizePow (total : ∀ b n,nEx fun z=>nPow b n z) (b n:Nat) : nPow b n (Nat.pow b n) :=
 fun no=>total b n (fun z h => (show nPow b n (Nat.pow b n) from (readPow h) ▸ h) no)
abbrev nGcdExact (a b g:Nat) := nPair (nDvd g a) (nPair (nDvd g b) (∀ d,nDvd d a→nDvd d b→nDvd d g))
structure GcdCert : Prop where
 bin : BinaryCert
 cmp : CmpCert
 sizeDiv : ∀ a e:Nat,nle e.succ 2→nDiv (a+a+e) 2 a e
 sizeAppend : ∀ a p e:Nat,nle a.succ p→nle e 1→nle (a+a+e).succ (p+p)
 productBound : ∀ a b p q:Nat,nle a.succ p→nle b.succ q→nle (a*b).succ (p*q)
 fuelZero : ∀ a b:Nat,nle a b→nle (a*b).succ 1→a=0
 fuelStep : ∀ a b p q r:Nat,nle 1 a→nle a b→nle r.succ a→a*q+r=b→nle (a*b).succ (2*p)→nle (r*a).succ p
 gcdStep : ∀ a b q r g:Nat,nle r.succ a→a*q+r=b→nGcdExact a b g→nGcdExact r a g
 gcdZero : ∀ b:Nat,nGcdExact 0 b b
 gcdSymm : ∀ a b g:Nat,nGcdExact a b g→nGcdExact b a g
 powTotal : ∀ b n,nEx fun z=>nPow b n z
 powMono : ∀ a n m x y:Nat,nle 1 a→nle n m→nPow a n x→nPow a m y→nle x y
 powAdd : ∀ a n x:Nat,nPow a n x→∀ m y,nPow a m y→nPow a (n+m) (x*y)
abbrev GB (n:Nat) := @Nat.below.{1} (fun _=>Num→Num→Num) n
noncomputable def gcdStepClean (n:Nat) (f:GB n) (a b:Num) : Num :=
 (Nat.casesOn (motive:=fun n=>GB n→Num) n
   (fun _=>b)
   (fun k=>nSparse (motive:=fun _=>GB (k+1)→Num) a (fun _=>b) (fun _ h=>h.1 (Num.mod b a) a))) f
noncomputable def gcdAuxClean (n:Nat) (a b:Num) : Num :=
 @Nat.brecOn.{1} (fun _=>Num→Num→Num) n gcdStepClean a b
noncomputable def decNLe (a b:Num) : Decidable (nLe a b) :=
 inferInstanceAs (Decidable (¬nCmpClean b a=Ordering.lt))
noncomputable def gcdClean (a b:Num) : Num :=
 @ite Num (nLe a b) (decNLe a b)
   (gcdAuxClean (Num.natSize a+Num.natSize b) a b)
   (gcdAuxClean (Num.natSize b+Num.natSize a) b a)
theorem sizeDivCF (C:GcdCert) (a e:Nat) (he:e<2) : (a+a+e)/2=a := by
 have h:=C.sizeDiv a e ((nltIff _ _).mpr he)
 have h' : nDiv (a+a+e) 2 ((a+a+e)/2) ((a+a+e)%2) := (nDivIff _ _ _ _).mpr ⟨Nat.mod_lt _ (Nat.succ_pos 1),splitNat (Nat.succ_pos 1) _⟩
 exact ((nAndIff Iff.rfl Iff.rfl).mp (C.bin.unique _ _ _ _ _ _ h' h)).1
theorem pSizeUpper (C:GcdCert) : ∀ a:PosNum,pVal a<Nat.pow 2 a.natSize
 | .one => Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 0))
 | .bit0 a => by
   have h:=C.sizeAppend (pVal a) (Nat.pow 2 a.natSize) 0 ((nltIff _ _).mpr (pSizeUpper C a)) ((nleIff _ _).mpr (Nat.zero_le 1))
   have e: pVal a+pVal a < Nat.pow 2 a.natSize+Nat.pow 2 a.natSize := (nltIff _ _).mp h
   change pVal a+pVal a<Nat.pow 2 a.natSize*2
   rw [Nat.mul_two]; exact e
 | .bit1 a => by
   have h:=C.sizeAppend (pVal a) (Nat.pow 2 a.natSize) 1 ((nltIff _ _).mpr (pSizeUpper C a)) ((nleIff _ _).mpr (Nat.le_refl 1))
   have e: pVal a+pVal a+1 < Nat.pow 2 a.natSize+Nat.pow 2 a.natSize := (nltIff _ _).mp h
   change pVal a+pVal a+1<Nat.pow 2 a.natSize*2
   rw [Nat.mul_two]; exact e
theorem nSizeUpper (C:GcdCert) (a:Num) : nVal a<Nat.pow 2 a.natSize := by
 cases a with
 | zero => exact Nat.succ_le_succ (Nat.zero_le 0)
 | pos a => exact pSizeUpper C a
theorem pNatSizeCF (C:GcdCert) : ∀ a:PosNum, a.natSize=cleanSize (pVal a)
 | .one => rfl
 | .bit0 a => by
   have h:=pNatSizeCF C a
   rw [codeSize] at h
   have pr:=pPositive (.bit0 a)
   have nz:pVal (.bit0 a)≠0:=fun e=>Nat.not_lt_zero _ (e ▸ pr)
   have s:=measureStep (pVal (.bit0 a)) nz
   change (bitMeasure ((pVal a+pVal a+0)/2)).succ=bitMeasure (pVal (.bit0 a)) at s
   rw [sizeDivCF C (pVal a) 0 (Nat.succ_pos 1)] at s
   change a.natSize.succ=cleanSize (pVal (.bit0 a))
   exact (congrArg Nat.succ h).trans (s.trans (codeSize _).symm)
 | .bit1 a => by
   have h:=pNatSizeCF C a
   rw [codeSize] at h
   have pr:=pPositive (.bit1 a)
   have nz:pVal (.bit1 a)≠0:=fun e=>Nat.not_lt_zero _ (e ▸ pr)
   have s:=measureStep (pVal (.bit1 a)) nz
   change (bitMeasure ((pVal a+pVal a+1)/2)).succ=bitMeasure (pVal (.bit1 a)) at s
   rw [sizeDivCF C (pVal a) 1 (Nat.le_refl 2)] at s
   change a.natSize.succ=cleanSize (pVal (.bit1 a))
   exact (congrArg Nat.succ h).trans (s.trans (codeSize _).symm)
theorem pSizeVal : ∀ a:PosNum,pVal a.size=a.natSize
 | .one => rfl
 | .bit0 a => (pSucc a.size).trans (congrArg (·+1) (pSizeVal a))
 | .bit1 a => (pSucc a.size).trans (congrArg (·+1) (pSizeVal a))
theorem pSizeCF (C:GcdCert) (a:PosNum) : pVal a.size=cleanSize (pVal a) :=
 (pSizeVal a).trans (pNatSizeCF C a)
theorem pSizeEqCF (C:GcdCert) (a:PosNum) : pVal a.size=a.natSize :=
 (pSizeCF C a).trans (pNatSizeCF C a).symm
theorem nNatSizeCF (C:GcdCert) (a:Num) : a.natSize=cleanSize (nVal a) := by
 cases a with
 | zero => rfl
 | pos a => exact pNatSizeCF C a
theorem nSizeCF (C:GcdCert) (a:Num) : nVal a.size=cleanSize (nVal a) := by
 cases a with
 | zero => rfl
 | pos a => exact pSizeCF C a
theorem nSizeEqCF (C:GcdCert) (a:Num) : nVal a.size=a.natSize :=
 (nSizeCF C a).trans (nNatSizeCF C a).symm
theorem pSizePosCF (C:GcdCert) (a:PosNum) : 0<a.natSize := by
 cases e:a.natSize with
 | zero =>
   have h:=pSizeUpper C a
   rw [e] at h
   change pVal a<1 at h
   exact False.elim (Nat.not_lt_of_ge (pPositive a) h)
 | succ n => exact Nat.succ_pos _
theorem gcdZeroCF (C:GcdCert) (b:Num) : nVal b=Nat.gcd 0 (nVal b) :=
 (nGcdIff _ _ _).mp (C.gcdZero (nVal b))
abbrev gcdStepType := ∀ n (a:PosNum) (b:Num),
 gcdAuxClean n.succ (.pos a) b=gcdAuxClean n (numModClean b (.pos a)) (.pos a)
theorem gcdStepReflexive (n:Nat) (a:PosNum) (b:Num) :
 gcdAuxClean n (numModClean b (.pos a)) (.pos a)=gcdAuxClean n (numModClean b (.pos a)) (.pos a) := rfl
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let env ← getEnv
 let expected := mkConst ``gcdStepType
 let proof := mkConst ``gcdStepReflexive
 let actual ← inferType proof
 let .ok true := Kernel.isDefEq env {} expected actual | throwError "recursive gcd step is not definitionally reflexive"
 addDecl (.thmDecl {name := `Peanlib.CheckedBinaryGcd.gcdStepEq,levelParams:=[],type:=expected,value:=proof})
 unless (← collectAxioms `Peanlib.CheckedBinaryGcd.gcdStepEq).isEmpty do throwError "gcd step leaked axioms"
theorem gcdAuxBound (C:GcdCert) : ∀ n (a b:Num),nVal a≤nVal b→nVal a*nVal b<Nat.pow 2 n→
 nVal (gcdAuxClean n a b)=Nat.gcd (nVal a) (nVal b) := by
 intro n
 induction n with
 | zero =>
   intro a b ab bound
   have az:=C.fuelZero (nVal a) (nVal b) ((nleIff _ _).mpr ab) ((nltIff _ _).mpr bound)
   have ae:a=.zero := nInj _ _ az
   rw [ae]; exact gcdZeroCF C b
 | succ n ih =>
   intro a b ab bound
   cases a with
   | zero => exact gcdZeroCF C b
   | pos a =>
     let r:=numModClean b (.pos a)
     let nv:=nVal b
     let av:=pVal a
     let rv:=nVal r
     let pv:=Nat.pow 2 n
     have ap:=pPositive a
     have rm:rv=nv%av := numModCF C.bin b (.pos a)
     have rlt:rv<av := by rw [rm]; exact Nat.mod_lt _ ap
     have split:av*(nv/av)+rv=nv := by rw [rm]; exact splitNat ap nv
     have bound':av*nv<2*pv := by
       change av*nv<pv*2 at bound
       rw [Nat.mul_comm 2 pv]; exact bound
     have smaller:rv*av<pv := (nltIff _ _).mp (C.fuelStep av nv pv (nv/av) rv ((nltIff _ _).mpr ap) ((nleIff _ _).mpr ab) ((nltIff _ _).mpr rlt) split ((nltIff _ _).mpr bound'))
     have eg:Nat.gcd av nv=Nat.gcd rv av := (nGcdIff _ _ _).mp (C.gcdStep av nv (nv/av) rv (Nat.gcd av nv) ((nltIff _ _).mpr rlt) split ((nGcdIff _ _ _).mpr rfl))
     rw [gcdStepEq]
     change nVal (gcdAuxClean n r (.pos a))=Nat.gcd av nv
     exact (ih r (.pos a) (Nat.le_of_lt rlt) smaller).trans eg.symm
theorem powMonotoneCF (C:GcdCert) (n m:Nat) (h:n≤m) : Nat.pow 2 n≤Nat.pow 2 m :=
 (nleIff _ _).mp (C.powMono 2 n m _ _ ((nleIff _ _).mpr (Nat.le_succ 1)) ((nleIff _ _).mpr h) (realizePow C.powTotal 2 n) (realizePow C.powTotal 2 m))
theorem gcdAuxCF (C:GcdCert) {n:Nat} {a b:Num} (ab:nLe a b) (h:(Num.mul a b).natSize≤n) :
 nVal (gcdAuxClean n a b)=Nat.gcd (nVal a) (nVal b) := by
 have up:=nSizeUpper C (Num.mul a b)
 rw [nMul] at up
 exact gcdAuxBound C n a b ((nLeCF C.cmp _ _).mpr ab) (Nat.lt_of_lt_of_le up (powMonotoneCF C _ _ h))
theorem productSizeBound (C:GcdCert) (a b:Num) : nVal a*nVal b<Nat.pow 2 (a.natSize+b.natSize) := by
 let x:=Nat.pow 2 a.natSize
 let y:=Nat.pow 2 b.natSize
 have h:nVal a*nVal b<x*y := (nltIff _ _).mp (C.productBound (nVal a) (nVal b) x y ((nltIff _ _).mpr (nSizeUpper C a)) ((nltIff _ _).mpr (nSizeUpper C b)))
 have eqp := readPow (C.powAdd 2 a.natSize x (realizePow C.powTotal _ _) b.natSize y (realizePow C.powTotal _ _))
 exact eqp ▸ h
theorem gcdCF (C:GcdCert) (a b:Num) : nVal (gcdClean a b)=Nat.gcd (nVal a) (nVal b) := by
 unfold gcdClean
 cases decNLe a b with
 | isTrue h =>
   change nVal (gcdAuxClean (a.natSize+b.natSize) a b)=Nat.gcd (nVal a) (nVal b)
   exact gcdAuxBound C _ a b ((nLeCF C.cmp _ _).mpr h) (productSizeBound C a b)
 | isFalse h =>
   change nVal (gcdAuxClean (b.natSize+a.natSize) b a)=Nat.gcd (nVal a) (nVal b)
   have ba:nVal b≤nVal a := by
     cases Nat.le_total (nVal a) (nVal b) with
     | inl ab => exact False.elim (h ((nLeCF C.cmp _ _).mp ab))
     | inr ba => exact ba
   have symm:Nat.gcd (nVal a) (nVal b)=Nat.gcd (nVal b) (nVal a) :=
     (nGcdIff _ _ _).mp (C.gcdSymm _ _ _ ((nGcdIff _ _ _).mpr rfl))
   exact (gcdAuxBound C _ b a ba (productSizeBound C b a)).trans symm.symm

open Peanlib.CheckedQuad.Difference
theorem pPredInvCF (C:GcdCert) (a:PosNum) : pVal a=nVal (PosNum.pred' a)+1 :=
 (C.bin.predInverse _ _ (C.bin.subPositive _ 1 _ ((Nat.add_comm _ _).trans (pPred a))) ((nltIff _ _).mpr (pPositive a))).symm
theorem pIntPredCF (C:GcdCert) (a:PosNum) : pInt a=Int.ofNat (nVal (PosNum.pred' a))+1 :=
 (pIntVal a).trans (congrArg Int.ofNat (pPredInvCF C a))
theorem zPosVal (a:PosNum) : zInt (.pos a)=Int.ofNat (pVal a) := pIntVal a
theorem zNegVal (C:GcdCert) (a:PosNum) : zInt (.neg a)=Int.negSucc (nVal (PosNum.pred' a)) := by
 change -pInt a=_
 rw [pIntPredCF C a]
 rfl
theorem zToVal (a:Num) : zInt a.toZNum=Int.ofNat (nVal a) := by
 cases a with
 | zero => rfl
 | pos a => exact pIntVal a
theorem zToNegVal (a:Num) : zInt a.toZNumNeg=Int.negOfNat (nVal a) := by
 cases a with
 | zero => rfl
 | pos a => exact congrArg Int.neg (pIntVal a)
theorem absCF (C:GcdCert) (a:ZNum) : nVal a.abs=Int.natAbs (zInt a) := by
 cases a with
 | zero => rfl
 | pos a => change pVal a=Int.natAbs (zInt (.pos a)); rw [zPosVal]; rfl
 | neg a =>
   change pVal a=Int.natAbs (zInt (.neg a))
   rw [zNegVal C]
   exact pPredInvCF C a
theorem zSubVal (C:GcdCert) (a b:Num) : zInt (a.sub' b)=value (nVal a) (nVal b) := by
 rw [zIntVal]
 apply (Peanlib.CheckedQuad.Difference.eq _ _ _ _).mpr
 have e:=nSubBal C.bin a b
 exact (Nat.add_comm _ _).trans (e.symm.trans (Nat.add_comm _ _))
abbrev divRawType := ∀ (C:BinaryCert) (a b:Num), nVal (Num.div a b)=nVal a/nVal b
abbrev modRawType := ∀ (C:BinaryCert) (a b:Num), nVal (Num.mod a b)=nVal a%nVal b
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 for (name,typ,cert) in [(`Peanlib.CheckedBinaryGcd.numDivRawCF,``divRawType,``numDivCF),(`Peanlib.CheckedBinaryGcd.numModRawCF,``modRawType,``numModCF)] do
   let env ← getEnv
   let expected := mkConst typ
   let proof := mkConst cert
   let actual ← inferType proof
   let .ok true := Kernel.isDefEq env {} expected actual | throwError "raw Num operation is not definitionally equal"
   addDecl (.thmDecl {name:=name,levelParams:=[],type:=expected,value:=proof})
   unless (← collectAxioms name).isEmpty do throwError "raw Num operation leaks axioms"
theorem zDivCF (C:GcdCert) (a b:ZNum) : zInt (ZNum.div a b)=Int.ediv (zInt a) (zInt b) := by
 cases a with
 | zero =>
   cases b with
   | zero => rfl
   | pos b =>
     change Int.ofNat 0=Int.ediv (Int.ofNat 0) (zInt (.pos b))
     rw [zPosVal]
     exact congrArg Int.ofNat (zeroSplit C.bin _ (pPositive b)).1.symm
   | neg b =>
     change Int.ofNat 0=Int.ediv (Int.ofNat 0) (zInt (.neg b))
     rw [zNegVal C]
     change -Int.ofNat 0 = -Int.ofNat (0/(nVal b.pred'+1))
     exact congrArg (fun n:Nat=>-Int.ofNat n) (zeroSplit C.bin _ (Nat.succ_pos _)).1.symm
 | pos a =>
   cases b with
   | zero =>
     change Int.ofNat 0=Int.ediv (zInt (.pos a)) (Int.ofNat 0)
     rw [zPosVal]
     exact congrArg Int.ofNat ((ndivIff _ _ _).mp (C.bin.quotZero _))
   | pos b =>
     change zInt (PosNum.div' a b).toZNum=Int.ediv (zInt (.pos a)) (zInt (.pos b))
     rw [zToVal,zPosVal,zPosVal]
     exact congrArg Int.ofNat (divModCF C.bin b a).1.symm
   | neg b =>
     change zInt (PosNum.div' a b).toZNumNeg=Int.ediv (zInt (.pos a)) (zInt (.neg b))
     rw [zToNegVal,zPosVal,zNegVal C]
     change Int.negOfNat (nVal (PosNum.div' a b))=Int.negOfNat (pVal a/(nVal b.pred'+1))
     rw [← pPredInvCF C b]
     exact congrArg Int.negOfNat (divModCF C.bin b a).1.symm
 | neg a =>
   cases b with
   | zero =>
     change Int.ofNat 0=Int.ediv (zInt (.neg a)) (Int.ofNat 0)
     rw [zNegVal C]; rfl
   | pos b =>
     change zInt (.neg (Num.succ' (Num.div a.pred' (.pos b))))=Int.ediv (zInt (.neg a)) (zInt (.pos b))
     rw [zNegVal C,zNegVal C,zPosVal]
     have h:=C.bin.predCancel (nVal (PosNum.pred' (Num.succ' (Num.div a.pred' (.pos b))))) (nVal (Num.div a.pred' (.pos b)))
       ((pPred _).trans (nSucc' _))
     rw [h,numDivRawCF C.bin]
     change Int.negSucc (nVal a.pred'/pVal b)=Int.ediv (Int.negSucc (nVal a.pred')) (Int.ofNat (pVal b))
     rw [pPredInvCF C b]
     rfl
   | neg b =>
     change zInt (.pos (Num.succ' (Num.div a.pred' (.pos b))))=Int.ediv (zInt (.neg a)) (zInt (.neg b))
     rw [zPosVal,nSucc',zNegVal C,zNegVal C,numDivRawCF C.bin]
     change Int.ofNat (nVal a.pred'/pVal b+1)=Int.ofNat (nVal a.pred'/(nVal b.pred'+1)+1)
     rw [pPredInvCF C b]
theorem zModCF (C:GcdCert) (a b:ZNum) : zInt (ZNum.mod a b)=Int.emod (zInt a) (zInt b) := by
 cases a with
 | zero =>
   change Int.ofNat 0=Int.ofNat (0 % Int.natAbs (zInt b))
   rw [← absCF C b]
   exact congrArg Int.ofNat (numModRawCF C.bin .zero b.abs)
 | pos a =>
   change zInt (Num.mod (.pos a) b.abs).toZNum=Int.emod (zInt (.pos a)) (zInt b)
   rw [zToVal,zPosVal]
   change Int.ofNat (nVal (Num.mod (.pos a) b.abs))=Int.ofNat (pVal a%Int.natAbs (zInt b))
   rw [numModRawCF C.bin, absCF C b]
   rfl
 | neg a =>
   change zInt (Num.sub' b.abs (Num.succ (Num.mod a.pred' b.abs)))=Int.emod (zInt (.neg a)) (zInt b)
   rw [zSubVal C,nSucc,zNegVal C]
   change value (nVal b.abs) (nVal (Num.mod a.pred' b.abs)+1)=Int.subNatNat (Int.natAbs (zInt b)) (nVal a.pred'%Int.natAbs (zInt b)+1)
   rw [numModRawCF C.bin,absCF C b]
theorem zIntInjCF (C:GcdCert) (a b:ZNum) : zInt a=zInt b↔a=b := by
 constructor
 · intro eq
   have e: value (Peanlib.CheckedBinaryCompare.zP a) (Peanlib.CheckedBinaryCompare.zN a)=value (Peanlib.CheckedBinaryCompare.zP b) (Peanlib.CheckedBinaryCompare.zN b) := (zIntVal a).symm.trans (eq.trans (zIntVal b))
   have h:= (Peanlib.CheckedQuad.Difference.eq _ _ _ _).mp e
   have q:= (ordEq C.cmp (zCmpClean a b) (zCmpNat C.cmp a b)).mpr h
   have sound:=zCmp C.cmp a b
   unfold zSound at sound
   rw [q] at sound
   exact sound
 · exact congrArg zInt
theorem zDivZeroCF (C:GcdCert) (a:ZNum) : ZNum.div a .zero=.zero := by
 apply (zIntInjCF C _ _).mp
 rw [zDivCF C]
 cases a with
 | zero => rfl
 | pos a =>
   rw [zPosVal]
   change Int.ofNat (pVal a/0)=Int.ofNat 0
   exact congrArg Int.ofNat ((ndivIff _ _ _).mp (C.bin.quotZero _)).symm
 | neg a => rw [zNegVal C]; rfl
theorem zGcdCF (C:GcdCert) (a b:ZNum) : nVal (gcdClean a.abs b.abs)=Int.gcd (zInt a) (zInt b) := by
 rw [gcdCF C,absCF C a,absCF C b]
 rfl
end Peanlib.CheckedBinaryGcd

namespace Peanlib.CheckedBinaryCast
open Peanlib.BinaryNat Peanlib.CheckedBinaryCompare Peanlib.CheckedBinaryDiv Peanlib.CheckedBinaryGcd Peanlib.BitView Peanlib.ScopeListSum Peanlib.Compare
structure CastCert : Prop where
 g : GcdCert
 succOdd : ∀ a : Nat,(a+1)+(a+1)=a+a+1+1
 addEE : ∀ a b : Nat,(a+b)+(a+b)=(a+a)+(b+b)
 addEO : ∀ a b : Nat,(a+b)+(a+b)+1=(a+a)+(b+b+1)
 addOE : ∀ a b : Nat,(a+b)+(a+b)+1=(a+a+1)+(b+b)
 addOO : ∀ a b : Nat,(a+b+1)+(a+b+1)=(a+a+1)+(b+b+1)
 mulE : ∀ a b : Nat,a*b+a*b=a*(b+b)
 mulO : ∀ a b : Nat,a*b+a*b+a=a*(b+b+1)
 double : ∀ a : Nat,2*a=a+a

theorem pSuccCF (C:CastCert) : ∀ a : PosNum,pVal (PosNum.succ a)=pVal a+1
 | .one => rfl
 | .bit0 a => rfl
 | .bit1 a => by
   change pVal (PosNum.succ a)+pVal (PosNum.succ a)=pVal a+pVal a+1+1
   rw [pSuccCF C a]
   exact C.succOdd _
theorem pAddCF (C:CastCert) : ∀ a b : PosNum,pVal (a+b)=pVal a+pVal b
 | .one,b => (pSuccCF C b).trans (Nat.add_comm _ _)
 | .bit0 a,.one => pSuccCF C (.bit0 a)
 | .bit1 a,.one => pSuccCF C (.bit1 a)
 | .bit0 a,.bit0 b => by
   change pVal (a+b)+pVal (a+b)=(pVal a+pVal a)+(pVal b+pVal b)
   rw [pAddCF C a b];exact C.addEE _ _
 | .bit0 a,.bit1 b => by
   change pVal (a+b)+pVal (a+b)+1=(pVal a+pVal a)+(pVal b+pVal b+1)
   rw [pAddCF C a b];exact C.addEO _ _
 | .bit1 a,.bit0 b => by
   change pVal (a+b)+pVal (a+b)+1=(pVal a+pVal a+1)+(pVal b+pVal b)
   rw [pAddCF C a b];exact C.addOE _ _
 | .bit1 a,.bit1 b => by
   change pVal (PosNum.succ (a+b))+pVal (PosNum.succ (a+b))=(pVal a+pVal a+1)+(pVal b+pVal b+1)
   rw [pSuccCF C,pAddCF C a b];exact C.addOO _ _
theorem pMulCF (C:CastCert) (a:PosNum) : ∀ b:PosNum,pVal (a*b)=pVal a*pVal b
 | .one => (Nat.mul_one _).symm
 | .bit0 b => by
   change pVal (a*b)+pVal (a*b)=pVal a*(pVal b+pVal b)
   rw [pMulCF C a b];exact C.mulE _ _
 | .bit1 b => by
   change pVal (PosNum.bit0 (a*b)+a)=pVal a*(pVal b+pVal b+1)
   rw [pAddCF C]
   change pVal (a*b)+pVal (a*b)+pVal a=pVal a*(pVal b+pVal b+1)
   rw [pMulCF C a b];exact C.mulO _ _
theorem nSuccPCF (C:CastCert) (a:Num) : pVal (Num.succ' a)=nVal a+1 := by
 cases a with
 | zero => rfl
 | pos a => exact pSuccCF C a
theorem nSuccCF (C:CastCert) (a:Num) : nVal (Num.succ a)=nVal a+1 := nSuccPCF C a
theorem nAddCF (C:CastCert) (a b:Num) : nVal (Num.add a b)=nVal a+nVal b := by
 cases a with
 | zero => exact (Nat.zero_add _).symm
 | pos a => cases b with
   | zero => rfl
   | pos b => exact pAddCF C a b
theorem nMulCF (C:CastCert) (a b:Num) : nVal (Num.mul a b)=nVal a*nVal b := by
 cases a with
 | zero => exact (Nat.zero_mul _).symm
 | pos a => cases b with
   | zero => rfl
   | pos b => exact pMulCF C a b
theorem pBitCF (C:CastCert) (b:Bool) (a:PosNum) : pVal (PosNum.bit b a)=Nat.bit b (pVal a) := by
 cases b with
 | false => exact (C.double _).symm
 | true => exact congrArg Nat.succ (C.double _).symm
theorem nBitCF (C:CastCert) (b:Bool) (a:Num) : nVal (Num.bit b a)=Nat.bit b (nVal a) := by
 cases b with
 | false => exact (nBit0 a).trans (C.double _).symm
 | true => exact (nBit1 a).trans (congrArg Nat.succ (C.double _).symm)
theorem pEqNatCF (C:CastCert) (a b:PosNum) : pVal a=pVal b↔a=b := by
 have e:=pEqCF C.g.cmp a b
 have f:=ordEq C.g.cmp _ (pCmpNat C.g.cmp a b)
 exact f.symm.trans e
theorem nEqNatCF (C:CastCert) (a b:Num) : nVal a=nVal b↔a=b := by
 have e:=nEqCF C.g.cmp a b
 have f:=ordEq C.g.cmp _ (nCmpNat C.g.cmp a b)
 exact f.symm.trans e
theorem pLtCmpCF (C:CastCert) (a b:PosNum) : pLt a b↔pCmpClean a b=.lt := (pLtCF C.g.cmp a b).symm.trans (ordLt C.g.cmp _ (pCmpNat C.g.cmp a b))
theorem nLtCmpCF (C:CastCert) (a b:Num) : nLt a b↔nCmpClean a b=.lt := (nLtCF C.g.cmp a b).symm.trans (ordLt C.g.cmp _ (nCmpNat C.g.cmp a b))
theorem pPosCF (C:CastCert) (a:PosNum) : 0<pVal a := by
 cases a with
 | one => exact Nat.zero_lt_one
 | bit0 a => have h:=bitPos C.g.cmp a 0;exact Nat.lt_of_succ_lt h
 | bit1 a => exact Nat.succ_pos _

def recNumStep (n:Nat) (rec:(q:Nat)→InvImage (fun a b:Nat=>a<b) bitMeasure q n→Num) : Num :=
 if hn : n=0 then .zero else cond (cleanLand 1 n != 0) Num.bit1 Num.bit0 (rec (n>>>1) (bitMeasureDecrease n hn))
def ofNatClean (n:Nat) : Num := WellFounded.Nat.fix bitMeasure recNumStep n
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let env ← getEnv
 let .ok true := Kernel.isDefEq env {} (mkConst ``Num.ofNat') (mkConst ``ofNatClean) | throwError "raw Num.ofNat' not defeq to clean recursion"
 unless (← collectAxioms ``ofNatClean).isEmpty do throwError "clean Num conversion uses axioms"
theorem lowBit (n:Nat) : (cleanLand 1 n != 0) = decide (n%2=1) := by
 cases n with
 | zero => rfl
 | succ n =>
   change ((if _h : (decide ((n+1)%2=1))=true then 1 else 0) != 0)=decide ((n+1)%2=1)
   cases decide ((n+1)%2=1) <;> rfl
theorem bitSplit (C:CastCert) (n:Nat) : Nat.bit (decide (n%2=1)) (n>>>1)=n := by
 have h:=splitNat (Nat.succ_pos 1) n
 have hlt:=Nat.mod_lt n (Nat.succ_pos 1)
 cases e:n%2 with
 | zero =>
   rw [e,Nat.add_zero] at h
   exact h
 | succ r =>
   cases r with
   | zero => rw [e] at h;exact h
   | succ r => rw [e] at hlt;exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) hlt)
theorem ofNatGoCF (C:CastCert) : ∀ f n (h:bitMeasure n<f), nVal (WellFounded.Nat.fix.go bitMeasure recNumStep f n h)=n := by
 intro f
 induction f with
 | zero => intro n h;exact False.elim (Nat.not_lt_zero _ h)
 | succ f ih =>
   intro n h
   by_cases hn:n=0
   · subst n;rfl
   · change nVal (if h' : n=0 then .zero else cond (cleanLand 1 n != 0) Num.bit1 Num.bit0 (WellFounded.Nat.fix.go bitMeasure recNumStep f (n>>>1) (Nat.lt_of_lt_of_le (bitMeasureDecrease n h') (Nat.le_of_lt_succ h))))=n
     rw [dif_neg hn,lowBit]
     generalize hb : decide (n%2=1)=b
     have eq:=bitSplit C n
     rw [hb] at eq
     cases b with
     | false =>
       change nVal (Num.bit0 _)=n
       rw [nBit0,ih]
       exact (C.double _).symm.trans eq
     | true =>
       change nVal (Num.bit1 _)=n
       rw [nBit1,ih]
       exact (congrArg Nat.succ (C.double _).symm).trans eq
theorem ofNatCF (C:CastCert) (n:Nat) : nVal (ofNatClean n)=n := ofNatGoCF C _ _ _
theorem ofNatInverseCF (C:CastCert) (a:Num) : ofNatClean (nVal a)=a := (nEqNatCF C _ _).mp (ofNatCF C _)
theorem ofNatBitCF (C:CastCert) (b:Bool) (n:Nat) : ofNatClean (Nat.bit b n)=cond b Num.bit1 Num.bit0 (ofNatClean n) := by
 apply (nEqNatCF C _ _).mp
 rw [ofNatCF C]
 cases b with
 | false => exact (nBitCF C false (ofNatClean n)).trans (congrArg (Nat.bit false) (ofNatCF C n)) |>.symm
 | true => exact (nBitCF C true (ofNatClean n)).trans (congrArg (Nat.bit true) (ofNatCF C n)) |>.symm
theorem ofNatSuccCF (C:CastCert) (n:Nat) : ofNatClean (n+1)=Num.add (ofNatClean n) 1 := by
 apply (nEqNatCF C _ _).mp
 rw [ofNatCF C,nAddCF C,ofNatCF C]
 rfl
theorem ofNatAddCF (C:CastCert) (a b:Nat) : ofNatClean (a+b)=Num.add (ofNatClean a) (ofNatClean b) := by
 apply (nEqNatCF C _ _).mp
 rw [ofNatCF C,nAddCF C,ofNatCF C,ofNatCF C]
theorem ofNatInjCF (C:CastCert) (a b:Nat) : ofNatClean a=ofNatClean b↔a=b := by
 constructor
 · intro h
   exact (ofNatCF C a).symm.trans ((congrArg nVal h).trans (ofNatCF C b))
 · exact congrArg ofNatClean
theorem pOfNatInverseCF (C:CastCert) (a:PosNum) : ofNatClean (pVal a)=Num.pos a := ofNatInverseCF C (.pos a)
theorem pPredCF (C:CastCert) (a:PosNum) (h:pLt .one a) : pVal a.pred=Nat.pred (pVal a) := by
 have hn:1<pVal a := (pLtCF C.g.cmp .one a).mpr h
 cases a with
 | one => exact False.elim (Nat.not_lt_of_ge (Nat.le_refl 1) hn)
 | bit0 a => exact predValue C.g.bin (.bit0 a)
 | bit1 a => exact predValue C.g.bin (.bit1 a)
theorem pDvdCF (C:CastCert) (a b:PosNum) : pVal a ∣ pVal b↔∃ t:PosNum,b=a*t := by
 constructor
 · intro h
   obtain ⟨t,ht⟩:=h
   cases t with
   | zero => exact False.elim (Nat.not_lt_zero 0 ((ht.trans (Nat.mul_zero _)) ▸ pPosCF C b))
   | succ t =>
     let q:=Num.succ' (ofNatClean t)
     have hq:=nSuccPCF C (ofNatClean t)
     rw [ofNatCF C] at hq
     exact ⟨q,(pEqNatCF C _ _).mp (ht.trans ((congrArg (fun n=>pVal a*n) hq).symm.trans (pMulCF C a q).symm))⟩
 · intro ⟨t,h⟩
   exact ⟨pVal t,(congrArg pVal h).trans (pMulCF C a t)⟩
def ofIntClean : Int→ZNum
 | .ofNat n => (ofNatClean n).toZNum
 | .negSucc n => (ofNatClean (n+1)).toZNumNeg
theorem ofIntCF (C:CastCert) (n:Int) : zInt (ofIntClean n)=n := by
 cases n with
 | ofNat n =>
   change zInt (ofNatClean n).toZNum=Int.ofNat n
   rw [zToVal,ofNatCF C]
 | negSucc n =>
   change zInt (ofNatClean (n+1)).toZNumNeg=Int.negSucc n
   rw [zToNegVal,ofNatCF C]
   rfl
theorem ofIntInverseCF (C:CastCert) (n:ZNum) : ofIntClean (zInt n)=n := (zIntInjCF C.g _ _).mp (ofIntCF C _)
theorem ofIntNegCF (C:CastCert) (n:Int) : ofIntClean (-n) = ZNum.zNeg (ofIntClean n) := by
 apply (zIntInjCF C.g _ _).mp
 rw [ofIntCF C]
 cases h:ofIntClean n with
 | zero =>
   have e:=ofIntCF C n
   rw [h] at e
   rw [← e]
   rfl
 | pos a =>
   have e:=ofIntCF C n
   rw [h] at e
   rw [← e]
   rfl
 | neg a =>
   have e:=ofIntCF C n
   rw [h] at e
   rw [← e]
   change -zInt (.neg a)=zInt (.pos a)
   rw [zNegVal C.g,zPosVal,pPredInvCF C.g]
   rfl
theorem absToZCF (C:CastCert) (n:Num) : (n.toZNum).abs=n := by
 apply (nEqNatCF C _ _).mp
 rw [absCF C.g,zToVal]
 rfl
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let env ← getEnv
 let .ok true := Kernel.isDefEq env {} (mkConst ``ZNum.ofInt') (mkConst ``ofIntClean) | throwError "raw ZNum.ofInt' not defeq"
 unless (← collectAxioms ``ofIntClean).isEmpty do throwError "clean signed conversion uses axioms"
abbrev posCoord := Peanlib.CheckedBinaryCompare.zP
abbrev negCoord := Peanlib.CheckedBinaryCompare.zN
open Peanlib.CheckedQuad.Difference in
theorem zAddCF (C:CastCert) (a b:ZNum) : zInt (ZNum.add a b)=zInt a+zInt b := by
 rw [zIntVal a,zIntVal b,← add]
 cases a <;> cases b
 · rfl
 · rename_i a
   change zInt (.pos a)=value (0+pVal a) (0+0)
   rw [zIntVal];change value (pVal a) 0=value (0+pVal a) 0
   rw [Nat.zero_add]
 · rename_i a
   change zInt (.neg a)=value (0+0) (0+pVal a)
   rw [zIntVal];change value 0 (pVal a)=value 0 (0+pVal a)
   rw [Nat.zero_add]
 · rename_i a
   change zInt (.pos a)=value (pVal a+0) (0+0)
   exact zIntVal (.pos a)
 · rename_i a b
   change zInt (.pos (a+b))=value (pVal a+pVal b) 0
   rw [zIntVal];change value (pVal (a+b)) 0=value (pVal a+pVal b) 0
   rw [pAddCF C]
 · rename_i a b
   change zInt (Num.sub' (.pos a) (.pos b))=value (pVal a+0) (0+pVal b)
   rw [zSubVal C.g,Nat.zero_add]
   rfl
 · rename_i a
   change zInt (.neg a)=value (0+0) (pVal a+0)
   exact zIntVal (.neg a)
 · rename_i a b
   change zInt (Num.sub' (.pos b) (.pos a))=value (0+pVal b) (pVal a+0)
   rw [zSubVal C.g,Nat.zero_add]
   rfl
 · rename_i a b
   change zInt (.neg (a+b))=value 0 (pVal a+pVal b)
   rw [zIntVal]
   change value 0 (pVal (a+b))=value 0 (pVal a+pVal b)
   rw [pAddCF C]
open Peanlib.CheckedQuad.Difference in
theorem zMulCF (C:CastCert) (a b:ZNum) : zInt (ZNum.mul a b)=zInt a*zInt b := by
 rw [zIntVal a,zIntVal b,← mul]
 cases a <;> cases b
 · rfl
 · rename_i b
   change value 0 0=value (0*pVal b+0*0) (0*pVal b+0*0)
   repeat first | rw [Nat.zero_mul] | rw [Nat.mul_zero] | rw [Nat.zero_add] | rw [Nat.add_zero] | rw [pMulCF C]
 · rename_i b
   change value 0 0=value (0*0+0*pVal b) (0*0+0*pVal b)
   repeat first | rw [Nat.zero_mul] | rw [Nat.mul_zero] | rw [Nat.zero_add] | rw [Nat.add_zero] | rw [pMulCF C]
 · rfl
 · rename_i a b
   rw [zIntVal]
   change value (pVal (a*b)) 0=value (pVal a*pVal b+0*0) (0*pVal b+pVal a*0)
   repeat first | rw [Nat.zero_mul] | rw [Nat.mul_zero] | rw [Nat.zero_add] | rw [Nat.add_zero] | rw [pMulCF C]
 · rename_i a b
   rw [zIntVal]
   change value 0 (pVal (a*b))=value (pVal a*0+0*pVal b) (0*0+pVal a*pVal b)
   repeat first | rw [Nat.zero_mul] | rw [Nat.mul_zero] | rw [Nat.zero_add] | rw [Nat.add_zero] | rw [pMulCF C]
 · rfl
 · rename_i a b
   rw [zIntVal]
   change value 0 (pVal (a*b))=value (0*pVal b+pVal a*0) (pVal a*pVal b+0*0)
   repeat first | rw [Nat.zero_mul] | rw [Nat.mul_zero] | rw [Nat.zero_add] | rw [Nat.add_zero] | rw [pMulCF C]
 · rename_i a b
   rw [zIntVal]
   change value (pVal (a*b)) 0=value (0*0+pVal a*pVal b) (pVal a*0+0*pVal b)
   repeat first | rw [Nat.zero_mul] | rw [Nat.mul_zero] | rw [Nat.zero_add] | rw [Nat.add_zero] | rw [pMulCF C]
theorem addToZCF (C:CastCert) (a b:Num) : (Num.add a b).toZNum=ZNum.add a.toZNum b.toZNum := by
 apply (zIntInjCF C.g _ _).mp
 rw [zToVal,zAddCF C,zToVal,zToVal,nAddCF C]
 rfl
theorem ofIntSuccCF (C:CastCert) (n:Int) : ofIntClean (n+1)=ZNum.add (ofIntClean n) 1 := by
 apply (zIntInjCF C.g _ _).mp
 rw [ofIntCF C,zAddCF C,ofIntCF C]
 rfl
theorem nDvdCF (C:CastCert) (a b:Num) : nVal a∣nVal b↔numDvd a b := by
 constructor
 · intro ⟨k,h⟩
   exact ⟨ofNatClean k,(nEqNatCF C _ _).mp (h.trans ((congrArg (nVal a*·) (ofNatCF C k).symm).trans (nMulCF C a _).symm))⟩
 · intro ⟨k,h⟩
   exact ⟨nVal k,(congrArg nVal h).trans (nMulCF C a k)⟩
theorem zDvdCF (C:CastCert) (a b:ZNum) : zInt a∣zInt b↔∃ k:ZNum,b=ZNum.mul a k := by
 constructor
 · intro ⟨k,h⟩
   exact ⟨ofIntClean k,(zIntInjCF C.g _ _).mp (h.trans ((congrArg (zInt a*·) (ofIntCF C k).symm).trans (zMulCF C a _).symm))⟩
 · intro ⟨k,h⟩
   exact ⟨zInt k,(congrArg zInt h).trans (zMulCF C a k)⟩
noncomputable abbrev ofZClean := Peanlib.CheckedBinaryDiv.ofZClean
theorem ofZNumCF (C:CastCert) (a:ZNum) : nVal (ofZClean a)=Int.toNat (zInt a) := by
 cases a with
 | zero => rfl
 | pos a => change pVal a=Int.toNat (zInt (.pos a));rw [zPosVal];rfl
 | neg a => change 0=Int.toNat (zInt (.neg a));rw [zNegVal C.g];rfl
theorem ofZNumOptCF (C:CastCert) (a:ZNum) : Option.map nVal (Num.ofZNum' a)=Int.toNat? (zInt a) := by
 cases a with
 | zero => rfl
 | pos a => change some (pVal a)=Int.toNat? (zInt (.pos a));rw [zPosVal];rfl
 | neg a => change none=Int.toNat? (zInt (.neg a));rw [zNegVal C.g];rfl
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let env ← getEnv
 let .ok true := Kernel.isDefEq env {} (mkConst ``Num.ofZNum) (mkConst ``ofZClean) | throwError "raw Num.ofZNum not defeq"
 unless (← collectAxioms ``ofZClean).isEmpty do throwError "clean truncation uses axioms"
def intCastClean : Int→ZNum
 | .ofNat n => (ofNatClean n).toZNum
 | .negSucc n => ZNum.zNeg ((ofNatClean (n+1)).toZNum)
theorem intCastEqCF (C:CastCert) (a:Int) : intCastClean a=ofIntClean a := by
 apply (zIntInjCF C.g _ _).mp
 cases a with
 | ofNat n => rfl
 | negSucc n =>
   change zInt (ZNum.zNeg (ofNatClean (n+1)).toZNum)=zInt (ofNatClean (n+1)).toZNumNeg
   cases ofNatClean (n+1) <;> rfl
theorem castNegCF (C:CastCert) (a:Int) : intCastClean (-a)=ZNum.zNeg (intCastClean a) := by
 rw [intCastEqCF C,intCastEqCF C,ofIntNegCF C]
theorem castToIntCF (C:CastCert) (a:Int) : zInt (intCastClean a)=a := by
 rw [intCastEqCF C,ofIntCF C]
theorem castFromIntCF (C:CastCert) (a:ZNum) : intCastClean (zInt a)=a := by
 rw [intCastEqCF C,ofIntInverseCF C]
end Peanlib.CheckedBinaryCast
namespace Peanlib.CheckedBinaryBits
open Peanlib.BinaryNat Peanlib.CheckedBinaryCompare Peanlib.CheckedBinaryDiv Peanlib.CheckedBinaryGcd Peanlib.CheckedBinaryCast Peanlib.ScopeListSum Peanlib.Compare

theorem divBit (C:CastCert) (a:Nat) (b:Bool) : (Nat.bit b a)/2=a ∧ (Nat.bit b a)%2=(if b then 1 else 0) := by
 cases b with
 | false =>
   have e := (nDivIff _ _ _ _).mp (C.g.sizeDiv a 0 ((nltIff _ _).mpr (by decide : (0:Nat)<2)))
   have h:= (nDivIff _ _ _ _).mpr ⟨Nat.mod_lt (a+a+0) (Nat.succ_pos 1),splitNat (Nat.succ_pos 1) (a+a+0)⟩
   have z:=(nAndIff Iff.rfl Iff.rfl).mp (C.g.bin.unique _ _ _ _ _ _ h ((nDivIff _ _ _ _).mpr e))
   rw [show Nat.bit false a=a+a+0 from C.double a]
   exact z
 | true =>
   have h:= (nDivIff _ _ _ _).mpr ⟨Nat.mod_lt (a+a+1) (Nat.succ_pos 1),splitNat (Nat.succ_pos 1) (a+a+1)⟩
   have z:=(nAndIff Iff.rfl Iff.rfl).mp (C.g.bin.unique _ _ _ _ _ _ h (C.g.sizeDiv a 1 ((nltIff _ _).mpr (by decide : (1:Nat)<2))))
   rw [show Nat.bit true a=a+a+1 from congrArg Nat.succ (C.double a)]
   exact z
theorem pShiftCF (C:CastCert) (n:Nat) (p:PosNum) : pVal (PosNum.shiftl p n)=Nat.shiftLeft (pVal p) n := by
 induction n generalizing p with
 | zero => rfl
 | succ n ih =>
   change pVal (PosNum.shiftl p.bit0 n)=Nat.shiftLeft (2*pVal p) n
   rw [ih]
   exact congrArg (fun a=>Nat.shiftLeft a n) (C.double _).symm
theorem nShiftCF (C:CastCert) (p:Num) (n:Nat) : nVal (Num.shiftl p n)=Nat.shiftLeft (nVal p) n := by
 cases p with
 | zero =>
   induction n with
   | zero => rfl
   | succ n ih => exact ih
 | pos p => exact pShiftCF C n p
theorem shiftLeftNext (C:CastCert) (a n:Nat) : Nat.shiftLeft a n.succ=Nat.shiftLeft a n+Nat.shiftLeft a n := by
 induction n generalizing a with
 | zero => exact C.double a
 | succ n ih => exact ih (2*a)
theorem pShiftNextCF (C:CastCert) (p:PosNum) (n:Nat) : PosNum.shiftl p n.succ=PosNum.bit0 (PosNum.shiftl p n) := by
 apply (pEqNatCF C _ _).mp
 rw [pShiftCF C]
 change Nat.shiftLeft (pVal p) n.succ=pVal (PosNum.shiftl p n)+pVal (PosNum.shiftl p n)
 rw [pShiftCF C,shiftLeftNext C]
theorem shiftRightStep (a n:Nat) : Nat.shiftRight (a/2) n=Nat.shiftRight a n.succ := by
 induction n with
 | zero => rfl
 | succ n ih => exact congrArg (·/2) ih
theorem zeroShiftRight (C:CastCert) (n:Nat) : Nat.shiftRight 0 n=0 := by
 induction n with
 | zero => rfl
 | succ n ih => exact (congrArg (·/2) ih).trans (divBit C 0 false).1
theorem pShiftrCF (C:CastCert) (n:Nat) (p:PosNum) : nVal (PosNum.shiftr p n)=Nat.shiftRight (pVal p) n := by
 induction n generalizing p with
 | zero => cases p <;> rfl
 | succ n ih =>
   cases p with
   | one =>
     change 0=Nat.shiftRight 1 n.succ
     rw [← shiftRightStep]
     change 0=Nat.shiftRight 0 n
     exact (zeroShiftRight C n).symm
   | bit0 p =>
     change nVal (PosNum.shiftr p n)=Nat.shiftRight (pVal p+pVal p) n.succ
     rw [ih,← shiftRightStep]
     have e:= (divBit C (pVal p) false).1
     change (2*pVal p)/2=pVal p at e
     rw [C.double _] at e
     rw [e]
   | bit1 p =>
     change nVal (PosNum.shiftr p n)=Nat.shiftRight (pVal p+pVal p+1) n.succ
     rw [ih,← shiftRightStep]
     have e:= (divBit C (pVal p) true).1
     change (2*pVal p+1)/2=pVal p at e
     rw [C.double _] at e
     rw [e]
theorem nShiftrCF (C:CastCert) (p:Num) (n:Nat) : nVal (Num.shiftr p n)=Nat.shiftRight (nVal p) n := by
 cases p with
 | zero => exact (zeroShiftRight C n).symm
 | pos p => exact pShiftrCF C n p

def cleanTest (a i:Nat) := cleanLand 1 (Nat.shiftRight a i) != 0
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let env ← getEnv
 let .ok true := Kernel.isDefEq env {} (mkConst ``Nat.testBit) (mkConst ``cleanTest) | throwError "testBit not definitionally clean"
 unless (← collectAxioms ``cleanTest).isEmpty do throwError "clean testBit leaks axioms"
theorem pTestCF (C:CastCert) (p:PosNum) (n:Nat) : PosNum.testBit p n=cleanTest (pVal p) n := by
 induction n generalizing p with
 | zero =>
   cases p with
   | one => rfl
   | bit0 a =>
     change false=(cleanLand 1 (pVal a+pVal a) != 0)
     rw [lowBit]
     have e:=(divBit C (pVal a) false).2
     change (2*pVal a)%2=0 at e
     rw [C.double _] at e
     rw [e];rfl
   | bit1 a =>
     change true=(cleanLand 1 (pVal a+pVal a+1) != 0)
     rw [lowBit]
     have e:=(divBit C (pVal a) true).2
     change (2*pVal a+1)%2=1 at e
     rw [C.double _] at e
     rw [e];rfl
 | succ n ih =>
   cases p with
   | one =>
     change false=(cleanLand 1 (Nat.shiftRight 1 n.succ) != 0)
     rw [← shiftRightStep]
     change false=(cleanLand 1 (Nat.shiftRight 0 n) != 0)
     rw [zeroShiftRight C]
     rfl
   | bit0 a =>
     change PosNum.testBit a n=(cleanLand 1 (Nat.shiftRight (pVal a+pVal a) n.succ) != 0)
     rw [← shiftRightStep]
     have e:=(divBit C (pVal a) false).1
     change (2*pVal a)/2=pVal a at e
     rw [C.double _] at e
     rw [e];exact ih a
   | bit1 a =>
     change PosNum.testBit a n=(cleanLand 1 (Nat.shiftRight (pVal a+pVal a+1) n.succ) != 0)
     rw [← shiftRightStep]
     have e:=(divBit C (pVal a) true).1
     change (2*pVal a+1)/2=pVal a at e
     rw [C.double _] at e
     rw [e];exact ih a
theorem nTestCF (C:CastCert) (p:Num) (n:Nat) : Num.testBit p n=cleanTest (nVal p) n := by
 cases p with
 | zero => change false=(cleanLand 1 (Nat.shiftRight 0 n) != 0);rw [zeroShiftRight C];rfl
 | pos p => exact pTestCF C p n
abbrev BGo (g:Bool→Bool→Bool) (f a b:Nat) (h:a<f) := WellFounded.Nat.fix.go bitPairMeasure (cleanBitwiseStep g) f ⟨a,b⟩ h

theorem goZeroL (g:Bool→Bool→Bool) (f b:Nat) (h:0<f) : BGo g f 0 b h=if g false true=true then b else 0 := by
 cases f with
 | zero => exact False.elim (Nat.not_lt_zero _ h)
 | succ f => rfl
theorem goZeroR (g:Bool→Bool→Bool) (f a:Nat) (h:a<f) : BGo g f a 0 h=if g true false=true then a else 0 := by
 cases f with
 | zero => exact False.elim (Nat.not_lt_zero _ h)
 | succ f =>
   cases a with
   | zero => rw [goZeroL];cases g false true <;> cases g true false <;> rfl
   | succ a => rfl
theorem goPos (g:Bool→Bool→Bool) (f a b:Nat) (h:a<f+1) (ha:a≠0) (hb:b≠0) :
 BGo g (f+1) a b h = if g (decide (a%2=1)) (decide (b%2=1))=true then
   (BGo g f (a/2) (b/2) (Nat.lt_of_lt_of_le (digitDecrease (Nat.le_refl 2) (Nat.pos_of_ne_zero ha)) (Nat.le_of_lt_succ h))) * 2 + 1 else
   (BGo g f (a/2) (b/2) (Nat.lt_of_lt_of_le (digitDecrease (Nat.le_refl 2) (Nat.pos_of_ne_zero ha)) (Nat.le_of_lt_succ h))) * 2 := by
 let v:=BGo g f (a/2) (b/2) (Nat.lt_of_lt_of_le (digitDecrease (Nat.le_refl 2) (Nat.pos_of_ne_zero ha)) (Nat.le_of_lt_succ h))
 change (if ha':a=0 then if g false true=true then b else 0 else if b=0 then if g true false=true then a else 0 else if g (decide (a%2=1)) (decide (b%2=1))=true then _ else _) = _
 rw [dif_neg ha,if_neg hb]
 change (if g (decide (a%2=1)) (decide (b%2=1))=true then v+v+1 else v+v) = if g (decide (a%2=1)) (decide (b%2=1))=true then v*2+1 else v*2
 cases g (decide (a%2=1)) (decide (b%2=1)) <;> rw [show v*2=v+v from (Nat.mul_succ v 1).trans (congrArg (·+v) (Nat.mul_one v))]
theorem goCongr (g:Bool→Bool→Bool) : ∀ f k a b (hf:a<f) (hk:a<k), BGo g f a b hf=BGo g k a b hk := by
 intro f
 induction f with
 | zero => intro k a b hf hk;exact False.elim (Nat.not_lt_zero _ hf)
 | succ f ih =>
   intro k a b hf hk
   cases k with
   | zero => exact False.elim (Nat.not_lt_zero _ hk)
   | succ k =>
     by_cases ha:a=0
     · subst a;rw [goZeroL,goZeroL]
     · by_cases hb:b=0
       · subst b;rw [goZeroR,goZeroR]
       · rw [goPos g f a b hf ha hb,goPos g k a b hk ha hb]
         rw [ih k (a/2) (b/2)]
theorem cleanAsGo (g:Bool→Bool→Bool) (a b:Nat) : cleanNatBitwise g a b=BGo g (a+1) a b (Nat.lt_succ_self _) := by
 unfold cleanNatBitwise WellFounded.Nat.fix
 apply goCongr
theorem cleanZeroL (g:Bool→Bool→Bool) (b:Nat) : cleanNatBitwise g 0 b=if g false true=true then b else 0 := (cleanAsGo g 0 b).trans (goZeroL g 1 b (Nat.zero_lt_one))
theorem cleanZeroR (g:Bool→Bool→Bool) (a:Nat) : cleanNatBitwise g a 0=if g true false=true then a else 0 := (cleanAsGo g a 0).trans (goZeroR g a.succ a (Nat.lt_succ_self _))
theorem cleanStep (g:Bool→Bool→Bool) (a b:Nat) (ha:a≠0) (hb:b≠0) : cleanNatBitwise g a b = Nat.bit (g (decide (a%2=1)) (decide (b%2=1))) (cleanNatBitwise g (a/2) (b/2)) := by
 rw [cleanAsGo g a b,goPos g a a b _ ha hb]
 rw [goCongr g a ((a/2)+1) (a/2) (b/2),← cleanAsGo]
 unfold Nat.bit
 cases g (decide (a%2=1)) (decide (b%2=1)) <;> rw [Nat.mul_comm] <;> rfl
 exact Nat.lt_succ_self _
theorem cleanPositiveBits (C:CastCert) (g:Bool→Bool→Bool) (a b:Nat) (e f:Bool) (ha:Nat.bit e a≠0) (hb:Nat.bit f b≠0) :
 cleanNatBitwise g (Nat.bit e a) (Nat.bit f b)=Nat.bit (g e f) (cleanNatBitwise g a b) := by
 rw [cleanStep g _ _ ha hb,(divBit C a e).1,(divBit C b f).1,(divBit C a e).2,(divBit C b f).2]
 cases e <;> cases f <;> rfl

theorem sparse5One : Peanlib.CheckedBinaryCompare.cleanHasNotBit 5 1 := by intro h;change 0=1 at h;exact Nat.noConfusion h
noncomputable def pSparse5 {motive:PosNum→Sort u} (x:PosNum) (one:motive .one) (bit0:∀ a,motive (.bit0 a)) : ((h:Peanlib.CheckedBinaryCompare.cleanHasNotBit 5 (PosNum.ctorIdx x))→motive x)→motive x :=
 PosNum.rec (motive:=fun t=>((h:Peanlib.CheckedBinaryCompare.cleanHasNotBit 5 (PosNum.ctorIdx t))→motive t)→motive t)
   (fun _=>one) (fun a _ e=>e sparse5One) (fun a _ _=>bit0 a) x
theorem sparse4Zero : Peanlib.CheckedBinaryCompare.cleanHasNotBit 4 0 := by intro h;change 0=1 at h;exact Nat.noConfusion h
theorem sparse4One : Peanlib.CheckedBinaryCompare.cleanHasNotBit 4 1 := by intro h;change 0=1 at h;exact Nat.noConfusion h
noncomputable def pSparse4 {motive:PosNum→Sort u} (x:PosNum) (bit0:∀ a,motive (.bit0 a)) : ((h:Peanlib.CheckedBinaryCompare.cleanHasNotBit 4 (PosNum.ctorIdx x))→motive x)→motive x :=
 PosNum.rec (motive:=fun t=>((h:Peanlib.CheckedBinaryCompare.cleanHasNotBit 4 (PosNum.ctorIdx t))→motive t)→motive t)
   (fun e=>e sparse4Zero) (fun a _ e=>e sparse4One) (fun a _ _=>bit0 a) x
abbrev BP (x:PosNum) := @PosNum.below.{1} (fun _=>PosNum→PosNum) x
abbrev BN (x:PosNum) := @PosNum.below.{1} (fun _=>PosNum→Num) x
noncomputable def pLorStep (x:PosNum) (f:BP x) (y:PosNum) : PosNum :=
 (PosNum.casesOn (motive:=fun x=>BP x→PosNum) x
  (pSparse5 (motive:=fun _=>BP .one→PosNum) y (fun _=>.one) (fun a _=>.bit1 a) (fun _ _=>y))
  (fun a=>PosNum.casesOn (motive:=fun _=>BP (.bit1 a)→PosNum) y (fun _=>.bit1 a) (fun b h=>.bit1 (h.1 b)) (fun b h=>.bit1 (h.1 b)))
  (fun a=>PosNum.casesOn (motive:=fun _=>BP (.bit0 a)→PosNum) y (fun _=>.bit1 a) (fun b h=>.bit1 (h.1 b)) (fun b h=>.bit0 (h.1 b)))) f
noncomputable def pLandStep (x:PosNum) (f:BN x) (y:PosNum) : Num :=
 (PosNum.casesOn (motive:=fun x=>BN x→Num) x
  (pSparse5 (motive:=fun _=>BN .one→Num) y (fun _=>1) (fun _ _=>0) (fun _ _=>1))
  (fun a=>PosNum.casesOn (motive:=fun _=>BN (.bit1 a)→Num) y (fun _=>1) (fun b h=>Num.bit1 (h.1 b)) (fun b h=>Num.bit0 (h.1 b)))
  (fun a=>PosNum.casesOn (motive:=fun _=>BN (.bit0 a)→Num) y (fun _=>0) (fun b h=>Num.bit0 (h.1 b)) (fun b h=>Num.bit0 (h.1 b)))) f
noncomputable def pLdiffStep (x:PosNum) (f:BN x) (y:PosNum) : Num :=
 (PosNum.casesOn (motive:=fun x=>BN x→Num) x
  (pSparse4 (motive:=fun _=>BN .one→Num) y (fun _ _=>1) (fun _ _=>0))
  (fun a=>PosNum.casesOn (motive:=fun _=>BN (.bit1 a)→Num) y (fun _=>.pos (.bit0 a)) (fun b h=>Num.bit0 (h.1 b)) (fun b h=>Num.bit1 (h.1 b)))
  (fun a=>PosNum.casesOn (motive:=fun _=>BN (.bit0 a)→Num) y (fun _=>.pos (.bit0 a)) (fun b h=>Num.bit0 (h.1 b)) (fun b h=>Num.bit0 (h.1 b)))) f
noncomputable def pLorClean (a b:PosNum) : PosNum := @PosNum.brecOn.{1} (fun _=>PosNum→PosNum) a pLorStep b
noncomputable def pLandClean (a b:PosNum) : Num := @PosNum.brecOn.{1} (fun _=>PosNum→Num) a pLandStep b
noncomputable def pLdiffClean (a b:PosNum) : Num := @PosNum.brecOn.{1} (fun _=>PosNum→Num) a pLdiffStep b
noncomputable def nLorClean (a b:Num) : Num := Num.casesOn (motive:=fun _=>Num) a b (fun a=>Num.casesOn (motive:=fun _=>Num) b (.pos a) (fun b=>.pos (pLorClean a b)))
noncomputable def nLandClean (a b:Num) : Num := Num.casesOn (motive:=fun _=>Num) a .zero (fun a=>Num.casesOn (motive:=fun _=>Num) b .zero (fun b=>pLandClean a b))
noncomputable def nLdiffClean (a b:Num) : Num := Num.casesOn (motive:=fun _=>Num) a .zero (fun a=>Num.casesOn (motive:=fun _=>Num) b (.pos a) (fun b=>pLdiffClean a b))
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let env ← getEnv
 for (raw,saved) in [(``PosNum.lor,``pLorClean),(``PosNum.land,``pLandClean),(``PosNum.ldiff,``pLdiffClean),(``Num.lor,``nLorClean),(``Num.land,``nLandClean),(``Num.ldiff,``nLdiffClean)] do
   let .ok true := Kernel.isDefEq env {} (mkConst raw) (mkConst saved) | throwError "raw bitwise operation not definitionally clean: {raw}"
   unless (← collectAxioms saved).isEmpty do throwError "bitwise operation leaks axioms: {saved}"
   pure ()
theorem condVal (b:Bool) (n:Num) : nVal (cond b n 0)=if b=true then nVal n else 0 := by cases b <;> rfl
theorem bitNonzero (C:CastCert) (b:Bool) (p:PosNum) : Nat.bit b (pVal p)≠0 := by
 rw [← pBitCF C b p]
 exact Nat.ne_of_gt (pPosCF C (PosNum.bit b p))
theorem pBitwiseCF (C:CastCert) (g:Bool→Bool→Bool) (p:PosNum→PosNum→Num)
 (p11:p .one .one=cond (g true true) 1 0)
 (p1b:∀ b n,p .one (PosNum.bit b n)=Num.bit (g true b) (cond (g false true) (.pos n) 0))
 (pb1:∀ a m,p (PosNum.bit a m) .one=Num.bit (g a true) (cond (g true false) (.pos m) 0))
 (pbb:∀ a b m n,p (PosNum.bit a m) (PosNum.bit b n)=Num.bit (g a b) (p m n)) :
 ∀ a b:PosNum, nVal (p a b)=cleanNatBitwise g (pVal a) (pVal b) := by
 intro a
 induction a with
 | one =>
   intro b
   cases b with
   | one =>
     change nVal (p .one .one)=cleanNatBitwise g (Nat.bit true 0) (Nat.bit true 0)
     rw [cleanPositiveBits C g 0 0 true true (by decide) (by decide),cleanZeroL,p11]
     cases g false true <;> cases g true true <;> rfl
   | bit0 b =>
     change nVal (p .one (PosNum.bit false b))=cleanNatBitwise g (Nat.bit true 0) (pVal (PosNum.bit false b))
     rw [p1b,nBitCF C,pBitCF C]
     rw [cleanPositiveBits C g 0 _ true false (by decide) (bitNonzero C false b),cleanZeroL,condVal]
     cases g false true <;> rfl
   | bit1 b =>
     change nVal (p .one (PosNum.bit true b))=cleanNatBitwise g (Nat.bit true 0) (pVal (PosNum.bit true b))
     rw [p1b,nBitCF C,pBitCF C]
     rw [cleanPositiveBits C g 0 _ true true (by decide) (bitNonzero C true b),cleanZeroL,condVal]
     cases g false true <;> rfl
 | bit0 a ih =>
   intro b
   cases b with
   | one =>
     change nVal (p (PosNum.bit false a) .one)=cleanNatBitwise g (pVal (PosNum.bit false a)) (Nat.bit true 0)
     rw [pb1,nBitCF C,pBitCF C]
     rw [cleanPositiveBits C g _ 0 false true (bitNonzero C false a) (by decide),cleanZeroR,condVal]
     cases g true false <;> rfl
   | bit0 b =>
     change nVal (p (PosNum.bit false a) (PosNum.bit false b))=cleanNatBitwise g (pVal (PosNum.bit false a)) (pVal (PosNum.bit false b))
     rw [pbb,nBitCF C,pBitCF C,pBitCF C,cleanPositiveBits C g _ _ false false (bitNonzero C false a) (bitNonzero C false b),ih]
   | bit1 b =>
     change nVal (p (PosNum.bit false a) (PosNum.bit true b))=cleanNatBitwise g (pVal (PosNum.bit false a)) (pVal (PosNum.bit true b))
     rw [pbb,nBitCF C,pBitCF C,pBitCF C,cleanPositiveBits C g _ _ false true (bitNonzero C false a) (bitNonzero C true b),ih]
 | bit1 a ih =>
   intro b
   cases b with
   | one =>
     change nVal (p (PosNum.bit true a) .one)=cleanNatBitwise g (pVal (PosNum.bit true a)) (Nat.bit true 0)
     rw [pb1,nBitCF C,pBitCF C]
     rw [cleanPositiveBits C g _ 0 true true (bitNonzero C true a) (by decide),cleanZeroR,condVal]
     cases g true false <;> rfl
   | bit0 b =>
     change nVal (p (PosNum.bit true a) (PosNum.bit false b))=cleanNatBitwise g (pVal (PosNum.bit true a)) (pVal (PosNum.bit false b))
     rw [pbb,nBitCF C,pBitCF C,pBitCF C,cleanPositiveBits C g _ _ true false (bitNonzero C true a) (bitNonzero C false b),ih]
   | bit1 b =>
     change nVal (p (PosNum.bit true a) (PosNum.bit true b))=cleanNatBitwise g (pVal (PosNum.bit true a)) (pVal (PosNum.bit true b))
     rw [pbb,nBitCF C,pBitCF C,pBitCF C,cleanPositiveBits C g _ _ true true (bitNonzero C true a) (bitNonzero C true b),ih]

theorem lorCF (C:CastCert) (a b:Num) : nVal (nLorClean a b)=cleanNatBitwise or (nVal a) (nVal b) := by
 cases a with
 | zero => exact (cleanZeroL or (nVal b)).symm
 | pos a => cases b with
   | zero => exact (cleanZeroR or (pVal a)).symm
   | pos b =>
     exact pBitwiseCF C or (fun a b=>Num.pos (pLorClean a b)) rfl
       (fun d n=>by cases d <;> rfl) (fun d n=>by cases d <;> rfl) (fun d e m n=>by cases d <;> cases e <;> rfl) a b
theorem landCF (C:CastCert) (a b:Num) : nVal (nLandClean a b)=cleanNatBitwise and (nVal a) (nVal b) := by
 cases a with
 | zero => exact (cleanZeroL and (nVal b)).symm
 | pos a => cases b with
   | zero => exact (cleanZeroR and (pVal a)).symm
   | pos b =>
     exact pBitwiseCF C and pLandClean rfl
       (fun d n=>by cases d <;> rfl) (fun d n=>by cases d <;> rfl) (fun d e m n=>by cases d <;> cases e <;> rfl) a b
def diffBool (a b:Bool) := a && !b
theorem ldiffCF (C:CastCert) (a b:Num) : nVal (nLdiffClean a b)=cleanNatBitwise diffBool (nVal a) (nVal b) := by
 cases a with
 | zero => exact (cleanZeroL diffBool (nVal b)).symm
 | pos a => cases b with
   | zero => exact (cleanZeroR diffBool (pVal a)).symm
   | pos b =>
     exact pBitwiseCF C diffBool pLdiffClean rfl
       (fun d n=>by cases d <;> rfl) (fun d n=>by cases d <;> rfl) (fun d e m n=>by cases d <;> cases e <;> rfl) a b
theorem xorCF (C:CastCert) (a b:Num) : nVal (Num.lxor a b)=cleanNatBitwise xor (nVal a) (nVal b) := by
 cases a with
 | zero => exact (cleanZeroL xor (nVal b)).symm
 | pos a => cases b with
   | zero => exact (cleanZeroR xor (pVal a)).symm
   | pos b =>
     exact pBitwiseCF C xor PosNum.lxor rfl
       (fun d n=>by cases d <;> rfl) (fun d n=>by cases d <;> rfl) (fun d e m n=>by cases d <;> cases e <;> rfl) a b
end Peanlib.CheckedBinaryBits
namespace Peanlib.ScopeListSum
open Peanlib.BinaryNat Peanlib.CheckedBinaryDiv Peanlib.CheckedBinaryCompare Peanlib.CheckedBinaryGcd Peanlib.Compare Peanlib.BitView Peanlib.CheckedBinaryCast Peanlib.CheckedBinaryBits

theorem residualBitwiseCF (C:CastCert) {f : Num → Num → Num} {g : Bool → Bool → Bool}
    (p : PosNum → PosNum → Num)
    (_gff : g false false = false) (f00 : f 0 0 = 0)
    (f0n : ∀ n, f 0 (.pos n) = cond (g false true) (.pos n) 0)
    (fn0 : ∀ n, f (.pos n) 0 = cond (g true false) (.pos n) 0)
    (fnn : ∀ m n, f (.pos m) (.pos n) = p m n) (p11 : p 1 1 = cond (g true true) 1 0)
    (p1b : ∀ b n, p 1 (PosNum.bit b n) = Num.bit (g true b) (cond (g false true) (.pos n) 0))
    (pb1 : ∀ a m, p (PosNum.bit a m) 1 = Num.bit (g a true) (cond (g true false) (.pos m) 0))
    (pbb : ∀ a b m n, p (PosNum.bit a m) (PosNum.bit b n) = Num.bit (g a b) (p m n)) :
    ∀ m n : Num, nVal (f m n) = cleanNatBitwise g (nVal m) (nVal n) := by
  intro m n
  cases m with
  | zero =>
    cases n with
    | zero =>
      change nVal (f 0 0)=cleanNatBitwise g 0 0
      rw [f00,cleanZeroL]
      cases g false true <;> rfl
    | pos n =>
      change nVal (f 0 (.pos n))=cleanNatBitwise g 0 (pVal n)
      rw [f0n,cleanZeroL,condVal]
      rfl
  | pos m =>
    cases n with
    | zero =>
      change nVal (f (.pos m) 0)=cleanNatBitwise g (pVal m) 0
      rw [fn0,cleanZeroR,condVal]
      rfl
    | pos n =>
      change nVal (f (.pos m) (.pos n))=cleanNatBitwise g (pVal m) (pVal n)
      rw [fnn]
      exact pBitwiseCF C g p p11 p1b pb1 pbb m n

theorem residualMemOfZCF (C:CastCert) (m:Num) (n:ZNum) : m∈Num.ofZNum' n ↔ n=Num.toZNum m := by
  constructor
  · intro hm
    change Num.ofZNum' n=some m at hm
    have he:Int.toNat? (zInt n)=some (nVal m):=(ofZNumOptCF C n).symm.trans (congrArg (Option.map nVal) hm)
    apply (zIntInjCF C.g _ _).mp
    rw [zToVal]
    cases hv:zInt n with
    | ofNat k =>
      rw [hv] at he
      exact congrArg Int.ofNat (Option.some.inj he)
    | negSucc k =>
      rw [hv] at he
      cases he
  · intro hn
    subst n
    cases m <;> rfl
end Peanlib.ScopeListSum
open Peanlib.BinaryNat Peanlib.CheckedBinaryDiv Peanlib.CheckedBinaryCompare Peanlib.CheckedBinaryGcd Peanlib.Compare Peanlib.BitView Peanlib.CheckedBinaryCast Peanlib.CheckedBinaryBits

namespace Peanlib.ScopeListSum
theorem scopeExact_num_residual_f9da23c486de4bb1 : ∀ {f:Num→Num→Num} {g:Bool→Bool→Bool} (p:PosNum→PosNum→Num),g false false=false→f 0 0=0→(∀ n,f 0 (.pos n)=cond (g false true) (.pos n) 0)→(∀ n,f (.pos n) 0=cond (g true false) (.pos n) 0)→(∀ m n,f (.pos m) (.pos n)=p m n)→p 1 1=cond (g true true) 1 0→(∀ b n,p 1 (PosNum.bit b n)=Num.bit (g true b) (cond (g false true) (.pos n) 0))→(∀ a m,p (PosNum.bit a m) 1=Num.bit (g a true) (cond (g true false) (.pos m) 0))→(∀ a b m n,p (PosNum.bit a m) (PosNum.bit b n)=Num.bit (g a b) (p m n))→∀ m n:Num,nVal (f m n)=cleanNatBitwise g (nVal m) (nVal n) := by
  intro f g p gff f00 f0n fn0 fnn p11 p1b pb1 pbb
  have B : BinaryCert := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro a b p n e f P N h k
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun claim _=>no (claim a b p n e f P N h k))
    · intro a b p h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun claim _=>claim a b p h no))
    · intro a b n h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun claim _=>claim a b n h no)))
    · intro a d q r h hr no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun claim _=>claim a d q r h hr no))))
    · intro a d q r t h hr he no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun claim _=>claim a d q r t h hr he no)))))
    · intro a d q r e hr he hb no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun claim _=>claim a d q r e hr he hb no))))))
    · intro a d hp no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun claim _=>claim a d hp no)))))))
    · intro a d q r p z h k no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun claim _=>claim a d q r p z h k no))))))))
    · intro a b h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun claim _=>no (claim a b h))))))))))
    · intro d a no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun claim _=>claim d a no))))))))))
    · intro a no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun claim _=>claim a no)))))))))))
    · intro a no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun claim _=>claim a no))))))))))))
    · intro a p h hp
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun claim _=>no (claim a p h hp))))))))))))))
  have K : CmpCert := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro a b e f h he hf no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun claim _=>claim a b e f h he hf no))))))))))))))
    · intro a b e f h hef no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun claim _=>claim a b e f h hef no)))))))))))))))
    · intro a e h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun claim _=>claim a e h no))))))))))))))))
    · intro a b h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun claim _=>claim a b h no)))))))))))))))))
    · intro a b h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun claim _=>claim a b h no))))))))))))))))))
    · intro a b no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun claim _=>claim a b no)))))))))))))))))))
  have G : GcdCert := by
    refine ⟨B,K,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro a e he no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun claim _=>claim a e he no))))))))))))))))))))
    · intro a p e ha he no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun claim _=>claim a p e ha he no)))))))))))))))))))))
    · intro a b p q ha hb no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun claim _=>claim a b p q ha hb no))))))))))))))))))))))
    · intro a b hab h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun claim _=>no (claim a b hab h))))))))))))))))))))))))
    · intro a b p q r ha hab hr hsplit hbound no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun claim _=>claim a b p q r ha hab hr hsplit hbound no))))))))))))))))))))))))
    · intro a b q r g hr hsplit hg no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun claim _=>claim a b q r g hr hsplit hg no)))))))))))))))))))))))))
    · intro b no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun claim _=>claim b no))))))))))))))))))))))))))
    · intro a b g hg no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun claim _=>claim a b g hg no)))))))))))))))))))))))))))
    · intro b n no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun claim _=>claim b n no))))))))))))))))))))))))))))
    · intro a n m x y ha hnm hx hy no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun claim _=>claim a n m x y ha hnm hx hy no)))))))))))))))))))))))))))))
    · intro a n x hx m y hy no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun claim _=>claim a n x hx m y hy no))))))))))))))))))))))))))))))
  have C : CastCert := by
    refine ⟨G,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro a
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun claim _=>no (claim a))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun claim _=>no (claim a b)))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun claim _=>no (claim a b))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun claim _=>no (claim a b)))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun claim _=>no (claim a b))))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun _ t34=>t34 (fun claim _=>no (claim a b)))))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun _ t34=>t34 (fun _ t35=>t35 (fun claim _=>no (claim a b))))))))))))))))))))))))))))))))))))))
    · intro a
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun _ t34=>t34 (fun _ t35=>t35 (fun _ claim=>no (claim a))))))))))))))))))))))))))))))))))))))
  exact residualBitwiseCF C p gff f00 f0n fn0 fnn p11 p1b pb1 pbb

theorem scopeExact_num_residual_8a03988afe30b6c5 : ∀ {m:Num} {n:ZNum},m∈Num.ofZNum' n↔n=Num.toZNum m := by
  intro m n
  have B : BinaryCert := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro a b p n e f P N h k
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun claim _=>no (claim a b p n e f P N h k))
    · intro a b p h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun claim _=>claim a b p h no))
    · intro a b n h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun claim _=>claim a b n h no)))
    · intro a d q r h hr no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun claim _=>claim a d q r h hr no))))
    · intro a d q r t h hr he no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun claim _=>claim a d q r t h hr he no)))))
    · intro a d q r e hr he hb no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun claim _=>claim a d q r e hr he hb no))))))
    · intro a d hp no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun claim _=>claim a d hp no)))))))
    · intro a d q r p z h k no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun claim _=>claim a d q r p z h k no))))))))
    · intro a b h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun claim _=>no (claim a b h))))))))))
    · intro d a no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun claim _=>claim d a no))))))))))
    · intro a no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun claim _=>claim a no)))))))))))
    · intro a no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun claim _=>claim a no))))))))))))
    · intro a p h hp
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun claim _=>no (claim a p h hp))))))))))))))
  have K : CmpCert := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro a b e f h he hf no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun claim _=>claim a b e f h he hf no))))))))))))))
    · intro a b e f h hef no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun claim _=>claim a b e f h hef no)))))))))))))))
    · intro a e h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun claim _=>claim a e h no))))))))))))))))
    · intro a b h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun claim _=>claim a b h no)))))))))))))))))
    · intro a b h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun claim _=>claim a b h no))))))))))))))))))
    · intro a b no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun claim _=>claim a b no)))))))))))))))))))
  have G : GcdCert := by
    refine ⟨B,K,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro a e he no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun claim _=>claim a e he no))))))))))))))))))))
    · intro a p e ha he no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun claim _=>claim a p e ha he no)))))))))))))))))))))
    · intro a b p q ha hb no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun claim _=>claim a b p q ha hb no))))))))))))))))))))))
    · intro a b hab h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun claim _=>no (claim a b hab h))))))))))))))))))))))))
    · intro a b p q r ha hab hr hsplit hbound no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun claim _=>claim a b p q r ha hab hr hsplit hbound no))))))))))))))))))))))))
    · intro a b q r g hr hsplit hg no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun claim _=>claim a b q r g hr hsplit hg no)))))))))))))))))))))))))
    · intro b no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun claim _=>claim b no))))))))))))))))))))))))))
    · intro a b g hg no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun claim _=>claim a b g hg no)))))))))))))))))))))))))))
    · intro b n no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun claim _=>claim b n no))))))))))))))))))))))))))))
    · intro a n m x y ha hnm hx hy no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun claim _=>claim a n m x y ha hnm hx hy no)))))))))))))))))))))))))))))
    · intro a n x hx m y hy no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun claim _=>claim a n x hx m y hy no))))))))))))))))))))))))))))))
  have C : CastCert := by
    refine ⟨G,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro a
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun claim _=>no (claim a))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun claim _=>no (claim a b)))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun claim _=>no (claim a b))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun claim _=>no (claim a b)))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun claim _=>no (claim a b))))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun _ t34=>t34 (fun claim _=>no (claim a b)))))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun _ t34=>t34 (fun _ t35=>t35 (fun claim _=>no (claim a b))))))))))))))))))))))))))))))))))))))
    · intro a
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun _ t34=>t34 (fun _ t35=>t35 (fun _ claim=>no (claim a))))))))))))))))))))))))))))))))))))))
  exact residualMemOfZCF C m n

theorem scopeExact_num_residual_2948f8c73e795c1a : ∀ n:ZNum,ZNum.add 0 n=n := by
  intro n
  have B : BinaryCert := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro a b p n e f P N h k
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun claim _=>no (claim a b p n e f P N h k))
    · intro a b p h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun claim _=>claim a b p h no))
    · intro a b n h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun claim _=>claim a b n h no)))
    · intro a d q r h hr no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun claim _=>claim a d q r h hr no))))
    · intro a d q r t h hr he no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun claim _=>claim a d q r t h hr he no)))))
    · intro a d q r e hr he hb no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun claim _=>claim a d q r e hr he hb no))))))
    · intro a d hp no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun claim _=>claim a d hp no)))))))
    · intro a d q r p z h k no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun claim _=>claim a d q r p z h k no))))))))
    · intro a b h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun claim _=>no (claim a b h))))))))))
    · intro d a no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun claim _=>claim d a no))))))))))
    · intro a no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun claim _=>claim a no)))))))))))
    · intro a no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun claim _=>claim a no))))))))))))
    · intro a p h hp
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun claim _=>no (claim a p h hp))))))))))))))
  have K : CmpCert := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro a b e f h he hf no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun claim _=>claim a b e f h he hf no))))))))))))))
    · intro a b e f h hef no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun claim _=>claim a b e f h hef no)))))))))))))))
    · intro a e h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun claim _=>claim a e h no))))))))))))))))
    · intro a b h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun claim _=>claim a b h no)))))))))))))))))
    · intro a b h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun claim _=>claim a b h no))))))))))))))))))
    · intro a b no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun claim _=>claim a b no)))))))))))))))))))
  have G : GcdCert := by
    refine ⟨B,K,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro a e he no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun claim _=>claim a e he no))))))))))))))))))))
    · intro a p e ha he no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun claim _=>claim a p e ha he no)))))))))))))))))))))
    · intro a b p q ha hb no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun claim _=>claim a b p q ha hb no))))))))))))))))))))))
    · intro a b hab h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun claim _=>no (claim a b hab h))))))))))))))))))))))))
    · intro a b p q r ha hab hr hsplit hbound no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun claim _=>claim a b p q r ha hab hr hsplit hbound no))))))))))))))))))))))))
    · intro a b q r g hr hsplit hg no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun claim _=>claim a b q r g hr hsplit hg no)))))))))))))))))))))))))
    · intro b no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun claim _=>claim b no))))))))))))))))))))))))))
    · intro a b g hg no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun claim _=>claim a b g hg no)))))))))))))))))))))))))))
    · intro b n no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun claim _=>claim b n no))))))))))))))))))))))))))))
    · intro a n m x y ha hnm hx hy no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun claim _=>claim a n m x y ha hnm hx hy no)))))))))))))))))))))))))))))
    · intro a n x hx m y hy no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun claim _=>claim a n x hx m y hy no))))))))))))))))))))))))))))))
  have C : CastCert := by
    refine ⟨G,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro a
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun claim _=>no (claim a))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun claim _=>no (claim a b)))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun claim _=>no (claim a b))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun claim _=>no (claim a b)))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun claim _=>no (claim a b))))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun _ t34=>t34 (fun claim _=>no (claim a b)))))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun _ t34=>t34 (fun _ t35=>t35 (fun claim _=>no (claim a b))))))))))))))))))))))))))))))))))))))
    · intro a
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun _ t34=>t34 (fun _ t35=>t35 (fun _ claim=>no (claim a))))))))))))))))))))))))))))))))))))))
  apply (zIntInjCF C.g _ _).mp
  rw [zAddCF C,zIntVal 0,zIntVal n,← Peanlib.CheckedQuad.Difference.add]
  change Peanlib.CheckedQuad.Difference.value (0+Peanlib.CheckedBinaryCompare.zP n) (0+Peanlib.CheckedBinaryCompare.zN n)=Peanlib.CheckedQuad.Difference.value (Peanlib.CheckedBinaryCompare.zP n) (Peanlib.CheckedBinaryCompare.zN n)
  rw [Nat.zero_add,Nat.zero_add]

theorem scopeExact_num_residual_6a3db2d1a968be16 : ∀ a b:ZNum,ZNum.mul a b=ZNum.mul b a := by
  intro a b
  have B : BinaryCert := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro a b p n e f P N h k
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun claim _=>no (claim a b p n e f P N h k))
    · intro a b p h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun claim _=>claim a b p h no))
    · intro a b n h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun claim _=>claim a b n h no)))
    · intro a d q r h hr no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun claim _=>claim a d q r h hr no))))
    · intro a d q r t h hr he no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun claim _=>claim a d q r t h hr he no)))))
    · intro a d q r e hr he hb no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun claim _=>claim a d q r e hr he hb no))))))
    · intro a d hp no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun claim _=>claim a d hp no)))))))
    · intro a d q r p z h k no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun claim _=>claim a d q r p z h k no))))))))
    · intro a b h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun claim _=>no (claim a b h))))))))))
    · intro d a no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun claim _=>claim d a no))))))))))
    · intro a no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun claim _=>claim a no)))))))))))
    · intro a no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun claim _=>claim a no))))))))))))
    · intro a p h hp
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun claim _=>no (claim a p h hp))))))))))))))
  have K : CmpCert := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro a b e f h he hf no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun claim _=>claim a b e f h he hf no))))))))))))))
    · intro a b e f h hef no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun claim _=>claim a b e f h hef no)))))))))))))))
    · intro a e h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun claim _=>claim a e h no))))))))))))))))
    · intro a b h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun claim _=>claim a b h no)))))))))))))))))
    · intro a b h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun claim _=>claim a b h no))))))))))))))))))
    · intro a b no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun claim _=>claim a b no)))))))))))))))))))
  have G : GcdCert := by
    refine ⟨B,K,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro a e he no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun claim _=>claim a e he no))))))))))))))))))))
    · intro a p e ha he no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun claim _=>claim a p e ha he no)))))))))))))))))))))
    · intro a b p q ha hb no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun claim _=>claim a b p q ha hb no))))))))))))))))))))))
    · intro a b hab h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun claim _=>no (claim a b hab h))))))))))))))))))))))))
    · intro a b p q r ha hab hr hsplit hbound no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun claim _=>claim a b p q r ha hab hr hsplit hbound no))))))))))))))))))))))))
    · intro a b q r g hr hsplit hg no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun claim _=>claim a b q r g hr hsplit hg no)))))))))))))))))))))))))
    · intro b no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun claim _=>claim b no))))))))))))))))))))))))))
    · intro a b g hg no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun claim _=>claim a b g hg no)))))))))))))))))))))))))))
    · intro b n no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun claim _=>claim b n no))))))))))))))))))))))))))))
    · intro a n m x y ha hnm hx hy no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun claim _=>claim a n m x y ha hnm hx hy no)))))))))))))))))))))))))))))
    · intro a n x hx m y hy no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun claim _=>claim a n x hx m y hy no))))))))))))))))))))))))))))))
  have C : CastCert := by
    refine ⟨G,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro a
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun claim _=>no (claim a))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun claim _=>no (claim a b)))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun claim _=>no (claim a b))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun claim _=>no (claim a b)))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun claim _=>no (claim a b))))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun _ t34=>t34 (fun claim _=>no (claim a b)))))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun _ t34=>t34 (fun _ t35=>t35 (fun claim _=>no (claim a b))))))))))))))))))))))))))))))))))))))
    · intro a
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun _ t34=>t34 (fun _ t35=>t35 (fun _ claim=>no (claim a))))))))))))))))))))))))))))))))))))))
  apply (zIntInjCF C.g _ _).mp
  rw [zMulCF C,zMulCF C,zIntVal a,zIntVal b,← Peanlib.CheckedQuad.Difference.mul,← Peanlib.CheckedQuad.Difference.mul]
  congr 1
  · rw [Nat.mul_comm (Peanlib.CheckedBinaryCompare.zP a),Nat.mul_comm (Peanlib.CheckedBinaryCompare.zN a)]
  · rw [Nat.mul_comm (Peanlib.CheckedBinaryCompare.zN a),Nat.mul_comm (Peanlib.CheckedBinaryCompare.zP a),Nat.add_comm]

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_num_residual_f9da23c486de4bb1
#print axioms Peanlib.ScopeListSum.scopeExact_num_residual_8a03988afe30b6c5
#print axioms Peanlib.ScopeListSum.scopeExact_num_residual_2948f8c73e795c1a
#print axioms Peanlib.ScopeListSum.scopeExact_num_residual_6a3db2d1a968be16

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Num.castNum_eq_bitwise
  let proof := `Peanlib.ScopeListSum.scopeExact_num_residual_f9da23c486de4bb1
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
#print axioms Peanlib.ScopeListSum.scopeExact_num_residual_f9da23c486de4bb1

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Num.mem_ofZNum'
  let proof := `Peanlib.ScopeListSum.scopeExact_num_residual_8a03988afe30b6c5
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
#print axioms Peanlib.ScopeListSum.scopeExact_num_residual_8a03988afe30b6c5

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ZNum.zero_add
  let proof := `Peanlib.ScopeListSum.scopeExact_num_residual_2948f8c73e795c1a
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
#print axioms Peanlib.ScopeListSum.scopeExact_num_residual_2948f8c73e795c1a

run_cmd liftTermElabM do
  let env ← getEnv
  let source := (Name.str (Name.str (Name.num `_private.Mathlib.Data.Num.ZNum 0) "ZNum") "mul_comm")
  unless source.toString == "_private.Mathlib.Data.Num.ZNum.0.ZNum.mul_comm" do throwError "actual numeric source name mismatch"
  let proof := `Peanlib.ScopeListSum.scopeExact_num_residual_6a3db2d1a968be16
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
#print axioms Peanlib.ScopeListSum.scopeExact_num_residual_6a3db2d1a968be16
