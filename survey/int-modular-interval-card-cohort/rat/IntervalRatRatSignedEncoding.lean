import IntervalRatNNRatIntegerSupport

/-! Signed arithmetic for Peanlib. No new checker rules. Raw coordinates
represent p−n; the natural equation p*n=0 makes the pair canonical.
All graph predicates below are first-order arithmetic abbreviations.
The theorems in this file are Lean interpretation theorems, not PA certificates. -/
namespace Peanlib.IntervalRatSignedEncoding
open Peanis.Analysis
set_option genInjectivity false

structure Code where
  pos : Nat
  neg : Nat

def Normal (x : Code) : Prop := x.pos * x.neg = 0
def decode (x : Code) : Int := IntervalRatDifference.value x.pos x.neg
def encode : Int → Code
  | .ofNat n => ⟨n,0⟩
  | .negSucc n => ⟨0,n+1⟩

/-- Raw signed difference equality: no integer operation appears. -/
def Eqv (x y : Code) : Prop := x.pos + y.neg = x.neg + y.pos
def Le (x y : Code) : Prop := x.pos + y.neg ≤ x.neg + y.pos
def normalizeGraph (x y : Code) : Prop := Normal y ∧ Eqv x y
def rawNeg (x : Code) : Code := ⟨x.neg,x.pos⟩
def rawAdd (x y : Code) : Code := ⟨x.pos+y.pos,x.neg+y.neg⟩
def rawMul (x y : Code) : Code :=
  ⟨x.pos*y.pos+x.neg*y.neg,x.neg*y.pos+x.pos*y.neg⟩

def negGraph (x y : Code) : Prop := normalizeGraph (rawNeg x) y
def addGraph (x y z : Code) : Prop := normalizeGraph (rawAdd x y) z
def mulGraph (x y z : Code) : Prop := normalizeGraph (rawMul x y) z
def natAbsGraph (x : Code) (a : Nat) : Prop := Normal x ∧ x.pos+x.neg=a

theorem normal_split (p n : Nat) (h : p*n=0) : p=0 ∨ n=0 := by
  cases p with
  | zero => exact Or.inl rfl
  | succ p =>
    cases n with
    | zero => exact Or.inr rfl
    | succ n =>
      have hp : 0 < p.succ * n.succ := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      exact False.elim (Nat.not_lt_zero _ (h ▸ hp))

theorem encode_normal (z : Int) : Normal (encode z) := by
  cases z with
  | ofNat n => exact Nat.mul_zero n
  | negSucc n => exact Nat.zero_mul (n+1)

theorem decode_encode (z : Int) : decode (encode z) = z := by
  cases z with
  | ofNat n => exact IntervalRatDifference.pos n
  | negSucc n => exact IntervalRatDifference.neg n

theorem encode_decode (x : Code) (h : Normal x) : encode (decode x) = x := by
  rcases x with ⟨p,n⟩
  change p*n=0 at h
  rcases normal_split p n h with hp | hn
  · subst p
    cases n with
    | zero => rfl
    | succ n =>
      change encode (IntervalRatDifference.value 0 (n+1)) = _
      rw [IntervalRatDifference.neg]
      rfl
  · subst n
    change encode (IntervalRatDifference.value p 0) = _
    rw [IntervalRatDifference.pos]
    rfl

theorem eqv_iff (x y : Code) : Eqv x y ↔ decode x = decode y :=
  (IntervalRatDifference.eq _ _ _ _).symm

theorem le_iff (x y : Code) : Le x y ↔ decode x ≤ decode y :=
  (IntervalRatDifference.le _ _ _ _).symm

theorem rawNeg_correct (x : Code) : decode (rawNeg x) = -decode x :=
  IntervalRatDifference.flip _ _

theorem rawAdd_correct (x y : Code) : decode (rawAdd x y) = decode x + decode y :=
  IntervalRatDifference.add _ _ _ _

theorem rawMul_correct (x y : Code) : decode (rawMul x y) = decode x * decode y :=
  IntervalRatDifference.mul _ _ _ _

theorem normalizeGraph_iff (x y : Code) :
    normalizeGraph x y ↔ Normal y ∧ decode y = decode x := by
  constructor
  · intro h
    exact ⟨h.1, ((eqv_iff _ _).mp h.2).symm⟩
  · intro h
    exact ⟨h.1, (eqv_iff _ _).mpr h.2.symm⟩

theorem normal_unique {x y : Code} (hx : Normal x) (hy : Normal y) (he : Eqv x y) :
    x = y := by
  calc
    x = encode (decode x) := (encode_decode x hx).symm
    _ = encode (decode y) := congrArg encode ((eqv_iff _ _).mp he)
    _ = y := encode_decode y hy

theorem normalize_total (x : Code) : ∃ y : Code, normalizeGraph x y := by
  exact ⟨encode (decode x), (normalizeGraph_iff _ _).mpr
    ⟨encode_normal _, decode_encode _⟩⟩

theorem normalize_unique {x y z : Code} (hy : normalizeGraph x y) (hz : normalizeGraph x z) :
    y = z := by
  apply normal_unique hy.1 hz.1
  exact (eqv_iff _ _).mpr (((eqv_iff _ _).mp hy.2).symm.trans ((eqv_iff _ _).mp hz.2))

theorem negGraph_iff (x y : Code) :
    negGraph x y ↔ Normal y ∧ decode y = -decode x := by
  unfold negGraph
  refine (normalizeGraph_iff _ _).trans ?_
  exact ⟨fun h => ⟨h.1,h.2.trans (rawNeg_correct x)⟩,
    fun h => ⟨h.1,h.2.trans (rawNeg_correct x).symm⟩⟩

theorem addGraph_iff (x y z : Code) :
    addGraph x y z ↔ Normal z ∧ decode z = decode x + decode y := by
  unfold addGraph
  refine (normalizeGraph_iff _ _).trans ?_
  exact ⟨fun h => ⟨h.1,h.2.trans (rawAdd_correct x y)⟩,
    fun h => ⟨h.1,h.2.trans (rawAdd_correct x y).symm⟩⟩

theorem mulGraph_iff (x y z : Code) :
    mulGraph x y z ↔ Normal z ∧ decode z = decode x * decode y := by
  unfold mulGraph
  refine (normalizeGraph_iff _ _).trans ?_
  exact ⟨fun h => ⟨h.1,h.2.trans (rawMul_correct x y)⟩,
    fun h => ⟨h.1,h.2.trans (rawMul_correct x y).symm⟩⟩

theorem natAbs_correct (x : Code) (h : Normal x) :
    (decode x).natAbs = x.pos+x.neg := by
  rcases x with ⟨p,n⟩
  change p*n=0 at h
  rcases normal_split p n h with hp | hn
  · subst p
    cases n with
    | zero => rfl
    | succ n =>
      change (IntervalRatDifference.value 0 (n+1)).natAbs = 0+(n+1)
      rw [IntervalRatDifference.neg,Nat.zero_add]
      rfl
  · subst n
    change (IntervalRatDifference.value p 0).natAbs = p+0
    rw [IntervalRatDifference.pos,Nat.add_zero]
    rfl

theorem natAbsGraph_iff (x : Code) (a : Nat) :
    natAbsGraph x a ↔ Normal x ∧ (decode x).natAbs = a := by
  constructor
  · intro h
    exact ⟨h.1,(natAbs_correct x h.1).trans h.2⟩
  · intro h
    exact ⟨h.1,(natAbs_correct x h.1).symm.trans h.2⟩

/-- Exact (core Mathlib source type) ordinary interpretation of the
    signed_natabs_surjective PA task. No reference to Int.natAbs_surjective. -/
theorem natAbs_surjective_iff :
    (∀ a : Nat, ∃ p n : Nat, p*n=0 ∧ p+n=a) ↔
      Function.Surjective Int.natAbs := by
  constructor
  · intro h a
    obtain ⟨p,n,hn,he⟩ := h a
    exact ⟨decode ⟨p,n⟩, (natAbs_correct ⟨p,n⟩ hn).trans he⟩
  · intro h a
    obtain ⟨z,hz⟩ := h a
    let c := encode z
    have hc : Normal c := encode_normal z
    exact ⟨c.pos,c.neg,hc,(natAbs_correct c hc).symm.trans
      ((congrArg Int.natAbs (decode_encode z)).trans hz)⟩

/- Rational numerator representation reuses the checker’s existing [p,n,d]
   convention (denominator d+1), without gcd canonicalization or quotient
   assumptions. Equality is an explicit setoid relation by cross products. -/
structure QCode where
  num : Code
  denOffset : Nat
def QCode.den (q : QCode) : Nat := q.denOffset+1
def scaleRaw (x : Code) (d : Nat) : Code := ⟨x.pos*d,x.neg*d⟩
def qEq (x y : QCode) : Prop := Eqv (scaleRaw x.num y.den) (scaleRaw y.num x.den)
def qLe (x y : QCode) : Prop := Le (scaleRaw x.num y.den) (scaleRaw y.num x.den)
theorem scaleRaw_correct (x : Code) (d : Nat) : decode (scaleRaw x d) = decode x * (d : Int) :=
  IntervalRatDifference.scale _ _ _

theorem qEq_iff (x y : QCode) :
    qEq x y ↔ decode x.num * (y.den : Int) = decode y.num * (x.den : Int) := by
  unfold qEq
  refine (eqv_iff _ _).trans ?_
  exact ⟨fun h => (scaleRaw_correct x.num y.den).symm.trans
      (h.trans (scaleRaw_correct y.num x.den)),
    fun h => (scaleRaw_correct x.num y.den).trans
      (h.trans (scaleRaw_correct y.num x.den).symm)⟩

theorem qLe_iff (x y : QCode) :
    qLe x y ↔ decode x.num * (y.den : Int) ≤ decode y.num * (x.den : Int) := by
  unfold qLe
  refine (le_iff _ _).trans ?_
  constructor
  · intro h
    rw [scaleRaw_correct,scaleRaw_correct] at h
    exact h
  · intro h
    rw [scaleRaw_correct,scaleRaw_correct]
    exact h

end Peanlib.IntervalRatSignedEncoding

#print axioms Peanlib.IntervalRatSignedEncoding.normal_split
#print axioms Peanlib.IntervalRatSignedEncoding.encode_normal
#print axioms Peanlib.IntervalRatSignedEncoding.decode_encode
#print axioms Peanlib.IntervalRatSignedEncoding.encode_decode
#print axioms Peanlib.IntervalRatSignedEncoding.eqv_iff
#print axioms Peanlib.IntervalRatSignedEncoding.le_iff
#print axioms Peanlib.IntervalRatSignedEncoding.rawNeg_correct
#print axioms Peanlib.IntervalRatSignedEncoding.rawAdd_correct
#print axioms Peanlib.IntervalRatSignedEncoding.rawMul_correct
#print axioms Peanlib.IntervalRatSignedEncoding.normalizeGraph_iff
#print axioms Peanlib.IntervalRatSignedEncoding.normal_unique
#print axioms Peanlib.IntervalRatSignedEncoding.normalize_total
#print axioms Peanlib.IntervalRatSignedEncoding.normalize_unique
#print axioms Peanlib.IntervalRatSignedEncoding.negGraph_iff
#print axioms Peanlib.IntervalRatSignedEncoding.addGraph_iff
#print axioms Peanlib.IntervalRatSignedEncoding.mulGraph_iff
#print axioms Peanlib.IntervalRatSignedEncoding.natAbs_correct
#print axioms Peanlib.IntervalRatSignedEncoding.natAbsGraph_iff
#print axioms Peanlib.IntervalRatSignedEncoding.natAbs_surjective_iff
#print axioms Peanlib.IntervalRatSignedEncoding.scaleRaw_correct
#print axioms Peanlib.IntervalRatSignedEncoding.qEq_iff
#print axioms Peanlib.IntervalRatSignedEncoding.qLe_iff

