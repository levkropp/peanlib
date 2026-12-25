import IntervalRatRatSignedEncoding

namespace Peanlib.IntervalRatSignedEncoding
def natCode (n : Nat) : Code := ⟨n,0⟩
theorem natCode_correct (n : Nat) : decode (natCode n) = (n : Int) :=
  Peanis.Analysis.IntervalRatDifference.pos n
theorem neg_correct (x : Code) {a : Int} (h : decode x = a) : decode (rawNeg x) = -a :=
  (rawNeg_correct x).trans (congrArg (fun z : Int => -z) h)
theorem add_correct (x y : Code) {a b : Int} (h : decode x = a) (k : decode y = b) :
    decode (rawAdd x y) = a + b :=
  (rawAdd_correct x y).trans ((congrArg (fun z : Int => z + decode y) h).trans (congrArg (fun z : Int => a+z) k))
theorem mul_correct (x y : Code) {a b : Int} (h : decode x = a) (k : decode y = b) :
    decode (rawMul x y) = a * b :=
  (rawMul_correct x y).trans ((congrArg (fun z : Int => z * decode y) h).trans (congrArg (fun z : Int => a*z) k))
theorem eqBridge (x y : Code) {a b : Int} (h : decode x = a) (k : decode y = b) :
    Eqv x y ↔ a=b :=
  (eqv_iff x y).trans ⟨fun e => h.symm.trans (e.trans k),fun e => h.trans (e.trans k.symm)⟩
theorem negLeIff (a b : Nat) : (¬∀ w : Nat, a+w=b → False) ↔ a≤b := by
  constructor
  · intro H
    apply Decidable.byContradiction
    intro no
    exact H (fun w e => no (Nat.le.intro e))
  · intro H no
    obtain ⟨w,e⟩ := Nat.le.dest H
    exact no w e
theorem rawLtIff (x y : Code) : x.pos+y.neg < x.neg+y.pos ↔ decode x < decode y := by
  let u := rawAdd x (natCode 1)
  have h : (x.pos+y.neg < x.neg+y.pos) ↔ Le u y := by
    change (x.pos+y.neg).succ ≤ x.neg+y.pos ↔ (x.pos+1)+y.neg ≤ (x.neg+0)+y.pos
    rw [Nat.add_right_comm x.pos 1 y.neg, Nat.add_zero]
    exact Iff.rfl
  have hx : decode u = decode x+1 := add_correct x (natCode 1) rfl (natCode_correct 1)
  refine h.trans ((le_iff u y).trans ?_)
  constructor
  · intro H; apply Int.lt_iff_add_one_le.mpr; rw [← hx]; exact H
  · intro H; rw [hx]; exact Int.lt_iff_add_one_le.mp H
theorem ltBridge (x y : Code) {a b : Int} (h : decode x = a) (k : decode y = b) :
    (¬∀ w : Nat, (x.pos+y.neg).succ+w=x.neg+y.pos → False) ↔ a<b := by
  refine (negLeIff _ _).trans ((rawLtIff x y).trans ?_)
  constructor
  · intro H; rw [← h, ← k]; exact H
  · intro H; rw [h,k]; exact H
theorem add_sub_cancel_left_cf (a b : Nat) : (a+b)-a=b := by
  induction a with
  | zero => exact Nat.zero_add b
  | succ a ih => rw [Nat.succ_add, Nat.succ_sub_succ, ih]
theorem natAbs_cast_nonneg_cf {a : Int} (h : 0 ≤ a) : (a.natAbs : Int) = a := by
  cases a with
  | ofNat a => rfl
  | negSucc a =>
    change (Int.negSucc a).NonNeg at h
    cases h

theorem natAbs_cast_nonpos_cf {a : Int} (h : a ≤ 0) : (a.natAbs : Int) = -a := by
  cases a with
  | negSucc a => rfl
  | ofNat a =>
    cases a with
    | zero => rfl
    | succ a =>
      change (Int.negSucc a).NonNeg at h
      cases h
end Peanlib.IntervalRatSignedEncoding

#print axioms Peanlib.IntervalRatSignedEncoding.natCode_correct
#print axioms Peanlib.IntervalRatSignedEncoding.neg_correct
#print axioms Peanlib.IntervalRatSignedEncoding.add_correct
#print axioms Peanlib.IntervalRatSignedEncoding.mul_correct
#print axioms Peanlib.IntervalRatSignedEncoding.eqBridge
#print axioms Peanlib.IntervalRatSignedEncoding.negLeIff
#print axioms Peanlib.IntervalRatSignedEncoding.rawLtIff
#print axioms Peanlib.IntervalRatSignedEncoding.ltBridge

#print axioms Peanlib.IntervalRatSignedEncoding.add_sub_cancel_left_cf

#print axioms Peanlib.IntervalRatSignedEncoding.natAbs_cast_nonneg_cf
#print axioms Peanlib.IntervalRatSignedEncoding.natAbs_cast_nonpos_cf
