import GRNNRatCoreSupport
import GRNNRatIntegerSupport
import Lean.Util.CollectAxioms

set_option linter.deprecated false
namespace GaussianRat.RatOrderBridge
open GaussianRat.RatCoreBridge GaussianRat.Analysis.Difference
def ipos : Int → Nat | .ofNat n => n | .negSucc _ => 0
def ineg : Int → Nat | .ofNat _ => 0 | .negSucc n => n+1

theorem decode (z : Int) : value (ipos z) (ineg z) = z := by
  cases z with
  | ofNat n => exact pos n
  | negSucc n => exact neg n

theorem signedLe (a b : Int) : a ≤ b ↔ ipos a+ineg b ≤ ineg a+ipos b :=
  ⟨fun h => (le _ _ _ _).mp (Eq.mpr (congrArg (fun z : Int => z ≤ b) (decode a)) h |> fun h => Eq.mpr (congrArg (fun z : Int => value (ipos a) (ineg a) ≤ z) (decode b)) h),
   fun h => Eq.mp (congrArg (fun z : Int => a ≤ z) (decode b)) (Eq.mp (congrArg (fun z : Int => z ≤ value (ipos b) (ineg b)) (decode a)) ((le _ _ _ _).mpr h))⟩

theorem rawLt (p n q m : Nat) : value p n < value q m ↔ p+m < n+q := by
  have e : value (p+1) (n+0) = value p n + (1 : Int) :=
    (add p n 1 0).trans (congrArg (value p n + ·) (pos 1))
  constructor
  · intro h
    have h' := (le (p+1) (n+0) q m).mp (Eq.mpr (congrArg (· ≤ value q m) e) h)
    rw [Nat.add_zero, Nat.add_right_comm p 1 m] at h'
    exact h'
  · intro h
    have h' : (p+1)+m ≤ (n+0)+q := by
      rw [Nat.add_zero, Nat.add_right_comm p 1 m]
      exact h
    exact Eq.mp (congrArg (· ≤ value q m) e) ((le _ _ _ _).mpr h')
theorem signedLt (a b : Int) : a < b ↔ ipos a+ineg b < ineg a+ipos b := by
  have h := rawLt (ipos a) (ineg a) (ipos b) (ineg b)
  exact ⟨fun e => h.mp (Eq.mpr (congrArg (value (ipos a) (ineg a) < ·) (decode b)) (Eq.mpr (congrArg (· < b) (decode a)) e)),
    fun e => Eq.mp (congrArg (a < ·) (decode b)) (Eq.mp (congrArg (· < value (ipos b) (ineg b)) (decode a)) (h.mpr e))⟩

def crossLeft (a b : Rat) : Nat := ipos a.num*b.den + ineg b.num*a.den
def crossRight (a b : Rat) : Nat := ineg a.num*b.den + ipos b.num*a.den

theorem crossIntLt (a b : Rat) :
  a.num * (Int.ofNat b.den) < b.num * (Int.ofNat a.den) ↔ crossLeft a b < crossRight a b := by
  have ha : value (ipos a.num*b.den) (ineg a.num*b.den) = a.num * (Int.ofNat b.den) :=
    (scale b.den _ _).trans (congrArg (· * (Int.ofNat b.den)) (decode a.num))
  have hb : value (ipos b.num*a.den) (ineg b.num*a.den) = b.num * (Int.ofNat a.den) :=
    (scale a.den _ _).trans (congrArg (· * (Int.ofNat a.den)) (decode b.num))
  rw [← ha,← hb]
  exact rawLt _ _ _ _

theorem intNegNotNonneg (n : Nat) : ¬ (0 : Int) ≤ Int.negSucc n := by
  intro h
  change (Int.negSucc n).NonNeg at h
  cases h

theorem intNegNotPositive (n : Nat) : ¬ (0 : Int) < Int.negSucc n := by
  intro h
  have e : ipos 0+ineg (Int.negSucc n) < ineg 0+ipos (Int.negSucc n) := (signedLt _ _).mp h
  change 0+(n+1) < 0+0 at e
  exact Nat.not_lt_zero _ e

theorem intNatNotNonpos (n : Nat) : ¬ Int.ofNat (n+1) ≤ (0 : Int) := by
  intro h
  have e := (signedLe _ _).mp h
  change (n+1)+0 ≤ 0+0 at e
  exact Nat.not_succ_le_zero _ e

theorem intNatNonneg (n : Nat) : (0 : Int) ≤ Int.ofNat n := Int.ofNat_nonneg n
theorem intNegativeNonpos (n : Nat) : Int.negSucc n ≤ (0 : Int) := by
  apply (signedLe _ _).mpr
  exact Nat.zero_le _

theorem negNotPos {z : Int} (h : z < 0) : ¬ 0 < z := by
  cases z with
  | ofNat n => exact False.elim (intNatNotNeg n h)
  | negSucc n => exact intNegNotPositive n

theorem positiveNonzero {z : Int} (h : 0 < z) : z ≠ 0 := posNumNeZero h

theorem negativeCross (a b : Rat) (ha : a.num<0) (hb : 0≤b.num) : crossLeft a b<crossRight a b := by
  cases ea : a.num with
  | ofNat n => exact False.elim (intNatNotNeg n (Eq.mp (congrArg (fun z : Int => z<0) ea) ha))
  | negSucc n =>
    cases eb : b.num with
    | negSucc m => exact False.elim (intNegNotNonneg m (Eq.mp (congrArg (fun z : Int => 0≤z) eb) hb))
    | ofNat m =>
      unfold crossLeft crossRight
      rw [ea,eb]
      change 0*b.den+0*a.den < (n+1)*b.den+m*a.den
      rw [Nat.zero_mul,Nat.zero_mul]
      exact Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos _) (denPos b)) (Nat.le_add_right _ _)

theorem zeroCross (a b : Rat) (ha : a.num=0) : 0<b.num ↔ crossLeft a b<crossRight a b := by
  cases eb : b.num with
  | negSucc m =>
    constructor
    · intro h; exact False.elim (intNegNotPositive m h)
    · intro h
      unfold crossLeft crossRight at h
      rw [ha,eb] at h
      change 0*b.den+(m+1)*a.den < 0*b.den+0*a.den at h
      rw [Nat.zero_mul,Nat.zero_mul] at h
      exact False.elim (Nat.not_lt_zero _ h)
  | ofNat m =>
    have h : crossLeft a b = 0 := by
      unfold crossLeft
      rw [ha,eb]; change 0*b.den+0*a.den=0
      rw [Nat.zero_mul,Nat.zero_mul]
    have k : crossRight a b = m*a.den := by
      unfold crossRight
      rw [ha,eb]; change 0*b.den+m*a.den=m*a.den
      rw [Nat.zero_mul,Nat.zero_add]
    constructor
    · intro e
      have t := (signedLt 0 (Int.ofNat m)).mp e
      change 0+0 < 0+m at t
      rw [Nat.zero_add,Nat.zero_add] at t
      rw [h,k]
      exact Nat.mul_pos t (denPos a)
    · intro e
      rw [h,k] at e
      cases m with
      | zero =>
        rw [Nat.zero_mul] at e
        exact False.elim (Nat.not_lt_zero _ e)
      | succ m => exact intNatPos m

theorem nonposCross (a b : Rat) (ha : 0<a.num) (hb : b.num≤0) : ¬ crossLeft a b<crossRight a b := by
  cases ea : a.num with
  | negSucc n => exact False.elim (intNegNotPositive n (Eq.mp (congrArg (fun z : Int => 0<z) ea) ha))
  | ofNat n =>
    cases eb : b.num with
    | negSucc m =>
      intro h
      unfold crossLeft crossRight at h
      rw [ea,eb] at h
      change n*b.den+(m+1)*a.den < 0*b.den+0*a.den at h
      rw [Nat.zero_mul,Nat.zero_mul] at h
      exact Nat.not_lt_zero _ h
    | ofNat m =>
      cases m with
      | succ m => exact False.elim (intNatNotNonpos m (Eq.mp (congrArg (fun z : Int => z≤0) eb) hb))
      | zero =>
        intro h
        unfold crossLeft crossRight at h
        rw [ea,eb] at h
        change n*b.den+0*a.den < 0*b.den+0*a.den at h
        rw [Nat.zero_mul,Nat.zero_mul] at h
        exact Nat.not_lt_zero _ h

theorem firstFalse (a b : Rat) (h : ¬ a.num < 0) :
    ¬ (decide (a.num<0) && decide (0≤b.num)) = true := by
  rw [decide_eq_false h]
  exact Bool.noConfusion

theorem firstFalseRight (a b : Rat) (h : ¬ 0≤b.num) :
    ¬ (decide (a.num<0) && decide (0≤b.num)) = true := by
  rw [decide_eq_false h,Bool.and_false]
  exact Bool.noConfusion

theorem firstTrue (a b : Rat) (h : a.num<0) (k : 0≤b.num) :
    (decide (a.num<0) && decide (0≤b.num)) = true := by
  rw [decide_eq_true h,decide_eq_true k]
  rfl

theorem thirdFalse (a b : Rat) (h : ¬ 0<a.num) :
    ¬ (decide (0<a.num) && decide (b.num≤0)) = true := by
  rw [decide_eq_false h]
  exact Bool.noConfusion

theorem thirdFalseRight (a b : Rat) (h : ¬ b.num≤0) :
    ¬ (decide (0<a.num) && decide (b.num≤0)) = true := by
  rw [decide_eq_false h,Bool.and_false]
  exact Bool.noConfusion

theorem thirdTrue (a b : Rat) (h : 0<a.num) (k : b.num≤0) :
    (decide (0<a.num) && decide (b.num≤0)) = true := by
  rw [decide_eq_true h,decide_eq_true k]
  rfl

theorem fallthrough (a b : Rat)
    (h : ¬ (decide (a.num<0) && decide (0≤b.num))=true)
    (k : a.num≠0)
    (j : ¬ (decide (0<a.num) && decide (b.num≤0))=true) :
    rlt a b ↔ crossLeft a b < crossRight a b := by
  unfold rlt Rat.blt
  rw [if_neg h,if_neg k,if_neg j]
  exact (⟨of_decide_eq_true,decide_eq_true⟩ : decide (a.num * (Int.ofNat b.den) < b.num * (Int.ofNat a.den)) = true ↔ a.num * (Int.ofNat b.den) < b.num * (Int.ofNat a.den)).trans (crossIntLt a b)

theorem ratLtCross (a b : Rat) : rlt a b ↔ crossLeft a b<crossRight a b := by
  by_cases hn : a.num<0
  · by_cases hb : 0≤b.num
    · unfold rlt Rat.blt
      rw [if_pos (firstTrue a b hn hb)]
      exact ⟨fun _ => negativeCross a b hn hb,fun _ => rfl⟩
    · exact fallthrough a b (firstFalseRight a b hb) (negNumNeZero hn) (thirdFalse a b (negNotPos hn))
  · by_cases hz : a.num=0
    · unfold rlt Rat.blt
      rw [if_neg (firstFalse a b hn),if_pos hz]
      exact (⟨of_decide_eq_true,decide_eq_true⟩ : decide (0<b.num)=true ↔ 0<b.num).trans (zeroCross a b hz)
    · by_cases hp : 0<a.num
      · by_cases hb : b.num≤0
        · unfold rlt Rat.blt
          rw [if_neg (firstFalse a b hn),if_neg hz,if_pos (thirdTrue a b hp hb)]
          exact ⟨fun e => False.elim (Bool.noConfusion e),fun e => False.elim (nonposCross a b hp hb e)⟩
        · exact fallthrough a b (firstFalse a b hn) hz (thirdFalseRight a b hb)
      · exact fallthrough a b (firstFalse a b hn) hz (thirdFalse a b hp)

theorem boolFalseIff (x : Bool) : x=false ↔ ¬x=true := by
  cases x
  · exact ⟨fun _ h => Bool.noConfusion h,fun _ => rfl⟩
  · exact ⟨fun h => Bool.noConfusion h,fun h => False.elim (h rfl)⟩

theorem revCross (a b : Rat) : crossLeft b a = crossRight a b :=
  Nat.add_comm _ _

theorem ratLeCross (a b : Rat) : rle a b ↔ crossLeft a b ≤ crossRight a b := by
  exact (boolFalseIff (b.blt a)).trans
    ⟨fun h => Nat.le_of_not_gt (fun e => h ((ratLtCross b a).mpr (Eq.mpr (congrArg₂ (· < ·) (revCross a b) (revCross b a).symm) e))),
     fun h e => Nat.not_lt_of_ge h (Eq.mp (congrArg₂ (· < ·) (revCross a b) (revCross b a).symm) ((ratLtCross b a).mp e))⟩

abbrev nnlt (a b : NNQ) : Prop := rlt a.val b.val
abbrev nnle (a b : NNQ) : Prop := rle a.val b.val

theorem nnPosCoord (a : NNQ) : ipos a.val.num = nnnum a :=
  congrArg ipos (nnNumInt a).symm
theorem nnNegCoord (a : NNQ) : ineg a.val.num = 0 :=
  congrArg ineg (nnNumInt a).symm

theorem nnCrossLeft (a b : NNQ) :
    crossLeft a.val b.val = nnnum a*nnden b+0*nnden a := by
  unfold crossLeft
  rw [nnPosCoord,nnNegCoord]
  rfl

theorem nnCrossRight (a b : NNQ) :
    crossRight a.val b.val = 0*nnden b+nnnum b*nnden a := by
  unfold crossRight
  rw [nnNegCoord,nnPosCoord]
  rfl

theorem nnLtRaw (a b : NNQ) : nnlt a b ↔ nnnum a*nnden b+0*nnden a < 0*nnden b+nnnum b*nnden a := by
  rw [← nnCrossLeft,← nnCrossRight]
  exact ratLtCross a.val b.val

theorem nnLeRaw (a b : NNQ) : nnle a b ↔ nnnum a*nnden b+0*nnden a ≤ 0*nnden b+nnnum b*nnden a := by
  rw [← nnCrossLeft,← nnCrossRight]
  exact ratLeCross a.val b.val

theorem nnPosRaw (a : NNQ) : nnlt nnzero a ↔ 0*nnden a+0*1 < 0*nnden a+nnnum a*1 :=
  nnLtRaw nnzero a

theorem nnNonposRaw (a : NNQ) : nnle a nnzero ↔ nnnum a*1+0*nnden a ≤ 0*1+0*nnden a :=
  nnLeRaw a nnzero

theorem crossNNLeftZero (a : NNQ) : crossLeft rzero a.val = 0*nnden a+0*1 := by
  unfold crossLeft; rw [nnNegCoord]; rfl

theorem crossNNRightZero (a : NNQ) : crossRight rzero a.val = 0*nnden a+nnnum a*1 := by
  unfold crossRight; rw [nnPosCoord]; rfl

end GaussianRat.RatOrderBridge

#print axioms GaussianRat.RatOrderBridge.signedLe
#print axioms GaussianRat.RatOrderBridge.signedLt
#print axioms GaussianRat.RatOrderBridge.ratLeCross
#print axioms GaussianRat.RatOrderBridge.ratLtCross
#print axioms GaussianRat.RatOrderBridge.nnLeRaw
#print axioms GaussianRat.RatOrderBridge.nnLtRaw
#print axioms GaussianRat.RatOrderBridge.nnPosRaw
#print axioms GaussianRat.RatOrderBridge.nnNonposRaw

