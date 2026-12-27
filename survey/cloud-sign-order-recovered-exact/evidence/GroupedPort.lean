import Arithmetic
import Mathlib.Data.Sign.Defs
namespace Peanlib.CloudSignOrder
def code : SignType → Nat
  | .neg => 0
  | .zero => 1
  | .pos => 2
theorem codeBound (a:SignType) : code a≤2 := by cases a <;> decide
def negCF : SignType→SignType
  | .neg => .pos
  | .zero => .zero
  | .pos => .neg
theorem negCode (a:SignType) : code a+code (negCF a)=2 := by cases a <;> rfl
def decode : Nat→SignType
  | 0 => .neg
  | 1 => .zero
  | _ => .pos
theorem decodeCode (a:SignType) : decode (code a)=a := by cases a <;> rfl
theorem codeInject {a b:SignType} (h:code a=code b) : a=b :=
  (decodeCode a).symm.trans ((congrArg decode h).trans (decodeCode b))
theorem eqCode (a b:SignType) : a=b ↔ code a=code b :=
  ⟨congrArg code,codeInject⟩
theorem neCode (a b:SignType) : code a≠code b ↔ a≠b :=
  ⟨fun h e=>h ((eqCode a b).mp e),fun h e=>h ((eqCode a b).mpr e)⟩
theorem leCode (a b:SignType) : SignType.LE a b ↔ code a≤code b := by
  constructor
  · intro h
    cases h with
    | of_neg a => exact Nat.zero_le _
    | zero => exact Nat.le_refl _
    | of_pos a => exact codeBound a
  · intro h
    cases a <;> cases b <;>
      first | exact .of_neg _ | exact .of_pos _ | exact .zero |
        exact False.elim ((by decide : ¬ code SignType.zero ≤ code SignType.neg) h) |
        exact False.elim ((by decide : ¬ code SignType.pos ≤ code SignType.zero) h) |
        exact False.elim ((by decide : ¬ code SignType.pos ≤ code SignType.neg) h)
abbrev ltCF (a b:SignType) := SignType.LE a b ∧ ¬ SignType.LE b a
theorem ltCode (a b:SignType) : ltCF a b ↔ code a<code b :=
  ⟨fun h=>Nat.lt_of_not_ge (fun q=>h.2 ((leCode b a).mpr q)),
   fun h=>⟨(leCode a b).mpr (Nat.le_of_lt h),fun q=>Nat.not_le_of_gt h ((leCode b a).mp q)⟩⟩
theorem orCode (a b c:SignType) : ((code a≠code b)→code a=code c) ↔ a=b ∨ a=c := by
  constructor
  · intro h
    by_cases he : code a=code b
    · exact Or.inl (codeInject he)
    · exact Or.inr (codeInject (h he))
  · intro h ne
    cases h with
    | inl h => exact False.elim (ne (congrArg code h))
    | inr h => exact congrArg code h
theorem trichotomy : ∀ a:SignType, a = SignType.neg ∨ a = SignType.zero ∨ a = SignType.pos := by
  intro a
  have h := Replay.arithmetic.1 (code a) (codeBound a)
  by_cases h0 : code a=0
  · exact Or.inl (codeInject h0)
  · by_cases h1 : code a=1
    · exact Or.inr (Or.inl (codeInject h1))
    · exact Or.inr (Or.inr (codeInject (h h0 h1)))
theorem nonneg_iff : ∀ {a:SignType}, SignType.LE SignType.zero a ↔ a=SignType.zero ∨ a=SignType.pos := by
  intro a
  exact (leCode SignType.zero a).trans ((Replay.arithmetic.2.1 (code a) (codeBound a)).trans (orCode a SignType.zero SignType.pos))
theorem nonneg_iff_ne_neg_one : ∀ {a:SignType}, SignType.LE SignType.zero a ↔ a≠SignType.neg := by
  intro a
  exact (leCode SignType.zero a).trans ((Replay.arithmetic.2.2.1 (code a) (codeBound a)).trans (neCode a SignType.neg))
theorem neg_one_lt_iff : ∀ {a:SignType}, ltCF SignType.neg a ↔ SignType.LE SignType.zero a := by
  intro a
  exact (ltCode SignType.neg a).trans ((Replay.arithmetic.2.2.2.1 (code a) (codeBound a)).trans (leCode SignType.zero a).symm)
theorem nonpos_iff : ∀ {a:SignType}, SignType.LE a SignType.zero ↔ a=SignType.neg ∨ a=SignType.zero := by
  intro a
  exact (leCode a SignType.zero).trans ((Replay.arithmetic.2.2.2.2.1 (code a) (codeBound a)).trans (orCode a SignType.neg SignType.zero))
theorem nonpos_iff_ne_one : ∀ {a:SignType}, SignType.LE a SignType.zero ↔ a≠SignType.pos := by
  intro a
  exact (leCode a SignType.zero).trans ((Replay.arithmetic.2.2.2.2.2.1 (code a) (codeBound a)).trans (neCode a SignType.pos))
theorem lt_one_iff : ∀ {a:SignType}, ltCF a SignType.pos ↔ SignType.LE a SignType.zero := by
  intro a
  exact (ltCode a SignType.pos).trans ((Replay.arithmetic.2.2.2.2.2.2.1 (code a) (codeBound a)).trans (leCode a SignType.zero).symm)
theorem neg_iff : ∀ {a:SignType}, ltCF a SignType.zero ↔ a=SignType.neg := by
  intro a
  exact (ltCode a SignType.zero).trans ((Replay.arithmetic.2.2.2.2.2.2.2.1 (code a) (codeBound a)).trans (eqCode a SignType.neg).symm)
theorem le_neg_one_iff : ∀ {a:SignType}, SignType.LE a SignType.neg ↔ a=SignType.neg := by
  intro a
  exact (leCode a SignType.neg).trans ((Replay.arithmetic.2.2.2.2.2.2.2.2.1 (code a) (codeBound a)).trans (eqCode a SignType.neg).symm)
theorem pos_iff : ∀ {a:SignType}, ltCF SignType.zero a ↔ a=SignType.pos := by
  intro a
  exact (ltCode SignType.zero a).trans ((Replay.arithmetic.2.2.2.2.2.2.2.2.2.1 (code a) (codeBound a)).trans (eqCode a SignType.pos).symm)
theorem one_le_iff : ∀ {a:SignType}, SignType.LE SignType.pos a ↔ a=SignType.pos := by
  intro a
  exact (leCode SignType.pos a).trans ((Replay.arithmetic.2.2.2.2.2.2.2.2.2.2.1 (code a) (codeBound a)).trans (eqCode a SignType.pos).symm)
theorem neg_one_le : ∀ a:SignType, SignType.LE SignType.neg a := by
  intro a
  exact (leCode SignType.neg a).mpr (Replay.arithmetic.2.2.2.2.2.2.2.2.2.2.2.1 (code a) (codeBound a))
theorem le_one : ∀ a:SignType, SignType.LE a SignType.pos := by
  intro a
  exact (leCode a SignType.pos).mpr (Replay.arithmetic.2.2.2.2.2.2.2.2.2.2.2.2.1 (code a) (codeBound a))
theorem not_lt_neg_one : ∀ a:SignType, ¬ ltCF a SignType.neg := by
  intro a h
  exact (Replay.arithmetic.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (code a) (codeBound a)) ((ltCode a SignType.neg).mp h)
theorem not_one_lt : ∀ a:SignType, ¬ ltCF SignType.pos a := by
  intro a h
  exact (Replay.arithmetic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (code a) (codeBound a)) ((ltCode SignType.pos a).mp h)
theorem self_eq_neg_iff : ∀ {a:SignType}, a=(negCF a) ↔ a=SignType.zero := by
  intro a
  exact (eqCode a (negCF a)).trans ((Replay.arithmetic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (code a) (code (negCF a)) (codeBound a) (codeBound (negCF a)) (negCode a)).trans (eqCode a SignType.zero).symm)
theorem neg_eq_self_iff : ∀ {a:SignType}, negCF a=a ↔ a=SignType.zero := by
  intro a
  exact (eqCode (negCF a) a).trans ((Replay.arithmetic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (code a) (code (negCF a)) (codeBound a) (codeBound (negCF a)) (negCode a)).trans (eqCode a SignType.zero).symm)
theorem neg_eq_zero_iff : ∀ {a:SignType}, negCF a=SignType.zero ↔ a=SignType.zero := by
  intro a
  exact (eqCode (negCF a) SignType.zero).trans ((Replay.arithmetic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (code a) (code (negCF a)) (codeBound a) (codeBound (negCF a)) (negCode a)).trans (eqCode a SignType.zero).symm)
theorem neg_one_lt_one : ltCF SignType.neg SignType.pos := by
  exact (ltCode SignType.neg SignType.pos).mpr Replay.arithmetic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem neg_le_neg_iff : ∀ {a b:SignType}, SignType.LE (negCF a) (negCF b) ↔ SignType.LE b a := by
  intro a b
  exact (leCode (negCF a) (negCF b)).trans ((Replay.arithmetic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (code a) (code b) (code (negCF a)) (code (negCF b)) (negCode a) (negCode b)).trans (leCode b a).symm)
theorem neg_lt_neg_iff : ∀ {a b:SignType}, ltCF (negCF a) (negCF b) ↔ ltCF b a := by
  intro a b
  exact (ltCode (negCF a) (negCF b)).trans ((Replay.arithmetic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (code a) (code b) (code (negCF a)) (code (negCF b)) (negCode a) (negCode b)).trans (ltCode b a).symm)
end Peanlib.CloudSignOrder
#print axioms Peanlib.CloudSignOrder.trichotomy
#print axioms Peanlib.CloudSignOrder.nonneg_iff
#print axioms Peanlib.CloudSignOrder.nonneg_iff_ne_neg_one
#print axioms Peanlib.CloudSignOrder.neg_one_lt_iff
#print axioms Peanlib.CloudSignOrder.nonpos_iff
#print axioms Peanlib.CloudSignOrder.nonpos_iff_ne_one
#print axioms Peanlib.CloudSignOrder.lt_one_iff
#print axioms Peanlib.CloudSignOrder.neg_iff
#print axioms Peanlib.CloudSignOrder.le_neg_one_iff
#print axioms Peanlib.CloudSignOrder.pos_iff
#print axioms Peanlib.CloudSignOrder.one_le_iff
#print axioms Peanlib.CloudSignOrder.neg_one_le
#print axioms Peanlib.CloudSignOrder.le_one
#print axioms Peanlib.CloudSignOrder.not_lt_neg_one
#print axioms Peanlib.CloudSignOrder.not_one_lt
#print axioms Peanlib.CloudSignOrder.self_eq_neg_iff
#print axioms Peanlib.CloudSignOrder.neg_eq_self_iff
#print axioms Peanlib.CloudSignOrder.neg_eq_zero_iff
#print axioms Peanlib.CloudSignOrder.neg_one_lt_one
#print axioms Peanlib.CloudSignOrder.neg_le_neg_iff
#print axioms Peanlib.CloudSignOrder.neg_lt_neg_iff

#print axioms Peanlib.CloudSignOrder.codeBound
#print axioms Peanlib.CloudSignOrder.negCode
#print axioms Peanlib.CloudSignOrder.codeInject
#print axioms Peanlib.CloudSignOrder.eqCode
#print axioms Peanlib.CloudSignOrder.neCode
#print axioms Peanlib.CloudSignOrder.leCode
#print axioms Peanlib.CloudSignOrder.ltCode
#print axioms Peanlib.CloudSignOrder.orCode
