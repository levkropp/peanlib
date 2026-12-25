import IntPorts
import IntMoreReplays
import Mathlib.Data.Int.NatAbs
import Lean.Util.CollectAxioms

namespace Peanlib.SignedEncoding

theorem square_eq_iff_cf (a b : Nat) : a=b ↔ a*a=b*b := by
  have H := Replay_int_two_square_eq_iff.exportedNegative a b
  constructor
  · intro h
    apply Decidable.byContradiction
    intro no
    exact H (fun f _ => no (f h))
  · intro h
    apply Decidable.byContradiction
    intro no
    exact H (fun _ f => no (f h))

theorem square_le_iff_cf (a b : Nat) : a≤b ↔ a*a≤b*b := by
  have H := Replay_int_two_square_le_iff.exportedNegative a b
  constructor
  · intro h
    apply Decidable.byContradiction
    intro no
    exact H (fun f _ => no ((negLeIff _ _).mp (f ((negLeIff _ _).mpr h))))
  · intro h
    apply Decidable.byContradiction
    intro no
    exact H (fun _ f => no ((negLeIff _ _).mp (f ((negLeIff _ _).mpr h))))

theorem square_lt_iff_cf (a b : Nat) : a<b ↔ a*a<b*b := by
  have H := Replay_int_two_square_lt_iff.exportedNegative a b
  constructor
  · intro h
    apply Decidable.byContradiction
    intro no
    exact H (fun f _ => no ((negLeIff _ _).mp (f ((negLeIff _ _).mpr h))))
  · intro h
    apply Decidable.byContradiction
    intro no
    exact H (fun _ f => no ((negLeIff _ _).mp (f ((negLeIff _ _).mpr h))))

theorem natPowTwo_cf (a : Nat) : Nat.pow a 2 = Nat.mul a a :=
  congrArg (fun x => Nat.mul x a) (Nat.one_mul a)

theorem absSquare_cf (a : Int) : Int.pow a 2 = Int.ofNat (Nat.mul a.natAbs a.natAbs) := by
  cases a with
  | ofNat n =>
    change Int.ofNat (Nat.pow n 2) = Int.ofNat (Nat.mul n n)
    exact congrArg Int.ofNat (natPowTwo_cf n)
  | negSucc n =>
    change Int.ofNat (Nat.pow n.succ 2) = Int.ofNat (Nat.mul n.succ n.succ)
    exact congrArg Int.ofNat (natPowTwo_cf n.succ)

theorem natCastEqCf (a b : Nat) : (a : Int) = (b : Int) ↔ a=b :=
  ⟨fun h => int_tranche_int_ofnat_injective h,congrArg Int.ofNat⟩

theorem natCastLeCf (a b : Nat) : (a : Int) ≤ (b : Int) ↔ a≤b := by
  have H := (le_iff (natCode a) (natCode b)).symm
  rw [natCode_correct, natCode_correct] at H
  change (a : Int) ≤ (b : Int) ↔ a+0≤0+b at H
  rw [Nat.zero_add, Nat.add_zero] at H
  exact H

theorem natCastLtCf (a b : Nat) : (a : Int) < (b : Int) ↔ a<b := by
  have H := (rawLtIff (natCode a) (natCode b)).symm
  rw [natCode_correct,natCode_correct] at H
  change (a : Int) < (b : Int) ↔ a+0<0+b at H
  rw [Nat.zero_add,Nat.add_zero] at H
  exact H

theorem int_two_natAbs_eq_iff_sq_eq {a b : Int} : a.natAbs=b.natAbs ↔ Int.pow a 2=Int.pow b 2 := by
  constructor
  · intro h
    rw [absSquare_cf,absSquare_cf]
    exact (natCastEqCf _ _).mpr ((square_eq_iff_cf _ _).mp h)
  · intro h
    rw [absSquare_cf,absSquare_cf] at h
    exact (square_eq_iff_cf _ _).mpr ((natCastEqCf _ _).mp h)

theorem int_two_natAbs_le_iff_sq_le {a b : Int} : a.natAbs≤b.natAbs ↔ Int.pow a 2≤Int.pow b 2 := by
  constructor
  · intro h
    rw [absSquare_cf,absSquare_cf]
    exact (natCastLeCf _ _).mpr ((square_le_iff_cf _ _).mp h)
  · intro h
    rw [absSquare_cf,absSquare_cf] at h
    exact (square_le_iff_cf _ _).mpr ((natCastLeCf _ _).mp h)

theorem int_two_natAbs_lt_iff_sq_lt {a b : Int} : a.natAbs<b.natAbs ↔ Int.pow a 2<Int.pow b 2 := by
  constructor
  · intro h
    rw [absSquare_cf,absSquare_cf]
    exact (natCastLtCf _ _).mpr ((square_lt_iff_cf _ _).mp h)
  · intro h
    rw [absSquare_cf,absSquare_cf] at h
    exact (square_lt_iff_cf _ _).mpr ((natCastLtCf _ _).mp h)

theorem natGapInt_cf (b k : Nat) : ((b+k : Nat) : Int) - (b:Int) = (k:Int) := by
  have H := Replay_int_two_gap_difference.exportedNegative b k
  apply (eqBridge
    (rawAdd (natCode (b+k)) (rawNeg (natCode b))) (natCode k)
    (add_correct _ _ (natCode_correct _) (neg_correct _ (natCode_correct _))) (natCode_correct _)).mp
  change ((b+k)+0)+0=(0+b)+k
  rw [Nat.zero_add]
  exact H

theorem int_two_natAbs_natCast_sub_natCast_of_ge {a b : Nat} (h : b≤a) :
    Int.natAbs ((a:Int)-(b:Int))=a-b := by
  obtain ⟨k,e⟩ := Nat.le.dest h
  rw [←e,add_sub_cancel_left_cf]
  rw [natGapInt_cf]
  rfl

theorem int_two_natAbs_natCast_sub_natCast_of_le {a b : Nat} (h : a≤b) :
    Int.natAbs ((a:Int)-(b:Int))=b-a := by
  obtain ⟨k,e⟩ := Nat.le.dest h
  rw [←e,add_sub_cancel_left_cf]
  have H : Peanis.Analysis.Difference.value (a+k) a = (k:Int) :=
     (Peanis.Analysis.Difference.as_sub _ _).trans (natGapInt_cf a k)
  have H' : (a:Int)-((a+k:Nat):Int) = -(k:Int) :=
     (Peanis.Analysis.Difference.as_sub _ _).symm.trans
       ((Peanis.Analysis.Difference.flip _ _).trans (congrArg (fun z:Int => -z) H))
  rw [H',Int.natAbs_neg]
  rfl

theorem int_two_natAbs_coe_sub_coe_le_of_le {a b n : Nat} (ha : a≤n) (hb : b≤n) :
    Int.natAbs ((a:Int)-(b:Int)) ≤ n := by
  have H := Replay_int_two_abs_within_max.exportedNegative a b n
    ((negLeIff _ _).mpr ha) ((negLeIff _ _).mpr hb)
  have h1 : a≤b+n := by
    apply Decidable.byContradiction
    intro no
    exact H (fun x _ => no ((negLeIff _ _).mp x))
  have h2 : b≤a+n := by
    apply Decidable.byContradiction
    intro no
    exact H (fun _ y => no ((negLeIff _ _).mp y))
  have H' := (Peanis.Analysis.Difference.abs_le n a b).mpr ⟨h1,h2⟩
  rw [Peanis.Analysis.Difference.as_sub] at H'
  exact H'

theorem int_two_natAbs_coe_sub_coe_lt_of_lt {a b n : Nat} (ha : a<n) (hb : b<n) :
    Int.natAbs ((a:Int)-(b:Int)) < n := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ ha)
  | succ n =>
    exact Nat.lt_succ_of_le (int_two_natAbs_coe_sub_coe_le_of_le (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ hb))

end Peanlib.SignedEncoding


#print axioms Peanlib.SignedEncoding.square_eq_iff_cf
#print axioms Peanlib.SignedEncoding.square_le_iff_cf
#print axioms Peanlib.SignedEncoding.square_lt_iff_cf
#print axioms Peanlib.SignedEncoding.natPowTwo_cf
#print axioms Peanlib.SignedEncoding.absSquare_cf
#print axioms Peanlib.SignedEncoding.natCastEqCf
#print axioms Peanlib.SignedEncoding.natCastLeCf
#print axioms Peanlib.SignedEncoding.natCastLtCf
#print axioms Peanlib.SignedEncoding.natGapInt_cf
#print axioms Peanlib.SignedEncoding.int_two_natAbs_eq_iff_sq_eq
#print axioms Peanlib.SignedEncoding.int_two_natAbs_le_iff_sq_le
#print axioms Peanlib.SignedEncoding.int_two_natAbs_lt_iff_sq_lt
#print axioms Peanlib.SignedEncoding.int_two_natAbs_natCast_sub_natCast_of_ge
#print axioms Peanlib.SignedEncoding.int_two_natAbs_natCast_sub_natCast_of_le
#print axioms Peanlib.SignedEncoding.int_two_natAbs_coe_sub_coe_le_of_le
#print axioms Peanlib.SignedEncoding.int_two_natAbs_coe_sub_coe_lt_of_lt

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.natAbs_eq_iff_sq_eq
  let t ← getConstInfo ``Peanlib.SignedEncoding.int_two_natAbs_eq_iff_sq_eq
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.natAbs_eq_iff_sq_eq"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.int_two_natAbs_eq_iff_sq_eq
  unless ax.isEmpty do throwError "Axioms in Int.natAbs_eq_iff_sq_eq: {ax}"
  logInfo "exact zero-axiom: Int.natAbs_eq_iff_sq_eq"
  let s ← getConstInfo ``Int.natAbs_le_iff_sq_le
  let t ← getConstInfo ``Peanlib.SignedEncoding.int_two_natAbs_le_iff_sq_le
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.natAbs_le_iff_sq_le"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.int_two_natAbs_le_iff_sq_le
  unless ax.isEmpty do throwError "Axioms in Int.natAbs_le_iff_sq_le: {ax}"
  logInfo "exact zero-axiom: Int.natAbs_le_iff_sq_le"
  let s ← getConstInfo ``Int.natAbs_lt_iff_sq_lt
  let t ← getConstInfo ``Peanlib.SignedEncoding.int_two_natAbs_lt_iff_sq_lt
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.natAbs_lt_iff_sq_lt"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.int_two_natAbs_lt_iff_sq_lt
  unless ax.isEmpty do throwError "Axioms in Int.natAbs_lt_iff_sq_lt: {ax}"
  logInfo "exact zero-axiom: Int.natAbs_lt_iff_sq_lt"
  let s ← getConstInfo ``Int.natAbs_natCast_sub_natCast_of_ge
  let t ← getConstInfo ``Peanlib.SignedEncoding.int_two_natAbs_natCast_sub_natCast_of_ge
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.natAbs_natCast_sub_natCast_of_ge"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.int_two_natAbs_natCast_sub_natCast_of_ge
  unless ax.isEmpty do throwError "Axioms in Int.natAbs_natCast_sub_natCast_of_ge: {ax}"
  logInfo "exact zero-axiom: Int.natAbs_natCast_sub_natCast_of_ge"
  let s ← getConstInfo ``Int.natAbs_natCast_sub_natCast_of_le
  let t ← getConstInfo ``Peanlib.SignedEncoding.int_two_natAbs_natCast_sub_natCast_of_le
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.natAbs_natCast_sub_natCast_of_le"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.int_two_natAbs_natCast_sub_natCast_of_le
  unless ax.isEmpty do throwError "Axioms in Int.natAbs_natCast_sub_natCast_of_le: {ax}"
  logInfo "exact zero-axiom: Int.natAbs_natCast_sub_natCast_of_le"
  let s ← getConstInfo ``Int.natAbs_coe_sub_coe_le_of_le
  let t ← getConstInfo ``Peanlib.SignedEncoding.int_two_natAbs_coe_sub_coe_le_of_le
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.natAbs_coe_sub_coe_le_of_le"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.int_two_natAbs_coe_sub_coe_le_of_le
  unless ax.isEmpty do throwError "Axioms in Int.natAbs_coe_sub_coe_le_of_le: {ax}"
  logInfo "exact zero-axiom: Int.natAbs_coe_sub_coe_le_of_le"
  let s ← getConstInfo ``Int.natAbs_coe_sub_coe_lt_of_lt
  let t ← getConstInfo ``Peanlib.SignedEncoding.int_two_natAbs_coe_sub_coe_lt_of_lt
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.natAbs_coe_sub_coe_lt_of_lt"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.int_two_natAbs_coe_sub_coe_lt_of_lt
  unless ax.isEmpty do throwError "Axioms in Int.natAbs_coe_sub_coe_lt_of_lt: {ax}"
  logInfo "exact zero-axiom: Int.natAbs_coe_sub_coe_lt_of_lt"
