import Replay
import GraphHost
import IntSemantic
import Mathlib.NumberTheory.SumFourSquares
import Lean.Util.CollectAxioms
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
namespace Peanlib.FourSquaresSignedHalves
open Peanlib.Compare Peanlib.SignedEncoding Peanis.Analysis.Difference
theorem sqAbs (x:Int) : Int.pow x 2=Int.ofNat (x.natAbs*x.natAbs) := by
  cases x with
  | ofNat x => exact congrArg Int.ofNat (congrArg (fun m:Nat=>m*x) (Nat.one_mul x))
  | negSucc x => exact congrArg Int.ofNat (congrArg (fun m:Nat=>m*(x+1)) (Nat.one_mul (x+1)))
theorem absCoord (x:Int) : (encode x).pos+(encode x).neg=x.natAbs :=
  ((congrArg Int.natAbs (decode_encode x)).symm.trans (natAbs_correct (encode x) (encode_normal x))).symm
abbrev GapPA (a b r:Nat) := (a+r=b→False)→b+r=a
theorem gapValue (a b:Nat) : GapPA a b (value a b).natAbs := by
  cases h:value a b with
  | ofNat n =>
    have e := (Peanis.Analysis.Difference.eq a b n 0).mp (h.trans (Peanis.Analysis.Difference.pos n).symm)
    rw [Nat.add_zero] at e
    exact fun _=>e.symm
  | negSucc n =>
    have e := (Peanis.Analysis.Difference.eq a b 0 (n+1)).mp (h.trans (Peanis.Analysis.Difference.neg n).symm)
    rw [Nat.add_zero] at e
    exact fun no=>False.elim (no e)
theorem halfAbs (z:Int) (q:Nat) (e:2*q=z.natAbs) : (Int.ediv z (Int.ofNat 2)).natAbs=q := by
  have p : 0<2 := Nat.succ_pos 1
  cases z with
  | ofNat n =>
    change n/2=q
    exact (splitUnique (Nat.mod_lt n p) p ((splitNat p n).trans e.symm)).1
  | negSucc n =>
    cases q with
    | zero => exact False.elim (Nat.noConfusion e)
    | succ q =>
      change n/2+1=q+1
      have en : 2*q+1=n := Nat.succ.inj ((Nat.mul_succ 2 q).symm.trans e)
      have eq := (splitUnique (Nat.mod_lt n p) (Nat.succ_lt_succ (Nat.zero_lt_succ 0)) ((splitNat p n).trans en.symm)).1
      exact congrArg Nat.succ eq
theorem exact {m x y:Int} (h:Int.mul (Int.ofNat 2) m=Int.pow x 2+Int.pow y 2) :
    m=Int.pow (Int.ediv (Int.sub x y) (Int.ofNat 2)) 2+Int.pow (Int.ediv (Int.add x y) (Int.ofNat 2)) 2 := by
  rw [sqAbs x,sqAbs y] at h
  change Int.mul (Int.ofNat 2) m=Int.ofNat (x.natAbs*x.natAbs+y.natAbs*y.natAbs) at h
  cases m with
  | negSucc m => exact False.elim (Int.noConfusion h)
  | ofNat m =>
    let X:=encode x;let Y:=encode y
    let ds:=(Int.sub x y).natAbs;let ss:=(Int.add x y).natAbs
    let qd:=ds/2;let qs:=ss/2
    have H : 2*m=(X.pos+X.neg)*(X.pos+X.neg)+(Y.pos+Y.neg)*(Y.pos+Y.neg) := by
      rw [absCoord x,absCoord y]
      exact Int.ofNat.inj h
    have subVal : value (X.pos+Y.neg) (X.neg+Y.pos)=Int.sub x y :=
      add_correct X (rawNeg Y) (decode_encode x) (neg_correct Y (decode_encode y))
    have addVal : value (X.pos+Y.pos) (X.neg+Y.neg)=Int.add x y :=
      add_correct X Y (decode_encode x) (decode_encode y)
    have gd : GapPA (X.pos+Y.neg) (X.neg+Y.pos) ds := by change GapPA _ _ (Int.sub x y).natAbs; rw [← subVal];exact gapValue _ _
    have gs : GapPA (X.pos+Y.pos) (X.neg+Y.neg) ss := by change GapPA _ _ (Int.add x y).natAbs; rw [← addVal];exact gapValue _ _
    have R : (2*qd=ds) ∧ (2*qs=ss) ∧ m=qd*qd+qs*qs := by
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative m X.pos X.neg Y.pos Y.neg ds ss qd qs H (encode_normal x) (encode_normal y)
        gd gs ((ndivIff ds 2 qd).mpr rfl) ((ndivIff ss 2 qs).mpr rfl)
        (fun ed rest=>rest (fun es eq=>no ⟨ed,es,eq⟩))
    have qde : (Int.ediv (Int.sub x y) (Int.ofNat 2)).natAbs=qd := halfAbs _ _ R.1
    have qse : (Int.ediv (Int.add x y) (Int.ofNat 2)).natAbs=qs := halfAbs _ _ R.2.1
    rw [sqAbs,sqAbs,qde,qse]
    exact congrArg Int.ofNat R.2.2
end Peanlib.FourSquaresSignedHalves
#print axioms Peanlib.FourSquaresSignedHalves.halfAbs
#print axioms Peanlib.FourSquaresSignedHalves.exact
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.sq_add_sq_of_two_mul_sq_add_sq
  let t ← getConstInfo ``Peanlib.FourSquaresSignedHalves.exact
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "type mismatch {s.type} vs {t.type}"
  let ax ← collectAxioms ``Peanlib.FourSquaresSignedHalves.exact
  unless ax.isEmpty do throwError "Axioms {ax}"
  logInfo "exact zero-axiom: Int.sq_add_sq_of_two_mul_sq_add_sq"
