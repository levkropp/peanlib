import PellPowerNativeGraph
import PellPowerNormLinked
import Lean.Util.CollectAxioms
namespace Peanlib.PellZPowerSupport
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed Peanlib.CheckedPell Peanlib.PellPowerNativeGraph
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def propCert : Peanlib.CheckedPellProperty.Cert := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro d x y
    have E : Eqv (rawAdd (rawMul (encode (x)) (encode (x))) (rawMul (rawMul (encode (d)) (encode (y))) (rawNeg (encode (y))))) (rawAdd (rawMul (encode (x)) (encode (x))) (rawNeg (rawMul (encode (d)) (rawMul (encode (y)) (encode (y)))))) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact PellPriorReplay.exportedNegative (fun f0 _ => no (f0 (encode d).pos (encode d).neg (encode x).pos (encode x).neg (encode y).pos (encode y).neg))
    exact (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (decode_encode (x))) (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (decode_encode (y))) (neg_correct _ (decode_encode (y))))).symm.trans (((eqv_iff _ _).mp E).trans (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (decode_encode (x))) (neg_correct _ (mul_correct _ _ (decode_encode (d)) (mul_correct _ _ (decode_encode (y)) (decode_encode (y)))))))
  · intro d x y
    have E : Eqv (rawAdd (rawMul (encode (x)) (rawNeg (encode (y)))) (rawMul (encode (y)) (encode (x)))) (natCode 0) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact PellPriorReplay.exportedNegative (fun _ t0 => t0 (fun f1 _ => no (f1 (encode x).pos (encode x).neg (encode y).pos (encode y).neg)))
    exact (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (neg_correct _ (decode_encode (y)))) (mul_correct _ _ (decode_encode (y)) (decode_encode (x)))).symm.trans (((eqv_iff _ _).mp E).trans (natCode_correct 0))
  · intro d x y
    have E : Eqv (rawAdd (rawMul (encode (x)) (encode (x))) (rawMul (rawMul (encode (d)) (rawNeg (encode (y)))) (encode (y)))) (rawAdd (rawMul (encode (x)) (encode (x))) (rawNeg (rawMul (encode (d)) (rawMul (encode (y)) (encode (y)))))) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact PellPriorReplay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun f2 _ => no (f2 (encode d).pos (encode d).neg (encode x).pos (encode x).neg (encode y).pos (encode y).neg))))
    exact (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (decode_encode (x))) (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (neg_correct _ (decode_encode (y)))) (decode_encode (y)))).symm.trans (((eqv_iff _ _).mp E).trans (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (decode_encode (x))) (neg_correct _ (mul_correct _ _ (decode_encode (d)) (mul_correct _ _ (decode_encode (y)) (decode_encode (y)))))))
  · intro d x y
    have E : Eqv (rawAdd (rawMul (encode (x)) (encode (y))) (rawMul (rawNeg (encode (y))) (encode (x)))) (natCode 0) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact PellPriorReplay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 _ => no (f3 (encode x).pos (encode x).neg (encode y).pos (encode y).neg)))))
    exact (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (decode_encode (y))) (mul_correct _ _ (neg_correct _ (decode_encode (y))) (decode_encode (x)))).symm.trans (((eqv_iff _ _).mp E).trans (natCode_correct 0))
  · intro d x y hp
    have HP : Eqv (rawAdd (rawMul (encode (x)) (encode (x))) (rawNeg (rawMul (encode (d)) (rawMul (encode (y)) (encode (y)))))) (natCode 1) := (eqBridge _ _ (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (decode_encode (x))) (neg_correct _ (mul_correct _ _ (decode_encode (d)) (mul_correct _ _ (decode_encode (y)) (decode_encode (y)))))) (natCode_correct 1)).mpr hp
    have E : Eqv (rawMul (encode (x)) (encode (x))) (rawAdd (natCode 1) (rawMul (encode (d)) (rawMul (encode (y)) (encode (y))))) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact PellPriorReplay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun f4 _ => no (f4 (encode d).pos (encode d).neg (encode x).pos (encode x).neg (encode y).pos (encode y).neg HP))))))
    exact (mul_correct _ _ (decode_encode (x)) (decode_encode (x))).symm.trans (((eqv_iff _ _).mp E).trans (add_correct _ _ (natCode_correct 1) (mul_correct _ _ (decode_encode (d)) (mul_correct _ _ (decode_encode (y)) (decode_encode (y))))))
  · intro d x y hp
    have HP : Eqv (rawAdd (rawMul (encode (x)) (encode (x))) (rawNeg (rawMul (encode (d)) (rawMul (encode (y)) (encode (y)))))) (natCode 1) := (eqBridge _ _ (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (decode_encode (x))) (neg_correct _ (mul_correct _ _ (decode_encode (d)) (mul_correct _ _ (decode_encode (y)) (decode_encode (y)))))) (natCode_correct 1)).mpr hp
    have E : Eqv (rawMul (encode (d)) (rawMul (encode (y)) (encode (y)))) (rawAdd (rawMul (encode (x)) (encode (x))) (rawNeg (natCode 1))) := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact PellPriorReplay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun f5 t5 => no (f5 (encode d).pos (encode d).neg (encode x).pos (encode x).neg (encode y).pos (encode y).neg HP)))))))
    exact (mul_correct _ _ (decode_encode (d)) (mul_correct _ _ (decode_encode (y)) (decode_encode (y)))).symm.trans (((eqv_iff _ _).mp E).trans (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (decode_encode (x))) (neg_correct _ (natCode_correct 1))))
  · intro n
    apply Decidable.byContradiction
    intro no
    exact PellPriorReplay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun f5 t5 => no (t5 n)))))))
theorem propertyOfRaw {d : Int} (z:Zsqrtd d) (h:z.re*z.re-d*(z.im*z.im)=1) :
    qmul (qstar z) z=qone d ∧ qmul z (qstar z)=qone d := by
  apply (Peanlib.CheckedPellProperty.unitaryFull propCert z).mp
  rw [intSq, intSq]
  exact h
def sone (d:Int) : Sol d := ⟨qone d, by cases d <;> exact ⟨rfl,rfl⟩⟩
theorem starTwice {d:Int} (z:Zsqrtd d) : qstar (qstar z)=z := by
  cases z with
  | mk r i =>
    cases i with
    | ofNat n => cases n <;> rfl
    | negSucc n => rfl
def sinv {d:Int} (a:Sol d) : Sol d :=
  ⟨qstar a.val, by rw [starTwice]; exact ⟨a.property.2,a.property.1⟩⟩
theorem mulNorm {d:Int} (a b:Sol d) :
    (qmul a.val b.val).re*(qmul a.val b.val).re-d*((qmul a.val b.val).im*(qmul a.val b.val).im)=1 := by
  let D := encode d
  let A := stateOf a.val
  let B := stateOf b.val
  let X := rawX D B A
  let Y := rawY B A
  have h : Eqv (rawAdd (rawMul X X) (rawNeg (rawMul D (rawMul Y Y)))) (natCode 1) :=
    PellPowerNormLinked.exportedNegative D.pos D.neg A.1.pos A.1.neg A.2.pos A.2.neg B.1.pos B.1.neg B.2.pos B.2.neg
      (encode_normal _) (encode_normal _) (encode_normal _) (encode_normal _) (encode_normal _) (baseNorm a) (baseNorm b)
  have dx : decode X=(qmul a.val b.val).re :=
    (add_correct _ _ (mul_correct _ _ (decode_encode _) (decode_encode _)) (mul_correct _ _ (decode_encode _) (mul_correct _ _ (decode_encode _) (decode_encode _)))).trans
      (congrArg (fun t:Int=>sx a*sx b+t) (mulAssocCF d (sy a) (sy b)).symm)
  have dy : decode Y=(qmul a.val b.val).im :=
    add_correct _ _ (mul_correct _ _ (decode_encode _) (decode_encode _)) (mul_correct _ _ (decode_encode _) (decode_encode _))
  exact (eqBridge _ _
    (add_correct _ _ (mul_correct _ _ dx dx) (neg_correct _ (mul_correct _ _ (decode_encode _) (mul_correct _ _ dy dy))))
    (natCode_correct 1)).mp h
def smul {d:Int} (a b:Sol d) : Sol d := ⟨qmul a.val b.val,propertyOfRaw _ (mulNorm a b)⟩
def snpow {d:Int} (a:Sol d) (n:Nat) : Sol d := @npowRec (Sol d) ⟨sone d⟩ ⟨smul⟩ n a
def szpow {d:Int} (a:Sol d) (n:Int) : Sol d :=
  @zpowRec (Sol d) ⟨sone d⟩ ⟨smul⟩ ⟨sinv⟩ (fun n a => snpow a n) n a
def sxzpow {d:Int} (a:Sol d) (n:Int) : Int := (szpow a n).val.re
def syzpow {d:Int} (a:Sol d) (n:Int) : Int := (szpow a n).val.im
theorem valNPow {d:Int} (a:Sol d) (n:Nat) : (snpow a n).val=qpow a.val n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change qmul (snpow a n).val a.val = qmul (qpow a.val n) a.val
    rw [ih]
def rawZX {d:Int} (a:Pell.Solution₁ d) (n:Int) : Int := (a^n).x
def rawZY {d:Int} (a:Pell.Solution₁ d) (n:Int) : Int := (a^n).y
end Peanlib.PellZPowerSupport
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  for (raw,clean) in #[(`Peanlib.PellZPowerSupport.rawZX,`Peanlib.PellZPowerSupport.sxzpow),(`Peanlib.PellZPowerSupport.rawZY,`Peanlib.PellZPowerSupport.syzpow)] do
    let some (.defnInfo a) := env.find? raw | throwError "missing raw"
    let some (.defnInfo b) := env.find? clean | throwError "missing clean"
    let .ok ok := Kernel.isDefEq env {} a.value b.value | throwError "kernel conversion error"
    logInfo m!"{raw} {ok}"
#print axioms Peanlib.PellZPowerSupport.sxzpow
#print axioms Peanlib.PellZPowerSupport.syzpow
#print axioms Peanlib.PellZPowerSupport.valNPow
