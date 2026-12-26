import IntDivGraph
namespace Peanlib.SignedDiv
open Peanlib.SignedEncoding Peanlib.SignedCongr

private theorem shuffleFour (a b c d:Nat) : (a+b)+(c+d)=(a+d)+(b+c) := by
  calc
    _ = ((a+b)+c)+d := (Nat.add_assoc _ _ _).symm
    _ = (a+(b+c))+d := congrArg (fun z=>z+d) (Nat.add_assoc _ _ _)
    _ = (a+d)+(b+c) := Nat.add_right_comm _ _ _

private theorem natAddMul (a b c:Nat) : (a+b)*c=a*c+b*c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Nat.mul_succ,Nat.mul_succ a,Nat.mul_succ b,ih]
    exact Nat.add_add_add_comm _ _ _ _

private theorem natMulAssoc (a b c:Nat) : (a*b)*c=a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Nat.mul_succ,Nat.mul_succ b,Nat.mul_add,ih]

theorem rawMulAssocCF (a b c:Code) :
  rawMul (rawMul a b) c = rawMul a (rawMul b c) := by
  cases a with | mk ap an =>
  cases b with | mk bp bn =>
  cases c with | mk cp cn =>
  change Code.mk (((ap*bp+an*bn)*cp)+((an*bp+ap*bn)*cn))
    (((an*bp+ap*bn)*cp)+((ap*bp+an*bn)*cn)) =
    Code.mk ((ap*(bp*cp+bn*cn))+(an*(bn*cp+bp*cn)))
    ((an*(bp*cp+bn*cn))+(ap*(bn*cp+bp*cn)))
  have p : ((ap*bp+an*bn)*cp)+((an*bp+ap*bn)*cn) =
      (ap*(bp*cp+bn*cn))+(an*(bn*cp+bp*cn)) := by
    rw [natAddMul,natAddMul,Nat.mul_add,Nat.mul_add,natMulAssoc,natMulAssoc,natMulAssoc,natMulAssoc]
    exact shuffleFour _ _ _ _
  have n : ((an*bp+ap*bn)*cp)+((ap*bp+an*bn)*cn) =
      (an*(bp*cp+bn*cn))+(ap*(bn*cp+bp*cn)) := by
    rw [natAddMul,natAddMul,Nat.mul_add,Nat.mul_add,natMulAssoc,natMulAssoc,natMulAssoc,natMulAssoc]
    exact shuffleFour _ _ _ _
  rw [p,n]

theorem intMulAssocCF (a b c:Int) : (a*b)*c=a*(b*c) := by
  let A:=encode a;let B:=encode b;let C:=encode c
  exact (mul_correct _ _ (mul_correct _ _ (decode_encode a) (decode_encode b)) (decode_encode c)).symm.trans
    ((congrArg decode (rawMulAssocCF A B C)).trans (mul_correct _ _ (decode_encode a) (mul_correct _ _ (decode_encode b) (decode_encode c))))

theorem dvdMulLeftCF {a b c:Int} (h:a*b∣c) : a∣c := by
  obtain ⟨t,e⟩ := h
  exact ⟨b*t,e.trans (intMulAssocCF a b t)⟩

theorem natCastNotNegative (a:Nat) : ¬ (a:Int)<0 := by
  intro h
  exact Nat.not_lt_zero a (intNatLt.mp h)

theorem negSuccNotPositive (a:Nat) : ¬ (0:Int)<Int.negSucc a := by
  intro h
  have z : decode (rawNeg (natCode (a+1)))=Int.negSucc a := Peanis.Analysis.Difference.neg a
  have H := (ltBridge (natCode 0) (rawNeg (natCode (a+1))) (natCode_correct 0) z).mpr h
  have N : 0+(a+1) < 0+0 := (negLeIff _ _).mp H
  exact Nat.not_lt_zero _ N

end Peanlib.SignedDiv
#print axioms Peanlib.SignedDiv.rawMulAssocCF
#print axioms Peanlib.SignedDiv.intMulAssocCF
#print axioms Peanlib.SignedDiv.dvdMulLeftCF
#print axioms Peanlib.SignedDiv.natCastNotNegative
#print axioms Peanlib.SignedDiv.negSuccNotPositive
