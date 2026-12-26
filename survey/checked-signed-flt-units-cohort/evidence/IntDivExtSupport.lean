import IntDivGraph
namespace Peanlib.SignedDiv
open Peanlib.SignedEncoding Peanlib.SignedCongr Peanlib.Compare

def positiveQuotCode (n q:Int) : Code :=
  match n with
  | .ofNat _ => encode q
  | .negSucc _ => rawNeg (encode q)

theorem positiveQuotCodeEq (n a b:Int) :
  Eqv (positiveQuotCode n a) (positiveQuotCode n b) ↔ a=b := by
  have h:=eqBridge (encode a) (encode b) (decode_encode a) (decode_encode b)
  cases n with
  | ofNat _ => exact h
  | negSucc _ =>
    exact (show Eqv (positiveQuotCode (Int.negSucc _) a) (positiveQuotCode (Int.negSucc _) b) ↔ Eqv (encode a) (encode b) from ⟨Eq.symm,Eq.symm⟩).trans h

private theorem mulMoveNeg (m:Nat) (x:Code) :
  rawMul (natCode m) (rawNeg x) = rawMul (rawNeg (natCode m)) x := by
  cases x with | mk p n =>
  change Code.mk (m*n+0*p) (0*n+m*p)=Code.mk (0*p+m*n) (m*p+0*n)
  rw [Nat.zero_mul,Nat.add_zero,Nat.zero_mul,Nat.zero_add,Nat.zero_add,Nat.add_zero]

theorem positiveQuotProd (n q:Int) :
  decode (rawMul (natCode n.natAbs) (positiveQuotCode n q))=n*q := by
  cases n with
  | ofNat m => exact mul_correct _ _ (natCode_correct m) (decode_encode q)
  | negSucc m =>
    change decode (rawMul (natCode (m+1)) (rawNeg (encode q)))=Int.negSucc m*q
    rw [mulMoveNeg]
    exact mul_correct _ _ (Peanis.Analysis.Difference.neg m) (decode_encode q)

theorem balancedDecode (m r s:Nat) (u v:Code) :
    decode (rawAdd (natCode r) (rawMul (natCode m) u)) =
      decode (rawAdd (natCode s) (rawMul (natCode m) v)) ↔
      m*(u.pos+v.neg)+r=m*(u.neg+v.pos)+s := by
  refine (eqv_iff _ _).symm.trans ?_
  change ((r+(m*u.pos+0*u.neg))+(0+(0*v.pos+m*v.neg)) =
    (0+(0*u.pos+m*u.neg))+(s+(m*v.pos+0*v.neg))) ↔ _
  rw [Nat.zero_mul,Nat.add_zero,Nat.zero_mul,Nat.zero_add,Nat.zero_add,
    Nat.zero_mul,Nat.zero_add,Nat.zero_add,Nat.zero_mul,Nat.add_zero,Nat.mul_add,Nat.mul_add]
  rw [Nat.add_comm r (m*u.pos),Nat.add_right_comm (m*u.pos) r (m*v.neg)]
  rw [Nat.add_comm s (m*v.pos),←Nat.add_assoc]

theorem divBalanced (x y n:Int) (r s:Nat) (hr:x%n=(r:Int)) (hs:y%n=(s:Int)) :
    x=y ↔ n.natAbs*((positiveQuotCode n (x/n)).pos+(positiveQuotCode n (y/n)).neg)+r =
      n.natAbs*((positiveQuotCode n (x/n)).neg+(positiveQuotCode n (y/n)).pos)+s := by
  let u:=positiveQuotCode n (x/n)
  let v:=positiveQuotCode n (y/n)
  let A:=rawAdd (natCode r) (rawMul (natCode n.natAbs) u)
  let B:=rawAdd (natCode s) (rawMul (natCode n.natAbs) v)
  have hx : decode A=x := (add_correct _ _ ((natCode_correct r).trans hr.symm) (positiveQuotProd n (x/n))).trans (edivDecompose x n).symm
  have hy : decode B=y := (add_correct _ _ ((natCode_correct s).trans hs.symm) (positiveQuotProd n (y/n))).trans (edivDecompose y n).symm
  refine (show x=y ↔ decode A=decode B from ⟨fun h => hx.trans (h.trans hy.symm),fun h => hx.symm.trans (h.trans hy)⟩).trans (balancedDecode _ _ _ _ _)

theorem remEqIff (x y n:Int) (r s:Nat) (hr:x%n=(r:Int)) (hs:y%n=(s:Int)) :
    r=s ↔ Int.ModEq n x y := by
  unfold Int.ModEq
  rw [hr,hs]
  exact ⟨congrArg Int.ofNat,Int.ofNat.inj⟩

theorem natAndBridge (a b r s:Nat) :
    (¬(a=b → r=s → False)) ↔ (a=b ∧ r=s) := by
  constructor
  · intro h
    exact ⟨Decidable.byContradiction (fun k => h (fun p _ => k p)),
           Decidable.byContradiction (fun k => h (fun _ p => k p))⟩
  · intro h no; exact no h.1 h.2

def splitNeg (m a b r s:Nat) : Prop :=
  ¬((m*a+r=m*b+s → ¬(a=b → r=s → False)) →
    ((¬(a=b → r=s → False)) → m*a+r=m*b+s) → False)

theorem recoverSplit (m a b r s:Nat) :
    splitNeg m a b r s ↔ (m*a+r=m*b+s ↔ a=b ∧ r=s) :=
  stableIffBridge Iff.rfl (natAndBridge _ _ _ _)
    (fun h => Decidable.byContradiction h) (fun h => Decidable.byContradiction h)

theorem nonzeroMagnitude (n:Int) (h:n≠0) : 0<n.natAbs := by
  cases n with
  | ofNat a =>
    cases a with
    | zero => exact False.elim (h rfl)
    | succ a => exact Nat.succ_pos _
  | negSucc a => exact Nat.succ_pos _

private theorem oneMulCF (a:Nat) : 1*a=a := by
  induction a with
  | zero => rfl
  | succ a ih => rw [Nat.mul_succ,ih]

theorem oneSplitEq (a b:Nat) : (1*a+0=1*b+0) ↔ a=b := by
  rw [oneMulCF,oneMulCF,Nat.add_zero,Nat.add_zero]

end Peanlib.SignedDiv
#print axioms Peanlib.SignedDiv.positiveQuotCodeEq
#print axioms Peanlib.SignedDiv.positiveQuotProd
#print axioms Peanlib.SignedDiv.balancedDecode
#print axioms Peanlib.SignedDiv.divBalanced
#print axioms Peanlib.SignedDiv.remEqIff
#print axioms Peanlib.SignedDiv.natAndBridge
#print axioms Peanlib.SignedDiv.recoverSplit
#print axioms Peanlib.SignedDiv.nonzeroMagnitude
#print axioms Peanlib.SignedDiv.oneSplitEq
