import Mathlib.Data.Num.Lemmas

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
#print axioms Peanlib.BinaryNat.pSucc
#print axioms Peanlib.BinaryNat.pAdd
#print axioms Peanlib.BinaryNat.pMul
#print axioms Peanlib.BinaryNat.pPositive
#print axioms Peanlib.BinaryNat.doubleInj
#print axioms Peanlib.BinaryNat.doubleNotOdd
#print axioms Peanlib.BinaryNat.pInj
#print axioms Peanlib.BinaryNat.nSucc'
#print axioms Peanlib.BinaryNat.nSucc
#print axioms Peanlib.BinaryNat.nAdd
#print axioms Peanlib.BinaryNat.nMul
#print axioms Peanlib.BinaryNat.nInj


#print axioms Peanlib.BinaryNat.pBit0
#print axioms Peanlib.BinaryNat.pBit1
#print axioms Peanlib.BinaryNat.nBit0
#print axioms Peanlib.BinaryNat.nBit1
#print axioms Peanlib.BinaryNat.pCastNumVal
#print axioms Peanlib.BinaryNat.nCastCorrect
