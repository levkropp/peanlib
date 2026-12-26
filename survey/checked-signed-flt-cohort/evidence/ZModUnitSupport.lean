import ZModRepresentSupport
import ModeqPort_cf5130c66e05c95b
import DivFinalSupport
import ExtReplay_8023228f2c6e6f69
namespace Peanlib.ZModInt
open Peanlib.SignedBits Peanlib.SignedEncoding Peanlib.SignedDiv Peanlib.SignedCongr Peanlib.Compare
open Peanlib.ZModBridge Peanlib.ZModExtBridge

theorem zintMulCF (S:NatSplitCert) (n:Nat) (a b:Int) :
    zint n (a*b)=zmul n (zint n a) (zint n b) := by
  have e1 : Int.ModEq (n:Int) a (zout n (zint n a)) :=
    (signedCastEqCF S n _ _).mp (castRightInverseCF S n (zint n a)).symm
  have e2 : Int.ModEq (n:Int) b (zout n (zint n b)) :=
    (signedCastEqCF S n _ _).mp (castRightInverseCF S n (zint n b)).symm
  have E:=modeq_auto_int_modeq_mul (n:Int) a (zout n (zint n a)) b (zout n (zint n b)) e1 e2
  apply ((signedCastEqCF S n _ _).mpr E).trans
  apply zoutInjectiveCF
  exact (signedCastOutCF S n _).trans (castMulRealizeCF S n (zint n a) (zint n b)).symm

theorem intMulOneCF (a:Int) : a*1=a := by
  cases a with
  | ofNat a => exact congrArg Int.ofNat (Nat.mul_one a)
  | negSucc a => exact congrArg Int.negOfNat (Nat.mul_one a.succ)

theorem zmulAssocCF (S:NatSplitCert) (n:Nat) (a b c:ZMod n) :
    zmul n (zmul n a b) c=zmul n a (zmul n b c) := by
  have E:zmul n a b=zint n (zout n a*zout n b):=
    (congrArg₂ (zmul n) (castRightInverseCF S n a).symm (castRightInverseCF S n b).symm).trans (zintMulCF S n _ _).symm
  have F:zmul n b c=zint n (zout n b*zout n c):=
    (congrArg₂ (zmul n) (castRightInverseCF S n b).symm (castRightInverseCF S n c).symm).trans (zintMulCF S n _ _).symm
  rw [E,F]
  calc
    _ = zmul n (zint n _) (zint n (zout n c)) := congrArg (zmul n (zint n _)) (castRightInverseCF S n c).symm
    _ = zint n ((zout n a*zout n b)*zout n c) := (zintMulCF S n _ _).symm
    _ = zint n (zout n a*(zout n b*zout n c)) := congrArg (zint n) (intMulAssocCF _ _ _)
    _ = zmul n (zint n (zout n a)) (zint n _) := zintMulCF S n _ _
    _ = _ := congrArg (fun z=>zmul n z (zint n _)) (castRightInverseCF S n a)

theorem zmulOneCF (S:NatSplitCert) (n:Nat) (a:ZMod n) : zmul n a (zone n)=a := by
  calc
    _ = zmul n (zint n (zout n a)) (zint n 1) := congrArg₂ (zmul n) (castRightInverseCF S n a).symm (zintOneCF n).symm
    _ = zint n (zout n a*1) := (zintMulCF S n _ _).symm
    _ = zint n (zout n a) := congrArg (zint n) (intMulOneCF _)
    _ = a := castRightInverseCF S n a

theorem rawMulCommUnitCF (A B:Code) : rawMul A B=rawMul B A := by
  have p:A.pos*B.pos+A.neg*B.neg=B.pos*A.pos+B.neg*A.neg:=by rw [Nat.mul_comm A.pos B.pos,Nat.mul_comm A.neg B.neg]
  have q:A.neg*B.pos+A.pos*B.neg=B.neg*A.pos+B.pos*A.neg:=by rw [Nat.mul_comm A.pos B.neg,Nat.mul_comm A.neg B.pos,Nat.add_comm]
  exact congrArg₂ Code.mk p q

theorem zmulCommCF (n:Nat) (a b:ZMod n) : zmul n a b=zmul n b a := by
  cases n with
  | zero =>
    change Int.mul a b=Int.mul b a
    exact (mul_correct _ _ (decode_encode a) (decode_encode b)).symm.trans ((congrArg decode (rawMulCommUnitCF (encode a) (encode b))).trans (mul_correct _ _ (decode_encode b) (decode_encode a)))
  | succ m =>
    apply finEqCF
    change (a.val*b.val)%m.succ=(b.val*a.val)%m.succ
    rw [Nat.mul_comm]

theorem zoneMulCF (S:NatSplitCert) (n:Nat) (a:ZMod n) : zmul n (zone n) a=a :=
  (zmulCommCF n _ _).trans (zmulOneCF S n a)

def zpow (n:Nat) : Nat→ZMod n→ZMod n :=
  Nat.casesOn n (fun k a=>Int.pow a k)
    (fun m=> @npowRec (Fin m.succ) ⟨zone m.succ⟩ ⟨zmul m.succ⟩)

theorem parityNextCF (S:NatSplitCert) (k:Nat) :
    (k%2=0 ∧ k.succ%2=1) ∨ (k%2=1 ∧ k.succ%2=0) := by
  have L:=Nat.mod_lt k (Nat.succ_pos 1)
  have E:=splitNat (Nat.succ_pos 1) k
  cases F:k%2 with
  | zero =>
    left
    refine ⟨rfl,?_⟩
    rw [F,Nat.add_zero] at E
    have T:2*(k.succ/2)+k.succ%2=2*(k/2)+1:=(splitNat (Nat.succ_pos 1) k.succ).trans (congrArg Nat.succ E.symm)
    exact (((recoverSplit 2 (k.succ/2) (k/2) (k.succ%2) 1).mp (S 2 (k.succ/2) (k/2) (k.succ%2) 1 ((nltIff _ _).mpr (Nat.mod_lt _ (Nat.succ_pos 1))) ((nltIff _ _).mpr (Nat.succ_lt_succ (Nat.zero_lt_succ 0))))).mp T).2
  | succ r =>
    cases r with
    | zero =>
      right
      refine ⟨rfl,?_⟩
      rw [F] at E
      have T:2*(k.succ/2)+k.succ%2=2*(k/2).succ+0:=(splitNat (Nat.succ_pos 1) k.succ).trans ((congrArg Nat.succ E.symm).trans (by rw [Nat.mul_succ,Nat.add_zero]))
      exact (((recoverSplit 2 (k.succ/2) (k/2).succ (k.succ%2) 0).mp (S 2 (k.succ/2) (k/2).succ (k.succ%2) 0 ((nltIff _ _).mpr (Nat.mod_lt _ (Nat.succ_pos 1))) ((nltIff _ _).mpr (Nat.succ_pos 1)))).mp T).2
    | succ r =>
      rw [F] at L
      exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) L)

theorem negNatMulNegSuccCF (a b:Nat) : Int.negOfNat a * Int.negSucc b=Int.ofNat (a*b.succ) := by
  cases a with
  | zero =>
    change Int.negOfNat (0*b.succ)=Int.ofNat (0*b.succ)
    rw [Nat.zero_mul];rfl
  | succ a => rfl

theorem intPowZeroCF (a:Int) : Int.pow a 0=1 := by cases a <;> rfl

theorem intPowSuccCF (S:NatSplitCert) (a:Int) (k:Nat) :
    Int.pow a k.succ=Int.pow a k*a := by
  cases a with
  | ofNat a => rfl
  | negSucc a =>
    change (if k.succ%2=0 then Int.ofNat (Nat.pow a.succ k.succ) else Int.negOfNat (Nat.pow a.succ k.succ))=(if k%2=0 then Int.ofNat (Nat.pow a.succ k) else Int.negOfNat (Nat.pow a.succ k))*Int.negSucc a
    cases parityNextCF S k with
    | inl e =>
      have H:k.succ%2≠0:=fun h=>Nat.noConfusion (e.2.symm.trans h)
      rw [if_pos e.1,if_neg H]
      rfl
    | inr e =>
      have H:k%2≠0:=fun h=>Nat.noConfusion (e.1.symm.trans h)
      rw [if_neg H,if_pos e.2,negNatMulNegSuccCF]
      rfl

theorem zpowZeroCF (n:Nat) (a:ZMod n) : zpow n 0 a=zone n := by
  cases n with
  | zero => exact intPowZeroCF a
  | succ n => rfl
theorem zpowSuccCF (n k:Nat) (a:ZMod n) : zpow n k.succ a=zmul n (zpow n k a) a := by
  cases n with
  | zero => exact intPowSuccCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative a k
  | succ n => rfl

@[instance_reducible] def zmonoid (n:Nat) : Monoid (ZMod n) where
  mul:=zmul n
  mul_assoc:=zmulAssocCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative n
  one:=zone n
  one_mul:=zoneMulCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative n
  mul_one:=zmulOneCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative n
  npow:=zpow n
  npow_zero:=zpowZeroCF n
  npow_succ:=zpowSuccCF n

abbrev zunit (n:Nat) (a:ZMod n) := @IsUnit (ZMod n) (zmonoid n) a

theorem zunitIffInvCF (n:Nat) (a:ZMod n) : zunit n a↔∃ b:ZMod n,zmul n a b=zone n := by
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨u.inv,u.val_inv⟩
  · rintro ⟨b,e⟩
    exact ⟨⟨a,b,e,(zmulCommCF n _ _).trans e⟩,rfl⟩

-- Same Nat monoid data and constructive unit characterization as the
-- published Peanlib ScopePrimeFactorsLeast gateway (the monoid proofs are
-- proof-irrelevant and the computational fields agree).
@[instance_reducible] def znatMonoid : Monoid Nat where
  mul := Nat.mul
  mul_assoc := Peanlib.Compare.mulAssoc
  one := 1
  one_mul := Nat.one_mul
  mul_one := Nat.mul_one
  npow := fun k x=>Nat.pow x k
  npow_zero := fun _x=>rfl
  npow_succ := fun _k _x=>rfl

abbrev znatPrime (n:Nat) := @Irreducible Nat znatMonoid n
abbrev znatUnit (n:Nat) := @IsUnit Nat znatMonoid n

theorem znatUnitOneCF (n:Nat) : znatUnit n↔n=1 := by
  constructor
  · rintro ⟨u,rfl⟩
    have e:u.val*u.inv=1:=u.val_inv
    have h1:0<u.val:=Nat.pos_of_ne_zero (fun hz=>by rw [hz,Nat.zero_mul] at e;cases e)
    have h2:0<u.inv:=Nat.pos_of_ne_zero (fun hz=>by rw [hz,Nat.mul_zero] at e;cases e)
    have le1:u.val*1≤u.val*u.inv:=Nat.mul_le_mul_left u.val h2
    have le2:u.val≤u.val*u.inv:=Eq.mp (congrArg (fun t=>t≤u.val*u.inv) (Nat.mul_one u.val)) le1
    exact Nat.le_antisymm (Nat.le_trans le2 (Nat.le_of_eq e)) h1
  · intro e;cases e
    exact ⟨⟨1,1,rfl,rfl⟩,rfl⟩

theorem znatPrimeLowerCF (p:Nat) (h:znatPrime p) : 1<p := by
  cases p with
  | zero =>
    cases h.isUnit_or_isUnit (a:=0) (b:=0) rfl with
    | inl u => exact False.elim (Nat.noConfusion ((znatUnitOneCF 0).mp u))
    | inr u => exact False.elim (Nat.noConfusion ((znatUnitOneCF 0).mp u))
  | succ p =>
    cases p with
    | zero => exact False.elim (h.not_isUnit ((znatUnitOneCF 1).mpr rfl))
    | succ p => exact Nat.succ_lt_succ (Nat.succ_pos p)

theorem zmodPrimeNeZeroCF (S:NatSplitCert) (p q:Nat) (hp:znatPrime p) (hq:znatPrime q) (h:p≠q) :
    zcast p q≠zzero p := by
  intro e
  have hp0:0<p:=Nat.lt_trans (Nat.zero_lt_succ _) (znatPrimeLowerCF p hp)
  have Z:zcast p 0=zzero p:=(signedCastNatCF p 0).symm.trans (zintZeroCF p)
  have E:q%p=0%p:=(natCastEqCF S p q 0).mp (e.trans Z.symm)
  rw [smallModPACF S _ _ hp0] at E
  have F:=splitNat hp0 q
  rw [E,Nat.add_zero] at F
  cases hq.isUnit_or_isUnit (a:=p) (b:=q/p) F.symm with
  | inl u => exact hp.not_isUnit u
  | inr u =>
    have G: q/p=1:=(znatUnitOneCF _).mp u
    rw [G,Nat.mul_one] at F
    exact h F

end Peanlib.ZModInt
#print axioms Peanlib.ZModInt.znatMonoid
#print axioms Peanlib.ZModInt.znatUnitOneCF
#print axioms Peanlib.ZModInt.znatPrimeLowerCF
#print axioms Peanlib.ZModInt.zmodPrimeNeZeroCF
#print axioms Peanlib.ZModInt.zintMulCF
#print axioms Peanlib.ZModInt.zmulAssocCF
#print axioms Peanlib.ZModInt.zmulOneCF
#print axioms Peanlib.ZModInt.zmulCommCF
#print axioms Peanlib.ZModInt.zpow
#print axioms Peanlib.ZModInt.zpowSuccCF
#print axioms Peanlib.ZModInt.zmonoid
#print axioms Peanlib.ZModInt.zunitIffInvCF
