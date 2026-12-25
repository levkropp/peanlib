import ZModIntSupport
namespace Peanlib.ZModInt
open Peanlib.SignedBits Peanlib.SignedEncoding Peanlib.SignedDiv Peanlib.SignedCongr Peanlib.Compare
open Peanlib.ZModBridge Peanlib.ZModExtBridge

theorem castAddRealizeCF (H:NatSplitCert) (n:Nat) (a b:ZMod n) :
    zout n (zadd n a b)=(zout n a+zout n b)%(n:Int) := by
  have E:zint n (zout n a+zout n b)=zadd n a b := by
    cases n with
    | zero => rfl
    | succ n =>
      change zint n.succ (Int.ofNat (a.val+b.val))=zadd n.succ a b
      exact signedCastNatCF _ _
  exact (congrArg (zout n) E.symm).trans (signedCastOutCF H n _)

theorem castMulRealizeCF (H:NatSplitCert) (n:Nat) (a b:ZMod n) :
    zout n (zmul n a b)=(zout n a*zout n b)%(n:Int) := by
  have E:zint n (zout n a*zout n b)=zmul n a b := by
    cases n with
    | zero => rfl
    | succ n =>
      change zint n.succ (Int.ofNat (a.val*b.val))=zmul n.succ a b
      exact signedCastNatCF _ _
  exact (congrArg (zout n) E.symm).trans (signedCastOutCF H n _)

theorem liftedSubCF (m a b:Nat) (hb:b≤m) :
    Int.ofNat ((m-b)+a)=(a:Int)-(b:Int)+(m:Int) := by
  let A:=natCode a;let B:=rawNeg (natCode b);let M:=natCode m
  have E:=add_correct (rawAdd A B) M (add_correct _ _ (natCode_correct a) (neg_correct _ (natCode_correct b))) (natCode_correct m)
  refine (natCode_correct ((m-b)+a)).symm.trans (((eqv_iff _ _).mp ?_).trans E)
  change ((m-b)+a)+((0+b)+0)=0+((a+0)+m)
  rw [Nat.add_zero,Nat.zero_add,Nat.add_zero,Nat.add_right_comm (m-b) a b,Nat.add_comm (m-b) b,addSub hb,Nat.add_comm m a]
  exact (Nat.zero_add _).symm

theorem liftedSubModCF (m a b:Nat) (hb:b≤m) :
    (Int.ofNat ((m-b)+a))%(m:Int)=((a:Int)-(b:Int))%(m:Int) := by
  have E := liftedSubCF m a b hb
  have F:Int.ofNat m=Int.ofNat m*1 := (congrArg Int.ofNat (Nat.mul_one m)).symm
  exact intCongrOfDecomp (Int.ofNat ((m-b)+a)) (Int.ofNat m) 1 ((a:Int)-(b:Int))
    (E.trans (congrArg (fun z=>((a:Int)-(b:Int))+z) F))

theorem castSubRealizeCF (H:NatSplitCert) (n:Nat) (a b:ZMod n) :
    zout n (zsub n a b)=(zout n a-zout n b)%(n:Int) := by
  cases n with
  | zero => exact (signedCastOutCF H 0 (Int.sub a b))
  | succ n =>
    have E:zint n.succ (Int.ofNat (n.succ-b.val+a.val))=zsub n.succ a b := signedCastNatCF _ _
    exact (congrArg (zout n.succ) E.symm).trans ((signedCastOutCF H n.succ _).trans (liftedSubModCF n.succ a.val b.val (Nat.le_of_lt b.isLt)))

theorem castNegRealizeCF (H:NatSplitCert) (n:Nat) (a:ZMod n) :
    zout n (zneg n a)=(-zout n a)%(n:Int) := by
  cases n with
  | zero => exact signedCastOutCF H 0 (Int.neg a)
  | succ n =>
    have F:zint n.succ (Int.ofNat (n.succ-a.val))=zneg n.succ a := signedCastNatCF _ _
    apply (congrArg (zout n.succ) F.symm).trans
    apply (signedCastOutCF H n.succ _).trans
    have E := liftedSubModCF n.succ 0 a.val (Nat.le_of_lt a.isLt)
    rw [Nat.add_zero] at E
    change Int.ofNat ((n.succ-a.val)%n.succ)=(0+ -(a.val:Int))%(n.succ:Int) at E
    rw [zeroAddCF] at E
    exact E

theorem intNatAbsZeroCF (a:Int) : a.natAbs=0 ↔ a=0 := by
  cases a with
  | ofNat a => exact ⟨congrArg Int.ofNat,Int.ofNat.inj⟩
  | negSucc a => exact ⟨fun h=>False.elim (Nat.noConfusion h),fun h=>False.elim (Int.noConfusion h)⟩

theorem valZeroCF (H:NatSplitCert) (n:Nat) (a:ZMod n) : a.val=0↔a=zzero n := by
  cases n with
  | zero => exact intNatAbsZeroCF a
  | succ n =>
    constructor
    · intro e
      have E := castRightInverseCF H n.succ a
      change zint n.succ (Int.ofNat a.val)=a at E
      rw [e] at E
      change zint n.succ 0=a at E
      rw [zintZeroCF] at E
      exact E.symm
    · intro e
      exact congrArg Fin.val e


theorem zintOneCF (n:Nat) : zint n 1=zone n := by cases n <;> rfl

theorem intDoubleCF (a:Int) : (2:Int)*a=a+a := by
  let A:=encode a
  have x:=mul_correct (natCode 2) A (natCode_correct 2) (decode_encode a)
  have y:=add_correct A A (decode_encode a) (decode_encode a)
  apply x.symm.trans
  refine ((eqv_iff _ _).mp ?_).trans y
  change (2*A.pos+0*A.neg)+(A.neg+A.neg)=(0*A.pos+2*A.neg)+(A.pos+A.pos)
  rw [Nat.zero_mul,Nat.add_zero,Nat.zero_mul,Nat.zero_add]
  have two (n:Nat) : 2*n=n+n := (Nat.succ_mul 1 n).trans (congrArg (fun z=>z+n) (Nat.one_mul n))
  rw [two A.pos,two A.neg,Nat.add_comm (A.pos+A.pos)]

theorem intEvenCF (H:NatSplitCert) (n:Int) :
    zint 2 n=zzero 2 ↔ ∃ q:Int,n=q+q := by
  refine (signedCastDvdCF H 2 n).trans ?_
  constructor
  · rintro ⟨q,e⟩
    exact ⟨q,e.trans (intDoubleCF q)⟩
  · rintro ⟨q,e⟩
    exact ⟨q,e.trans (intDoubleCF q).symm⟩

theorem intOddCF (H:NatSplitCert) (n:Int) :
    zint 2 n=zone 2 ↔ ∃ q:Int,n=2*q+1 := by
  rw [←zintOneCF]
  refine (signedCastEqCF H 2 n 1).trans ?_
  constructor
  · intro h
    have E:n%2=1:=h
    refine ⟨n/2,?_⟩
    exact (edivDecompose n 2).trans ((congrArg (fun x:Int=>x+2*(n/2)) E).trans (intAddCommCF _ _))
  · rintro ⟨q,e⟩
    exact intCongrOfDecomp n 2 q 1 (e.trans (intAddCommCF _ _))

theorem natDoubleCF (n:Nat) : 2*n=n+n := (Nat.succ_mul 1 n).trans (congrArg (fun z=>z+n) (Nat.one_mul n))

theorem natEvenCF (H:NatSplitCert) (n:Nat) :
    zcast 2 n=zzero 2 ↔ ∃ q:Nat,n=q+q := by
  change zcast 2 n=zcast 2 0 ↔ _
  refine (natCastEqCF H 2 n 0).trans ?_
  constructor
  · intro h
    have E:n%2=0:=h
    refine ⟨n/2,?_⟩
    have F:=splitNat (Nat.succ_pos 1) n
    rw [E,Nat.add_zero,natDoubleCF] at F
    exact F.symm
  · rintro ⟨q,e⟩
    exact (dvdMod 2 n).mp ⟨q,e.trans (natDoubleCF q).symm⟩

theorem natOddCF (H:NatSplitCert) (n:Nat) :
    zcast 2 n=zone 2 ↔ ∃ q:Nat,n=2*q+1 := by
  change zcast 2 n=zcast 2 1 ↔ _
  refine (natCastEqCF H 2 n 1).trans ?_
  constructor
  · intro h
    have E:n%2=1:=h
    refine ⟨n/2,?_⟩
    have F:=splitNat (Nat.succ_pos 1) n
    rw [E] at F
    exact F.symm
  · rintro ⟨q,e⟩
    have U := ((recoverSplit 2 (n/2) q (n%2) 1).mp (H 2 (n/2) q (n%2) 1
        ((negLeIff _ _).mpr (Nat.mod_lt n (Nat.succ_pos 1))) ((negLeIff _ _).mpr (Nat.le_refl 2)))).mp
        ((splitNat (Nat.succ_pos 1) n).trans e)
    exact U.2

theorem natOddNeZeroCF (H:NatSplitCert) (P:NatParityCert) (n:Nat) :
    zcast 2 n≠zzero 2 ↔ ∃ q:Nat,n=2*q+1 := by
  have E : zcast 2 n=zzero 2 ↔ n%2=0:=natCastEqCF H 2 n 0
  have F : zcast 2 n=zone 2 ↔ n%2=1:=natCastEqCF H 2 n 1
  constructor
  · intro h
    exact (natOddCF H n).mp (F.mpr (P (n%2) ((negLeIff _ _).mpr (Nat.mod_lt n (Nat.succ_pos 1))) (fun e=>h (E.mpr e))))
  · intro h no
    have r0:=E.mp no
    have r1:=F.mp ((natOddCF H n).mpr h)
    exact Nat.noConfusion (r0.symm.trans r1)
end Peanlib.ZModInt
#print axioms Peanlib.ZModInt.castAddRealizeCF
#print axioms Peanlib.ZModInt.castMulRealizeCF
#print axioms Peanlib.ZModInt.liftedSubCF
#print axioms Peanlib.ZModInt.liftedSubModCF
#print axioms Peanlib.ZModInt.castSubRealizeCF
#print axioms Peanlib.ZModInt.castNegRealizeCF
#print axioms Peanlib.ZModInt.intNatAbsZeroCF
#print axioms Peanlib.ZModInt.valZeroCF

#print axioms Peanlib.ZModInt.zintOneCF
#print axioms Peanlib.ZModInt.intDoubleCF
#print axioms Peanlib.ZModInt.intEvenCF
#print axioms Peanlib.ZModInt.intOddCF
#print axioms Peanlib.ZModInt.natDoubleCF
#print axioms Peanlib.ZModInt.natEvenCF
#print axioms Peanlib.ZModInt.natOddCF
#print axioms Peanlib.ZModInt.natOddNeZeroCF
