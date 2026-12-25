import ZModPowerCoprimeSupport
import Mathlib.Data.ZMod.Units
import ModeqPort_87068eb59b1651bb
namespace Peanlib.ZModInt
open Peanlib.FinSigned Peanlib.SignedBits Peanlib.SignedEncoding Peanlib.SignedDiv Peanlib.SignedCongr Peanlib.Compare
open Peanlib.ZModBridge Peanlib.ZModExtBridge

def rawSubX (a b:Code):Code := rawAdd a (rawNeg b)

theorem rawSubCorrectX (a b:Code) {x y:Int} (hx:decode a=x) (hy:decode b=y) :
  decode (rawSubX a b)=x-y := by
  have E:=add_correct a (rawNeg b) hx (neg_correct b hy)
  rw [←Int.sub_eq_add_neg] at E
  exact E

def XgcdStepCert:Prop := ∀ x y q sp sn tp tn up un vp vn:Nat,
  Eqv
    (rawAdd (rawMul (natCode x) (rawSubX ⟨up,un⟩ (rawMul (natCode q) ⟨sp,sn⟩)))
      (rawMul (natCode y) (rawSubX ⟨vp,vn⟩ (rawMul (natCode q) ⟨tp,tn⟩))))
    (rawSubX
      (rawAdd (rawMul (natCode x) ⟨up,un⟩) (rawMul (natCode y) ⟨vp,vn⟩))
      (rawMul (natCode q) (rawAdd (rawMul (natCode x) ⟨sp,sn⟩) (rawMul (natCode y) ⟨tp,tn⟩))))

theorem weightedSubCF (C:XgcdStepCert) (x y q:Nat) (s t u v:Int) :
  (x:Int)*(u-(q:Int)*s)+(y:Int)*(v-(q:Int)*t)=((x:Int)*u+(y:Int)*v)-(q:Int)*((x:Int)*s+(y:Int)*t) := by
  let X:=natCode x;let Y:=natCode y;let Q:=natCode q
  let S:=encode s;let T:=encode t;let U:=encode u;let V:=encode v
  let LS:=rawSubX U (rawMul Q S);let LT:=rawSubX V (rawMul Q T)
  let L:=rawAdd (rawMul X LS) (rawMul Y LT)
  let R:=rawSubX (rawAdd (rawMul X U) (rawMul Y V)) (rawMul Q (rawAdd (rawMul X S) (rawMul Y T)))
  have E:Eqv L R:=C x y q S.pos S.neg T.pos T.neg U.pos U.neg V.pos V.neg
  have LSd:=rawSubCorrectX U (rawMul Q S) (decode_encode u) (mul_correct Q S (natCode_correct q) (decode_encode s))
  have LTd:=rawSubCorrectX V (rawMul Q T) (decode_encode v) (mul_correct Q T (natCode_correct q) (decode_encode t))
  have Ld:=add_correct (rawMul X LS) (rawMul Y LT) (mul_correct X LS (natCode_correct x) LSd) (mul_correct Y LT (natCode_correct y) LTd)
  have U1:=add_correct (rawMul X U) (rawMul Y V) (mul_correct X U (natCode_correct x) (decode_encode u)) (mul_correct Y V (natCode_correct y) (decode_encode v))
  have S1:=add_correct (rawMul X S) (rawMul Y T) (mul_correct X S (natCode_correct x) (decode_encode s)) (mul_correct Y T (natCode_correct y) (decode_encode t))
  have Rd:=rawSubCorrectX _ _ U1 (mul_correct Q _ (natCode_correct q) S1)
  exact Ld.symm.trans (((eqv_iff L R).mp E).trans Rd)

theorem remSignedSplitCF (r b:Nat) (hr:0<r) : Int.ofNat (b%r)=Int.ofNat b-Int.ofNat (b/r)*Int.ofNat r := by
  have E:r*(b/r)+b%r=b:=splitNat hr b
  have L:r*(b/r)≤b:=Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq E)
  change Int.ofNat (b%r)=Int.ofNat b-Int.ofNat ((b/r)*r)
  rw [Nat.mul_comm (b/r) r,intSubNatOfLeCF _ _ L]
  exact congrArg Int.ofNat (by
    apply addLeftCancelCF (n:=r*(b/r))
    rw [E,addSub L])

abbrev XState := Int→Int→Nat→Int→Int→Nat×Int×Int
abbrev xstep (r:Nat) (rec:(m:Nat)→m<r→XState) : XState :=
  fun s t b u v=>match r with
  | 0=>(b,u,v)
  | Nat.succ k=>
    let q:=b/k.succ
    rec (b%k.succ) (Nat.mod_lt _ (Nat.succ_pos _)) (u-(q:Int)*s) (v-(q:Int)*t) k.succ s t

abbrev xrun (fuel r:Nat) (h:r<fuel) : XState :=
  WellFounded.Nat.fix.go (motive:=fun _=>XState) (fun x=>x) (fun r rec=>xstep r rec) fuel r h

theorem xgcdRunEq (r:Nat) (s t:Int) (b:Nat) (u v:Int) :
  Nat.xgcdAux r s t b u v=xrun (WellFounded.Nat.eager (r+1)) r (by rw [WellFounded.Nat.eager_eq];exact Nat.lt_succ_self _) s t b u v := by
  delta Nat.xgcdAux Nat.strongRec
  rfl

theorem xrunInvariantCF (C:XgcdStepCert) (x y:Nat) (fuel r:Nat) (h:r<fuel) (s t:Int) (b:Nat) (u v:Int)
    (P:Int.ofNat r=(x:Int)*s+(y:Int)*t) (Q:Int.ofNat b=(x:Int)*u+(y:Int)*v) :
    greatest r b (xrun fuel r h s t b u v).1 ∧
      Int.ofNat (xrun fuel r h s t b u v).1=(x:Int)*(xrun fuel r h s t b u v).2.1+(y:Int)*(xrun fuel r h s t b u v).2.2 := by
  induction fuel generalizing r s t b u v with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ fuel ih =>
    cases r with
    | zero => exact ⟨⟨dvdToZero b,dvdSelf b,fun _ _ e=>e⟩,Q⟩
    | succ r =>
      have hp:=Nat.succ_pos r
      have lt:=Nat.lt_of_lt_of_le (Nat.mod_lt b hp) (Nat.le_of_lt_succ h)
      let q:=b/r.succ
      have N:Int.ofNat (b%r.succ)=(x:Int)*(u-(q:Int)*s)+(y:Int)*(v-(q:Int)*t) :=
        (remSignedSplitCF r.succ b hp).trans ((congrArg₂ (fun A B:Int=> A-(q:Int)*B) Q P).trans (weightedSubCF C x y q s t u v).symm)
      have E:=ih (b%r.succ) lt (u-(q:Int)*s) (v-(q:Int)*t) r.succ s t N P
      exact ⟨stepGreatest hp E.1,E.2⟩

theorem xgcdInvariantCF (C:XgcdStepCert) (x y r:Nat) (s t:Int) (b:Nat) (u v:Int)
    (P:Int.ofNat r=(x:Int)*s+(y:Int)*t) (Q:Int.ofNat b=(x:Int)*u+(y:Int)*v) :
    greatest r b (Nat.xgcdAux r s t b u v).1 ∧
      Int.ofNat (Nat.xgcdAux r s t b u v).1=(x:Int)*(Nat.xgcdAux r s t b u v).2.1+(y:Int)*(Nat.xgcdAux r s t b u v).2.2 := by
  rw [xgcdRunEq]
  exact xrunInvariantCF C x y _ _ _ _ _ _ _ _ P Q

theorem intGcdBezoutCF (C:XgcdStepCert) (x y:Nat) : Int.ofNat (Nat.gcd x y)=(x:Int)*Nat.gcdA x y+(y:Int)*Nat.gcdB x y := by
  have P:Int.ofNat x=(x:Int)*1+(y:Int)*0:=by
    rw [intMulOneCF]
    change Int.ofNat x=Int.ofNat x+Int.ofNat (y*0)
    rw [Nat.mul_zero]
    exact (addZeroCF _).symm
  have Q:Int.ofNat y=(x:Int)*0+(y:Int)*1:=by
    rw [intMulOneCF]
    change Int.ofNat y=Int.ofNat (x*0)+Int.ofNat y
    rw [Nat.mul_zero]
    exact (zeroAddCF _).symm
  have E:=xgcdInvariantCF C x y x 1 0 y 0 1 P Q
  have G: (Nat.xgcdAux x 1 0 y 0 1).1=Nat.gcd x y:=(greatestIff _ _ _).mp E.1
  exact (congrArg Int.ofNat G.symm).trans E.2

theorem gcdACZeroCF (n:Nat) : Nat.gcdA 0 n=0 := by
  unfold Nat.gcdA Nat.xgcd
  rw [xgcdRunEq]
  rfl

theorem zcastZeroCF' (n:Nat) : zcast n 0=zzero n :=
  (signedCastNatCF n 0).symm.trans (zintZeroCF n)

theorem zcastSelfCF (S:NatSplitCert) (n:Nat) : zcast n n=zzero n := by
  apply ((natCastEqCF S n n 0).mpr ?_).trans (zcastZeroCF' n)
  exact ((dvdMod n n).mp (dvdSelf n)).trans ((dvdMod n 0).mp (dvdToZero n)).symm

theorem zmulZeroCF (S:NatSplitCert) (n:Nat) (a:ZMod n) : zmul n a (zzero n)=zzero n := by
  cases n with
  | zero =>
    change Int.mul a 0=0
    cases a with
    | ofNat a => rfl
    | negSucc a => rfl
  | succ m =>
    apply finEqCF
    change (a.val*(0%m.succ))%m.succ=0%m.succ
    rw [smallModPACF S _ 0 (Nat.succ_pos m),Nat.mul_zero]
    exact smallModPACF S _ 0 (Nat.succ_pos m)

theorem zaddZeroCF (S:NatSplitCert) (n:Nat) (a:ZMod n) : zadd n a (zzero n)=a := by
  cases n with
  | zero => exact addZeroCF a
  | succ m =>
    apply finEqCF
    change (a.val+0%m.succ)%m.succ=a.val
    rw [smallModPACF S _ 0 (Nat.succ_pos m),Nat.add_zero]
    exact smallModPACF S _ _ a.isLt

theorem zmodBezoutCF (S:NatSplitCert) (C:XgcdStepCert) (n a:Nat) :
    zmul n (zcast n a) (zint n (Nat.gcdA a n))=zcast n (Nat.gcd a n) := by
  have E:=congrArg (zint n) (intGcdBezoutCF C a n)
  rw [show zint n (Int.ofNat (Nat.gcd a n))=zcast n (Nat.gcd a n) from signedCastNatCF _ _] at E
  have A:=zintAddCF S n ((a:Int)*Nat.gcdA a n) ((n:Int)*Nat.gcdB a n)
  have B:=zintMulCF S n (a:Int) (Nat.gcdA a n)
  have D:=zintMulCF S n (n:Int) (Nat.gcdB a n)
  rw [signedCastNatCF] at B D
  rw [zcastSelfCF S,zmulCommCF n (zzero n),zmulZeroCF S] at D
  exact ((zaddZeroCF S n _).symm.trans ((congrArg₂ (zadd n) B.symm D.symm).trans (A.symm.trans E.symm)))

def zinv (n:Nat) : ZMod n→ZMod n :=
  Nat.casesOn n Int.sign (fun m a=>zint m.succ (Nat.gcdA a.val m.succ))

theorem zinvZeroCF (S:NatSplitCert) (n:Nat) : zinv n (zzero n)=zzero n := by
  cases n with
  | zero => rfl
  | succ m =>
    change zint m.succ (Nat.gcdA (0%m.succ) m.succ)=zzero m.succ
    rw [smallModPACF S _ 0 (Nat.succ_pos m),gcdACZeroCF]
    exact zintZeroCF m.succ

theorem gcdZeroRightCF (n:Nat) : Nat.gcd n 0=n :=
  ((greatestIff n 0 n).mp ⟨dvdSelf n,dvdToZero n,fun d h _=>h⟩).symm

theorem intSignMulCF (a:Int) : Int.mul a (Int.sign a)=Int.ofNat a.natAbs := by
  cases a with
  | ofNat a =>
    cases a with
    | zero => rfl
    | succ a => exact congrArg Int.ofNat (Nat.mul_one a.succ)
  | negSucc a => exact congrArg Int.ofNat (Nat.mul_one a.succ)

theorem zmulInvGcdCF (S:NatSplitCert) (C:XgcdStepCert) (n:Nat) (a:ZMod n) :
    zmul n a (zinv n a)=zcast n (Nat.gcd a.val n) := by
  cases n with
  | zero =>
    change Int.mul a (Int.sign a)=Int.ofNat (Nat.gcd a.natAbs 0)
    rw [gcdZeroRightCF]
    exact intSignMulCF a
  | succ m =>
    have E:zcast m.succ a.val=a:=(signedCastNatCF _ _).symm.trans (castRightInverseCF S m.succ a)
    exact (congrArg (fun z=>zmul m.succ z (zinv m.succ a)) E.symm).trans (zmodBezoutCF S C m.succ a.val)

theorem gcdOneRightCF (n:Nat) : Nat.gcd n 1=1 := by
  have G:=gcdGreatest n 1
  have L:Nat.gcd n 1≤1:=dvdSmaller G.2.1 (fun e=>Nat.noConfusion e)
  have H:1≤Nat.gcd n 1:=by
    cases E:Nat.gcd n 1 with
    | zero =>
      obtain ⟨q,F⟩:=G.2.1
      rw [E,Nat.zero_mul] at F
      exact False.elim (Nat.noConfusion F)
    | succ g => exact Nat.succ_le_succ (Nat.zero_le _)
  exact Nat.le_antisymm L H

theorem gcdOneLeftCF (n:Nat) : Nat.gcd 1 n=1 := by
  have G:=gcdGreatest 1 n
  have L:Nat.gcd 1 n≤1:=dvdSmaller G.1 (fun e=>Nat.noConfusion e)
  have H:1≤Nat.gcd 1 n:=by
    cases E:Nat.gcd 1 n with
    | zero =>
      obtain ⟨q,F⟩:=G.1
      rw [E,Nat.zero_mul] at F
      exact False.elim (Nat.noConfusion F)
    | succ g => exact Nat.succ_le_succ (Nat.zero_le _)
  exact Nat.le_antisymm L H

theorem zinvOneCF (S:NatSplitCert) (C:XgcdStepCert) (n:Nat) : zinv n (zone n)=zone n := by
  have E:=zmulInvGcdCF S C n (zone n)
  rw [zoneMulCF S] at E
  cases Nat.decEq n 1 with
  | isTrue h => exact @Subsingleton.elim _ ((zmodSubsingletonCF S n).mpr h) _ _
  | isFalse h =>
    have V:(zone n).val=1:=by
      cases n with
      | zero => rfl
      | succ m =>
        have L:1<m.succ:=by
          cases m with
          | zero => exact False.elim (h rfl)
          | succ m=>exact Nat.succ_lt_succ (Nat.succ_pos m)
        exact smallModPACF S _ 1 L
    rw [V,gcdOneLeftCF] at E
    exact E.trans ((signedCastNatCF n 1).symm.trans (zintOneCF n))

theorem negPairMulNatCF (a:Nat) (b:Int) : (-Int.ofNat a)*(-b)=Int.ofNat a*b := by
  cases a with
  | zero =>
    cases b with
    | ofNat b =>
      cases b with
      | zero => rfl
      | succ b =>
        change Int.negOfNat (0*b.succ)=Int.ofNat (0*b.succ)
        rw [Nat.zero_mul];rfl
    | negSucc b =>
      change Int.ofNat (0*b.succ)=Int.negOfNat (0*b.succ)
      rw [Nat.zero_mul];rfl
  | succ a =>
    cases b with
    | ofNat b => cases b <;> rfl
    | negSucc b => rfl

theorem zunitCastGcdCF (S:NatSplitCert) (C:XgcdStepCert) (n:Nat) (a:Int) :
    zunit n (zint n a)↔Nat.gcd a.natAbs n=1 := by
  constructor
  · intro hu
    obtain ⟨b,E⟩:=(zunitIffInvCF n _).mp hu
    let y:=zout n b
    have EQ:zint n (a*y)=zint n 1:=(zintMulCF S n a y).trans ((congrArg (zmul n (zint n a)) (castRightInverseCF S n b)).trans (E.trans (zintOneCF n).symm))
    have M: Int.ModEq (n:Int) (a*y) 1:=(signedCastEqCF S n _ _).mp EQ
    let d:=Nat.gcd a.natAbs n
    have G:=gcdGreatest a.natAbs n
    have hda:(d:Int)∣a:=(Peanlib.SignedMagnitude.dvdMagnitudeCF (d:Int) a).mpr G.1
    have hdn:(d:Int)∣(n:Int):=(Peanlib.SignedMagnitude.dvdMagnitudeCF (d:Int) (n:Int)).mpr G.2.1
    have hdprod:(d:Int)∣a*y:=by
      obtain ⟨k,e⟩:=hda
      exact ⟨k*y,(congrArg (fun z:Int=>z*y) e).trans (intMulAssocCF _ _ _)⟩
    have MD: Int.ModEq (d:Int) (a*y) 1:=modeq_auto_int_modeq_of_dvd (d:Int) (n:Int) (a*y) 1 hdn M
    have DE:zint d (a*y)=zone d:=((signedCastEqCF S d _ _).mpr MD).trans (zintOneCF d)
    exact (zmodOneZeroCF S d).mp (DE.symm.trans ((signedCastDvdCF S d _).mpr hdprod))
  · intro h
    apply (zunitIffInvCF n _).mpr
    cases a with
    | ofNat a =>
      refine ⟨zint n (Nat.gcdA a n),?_⟩
      rw [show zint n (Int.ofNat a)=zcast n a from signedCastNatCF n a,zmodBezoutCF S C]
      have E:Nat.gcd a n=1:=h
      rw [E]
      exact (signedCastNatCF n 1).symm.trans (zintOneCF n)
    | negSucc a =>
      refine ⟨zint n (-(Nat.gcdA a.succ n)),?_⟩
      change zmul n (zint n (-(Int.ofNat a.succ))) (zint n (-(Nat.gcdA a.succ n)))=zone n
      rw [←zintMulCF S,negPairMulNatCF,zintMulCF S,show zint n (Int.ofNat a.succ)=zcast n a.succ from signedCastNatCF n a.succ,zmodBezoutCF S C]
      have E:Nat.gcd a.succ n=1:=h
      rw [E]
      exact (signedCastNatCF n 1).symm.trans (zintOneCF n)

theorem zunitGcdCF (S:NatSplitCert) (C:XgcdStepCert) (n:Nat) (a:ZMod n) :
    zunit n a↔Nat.gcd a.val n=1 := by
  have E: (zout n a).natAbs=a.val:=by cases n <;> rfl
  have F:=zunitCastGcdCF S C n (zout n a)
  rw [castRightInverseCF S,E] at F
  exact F

theorem zunitNatCF (S:NatSplitCert) (C:XgcdStepCert) (n a:Nat) :
    zunit n (zcast n a)↔Nat.gcd a n=1 := by
  have F:=zunitCastGcdCF S C n (Int.ofNat a)
  rw [show zint n (Int.ofNat a)=zcast n a from signedCastNatCF n a] at F
  exact F

theorem zmulInvUnitCF (S:NatSplitCert) (C:XgcdStepCert) (n:Nat) (a:ZMod n) (h:zunit n a) :
    zmul n a (zinv n a)=zone n := by
  rw [zmulInvGcdCF S C,(zunitGcdCF S C n a).mp h]
  exact (signedCastNatCF n 1).symm.trans (zintOneCF n)

theorem zinvMulUnitCF (S:NatSplitCert) (C:XgcdStepCert) (n:Nat) (a:ZMod n) (h:zunit n a) :
    zmul n (zinv n a) a=zone n :=
  (zmulCommCF n _ _).trans (zmulInvUnitCF S C n a h)

theorem zinvEqCF (S:NatSplitCert) (C:XgcdStepCert) (n:Nat) (a b:ZMod n) (h:zmul n a b=zone n) :
    zinv n a=b := by
  have U:zunit n a:=(zunitIffInvCF n a).mpr ⟨b,h⟩
  calc
    _ = zmul n (zinv n a) (zone n) := (zmulOneCF S n _).symm
    _ = zmul n (zinv n a) (zmul n a b) := congrArg (zmul n (zinv n a)) h.symm
    _ = zmul n (zmul n (zinv n a) a) b := (zmulAssocCF S n _ _ _).symm
    _ = zmul n (zone n) b := congrArg (fun z=>zmul n z b) (zinvMulUnitCF S C n a U)
    _ = b := zoneMulCF S n b

theorem zinvNegOneCF (S:NatSplitCert) (C:XgcdStepCert) (n:Nat) : zinv n (zneg n (zone n))=zneg n (zone n) := by
  apply zinvEqCF S C
  rw [←zintOneCF n,←zintNegCF S,←zintMulCF S]
  rfl

theorem zinvMulEqOneIffCF (S:NatSplitCert) (C:XgcdStepCert) (n:Nat) (a b:ZMod n) (ha:zunit n a) :
    zmul n (zinv n a) b=zone n↔a=b := by
  constructor
  · intro E
    have F:=congrArg (zmul n a) E
    rw [←zmulAssocCF S,zmulInvUnitCF S C _ _ ha,zoneMulCF S,zmulOneCF S] at F
    exact F.symm
  · intro e
    rw [←e]
    exact zinvMulUnitCF S C n a ha

theorem zcastModPACF (S:NatSplitCert) (n a:Nat) : zcast n (a%n)=zcast n a := by
  apply (natCastEqCF S n _ _).mpr
  cases n with
  | zero => exact modZero (a%0)
  | succ m => exact smallModPACF S _ _ (Nat.mod_lt _ (Nat.succ_pos _))

theorem zmodCoprimeModCF (S:NatSplitCert) (C:XgcdStepCert) (m n:Nat) :
    Nat.gcd (m%n) n=1↔Nat.gcd m n=1 :=
  (zunitNatCF S C n (m%n)).symm.trans ((iff_of_eq (congrArg (zunit n) (zcastModPACF S n m))).trans (zunitNatCF S C n m))

theorem gcdCommXCF (a b:Nat) : Nat.gcd a b=Nat.gcd b a := by
  have G:=gcdGreatest a b
  exact (greatestIff b a _).mp ⟨G.2.1,G.1,fun d hb ha=>G.2.2 d ha hb⟩

theorem zmodPrimeUnitCF (S:NatSplitCert) (C:XgcdStepCert) (n p:Nat) (hp:znatPrime p) :
    zunit n (zcast n p)↔¬p∣n := by
  constructor
  · intro h e
    exact (primeGcdDvdCF p n hp).mp e ((gcdCommXCF p n).symm.trans ((zunitNatCF S C n p).mp h))
  · intro h
    apply (zunitNatCF S C n p).mpr
    cases Nat.decEq (Nat.gcd n p) 1 with
    | isTrue e => exact (gcdCommXCF p n).trans e
    | isFalse e => exact False.elim (h ((primeGcdDvdCF p n hp).mpr e))

theorem zmodNatMulInvCF (S:NatSplitCert) (C:XgcdStepCert) (n a:Nat) (h:Nat.gcd a n=1) :
    zmul n (zcast n a) (zinv n (zcast n a))=zone n :=
  zmulInvUnitCF S C n (zcast n a) ((zunitNatCF S C n a).mpr h)

theorem zmodNatMulValInvCF (S:NatSplitCert) (C:XgcdStepCert) (m n:Nat) (h:Nat.gcd m n=1) :
    zmul n (zcast n m) (zcast n (zinv n (zcast n m)).val)=zone n := by
  cases n with
  | zero =>
    rw [gcdZeroRightCF] at h
    rw [h]
    rfl
  | succ n =>
    have E:zcast n.succ (zinv n.succ (zcast n.succ m)).val=zinv n.succ (zcast n.succ m):=
      (signedCastNatCF _ _).symm.trans (castRightInverseCF S n.succ _)
    rw [E]
    exact zmodNatMulInvCF S C n.succ m h

theorem zmodValInvMulCF (S:NatSplitCert) (C:XgcdStepCert) (m n:Nat) (h:Nat.gcd m n=1) :
    zmul n (zcast n (zinv n (zcast n m)).val) (zcast n m)=zone n :=
  (zmulCommCF n _ _).trans (zmodNatMulValInvCF S C m n h)

abbrev zunits (n:Nat) := @Units (ZMod n) (zmonoid n)

def zunitOfNatCF (S:NatSplitCert) (C:XgcdStepCert) (n a:Nat) (h:Nat.gcd a n=1) : zunits n :=
  ⟨zcast n a,zinv n (zcast n a),zmodNatMulInvCF S C n a h,
    (zmulCommCF n _ _).trans (zmodNatMulInvCF S C n a h)⟩

theorem zcoeUnitNatCF (S:NatSplitCert) (C:XgcdStepCert) (n a:Nat) (h:Nat.gcd a n=1) :
    (zunitOfNatCF S C n a h).val=zcast n a := by rfl

theorem zvalUnitCoprimeCF (S:NatSplitCert) (C:XgcdStepCert) (n:Nat) (u:zunits n) :
    Nat.gcd u.val.val n=1 :=
  (zunitGcdCF S C n u.val).mp ⟨u,rfl⟩

theorem zinvUnitCF (S:NatSplitCert) (C:XgcdStepCert) (n:Nat) (u:zunits n) :
    zinv n u.val=u.inv :=
  zinvEqCF S C n u.val u.inv u.val_inv

theorem zinvIsUnitCF (S:NatSplitCert) (C:XgcdStepCert) (n:Nat) (a:Int) (h:zunit n (zint n a)) :
    zunit n (zinv n (zint n a)) :=
  (zunitIffInvCF n _).mpr ⟨zint n a,zinvMulUnitCF S C n _ h⟩

theorem intMulCommXCF (a b:Int) : a*b=b*a := zmulCommCF 0 a b

theorem rawMulNegLeftXCF (a b:Code) : rawMul (rawNeg a) b=rawNeg (rawMul a b) := by
  change Code.mk (a.neg*b.pos+a.pos*b.neg) (a.pos*b.pos+a.neg*b.neg)=Code.mk (a.neg*b.pos+a.pos*b.neg) (a.pos*b.pos+a.neg*b.neg)
  rfl

theorem intNegMulXCF (a b:Int) : (-a)*b= -(a*b) := by
  let A:=encode a;let B:=encode b
  have P:=mul_correct (rawNeg A) B (neg_correct A (decode_encode a)) (decode_encode b)
  have Q:=neg_correct (rawMul A B) (mul_correct A B (decode_encode a) (decode_encode b))
  exact P.symm.trans ((congrArg decode (rawMulNegLeftXCF A B)).trans Q)

def icoprimeX (a b:Int):Prop := ∃ u v:Int, u*a+v*b=1

theorem icoprimeCommXCF (a b:Int) : icoprimeX a b↔icoprimeX b a := by
  constructor
  · rintro ⟨u,v,E⟩
    exact ⟨v,u,(intAddCommCF _ _).trans E⟩
  · rintro ⟨u,v,E⟩
    exact ⟨v,u,(intAddCommCF _ _).trans E⟩

theorem zunitIntCoprimeCF (S:NatSplitCert) (n:Nat) (a:Int) :
    zunit n (zint n a)↔icoprimeX a (n:Int) := by
  constructor
  · intro hu
    obtain ⟨b,E⟩:=(zunitIffInvCF n _).mp hu
    let y:=zout n b
    have EQ:zint n (a*y)=zint n 1:=(zintMulCF S n a y).trans ((congrArg (zmul n (zint n a)) (castRightInverseCF S n b)).trans (E.trans (zintOneCF n).symm))
    have M: Int.ModEq (n:Int) (a*y) 1:=(signedCastEqCF S n _ _).mp EQ
    have G:rawCongr (natCode n) (encode (a*y)) (natCode 1):=(negCongrIff _ _ _).mp ((modEqBridge _ _ _ (natCode_correct n) (decode_encode _) (natCode_correct 1)).mpr M)
    obtain ⟨t,T⟩:=(rawCongrDecode _ _ _).mp G
    rw [decode_encode,natCode_correct,natCode_correct] at T
    refine ⟨y,-t,?_⟩
    rw [intMulCommXCF y a,intNegMulXCF,intMulCommXCF t (n:Int),←Int.sub_eq_add_neg,T]
    exact (congrArg (fun z:Int=>z-(n:Int)*t) (intAddCommCF _ _)).trans (Peanlib.SignedMagnitude.addSubCancelCF _ _)
  · rintro ⟨u,v,E⟩
    apply (zunitIffInvCF n _).mpr
    refine ⟨zint n u,?_⟩
    have Z:=congrArg (zint n) E
    have A:=zintAddCF S n (u*a) (v*(n:Int))
    have B:=zintMulCF S n u a
    have D:=zintMulCF S n v (n:Int)
    rw [signedCastNatCF,zcastSelfCF S,zmulZeroCF S] at D
    exact (zmulCommCF n _ _).trans ((zaddZeroCF S n _).symm.trans ((congrArg₂ (zadd n) B.symm D.symm).trans (A.symm.trans (Z.trans (zintOneCF n)))))

theorem zmodIntMulInvCF (S:NatSplitCert) (C:XgcdStepCert) (n:Nat) (a:Int) (h:icoprimeX a (n:Int)) :
    zmul n (zint n a) (zinv n (zint n a))=zone n :=
  zmulInvUnitCF S C n _ ((zunitIntCoprimeCF S n a).mpr h)

theorem zmodIntInvMulCF (S:NatSplitCert) (C:XgcdStepCert) (n:Nat) (a:Int) (h:icoprimeX a (n:Int)) :
    zmul n (zinv n (zint n a)) (zint n a)=zone n :=
  (zmulCommCF n _ _).trans (zmodIntMulInvCF S C n a h)

theorem zmodIntMulValInvCF (S:NatSplitCert) (C:XgcdStepCert) (n:Nat) (hn:n≠0) (a:Int) (h:icoprimeX a (n:Int)) :
    zmul n (zint n a) (zcast n (zinv n (zint n a)).val)=zone n := by
  cases n with
  | zero => exact False.elim (hn rfl)
  | succ n =>
    have E:zcast n.succ (zinv n.succ (zint n.succ a)).val=zinv n.succ (zint n.succ a):=
      (signedCastNatCF _ _).symm.trans (castRightInverseCF S n.succ _)
    rw [E]
    exact zmodIntMulInvCF S C n.succ a h

theorem zmodIntValInvMulCF (S:NatSplitCert) (C:XgcdStepCert) (n:Nat) (hn:n≠0) (a:Int) (h:icoprimeX a (n:Int)) :
    zmul n (zcast n (zinv n (zint n a)).val) (zint n a)=zone n :=
  (zmulCommCF n _ _).trans (zmodIntMulValInvCF S C n hn a h)

def zunitOfIntCF (S:NatSplitCert) (C:XgcdStepCert) (n:Nat) (a:Int) (h:icoprimeX a (n:Int)) : zunits n :=
  ⟨zint n a,zinv n (zint n a),zmodIntMulInvCF S C n a h,zmodIntInvMulCF S C n a h⟩

theorem zcoeUnitIntCF (S:NatSplitCert) (C:XgcdStepCert) (n:Nat) (a:Int) (h:icoprimeX a (n:Int)) :
    (zunitOfIntCF S C n a h).val=zint n a := by rfl

theorem natXgcdInitialCF (C:XgcdStepCert) (x y:Nat) :
    Nat.xgcdAux x 1 0 y 0 1=(Nat.gcd x y,Nat.xgcd x y) := by
  have P:Int.ofNat x=(x:Int)*1+(y:Int)*0:=by
    rw [intMulOneCF]
    change Int.ofNat x=Int.ofNat x+Int.ofNat (y*0)
    rw [Nat.mul_zero]
    exact (addZeroCF _).symm
  have Q:Int.ofNat y=(x:Int)*0+(y:Int)*1:=by
    rw [intMulOneCF]
    change Int.ofNat y=Int.ofNat (x*0)+Int.ofNat y
    rw [Nat.mul_zero]
    exact (zeroAddCF _).symm
  have G: (Nat.xgcdAux x 1 0 y 0 1).1=Nat.gcd x y:=(greatestIff _ _ _).mp (xgcdInvariantCF C x y x 1 0 y 0 1 P Q).1
  exact Prod.ext G rfl

theorem natExistsMulModGcdCF (S:NatSplitCert) (C:XgcdStepCert) (k n:Nat) (h:Nat.gcd n k<k) :
    ∃ m:Nat,m<k∧n*m%k=Nat.gcd n k := by
  cases k with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ k =>
    let b:=zint k.succ (Nat.gcdA n k.succ)
    have E:zcast k.succ b.val=b:=(signedCastNatCF _ _).symm.trans (castRightInverseCF S k.succ b)
    have F:zmul k.succ (zcast k.succ n) (zcast k.succ b.val)=zcast k.succ (Nat.gcd n k.succ):=
      (congrArg (zmul k.succ (zcast k.succ n)) E).trans (zmodBezoutCF S C k.succ n)
    have K:zcast k.succ (n*b.val)=zmul k.succ (zcast k.succ n) (zcast k.succ b.val):=by
      rw [← signedCastNatCF k.succ n,← signedCastNatCF k.succ b.val,← zintMulCF S]
      exact (signedCastNatCF _ _).symm
    have L:n*b.val%k.succ=Nat.gcd n k.succ%k.succ:=congrArg Fin.val (K.trans F)
    rw [smallModPACF S _ _ h] at L
    exact ⟨b.val,b.isLt,L⟩

theorem zprimePowNonUnitCF (S:NatSplitCert) (C:XgcdStepCert) (p d:Nat) (hp:znatPrime p) (hd:0<d) :
    ¬zunit (Nat.pow p d) (zcast (Nat.pow p d) p) := by
  intro h
  have ND:¬p∣Nat.pow p d:=(zmodPrimeUnitCF S C (Nat.pow p d) p hp).mp h
  cases d with
  | zero => exact False.elim (Nat.not_lt_zero _ hd)
  | succ d =>
    exact ND ⟨Nat.pow p d,Nat.mul_comm _ _⟩

end Peanlib.ZModInt
#print axioms Peanlib.ZModInt.natXgcdInitialCF
#print axioms Peanlib.ZModInt.natExistsMulModGcdCF
#print axioms Peanlib.ZModInt.zprimePowNonUnitCF
#print axioms Peanlib.ZModInt.zunitIntCoprimeCF
#print axioms Peanlib.ZModInt.zmodIntMulInvCF
#print axioms Peanlib.ZModInt.zmodIntInvMulCF
#print axioms Peanlib.ZModInt.zmodIntMulValInvCF
#print axioms Peanlib.ZModInt.zmodIntValInvMulCF
#print axioms Peanlib.ZModInt.zunitOfIntCF
#print axioms Peanlib.ZModInt.zmodCoprimeModCF
#print axioms Peanlib.ZModInt.zmodPrimeUnitCF
#print axioms Peanlib.ZModInt.zmodNatMulInvCF
#print axioms Peanlib.ZModInt.zmodNatMulValInvCF
#print axioms Peanlib.ZModInt.zmodValInvMulCF
#print axioms Peanlib.ZModInt.zunitOfNatCF
#print axioms Peanlib.ZModInt.zvalUnitCoprimeCF
#print axioms Peanlib.ZModInt.zinvUnitCF
#print axioms Peanlib.ZModInt.zinvIsUnitCF
#print axioms Peanlib.ZModInt.zunitCastGcdCF
#print axioms Peanlib.ZModInt.zunitGcdCF
#print axioms Peanlib.ZModInt.zunitNatCF
#print axioms Peanlib.ZModInt.zmulInvUnitCF
#print axioms Peanlib.ZModInt.zinvMulUnitCF
#print axioms Peanlib.ZModInt.zinvEqCF
#print axioms Peanlib.ZModInt.zinvNegOneCF
#print axioms Peanlib.ZModInt.zinvMulEqOneIffCF
#print axioms Peanlib.ZModInt.zmodBezoutCF
#print axioms Peanlib.ZModInt.zinv
#print axioms Peanlib.ZModInt.zinvZeroCF
#print axioms Peanlib.ZModInt.zmulInvGcdCF
#print axioms Peanlib.ZModInt.zinvOneCF
#print axioms Peanlib.ZModInt.weightedSubCF
#print axioms Peanlib.ZModInt.remSignedSplitCF
#print axioms Peanlib.ZModInt.xgcdRunEq
#print axioms Peanlib.ZModInt.xrunInvariantCF
#print axioms Peanlib.ZModInt.xgcdInvariantCF
#print axioms Peanlib.ZModInt.intGcdBezoutCF
