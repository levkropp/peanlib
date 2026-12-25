import IntInitPrimeSupport
import Mathlib.Data.Int.CardIntervalMod
namespace Peanlib.IntIntervalCount
open Peanlib.IntInitPrime Peanlib.IntInterval Peanlib.IntModEqCompletion Peanlib.IntScalar Peanlib.SignedDiv Peanlib.ZModInt Peanlib.SignedBits Peanlib.SignedCongr Peanlib.Compare Peanlib.IntParityFour Peanlib.IntFibRec

theorem emodDvdCF (m x:Int) : x%m=0↔m∣x := by
  constructor
  · intro h
    have H:=edivDecompose x m
    rw [h,zeroAddCF] at H
    exact ⟨x/m,H⟩
  · exact dvdRemZero _ _

theorem congrZeroDiscCF (D:DvdCert) (m x v:Int) : Int.ModEq m x v↔(x-v)%m=0 := by
  constructor
  · intro h
    exact (emodDvdCF _ _).mpr ((modEqDvdCF D m v x).mp h.symm)
  · intro h
    exact ((modEqDvdCF D m v x).mpr ((emodDvdCF _ _).mp h)).symm

theorem qStepCF (S:NatSplitCert) (x:Int) (m:Nat) (hm:m≠0) :
    (x+1)/Int.ofNat m = x/Int.ofNat m+Int.ofNat (if (x+1)%Int.ofNat m=0 then 1 else 0) := by
  let q:=x/Int.ofNat m
  obtain ⟨r,hr,rlt⟩:=remNatRepCF x m hm
  have E:x=Int.ofNat r+Int.ofNat m*q:=(edivDecompose x _).trans (congrArg (fun u:Int=>u+Int.ofNat m*q) hr)
  have e:x+1=Int.ofNat r.succ+Int.ofNat m*q:=by
    calc
      _=(Int.ofNat r+Int.ofNat m*q)+1:=congrArg (fun u:Int=>u+1) E
      _=(Int.ofNat r+1)+Int.ofNat m*q:=(intAddAssocCF _ _ _).trans ((congrArg (Int.add (Int.ofNat r)) (intAddCommCF _ _)).trans (intAddAssocCF _ _ _).symm)
      _=_:=rfl
  cases Nat.decEq r.succ m with
  | isTrue he=>
    have hd:x+1=0+Int.ofNat m*(q+1):=by
      rw [e,he,zeroAddCF,intMulAddCF,intMulOneCF,intAddCommCF (Int.ofNat m) _]
    have eq:=qRemUniquePACF S hm hd (Int.ofNat_nonneg 0) (intNatLt.mpr (Nat.pos_of_ne_zero hm))
    rw [←eq.2,if_pos rfl]
    exact eq.1.symm
  | isFalse he=>
    have lt:r.succ<m:=Nat.lt_of_le_of_ne rlt he
    have eq:=qRemUniquePACF S hm e (Int.ofNat_nonneg _) (intNatLt.mpr lt)
    have hn:(x+1)%Int.ofNat m≠0:=fun h=>Nat.noConfusion (Int.ofNat.inj (eq.2.trans h))
    rw [if_neg hn,show q+Int.ofNat 0=q from addZeroCF q]
    exact eq.1.symm

def intervalBit (m:Nat) (v x:Int) : Nat := if Int.ModEq (Int.ofNat m) x v then 1 else 0

theorem qStepResidueCF (S:NatSplitCert) (D:DvdCert) (x v:Int) (m:Nat) (hm:m≠0) :
    (x+1-v)/Int.ofNat m=(x-v)/Int.ofNat m+Int.ofNat (intervalBit m v (x+1)) := by
  have q:=qStepCF S (x-v) m hm
  rw [←distanceSuccCF v x] at q
  unfold intervalBit
  by_cases h:Int.ModEq (Int.ofNat m) (x+1) v
  · rw [if_pos h,if_pos ((congrZeroDiscCF D (Int.ofNat m) (x+1) v).mp h)] at *
    exact q
  · rw [if_neg h,if_neg (fun e=>h ((congrZeroDiscCF D _ _ _).mpr e))] at *
    exact q

-- Constructive list range snoc, with no use of generic Mathlib append proofs.
theorem appendAssocCF {α:Type} (a b c:List α) : (a++b)++c=a++(b++c) := by
  induction a with
  | nil=>rfl
  | cons a l ih=>exact congrArg (List.cons a) ih

theorem rangeLoopAppendCF (n:Nat) (l:List Nat) : List.range.loop n l=List.range n++l := by
  induction n generalizing l with
  | zero=>rfl
  | succ n ih=>
    change List.range.loop n (n::l)=List.range.loop n [n]++l
    rw [ih (n::l),ih [n],appendAssocCF]
    rfl

theorem rangeSnocCF (n:Nat) : List.range n.succ=List.range n++[n] := rangeLoopAppendCF n [n]

theorem mapAppendCF {α β:Type} (f:α→β) (l t:List α) : (l++t).map f=l.map f++t.map f := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg (List.cons (f a)) ih

theorem filterAppendCF {α:Type} (f:α→Bool) (l t:List α) : (l++t).filter f=l.filter f++t.filter f := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    cases e:f a with
    | false=>change (bif f a then a::(l++t).filter f else (l++t).filter f)=(bif f a then a::l.filter f else l.filter f)++t.filter f
             rw [e];exact ih
    | true=>change (bif f a then a::(l++t).filter f else (l++t).filter f)=(bif f a then a::l.filter f else l.filter f)++t.filter f
            rw [e];exact congrArg (List.cons a) ih

theorem lenAppendCF {α:Type} (l t:List α) : (l++t).length=l.length+t.length := by
  induction l with
  | nil=>exact (Nat.zero_add _).symm
  | cons a l ih=>change (l++t).length.succ=l.length.succ+t.length;rw [ih,Nat.succ_add]

def cleanIocCount (a:Int) (m:Nat) (v:Int) (n:Nat) : Nat :=
  (((List.range n).map (fun j=>a+Int.ofNat j.succ)).filter (fun x:Int=>decide (Int.ModEq (Int.ofNat m) x v))).length

theorem countSnocCF (a:Int) (m:Nat) (v:Int) (n:Nat) : cleanIocCount a m v n.succ=cleanIocCount a m v n+intervalBit m v (a+Int.ofNat n.succ) := by
  unfold cleanIocCount intervalBit
  rw [rangeSnocCF,mapAppendCF,filterAppendCF,lenAppendCF]
  apply congrArg (Nat.add _)
  by_cases h:Int.ModEq (Int.ofNat m) (a+Int.ofNat n.succ) v
  · rw [if_pos h]
    have E:decide (Int.ModEq (Int.ofNat m) (a+Int.ofNat n.succ) v)=true:=decide_eq_true h
    change (bif decide (Int.ModEq (Int.ofNat m) (a+Int.ofNat n.succ) v) then [a+Int.ofNat n.succ] else []).length=1
    rw [E]
    rfl
  · rw [if_neg h]
    have E:decide (Int.ModEq (Int.ofNat m) (a+Int.ofNat n.succ) v)=false:=decide_eq_false h
    change (bif decide (Int.ModEq (Int.ofNat m) (a+Int.ofNat n.succ) v) then [a+Int.ofNat n.succ] else []).length=0
    rw [E]
    rfl

theorem subAddRightCF (a b c:Int) : (a-b)+c=(a+c)-b:=by
  change (a+(-b))+c=(a+c)+(-b)
  exact (intAddAssocCF _ _ _).trans ((congrArg (Int.add a) (intAddCommCF _ _)).trans (intAddAssocCF _ _ _).symm)

theorem countGapCF (S:NatSplitCert) (D:DvdCert) (a v:Int) (m:Nat) (hm:m≠0) (n:Nat) :
    Int.ofNat (cleanIocCount a m v n)=(a+Int.ofNat n-v)/Int.ofNat m-(a-v)/Int.ofNat m := by
  induction n with
  | zero=>
    change 0=(a+Int.ofNat 0-v)/Int.ofNat m-(a-v)/Int.ofNat m
    rw [show a+Int.ofNat 0=a from addZeroCF a,intSubSelfCF]
  | succ n ih=>
    have E:a+Int.ofNat n.succ=(a+Int.ofNat n)+1:=by
      change a+(Int.ofNat n+1)=(a+Int.ofNat n)+1
      exact (intAddAssocCF _ _ _).symm
    rw [countSnocCF]
    change Int.ofNat (cleanIocCount a m v n)+Int.ofNat (intervalBit m v (a+Int.ofNat n.succ))=_
    rw [ih,E,qStepResidueCF S D (a+Int.ofNat n) v m hm]
    exact subAddRightCF _ _ _

theorem toNatCastCF {z:Int} (h:0≤z) : Int.ofNat z.toNat=z := by
  cases z with
  | ofNat n=>rfl
  | negSucc n=>cases h

theorem negNonnegToNatZeroCF {z:Int} (h:0≤z) : (-z).toNat=0 := by
  cases z with
  | ofNat n=>cases n <;> rfl
  | negSucc n=>cases h

theorem maxZeroCF (z:Int) : max z 0=Int.ofNat z.toNat := by
  cases z with
  | ofNat n=>cases n <;> rfl
  | negSucc n=>rfl

theorem countEndpointCF (S:NatSplitCert) (D:DvdCert) (a b v:Int) (m:Nat) (hm:m≠0) (hab:a≤b):
    Int.ofNat (cleanIocCount a m v (b-a).toNat)=(b-v)/Int.ofNat m-(a-v)/Int.ofNat m := by
  have E:a+Int.ofNat (b-a).toNat=b:=(congrArg (Int.add a) (toNatCastCF (distNonnegCF hab))).trans ((intAddCommCF _ _).trans (intSubAddCF b a))
  exact (countGapCF S D a v m hm (b-a).toNat).trans (congrArg (fun u:Int=>(u-v)/Int.ofNat m-(a-v)/Int.ofNat m) E)

theorem countEndpointMaxCF (S:NatSplitCert) (D:DvdCert) (a b v:Int) (m:Nat) (hm:m≠0):
    Int.ofNat (cleanIocCount a m v (b-a).toNat)=max ((b-v)/Int.ofNat m-(a-v)/Int.ofNat m) 0 := by
  cases intLeTotalCF a b with
  | inl hab=>
    have E:=countEndpointCF S D a b v m hm hab
    rw [maxZeroCF,←E]
    rfl
  | inr hba=>
    have E:=countEndpointCF S D b a v m hm hba
    have Z:(b-a).toNat=0:=by
      rw [intSubNegCF b a]
      exact negNonnegToNatZeroCF (distNonnegCF hba)
    rw [Z,maxZeroCF,intSubNegCF ((b-v)/Int.ofNat m) ((a-v)/Int.ofNat m),←E]
    cases cleanIocCount b m v (a-b).toNat <;> rfl

theorem mapPointwiseCF {α β:Type} (l:List α) (f g:α→β) (e:∀ a,f a=g a) : l.map f=l.map g := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg₂ List.cons (e a) ih

def rawIocCountClean (a b v:Int) (m:Nat) : Nat :=
  ((intervalList (a+1) (b-a).toNat).filter (fun x:Int=>decide (Int.ModEq (Int.ofNat m) x v))).length

theorem iocCountConvertCF (a b v:Int) (m:Nat) : rawIocCountClean a b v m=cleanIocCount a m v (b-a).toNat := by
  unfold rawIocCountClean cleanIocCount intervalList
  exact congrArg (fun l:List Int=> (l.filter (fun x:Int=>decide (Int.ModEq (Int.ofNat m) x v))).length)
    (mapPointwiseCF (List.range (b-a).toNat) (fun k:Nat=>(a+1)+Int.ofNat k) (fun k:Nat=>a+Int.ofNat k.succ)
      (fun k=>(intAddAssocCF _ _ _).trans (congrArg (Int.add a) (intAddCommCF 1 (Int.ofNat k)))))

def iocModCount (a b r v:Int) : Nat :=
  ((intervalList (a+1) (b-a).toNat).filter (fun x:Int=>decide (Int.ModEq r x v))).length

def cleanDvdDec (m x:Int) : Decidable (m∣x) :=
  decidable_of_decidable_of_iff (p:=x%m=0) (emodDvdCF m x)

def iocDvdCount (a b r:Int) : Nat :=
  ((intervalList (a+1) (b-a).toNat).filter (fun x:Int=>@decide (r∣x) (cleanDvdDec r x))).length

theorem decideIffCF {A B:Prop} (dA:Decidable A) (dB:Decidable B) (h:A↔B) :
    @decide A dA=@decide B dB := by
  cases dA with
  | isFalse nA=>cases dB with
    | isFalse nB=>rfl
    | isTrue yB=>exact False.elim (nA (h.mpr yB))
  | isTrue yA=>cases dB with
    | isFalse nB=>exact False.elim (nB (h.mp yA))
    | isTrue yB=>rfl

theorem filterPointwiseCF {α:Type} (l:List α) (f g:α→Bool) (e:∀ a,f a=g a) : l.filter f=l.filter g := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change (bif f a then a::l.filter f else l.filter f)=(bif g a then a::l.filter g else l.filter g)
    rw [e a,ih]

theorem iocDvdModCountCF (a b m:Int) : iocDvdCount a b m=iocModCount a b m 0 := by
  unfold iocDvdCount iocModCount
  apply congrArg List.length
  apply filterPointwiseCF
  intro x
  apply decideIffCF
  change m∣x↔x%m=0%m
  rw [zeroRem]
  exact (emodDvdCF m x).symm

def ceilI (x:Int) (m:Nat) : Int := -((-x)/Int.ofNat m)

theorem remZeroNegCF (m x:Int) : (-x)%m=0↔x%m=0 := by
  have E:=Peanlib.SignedMagnitude.dvdMagnitudeCF m (-x)
  rw [Peanlib.IntUnit.intNatAbsNegCF] at E
  exact (emodDvdCF m (-x)).trans (E.trans ((Peanlib.SignedMagnitude.dvdMagnitudeCF m x).symm.trans (emodDvdCF m x).symm))

theorem ceilStepCF (S:NatSplitCert) (x:Int) (m:Nat) (hm:m≠0) :
    ceilI (x+1) m=ceilI x m+Int.ofNat (if x%Int.ofNat m=0 then 1 else 0) := by
  have E:-(x+1)+1=-x:=by
    rw [intNegAddCF,intAddAssocCF]
    change -x+0=-x
    exact addZeroCF _
  have q:=qStepCF S (-(x+1)) m hm
  rw [E] at q
  have T:(if (-x)%Int.ofNat m=0 then 1 else 0 : Nat)=(if x%Int.ofNat m=0 then 1 else 0):=by
    by_cases h:x%Int.ofNat m=0
    · rw [if_pos h,if_pos ((remZeroNegCF (Int.ofNat m) x).mpr h)]
    · rw [if_neg h,if_neg (fun e=>h ((remZeroNegCF (Int.ofNat m) x).mp e))]
  rw [T] at q
  let k:Int:=Int.ofNat (if x%Int.ofNat m=0 then 1 else 0)
  have G:(-k)+k=0:=(intAddCommCF _ _).trans (intSubSelfCF k)
  have H: -((-(x+1))/Int.ofNat m+k)+k= -((-(x+1))/Int.ofNat m):=by
    rw [intNegAddCF,intAddAssocCF,G,addZeroCF]
  exact ((congrArg (fun z:Int=> -z+k) q).trans H).symm

theorem ceilStepResidueCF (S:NatSplitCert) (D:DvdCert) (x v:Int) (m:Nat) (hm:m≠0) :
    ceilI (x+1-v) m=ceilI (x-v) m+Int.ofNat (intervalBit m v x) := by
  have q:=ceilStepCF S (x-v) m hm
  rw [←distanceSuccCF v x] at q
  unfold intervalBit
  by_cases h:Int.ModEq (Int.ofNat m) x v
  · rw [if_pos h,if_pos ((congrZeroDiscCF D (Int.ofNat m) x v).mp h)] at *
    exact q
  · rw [if_neg h,if_neg (fun e=>h ((congrZeroDiscCF D _ _ _).mpr e))] at *
    exact q

def cleanIcoCount (a:Int) (m:Nat) (v:Int) (n:Nat) : Nat :=
  (((List.range n).map (fun j=>a+Int.ofNat j)).filter (fun x:Int=>decide (Int.ModEq (Int.ofNat m) x v))).length

theorem icoCountSnocCF (a:Int) (m:Nat) (v:Int) (n:Nat) : cleanIcoCount a m v n.succ=cleanIcoCount a m v n+intervalBit m v (a+Int.ofNat n) := by
  unfold cleanIcoCount intervalBit
  rw [rangeSnocCF,mapAppendCF,filterAppendCF,lenAppendCF]
  apply congrArg (Nat.add _)
  by_cases h:Int.ModEq (Int.ofNat m) (a+Int.ofNat n) v
  · rw [if_pos h]
    have E:decide (Int.ModEq (Int.ofNat m) (a+Int.ofNat n) v)=true:=decide_eq_true h
    change (bif decide (Int.ModEq (Int.ofNat m) (a+Int.ofNat n) v) then [a+Int.ofNat n] else []).length=1
    rw [E]
    rfl
  · rw [if_neg h]
    have E:decide (Int.ModEq (Int.ofNat m) (a+Int.ofNat n) v)=false:=decide_eq_false h
    change (bif decide (Int.ModEq (Int.ofNat m) (a+Int.ofNat n) v) then [a+Int.ofNat n] else []).length=0
    rw [E]
    rfl

theorem icoCountGapCF (S:NatSplitCert) (D:DvdCert) (a v:Int) (m:Nat) (hm:m≠0) (n:Nat) :
    Int.ofNat (cleanIcoCount a m v n)=ceilI (a+Int.ofNat n-v) m-ceilI (a-v) m := by
  induction n with
  | zero=>
    change 0=ceilI (a+Int.ofNat 0-v) m-ceilI (a-v) m
    rw [show a+Int.ofNat 0=a from addZeroCF a,intSubSelfCF]
  | succ n ih=>
    have E:a+Int.ofNat n.succ=(a+Int.ofNat n)+1:=by
      change a+(Int.ofNat n+1)=(a+Int.ofNat n)+1
      exact (intAddAssocCF _ _ _).symm
    rw [icoCountSnocCF]
    change Int.ofNat (cleanIcoCount a m v n)+Int.ofNat (intervalBit m v (a+Int.ofNat n))=_
    rw [ih,E,ceilStepResidueCF S D (a+Int.ofNat n) v m hm]
    exact subAddRightCF _ _ _

theorem icoCountEndpointCF (S:NatSplitCert) (D:DvdCert) (a b v:Int) (m:Nat) (hm:m≠0) (hab:a≤b):
    Int.ofNat (cleanIcoCount a m v (b-a).toNat)=ceilI (b-v) m-ceilI (a-v) m := by
  have E:a+Int.ofNat (b-a).toNat=b:=(congrArg (Int.add a) (toNatCastCF (distNonnegCF hab))).trans ((intAddCommCF _ _).trans (intSubAddCF b a))
  exact (icoCountGapCF S D a v m hm (b-a).toNat).trans (congrArg (fun u:Int=>ceilI (u-v) m-ceilI (a-v) m) E)

theorem icoCountEndpointMaxCF (S:NatSplitCert) (D:DvdCert) (a b v:Int) (m:Nat) (hm:m≠0):
    Int.ofNat (cleanIcoCount a m v (b-a).toNat)=max (ceilI (b-v) m-ceilI (a-v) m) 0 := by
  cases intLeTotalCF a b with
  | inl hab=>
    have E:=icoCountEndpointCF S D a b v m hm hab
    rw [maxZeroCF,←E]
    rfl
  | inr hba=>
    have E:=icoCountEndpointCF S D b a v m hm hba
    have Z:(b-a).toNat=0:=by
      rw [intSubNegCF b a]
      exact negNonnegToNatZeroCF (distNonnegCF hba)
    rw [Z,maxZeroCF,intSubNegCF (ceilI (b-v) m) (ceilI (a-v) m),←E]
    cases cleanIcoCount b m v (a-b).toNat <;> rfl

def icoModCount (a b r v:Int) : Nat :=
  ((intervalList a (b-a).toNat).filter (fun x:Int=>decide (Int.ModEq r x v))).length

def icoDvdCount (a b r:Int) : Nat :=
  ((intervalList a (b-a).toNat).filter (fun x:Int=>@decide (r∣x) (cleanDvdDec r x))).length

theorem icoDvdModCountCF (a b m:Int) : icoDvdCount a b m=icoModCount a b m 0 := by
  unfold icoDvdCount icoModCount
  apply congrArg List.length
  apply filterPointwiseCF
  intro x
  apply decideIffCF
  change m∣x↔x%m=0%m
  rw [zeroRem]
  exact (emodDvdCF m x).symm
end Peanlib.IntIntervalCount
#print axioms Peanlib.IntIntervalCount.qStepCF
#print axioms Peanlib.IntIntervalCount.qStepResidueCF
#print axioms Peanlib.IntIntervalCount.countGapCF

#print axioms Peanlib.IntIntervalCount.countEndpointMaxCF
#print axioms Peanlib.IntIntervalCount.iocCountConvertCF

#print axioms Peanlib.IntIntervalCount.iocDvdModCountCF

#print axioms Peanlib.IntIntervalCount.ceilStepCF
#print axioms Peanlib.IntIntervalCount.icoCountEndpointMaxCF
#print axioms Peanlib.IntIntervalCount.icoDvdModCountCF
