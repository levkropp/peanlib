import IntIntervalCountRatSupport
namespace Peanlib.NatIntervalCount
open Peanlib.IntIntervalCount Peanlib.IntInterval Peanlib.IntModEqCompletion Peanlib.IntInitPrime Peanlib.SignedBits Peanlib.SignedDiv Peanlib.Compare
open Peanlib.RatCoreBridge Peanlib.RatProductBridge Peanlib.RatDivisionBridge Peanlib.NNRatCeilSupport Peanlib.RatFloorSupport

theorem rangeLoopPrimeCF (s n:Nat) : List.range.loop s (List.range' s n)=List.range' 0 (n+s) := by
  induction s generalizing n with
  | zero=>rfl
  | succ s ih=>
    change List.range.loop s (List.range' s (n+1))=List.range' 0 (n+s.succ)
    have E:n+1+s=n+s.succ:=(Nat.add_assoc _ _ _).trans (congrArg (Nat.add n) (Nat.add_comm 1 s))
    exact (ih (n+1)).trans (congrArg (List.range' 0) E)

theorem rangeEqPrimeCF (n:Nat) : List.range n=List.range' 0 n :=
  (rangeLoopPrimeCF n 0).trans (congrArg (List.range' 0) (Nat.zero_add n))

theorem rangeMapShiftCF (a s n:Nat) : (List.range' s n).map (Nat.add a)=List.range' (a+s) n := by
  induction n generalizing s with
  | zero=>rfl
  | succ n ih=>
    change (a+s)::(List.range' (s+1) n).map (Nat.add a)=(a+s)::List.range' (a+s+1) n
    exact congrArg (List.cons (a+s)) (ih (s+1))

theorem mapComposeCF {α β γ:Type} (f:α→β) (g:β→γ) (l:List α) : (l.map f).map g=l.map (fun x=>g (f x)) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg (List.cons (g (f a))) ih

theorem castRangeCF (a n:Nat) : (List.range' a n).map Int.ofNat=intervalList (Int.ofNat a) n := by
  unfold intervalList
  rw [rangeEqPrimeCF]
  have H:=rangeMapShiftCF a 0 n
  rw [Nat.add_zero] at H
  exact (congrArg (List.map Int.ofNat) H.symm).trans (mapComposeCF (Nat.add a) Int.ofNat _)

theorem subNatCastToNatCF (a b:Nat) : (Int.ofNat b-Int.ofNat a).toNat=b-a := by
  have E:Int.subNatNat b a=Int.ofNat b-Int.ofNat a:=Peanis.Analysis.Difference.as_sub b a
  rw [←E]
  change (Int.subNatNat b a).toNat=b-a
  cases Nat.le_total a b with
  | inl h=>
    rw [Int.subNatNat_of_sub_eq_zero (subZero h)]
    rfl
  | inr h=>
    rw [subZero h]
    cases e:a-b with
    | zero=>rw [Int.subNatNat_of_sub_eq_zero e,subZero h];rfl
    | succ n=>rw [Int.subNatNat_of_sub_eq_succ e];rfl

theorem natModCastCF (m v x:Nat) : Nat.ModEq m x v↔Int.ModEq (Int.ofNat m) (Int.ofNat x) (Int.ofNat v) :=
  ⟨congrArg Int.ofNat,Int.ofNat.inj⟩

def natIcoCount (a b m v:Nat) : Nat :=
  ((List.range' a (b-a)).filter (fun x:Nat=>decide (Nat.ModEq m x v))).length
def natIocCount (a b m v:Nat) : Nat :=
  ((List.range' (a+1) (b-a)).filter (fun x:Nat=>decide (Nat.ModEq m x v))).length

theorem filterMapLenCF {α β:Type} (f:α→β) (p:α→Bool) (q:β→Bool) (l:List α) (E:∀ x,p x=q (f x)) :
    (l.filter p).length=((l.map f).filter q).length := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change (bif p a then a::l.filter p else l.filter p).length=(bif q (f a) then f a::(l.map f).filter q else (l.map f).filter q).length
    rw [E a]
    cases h:q (f a) with
    | false=>exact ih
    | true=>exact congrArg Nat.succ ih

theorem natIcoCastCountCF (a b m v:Nat) : natIcoCount a b m v=icoModCount (Int.ofNat a) (Int.ofNat b) (Int.ofNat m) (Int.ofNat v) := by
  unfold natIcoCount icoModCount
  rw [subNatCastToNatCF,←castRangeCF]
  exact filterMapLenCF Int.ofNat _ _ _ (fun x=>decideIffCF _ _ (natModCastCF m v x))

theorem natIocCastCountCF (a b m v:Nat) : natIocCount a b m v=iocModCount (Int.ofNat a) (Int.ofNat b) (Int.ofNat m) (Int.ofNat v) := by
  unfold natIocCount iocModCount
  rw [subNatCastToNatCF,show Int.ofNat a+1=Int.ofNat (a+1) from rfl,←castRangeCF]
  exact filterMapLenCF Int.ofNat _ _ _ (fun x=>decideIffCF _ _ (natModCastCF m v x))

theorem natIcoRatCF (S:NatSplitCert) (D:DvdCert) (pc:ProductCert) (fc:FloorCert) (sc:ScaleCert)
    (a b:Nat) {m:Nat} (hm:0<m) (v:Nat) :
    Int.ofNat (natIcoCount a b m v)=max (rceil (rdiv pc (iRatSub (Int.ofNat b) (Int.ofNat v)) (rnat m))-rceil (rdiv pc (iRatSub (Int.ofNat a) (Int.ofNat v)) (rnat m))) 0 := by
  exact (congrArg Int.ofNat (natIcoCastCountCF a b m v)).trans (icoModRatExactCF S D pc fc sc (Int.ofNat a) (Int.ofNat b) (intNatLt.mpr hm) (Int.ofNat v))

theorem natIocRatCF (S:NatSplitCert) (D:DvdCert) (pc:ProductCert) (fc:FloorCert) (sc:ScaleCert)
    (a b:Nat) {m:Nat} (hm:0<m) (v:Nat) :
    Int.ofNat (natIocCount a b m v)=max (Rat.floor (rdiv pc (iRatSub (Int.ofNat b) (Int.ofNat v)) (rnat m))-Rat.floor (rdiv pc (iRatSub (Int.ofNat a) (Int.ofNat v)) (rnat m))) 0 := by
  exact (congrArg Int.ofNat (natIocCastCountCF a b m v)).trans (iocModRatExactCF S D pc fc sc (Int.ofNat a) (Int.ofNat b) (intNatLt.mpr hm) (Int.ofNat v))


theorem ceilFromBalanceCF (S:NatSplitCert) (b w m q r:Nat) (hm:m≠0) (hr:r<m)
    (H:w+m*q=b+r) : ceilI (Int.ofNat b-Int.ofNat w) m=Int.ofNat q := by
  let A:=Peanlib.SignedEncoding.rawAdd (Peanlib.SignedEncoding.natCode w) (Peanlib.SignedEncoding.rawNeg (Peanlib.SignedEncoding.natCode b))
  let B:=Peanlib.SignedEncoding.rawAdd (Peanlib.SignedEncoding.natCode r) (Peanlib.SignedEncoding.rawMul (Peanlib.SignedEncoding.natCode m) (Peanlib.SignedEncoding.rawNeg (Peanlib.SignedEncoding.natCode q)))
  have E:Peanlib.SignedEncoding.Eqv A B:=by
    change (w+0)+(0+(0*0+m*q))=(0+b)+(r+(m*0+0*q))
    rw [Nat.add_zero,Nat.zero_mul,Nat.zero_add,Nat.zero_add,Nat.zero_add,Nat.mul_zero,Nat.zero_mul,Nat.add_zero]
    exact H
  open Peanlib.SignedEncoding in
  have eA:decode A=Int.ofNat w-Int.ofNat b:=add_correct _ _ (natCode_correct _) (neg_correct _ (natCode_correct _))
  open Peanlib.SignedEncoding in
  have eB:decode B=Int.ofNat r+Int.ofNat m*(-Int.ofNat q):=add_correct _ _ (natCode_correct _) (mul_correct _ _ (natCode_correct _) (neg_correct _ (natCode_correct _)))
  have hd:Int.ofNat w-Int.ofNat b=Int.ofNat r+Int.ofNat m*(-Int.ofNat q):=
    eA.symm.trans (((Peanlib.SignedEncoding.eqv_iff _ _).mp E).trans eB)
  have Q:=(qRemUniquePACF S hm hd (Int.ofNat_nonneg _) (intNatLt.mpr hr)).1
  unfold ceilI
  rw [←intSubNegCF (Int.ofNat w) (Int.ofNat b),←Q,intNegNegCF]

theorem ceilNatFormulaCF (S:NatSplitCert) (b w m:Nat) (hm:0<m) (hw:w<m) :
    ceilI (Int.ofNat b-Int.ofNat w) m=Int.ofNat (b/m+if w<b%m then 1 else 0) := by
  let q:=b/m;let t:=b%m
  have H:m*q+t=b:=splitNat hm b
  have tr:t<m:=Nat.mod_lt b hm
  by_cases e:w<t
  · let d:=t-w
    have wd:w+d=t:=addSub (Nat.le_of_lt e)
    have dp:0<d:=Nat.pos_of_ne_zero (fun z=>Nat.ne_of_lt e ((Nat.add_zero w).symm.trans ((congrArg (Nat.add w) z).symm.trans wd)))
    have dm:d≤m:=Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_lt tr)
    let r:=m-d
    have dr:d+r=m:=addSub dm
    have rl:r<m:=by
      have L:1+r≤d+r:=Nat.add_le_add_right dp r
      rw [dr,Nat.one_add] at L
      exact L
    have H2:t+r=w+m:=(congrArg (fun z=>z+r) wd.symm).trans ((Nat.add_assoc _ _ _).trans (congrArg (Nat.add w) dr))
    have B:w+m*q.succ=b+r:=by
      change w+(m*q+m)=b+r
      calc
        _=m*q+(w+m):=(Nat.add_left_comm _ _ _)
        _=m*q+(t+r):=congrArg (Nat.add (m*q)) H2.symm
        _=(m*q+t)+r:=(Nat.add_assoc _ _ _).symm
        _=b+r:=congrArg (fun z=>z+r) H
    rw [if_pos e]
    exact ceilFromBalanceCF S b w m q.succ r (Nat.ne_of_gt hm) rl B
  · have tw:t≤w:=Nat.le_of_not_gt e
    let r:=w-t
    have H2:t+r=w:=addSub tw
    have rl:r<m:=Nat.lt_of_le_of_lt (Nat.sub_le _ _) hw
    have B:w+m*q=b+r:=by
      calc
        _=m*q+w:=Nat.add_comm _ _
        _=m*q+(t+r):=congrArg (Nat.add (m*q)) H2.symm
        _=(m*q+t)+r:=(Nat.add_assoc _ _ _).symm
        _=b+r:=congrArg (fun z=>z+r) H
    rw [if_neg e,Nat.add_zero]
    exact ceilFromBalanceCF S b w m q r (Nat.ne_of_gt hm) rl B

theorem countPGoCF {α:Type} (p:α→Bool) (l:List α) (a:Nat) :
    List.countP.go p l a=(l.filter p).length+a := by
  induction l generalizing a with
  | nil=>exact (Nat.zero_add a).symm
  | cons x l ih=>
    change (bif p x then List.countP.go p l (a+1) else List.countP.go p l a)=(bif p x then x::l.filter p else l.filter p).length+a
    cases e:p x with
    | false=>exact ih a
    | true=>
      exact (ih (a+1)).trans ((Nat.add_assoc _ _ _).symm.trans (Nat.add_right_comm _ _ _)) 

theorem countPFilterLenCF {α:Type} (p:α→Bool) (l:List α) : List.countP p l=(l.filter p).length :=
  (countPGoCF p l 0).trans (Nat.add_zero _)

def natRangeCount (b m v:Nat) : Nat := List.countP (fun x:Nat=>decide (Nat.ModEq m x v)) (List.range b)

theorem natRangeCountResCF (S:NatSplitCert) (b m v:Nat) (hm:0<m) :
    natRangeCount b m v=natIcoCount 0 b m (v%m) := by
  unfold natRangeCount natIcoCount
  rw [countPFilterLenCF, rangeEqPrimeCF,Nat.sub_zero]
  apply congrArg List.length
  apply filterPointwiseCF
  intro x
  apply decideIffCF
  change x%m=v%m↔x%m=(v%m)%m
  rw [Peanlib.ZModInt.smallModPACF S m (v%m) (Nat.mod_lt v hm)]

theorem natRangeCeilCF (S:NatSplitCert) (D:DvdCert) (b m v:Nat) (hm:0<m) :
    Int.ofNat (natRangeCount b m v)=ceilI (Int.ofNat b-Int.ofNat (v%m)) m := by
  have E0:ceilI (Int.ofNat 0-Int.ofNat (v%m)) m=0:=by
    rw [ceilNatFormulaCF S 0 (v%m) m hm (Nat.mod_lt v hm),zeroNatDivCF,show 0%m=0 from ((dvdMod m 0).mp (dvdToZero m)),if_neg (Nat.not_lt_zero _)]
    rfl
  have C:=icoCountEndpointMaxCF S D (Int.ofNat 0) (Int.ofNat b) (Int.ofNat (v%m)) m (Nat.ne_of_gt hm)
  have F:Int.ofNat (natRangeCount b m v)=max (ceilI (Int.ofNat b-Int.ofNat (v%m)) m) 0:=by
    rw [natRangeCountResCF S b m v hm,natIcoCastCountCF]
    change Int.ofNat (cleanIcoCount (Int.ofNat 0) m (Int.ofNat (v%m)) ((Int.ofNat b)-(Int.ofNat 0)).toNat)=_
    rw [E0,show ceilI (Int.ofNat b-Int.ofNat (v%m)) m-0=ceilI (Int.ofNat b-Int.ofNat (v%m)) m from addZeroCF _] at C
    exact C
  rw [ceilNatFormulaCF S b (v%m) m hm (Nat.mod_lt v hm)]
  rw [ceilNatFormulaCF S b (v%m) m hm (Nat.mod_lt v hm),maxZeroCF] at F
  exact F

theorem natRangeClosedCF (S:NatSplitCert) (D:DvdCert) (b m v:Nat) (hm:0<m) :
    natRangeCount b m v=b/m+if v%m<b%m then 1 else 0 :=
  Int.ofNat.inj ((natRangeCeilCF S D b m v hm).trans (ceilNatFormulaCF S b (v%m) m hm (Nat.mod_lt v hm)))

theorem natRangeRatCF (S:NatSplitCert) (D:DvdCert) (pc:ProductCert) (fc:FloorCert) (sc:ScaleCert)
    (b:Nat) {m:Nat} (hm:0<m) (v:Nat) :
    Int.ofNat (natRangeCount b m v)=rceil (rdiv pc (iRatSub (Int.ofNat b) (Int.ofNat (v%m))) (rnat m)) := by
  rw [iRatSubEqCF,ceilDiv pc fc sc]
  exact natRangeCeilCF S D b m v hm
end Peanlib.NatIntervalCount
#print axioms Peanlib.NatIntervalCount.natIcoRatCF
#print axioms Peanlib.NatIntervalCount.natIocRatCF

#print axioms Peanlib.NatIntervalCount.ceilNatFormulaCF
#print axioms Peanlib.NatIntervalCount.natRangeClosedCF
#print axioms Peanlib.NatIntervalCount.natRangeRatCF
