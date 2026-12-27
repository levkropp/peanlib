import BinaryDivSupport
import BinaryCompareSupport
import BinarySizeView
namespace Peanlib.CheckedBinaryGcd
open Peanlib.BinaryNat Peanlib.Compare Peanlib.CheckedBinaryDiv Peanlib.CheckedBinaryCompare Peanlib.BitView Peanlib.ScopeListSum
abbrev cellMod (b i:Nat) := (i.succ*b).succ
abbrev nCell (a b i x:Nat) := nPair (nle x.succ (cellMod b i)) (nEx fun q=>a=q*cellMod b i+x)
theorem oneCell {a b i x y:Nat} (p:nCell a b i x) (q:nCell a b i y):x=y := by
 apply Decidable.byContradiction
 intro ne
 apply p
 intro hx ex
 apply q
 intro hy ey
 apply ex
 intro u eu
 apply ey
 intro v ev
 have e:cellMod b i*u+x=cellMod b i*v+y := by
   rw [Nat.mul_comm (cellMod b i) u,Nat.mul_comm (cellMod b i) v]
   exact eu.symm.trans ev
 exact ne (splitUnique ((nltIff _ _).mp hx) ((nltIff _ _).mp hy) e).2
abbrev nPow (b n z:Nat) :=
 nEx fun a=>nEx fun stride=>nPair (nCell a stride 0 1)
   (nPair (∀ i x,nle i.succ n→nCell a stride i x→nCell a stride i.succ (x*b)) (nCell a stride n z))
theorem readPow {b n z:Nat} (trace:nPow b n z) : z=Nat.pow b n := by
 apply Decidable.byContradiction
 intro bad
 apply trace
 intro a row
 apply row
 intro stride cells
 apply cells
 intro first rest
 apply rest
 intro advance last
 have atIndex (i:Nat) (hi:i≤n) : nCell a stride i (Nat.pow b i) := by
   induction i with
   | zero => exact first
   | succ i ih => exact advance i _ ((nltIff i n).mpr hi) (ih (Nat.le_of_lt hi))
 exact bad (oneCell last (atIndex n (Nat.le_refl n)))
theorem realizePow (total : ∀ b n,nEx fun z=>nPow b n z) (b n:Nat) : nPow b n (Nat.pow b n) :=
 fun no=>total b n (fun z h => (show nPow b n (Nat.pow b n) from (readPow h) ▸ h) no)
abbrev nGcdExact (a b g:Nat) := nPair (nDvd g a) (nPair (nDvd g b) (∀ d,nDvd d a→nDvd d b→nDvd d g))
structure GcdCert : Prop where
 bin : BinaryCert
 cmp : CmpCert
 sizeDiv : ∀ a e:Nat,nle e.succ 2→nDiv (a+a+e) 2 a e
 sizeAppend : ∀ a p e:Nat,nle a.succ p→nle e 1→nle (a+a+e).succ (p+p)
 productBound : ∀ a b p q:Nat,nle a.succ p→nle b.succ q→nle (a*b).succ (p*q)
 fuelZero : ∀ a b:Nat,nle a b→nle (a*b).succ 1→a=0
 fuelStep : ∀ a b p q r:Nat,nle 1 a→nle a b→nle r.succ a→a*q+r=b→nle (a*b).succ (2*p)→nle (r*a).succ p
 gcdStep : ∀ a b q r g:Nat,nle r.succ a→a*q+r=b→nGcdExact a b g→nGcdExact r a g
 gcdZero : ∀ b:Nat,nGcdExact 0 b b
 gcdSymm : ∀ a b g:Nat,nGcdExact a b g→nGcdExact b a g
 powTotal : ∀ b n,nEx fun z=>nPow b n z
 powMono : ∀ a n m x y:Nat,nle 1 a→nle n m→nPow a n x→nPow a m y→nle x y
 powAdd : ∀ a n x:Nat,nPow a n x→∀ m y,nPow a m y→nPow a (n+m) (x*y)
abbrev GB (n:Nat) := @Nat.below.{1} (fun _=>Num→Num→Num) n
noncomputable def gcdStepClean (n:Nat) (f:GB n) (a b:Num) : Num :=
 (Nat.casesOn (motive:=fun n=>GB n→Num) n
   (fun _=>b)
   (fun k=>nSparse (motive:=fun _=>GB (k+1)→Num) a (fun _=>b) (fun _ h=>h.1 (Num.mod b a) a))) f
noncomputable def gcdAuxClean (n:Nat) (a b:Num) : Num :=
 @Nat.brecOn.{1} (fun _=>Num→Num→Num) n gcdStepClean a b
noncomputable def decNLe (a b:Num) : Decidable (nLe a b) :=
 inferInstanceAs (Decidable (¬nCmpClean b a=Ordering.lt))
noncomputable def gcdClean (a b:Num) : Num :=
 @ite Num (nLe a b) (decNLe a b)
   (gcdAuxClean (Num.natSize a+Num.natSize b) a b)
   (gcdAuxClean (Num.natSize b+Num.natSize a) b a)
theorem sizeDivCF (C:GcdCert) (a e:Nat) (he:e<2) : (a+a+e)/2=a := by
 have h:=C.sizeDiv a e ((nltIff _ _).mpr he)
 have h' : nDiv (a+a+e) 2 ((a+a+e)/2) ((a+a+e)%2) := (nDivIff _ _ _ _).mpr ⟨Nat.mod_lt _ (Nat.succ_pos 1),splitNat (Nat.succ_pos 1) _⟩
 exact ((nAndIff Iff.rfl Iff.rfl).mp (C.bin.unique _ _ _ _ _ _ h' h)).1
theorem pSizeUpper (C:GcdCert) : ∀ a:PosNum,pVal a<Nat.pow 2 a.natSize
 | .one => Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 0))
 | .bit0 a => by
   have h:=C.sizeAppend (pVal a) (Nat.pow 2 a.natSize) 0 ((nltIff _ _).mpr (pSizeUpper C a)) ((nleIff _ _).mpr (Nat.zero_le 1))
   have e: pVal a+pVal a < Nat.pow 2 a.natSize+Nat.pow 2 a.natSize := (nltIff _ _).mp h
   change pVal a+pVal a<Nat.pow 2 a.natSize*2
   rw [Nat.mul_two]; exact e
 | .bit1 a => by
   have h:=C.sizeAppend (pVal a) (Nat.pow 2 a.natSize) 1 ((nltIff _ _).mpr (pSizeUpper C a)) ((nleIff _ _).mpr (Nat.le_refl 1))
   have e: pVal a+pVal a+1 < Nat.pow 2 a.natSize+Nat.pow 2 a.natSize := (nltIff _ _).mp h
   change pVal a+pVal a+1<Nat.pow 2 a.natSize*2
   rw [Nat.mul_two]; exact e
theorem nSizeUpper (C:GcdCert) (a:Num) : nVal a<Nat.pow 2 a.natSize := by
 cases a with
 | zero => exact Nat.succ_le_succ (Nat.zero_le 0)
 | pos a => exact pSizeUpper C a
theorem pNatSizeCF (C:GcdCert) : ∀ a:PosNum, a.natSize=cleanSize (pVal a)
 | .one => rfl
 | .bit0 a => by
   have h:=pNatSizeCF C a
   rw [codeSize] at h
   have pr:=pPositive (.bit0 a)
   have nz:pVal (.bit0 a)≠0:=fun e=>Nat.not_lt_zero _ (e ▸ pr)
   have s:=measureStep (pVal (.bit0 a)) nz
   change (bitMeasure ((pVal a+pVal a+0)/2)).succ=bitMeasure (pVal (.bit0 a)) at s
   rw [sizeDivCF C (pVal a) 0 (Nat.succ_pos 1)] at s
   change a.natSize.succ=cleanSize (pVal (.bit0 a))
   exact (congrArg Nat.succ h).trans (s.trans (codeSize _).symm)
 | .bit1 a => by
   have h:=pNatSizeCF C a
   rw [codeSize] at h
   have pr:=pPositive (.bit1 a)
   have nz:pVal (.bit1 a)≠0:=fun e=>Nat.not_lt_zero _ (e ▸ pr)
   have s:=measureStep (pVal (.bit1 a)) nz
   change (bitMeasure ((pVal a+pVal a+1)/2)).succ=bitMeasure (pVal (.bit1 a)) at s
   rw [sizeDivCF C (pVal a) 1 (Nat.le_refl 2)] at s
   change a.natSize.succ=cleanSize (pVal (.bit1 a))
   exact (congrArg Nat.succ h).trans (s.trans (codeSize _).symm)
theorem pSizeVal : ∀ a:PosNum,pVal a.size=a.natSize
 | .one => rfl
 | .bit0 a => (pSucc a.size).trans (congrArg (·+1) (pSizeVal a))
 | .bit1 a => (pSucc a.size).trans (congrArg (·+1) (pSizeVal a))
theorem pSizeCF (C:GcdCert) (a:PosNum) : pVal a.size=cleanSize (pVal a) :=
 (pSizeVal a).trans (pNatSizeCF C a)
theorem pSizeEqCF (C:GcdCert) (a:PosNum) : pVal a.size=a.natSize :=
 (pSizeCF C a).trans (pNatSizeCF C a).symm
theorem nNatSizeCF (C:GcdCert) (a:Num) : a.natSize=cleanSize (nVal a) := by
 cases a with
 | zero => rfl
 | pos a => exact pNatSizeCF C a
theorem nSizeCF (C:GcdCert) (a:Num) : nVal a.size=cleanSize (nVal a) := by
 cases a with
 | zero => rfl
 | pos a => exact pSizeCF C a
theorem nSizeEqCF (C:GcdCert) (a:Num) : nVal a.size=a.natSize :=
 (nSizeCF C a).trans (nNatSizeCF C a).symm
theorem pSizePosCF (C:GcdCert) (a:PosNum) : 0<a.natSize := by
 cases e:a.natSize with
 | zero =>
   have h:=pSizeUpper C a
   rw [e] at h
   change pVal a<1 at h
   exact False.elim (Nat.not_lt_of_ge (pPositive a) h)
 | succ n => exact Nat.succ_pos _
theorem gcdZeroCF (C:GcdCert) (b:Num) : nVal b=Nat.gcd 0 (nVal b) :=
 (nGcdIff _ _ _).mp (C.gcdZero (nVal b))
abbrev gcdStepType := ∀ n (a:PosNum) (b:Num),
 gcdAuxClean n.succ (.pos a) b=gcdAuxClean n (numModClean b (.pos a)) (.pos a)
theorem gcdStepReflexive (n:Nat) (a:PosNum) (b:Num) :
 gcdAuxClean n (numModClean b (.pos a)) (.pos a)=gcdAuxClean n (numModClean b (.pos a)) (.pos a) := rfl
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let env ← getEnv
 let expected := mkConst ``gcdStepType
 let proof := mkConst ``gcdStepReflexive
 let actual ← inferType proof
 let .ok true := Kernel.isDefEq env {} expected actual | throwError "recursive gcd step is not definitionally reflexive"
 addDecl (.thmDecl {name := `Peanlib.CheckedBinaryGcd.gcdStepEq,levelParams:=[],type:=expected,value:=proof})
 unless (← collectAxioms `Peanlib.CheckedBinaryGcd.gcdStepEq).isEmpty do throwError "gcd step leaked axioms"
theorem gcdAuxBound (C:GcdCert) : ∀ n (a b:Num),nVal a≤nVal b→nVal a*nVal b<Nat.pow 2 n→
 nVal (gcdAuxClean n a b)=Nat.gcd (nVal a) (nVal b) := by
 intro n
 induction n with
 | zero =>
   intro a b ab bound
   have az:=C.fuelZero (nVal a) (nVal b) ((nleIff _ _).mpr ab) ((nltIff _ _).mpr bound)
   have ae:a=.zero := nInj _ _ az
   rw [ae]; exact gcdZeroCF C b
 | succ n ih =>
   intro a b ab bound
   cases a with
   | zero => exact gcdZeroCF C b
   | pos a =>
     let r:=numModClean b (.pos a)
     let nv:=nVal b
     let av:=pVal a
     let rv:=nVal r
     let pv:=Nat.pow 2 n
     have ap:=pPositive a
     have rm:rv=nv%av := numModCF C.bin b (.pos a)
     have rlt:rv<av := by rw [rm]; exact Nat.mod_lt _ ap
     have split:av*(nv/av)+rv=nv := by rw [rm]; exact splitNat ap nv
     have bound':av*nv<2*pv := by
       change av*nv<pv*2 at bound
       rw [Nat.mul_comm 2 pv]; exact bound
     have smaller:rv*av<pv := (nltIff _ _).mp (C.fuelStep av nv pv (nv/av) rv ((nltIff _ _).mpr ap) ((nleIff _ _).mpr ab) ((nltIff _ _).mpr rlt) split ((nltIff _ _).mpr bound'))
     have eg:Nat.gcd av nv=Nat.gcd rv av := (nGcdIff _ _ _).mp (C.gcdStep av nv (nv/av) rv (Nat.gcd av nv) ((nltIff _ _).mpr rlt) split ((nGcdIff _ _ _).mpr rfl))
     rw [gcdStepEq]
     change nVal (gcdAuxClean n r (.pos a))=Nat.gcd av nv
     exact (ih r (.pos a) (Nat.le_of_lt rlt) smaller).trans eg.symm
theorem powMonotoneCF (C:GcdCert) (n m:Nat) (h:n≤m) : Nat.pow 2 n≤Nat.pow 2 m :=
 (nleIff _ _).mp (C.powMono 2 n m _ _ ((nleIff _ _).mpr (Nat.le_succ 1)) ((nleIff _ _).mpr h) (realizePow C.powTotal 2 n) (realizePow C.powTotal 2 m))
theorem gcdAuxCF (C:GcdCert) {n:Nat} {a b:Num} (ab:nLe a b) (h:(Num.mul a b).natSize≤n) :
 nVal (gcdAuxClean n a b)=Nat.gcd (nVal a) (nVal b) := by
 have up:=nSizeUpper C (Num.mul a b)
 rw [nMul] at up
 exact gcdAuxBound C n a b ((nLeCF C.cmp _ _).mpr ab) (Nat.lt_of_lt_of_le up (powMonotoneCF C _ _ h))
theorem productSizeBound (C:GcdCert) (a b:Num) : nVal a*nVal b<Nat.pow 2 (a.natSize+b.natSize) := by
 let x:=Nat.pow 2 a.natSize
 let y:=Nat.pow 2 b.natSize
 have h:nVal a*nVal b<x*y := (nltIff _ _).mp (C.productBound (nVal a) (nVal b) x y ((nltIff _ _).mpr (nSizeUpper C a)) ((nltIff _ _).mpr (nSizeUpper C b)))
 have eqp := readPow (C.powAdd 2 a.natSize x (realizePow C.powTotal _ _) b.natSize y (realizePow C.powTotal _ _))
 exact eqp ▸ h
theorem gcdCF (C:GcdCert) (a b:Num) : nVal (gcdClean a b)=Nat.gcd (nVal a) (nVal b) := by
 unfold gcdClean
 cases decNLe a b with
 | isTrue h =>
   change nVal (gcdAuxClean (a.natSize+b.natSize) a b)=Nat.gcd (nVal a) (nVal b)
   exact gcdAuxBound C _ a b ((nLeCF C.cmp _ _).mpr h) (productSizeBound C a b)
 | isFalse h =>
   change nVal (gcdAuxClean (b.natSize+a.natSize) b a)=Nat.gcd (nVal a) (nVal b)
   have ba:nVal b≤nVal a := by
     cases Nat.le_total (nVal a) (nVal b) with
     | inl ab => exact False.elim (h ((nLeCF C.cmp _ _).mp ab))
     | inr ba => exact ba
   have symm:Nat.gcd (nVal a) (nVal b)=Nat.gcd (nVal b) (nVal a) :=
     (nGcdIff _ _ _).mp (C.gcdSymm _ _ _ ((nGcdIff _ _ _).mpr rfl))
   exact (gcdAuxBound C _ b a ba (productSizeBound C b a)).trans symm.symm

open Peanlib.CheckedQuad.Difference
theorem pPredInvCF (C:GcdCert) (a:PosNum) : pVal a=nVal (PosNum.pred' a)+1 :=
 (C.bin.predInverse _ _ (C.bin.subPositive _ 1 _ ((Nat.add_comm _ _).trans (pPred a))) ((nltIff _ _).mpr (pPositive a))).symm
theorem pIntPredCF (C:GcdCert) (a:PosNum) : pInt a=Int.ofNat (nVal (PosNum.pred' a))+1 :=
 (pIntVal a).trans (congrArg Int.ofNat (pPredInvCF C a))
theorem zPosVal (a:PosNum) : zInt (.pos a)=Int.ofNat (pVal a) := pIntVal a
theorem zNegVal (C:GcdCert) (a:PosNum) : zInt (.neg a)=Int.negSucc (nVal (PosNum.pred' a)) := by
 change -pInt a=_
 rw [pIntPredCF C a]
 rfl
theorem zToVal (a:Num) : zInt a.toZNum=Int.ofNat (nVal a) := by
 cases a with
 | zero => rfl
 | pos a => exact pIntVal a
theorem zToNegVal (a:Num) : zInt a.toZNumNeg=Int.negOfNat (nVal a) := by
 cases a with
 | zero => rfl
 | pos a => exact congrArg Int.neg (pIntVal a)
theorem absCF (C:GcdCert) (a:ZNum) : nVal a.abs=Int.natAbs (zInt a) := by
 cases a with
 | zero => rfl
 | pos a => change pVal a=Int.natAbs (zInt (.pos a)); rw [zPosVal]; rfl
 | neg a =>
   change pVal a=Int.natAbs (zInt (.neg a))
   rw [zNegVal C]
   exact pPredInvCF C a
theorem zSubVal (C:GcdCert) (a b:Num) : zInt (a.sub' b)=value (nVal a) (nVal b) := by
 rw [zIntVal]
 apply (Peanlib.CheckedQuad.Difference.eq _ _ _ _).mpr
 have e:=nSubBal C.bin a b
 exact (Nat.add_comm _ _).trans (e.symm.trans (Nat.add_comm _ _))
abbrev divRawType := ∀ (C:BinaryCert) (a b:Num), nVal (Num.div a b)=nVal a/nVal b
abbrev modRawType := ∀ (C:BinaryCert) (a b:Num), nVal (Num.mod a b)=nVal a%nVal b
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 for (name,typ,cert) in [(`Peanlib.CheckedBinaryGcd.numDivRawCF,``divRawType,``numDivCF),(`Peanlib.CheckedBinaryGcd.numModRawCF,``modRawType,``numModCF)] do
   let env ← getEnv
   let expected := mkConst typ
   let proof := mkConst cert
   let actual ← inferType proof
   let .ok true := Kernel.isDefEq env {} expected actual | throwError "raw Num operation is not definitionally equal"
   addDecl (.thmDecl {name:=name,levelParams:=[],type:=expected,value:=proof})
   unless (← collectAxioms name).isEmpty do throwError "raw Num operation leaks axioms"
theorem zDivCF (C:GcdCert) (a b:ZNum) : zInt (ZNum.div a b)=Int.ediv (zInt a) (zInt b) := by
 cases a with
 | zero =>
   cases b with
   | zero => rfl
   | pos b =>
     change Int.ofNat 0=Int.ediv (Int.ofNat 0) (zInt (.pos b))
     rw [zPosVal]
     exact congrArg Int.ofNat (zeroSplit C.bin _ (pPositive b)).1.symm
   | neg b =>
     change Int.ofNat 0=Int.ediv (Int.ofNat 0) (zInt (.neg b))
     rw [zNegVal C]
     change -Int.ofNat 0 = -Int.ofNat (0/(nVal b.pred'+1))
     exact congrArg (fun n:Nat=>-Int.ofNat n) (zeroSplit C.bin _ (Nat.succ_pos _)).1.symm
 | pos a =>
   cases b with
   | zero =>
     change Int.ofNat 0=Int.ediv (zInt (.pos a)) (Int.ofNat 0)
     rw [zPosVal]
     exact congrArg Int.ofNat ((ndivIff _ _ _).mp (C.bin.quotZero _))
   | pos b =>
     change zInt (PosNum.div' a b).toZNum=Int.ediv (zInt (.pos a)) (zInt (.pos b))
     rw [zToVal,zPosVal,zPosVal]
     exact congrArg Int.ofNat (divModCF C.bin b a).1.symm
   | neg b =>
     change zInt (PosNum.div' a b).toZNumNeg=Int.ediv (zInt (.pos a)) (zInt (.neg b))
     rw [zToNegVal,zPosVal,zNegVal C]
     change Int.negOfNat (nVal (PosNum.div' a b))=Int.negOfNat (pVal a/(nVal b.pred'+1))
     rw [← pPredInvCF C b]
     exact congrArg Int.negOfNat (divModCF C.bin b a).1.symm
 | neg a =>
   cases b with
   | zero =>
     change Int.ofNat 0=Int.ediv (zInt (.neg a)) (Int.ofNat 0)
     rw [zNegVal C]; rfl
   | pos b =>
     change zInt (.neg (Num.succ' (Num.div a.pred' (.pos b))))=Int.ediv (zInt (.neg a)) (zInt (.pos b))
     rw [zNegVal C,zNegVal C,zPosVal]
     have h:=C.bin.predCancel (nVal (PosNum.pred' (Num.succ' (Num.div a.pred' (.pos b))))) (nVal (Num.div a.pred' (.pos b)))
       ((pPred _).trans (nSucc' _))
     rw [h,numDivRawCF C.bin]
     change Int.negSucc (nVal a.pred'/pVal b)=Int.ediv (Int.negSucc (nVal a.pred')) (Int.ofNat (pVal b))
     rw [pPredInvCF C b]
     rfl
   | neg b =>
     change zInt (.pos (Num.succ' (Num.div a.pred' (.pos b))))=Int.ediv (zInt (.neg a)) (zInt (.neg b))
     rw [zPosVal,nSucc',zNegVal C,zNegVal C,numDivRawCF C.bin]
     change Int.ofNat (nVal a.pred'/pVal b+1)=Int.ofNat (nVal a.pred'/(nVal b.pred'+1)+1)
     rw [pPredInvCF C b]
theorem zModCF (C:GcdCert) (a b:ZNum) : zInt (ZNum.mod a b)=Int.emod (zInt a) (zInt b) := by
 cases a with
 | zero =>
   change Int.ofNat 0=Int.ofNat (0 % Int.natAbs (zInt b))
   rw [← absCF C b]
   exact congrArg Int.ofNat (numModRawCF C.bin .zero b.abs)
 | pos a =>
   change zInt (Num.mod (.pos a) b.abs).toZNum=Int.emod (zInt (.pos a)) (zInt b)
   rw [zToVal,zPosVal]
   change Int.ofNat (nVal (Num.mod (.pos a) b.abs))=Int.ofNat (pVal a%Int.natAbs (zInt b))
   rw [numModRawCF C.bin, absCF C b]
   rfl
 | neg a =>
   change zInt (Num.sub' b.abs (Num.succ (Num.mod a.pred' b.abs)))=Int.emod (zInt (.neg a)) (zInt b)
   rw [zSubVal C,nSucc,zNegVal C]
   change value (nVal b.abs) (nVal (Num.mod a.pred' b.abs)+1)=Int.subNatNat (Int.natAbs (zInt b)) (nVal a.pred'%Int.natAbs (zInt b)+1)
   rw [numModRawCF C.bin,absCF C b]
theorem zIntInjCF (C:GcdCert) (a b:ZNum) : zInt a=zInt b↔a=b := by
 constructor
 · intro eq
   have e: value (Peanlib.CheckedBinaryCompare.zP a) (Peanlib.CheckedBinaryCompare.zN a)=value (Peanlib.CheckedBinaryCompare.zP b) (Peanlib.CheckedBinaryCompare.zN b) := (zIntVal a).symm.trans (eq.trans (zIntVal b))
   have h:= (Peanlib.CheckedQuad.Difference.eq _ _ _ _).mp e
   have q:= (ordEq C.cmp (zCmpClean a b) (zCmpNat C.cmp a b)).mpr h
   have sound:=zCmp C.cmp a b
   unfold zSound at sound
   rw [q] at sound
   exact sound
 · exact congrArg zInt
theorem zDivZeroCF (C:GcdCert) (a:ZNum) : ZNum.div a .zero=.zero := by
 apply (zIntInjCF C _ _).mp
 rw [zDivCF C]
 cases a with
 | zero => rfl
 | pos a =>
   rw [zPosVal]
   change Int.ofNat (pVal a/0)=Int.ofNat 0
   exact congrArg Int.ofNat ((ndivIff _ _ _).mp (C.bin.quotZero _)).symm
 | neg a => rw [zNegVal C]; rfl
theorem zGcdCF (C:GcdCert) (a b:ZNum) : nVal (gcdClean a.abs b.abs)=Int.gcd (zInt a) (zInt b) := by
 rw [gcdCF C,absCF C a,absCF C b]
 rfl
end Peanlib.CheckedBinaryGcd
#print axioms Peanlib.CheckedBinaryGcd.gcdAuxClean
#print axioms Peanlib.CheckedBinaryGcd.gcdClean
#print axioms Peanlib.CheckedBinaryGcd.pNatSizeCF
#print axioms Peanlib.CheckedBinaryGcd.pSizeCF
#print axioms Peanlib.CheckedBinaryGcd.pSizeEqCF
#print axioms Peanlib.CheckedBinaryGcd.nNatSizeCF
#print axioms Peanlib.CheckedBinaryGcd.nSizeCF
#print axioms Peanlib.CheckedBinaryGcd.nSizeEqCF
#print axioms Peanlib.CheckedBinaryGcd.pSizePosCF
#print axioms Peanlib.CheckedBinaryGcd.gcdAuxCF
#print axioms Peanlib.CheckedBinaryGcd.gcdCF

#print axioms Peanlib.CheckedBinaryGcd.pPredInvCF
#print axioms Peanlib.CheckedBinaryGcd.pIntPredCF
#print axioms Peanlib.CheckedBinaryGcd.absCF
#print axioms Peanlib.CheckedBinaryGcd.zDivCF
#print axioms Peanlib.CheckedBinaryGcd.zModCF
#print axioms Peanlib.CheckedBinaryGcd.zIntInjCF
#print axioms Peanlib.CheckedBinaryGcd.zDivZeroCF
#print axioms Peanlib.CheckedBinaryGcd.zGcdCF
