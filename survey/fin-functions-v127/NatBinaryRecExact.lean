import FinXorGraph
import Mathlib.Data.Nat.BinaryRec
namespace Peanlib.ScopeListSum

def logFuel : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,n => bif Nat.ble 2 n then (logFuel k (n/2)).succ else 0

theorem logFuelCongr (f g n : Nat) (hf : n≤f) (hg : n≤g) : logFuel f n=logFuel g n := by
  induction f generalizing g n with
  | zero =>
    cases n with
    | zero => cases g <;> rfl
    | succ n => exact False.elim (Nat.not_succ_le_zero _ hf)
  | succ f ih =>
    cases g with
    | zero =>
      cases n with
      | zero => rfl
      | succ n => exact False.elim (Nat.not_succ_le_zero _ hg)
    | succ g =>
      cases n with
      | zero => rfl
      | succ n =>
        cases n with
        | zero => rfl
        | succ n =>
          have qlt := digitDecrease (Nat.le_refl 2) (Nat.succ_pos n.succ)
          exact congrArg Nat.succ (ih g ((n+2)/2) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le qlt hf)) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le qlt hg)))

theorem logFuelCore (f n : Nat) :
    logFuel f n = Nat.rec (motive:=fun _=>Nat→Nat) (fun _=>0) (fun _ ih n=>Bool.rec 0 (ih (n/2)).succ (Nat.ble 2 n)) f n := by
  induction f generalizing n with
  | zero => rfl
  | succ f ih =>
    change (bif Nat.ble 2 n then (logFuel f (n/2)).succ else 0) =
      Bool.rec 0 ((Nat.rec (motive:=fun _=>Nat→Nat) (fun _=>0) (fun _ ih n=>Bool.rec 0 (ih (n/2)).succ (Nat.ble 2 n)) f (n/2)).succ) (Nat.ble 2 n)
    rw [ih]
    cases Nat.ble 2 n <;> rfl

theorem logFuelEq (n : Nat) : logFuel n n=Nat.log2 n := logFuelCore n n

theorem log2TwoStepClean (n : Nat) : Nat.log2 (n+2)=Nat.log2 ((n+2)/2)+1 := by
  have qlt := digitDecrease (Nat.le_refl 2) (Nat.succ_pos n.succ)
  have eqf := logFuelCongr (n+1) ((n+2)/2) ((n+2)/2) (Nat.le_of_lt_succ qlt) (Nat.le_refl _)
  exact (logFuelEq (n+2)).symm.trans (congrArg Nat.succ (eqf.trans (logFuelEq ((n+2)/2))))

def bitMeasure (n : Nat) : Nat := if n=0 then 0 else n.log2.succ

theorem bitMeasureDecrease (n : Nat) (h : n≠0) : bitMeasure (n>>>1)<bitMeasure n := by
  cases n with
  | zero => exact False.elim (h rfl)
  | succ n =>
    cases n with
    | zero => decide
    | succ n =>
      have hs : n+2≠0 := fun h=>by cases h
      have log := log2TwoStepClean n
      change bitMeasure ((n+2)/2)<bitMeasure (n+2)
      unfold bitMeasure
      rw [if_neg hs,log]
      by_cases q : (n+2)/2=0
      · rw [if_pos q]; exact Nat.zero_lt_succ _
      · rw [if_neg q]; exact Nat.lt_succ_self _

end Peanlib.ScopeListSum
namespace Peanlib.NatBinaryRecExact
open Peanlib.ScopeListSum Peanlib.Compare Peanlib.BitView
set_option linter.unusedVariables false

def lowTag (n:Nat):Bool:=cleanLand 1 n != 0

theorem landOne (n:Nat):cleanLand 1 n = if _h:n=0 then 0 else if _h':(decide (n%2=1):Bool)=true then 1 else 0 := rfl

theorem lowTagCode (n:Nat):(lowTag n).toNat=n%2 := by
 cases Peanlib.BitView.parityCases n with
 | inl h=>
   unfold lowTag;rw [landOne]
   by_cases e:n=0
   · subst n;rfl
   · rw [dif_neg e,h];rfl
 | inr h=>
   have e:n≠0:=fun z=>by cases z;exact Nat.noConfusion h
   unfold lowTag;rw [landOne,dif_neg e,h];rfl

theorem bitRecon (n:Nat):Nat.bit (lowTag n) (n>>>1)=n :=
 (Peanlib.BitView.codeBit (lowTag n) (n/2)).trans ((congrArg (fun t:Nat=>2*(n/2)+t) (lowTagCode n)).trans (Peanlib.Compare.splitNat (Nat.succ_pos 1) n))

def bitCasesCF {motive:Nat→Sort u} (n:Nat) (step:∀ b n,motive (Nat.bit b n)):motive n :=
 let x:=step (lowTag n) (n>>>1)
 congrArg motive (bitRecon n) ▸ x

def recStepCF {motive:Nat→Sort u} (zero:motive 0) (step:∀b n,motive n→motive (Nat.bit b n)) (n:Nat)
 (rec:(q:Nat)→InvImage (fun a b:Nat=>a<b) bitMeasure q n→motive q):motive n :=
 if n0:n=0 then congrArg motive n0 ▸ zero
 else let x:=step (lowTag n) (n>>>1) (rec (n>>>1) (bitMeasureDecrease n n0));congrArg motive (bitRecon n) ▸ x

def binaryRecCF {motive:Nat→Sort u} (zero:motive 0) (step:∀b n,motive n→motive (Nat.bit b n)) (n:Nat):motive n:=
 WellFounded.Nat.fix bitMeasure (recStepCF zero step) n

theorem goSucc {motive:Nat→Sort u} (zero:motive 0) (step:∀ b n,motive n→motive (Nat.bit b n)) (fuel n:Nat) (h:bitMeasure n<fuel+1):
 WellFounded.Nat.fix.go bitMeasure (recStepCF zero step) (fuel+1) n h =
 if n0:n=0 then congrArg motive n0 ▸ zero else
 let x:=step (lowTag n) (n>>>1) (WellFounded.Nat.fix.go bitMeasure (recStepCF zero step) fuel (n>>>1) (Nat.lt_of_lt_of_le (bitMeasureDecrease n n0) (Nat.le_of_lt_succ h)))
 congrArg motive (bitRecon n) ▸ x := rfl

theorem goCongr {motive:Nat→Sort u} (zero:motive 0) (step:∀ b n,motive n→motive (Nat.bit b n)) (f g n:Nat) (hf:bitMeasure n<f) (hg:bitMeasure n<g):
 WellFounded.Nat.fix.go bitMeasure (recStepCF zero step) f n hf=WellFounded.Nat.fix.go bitMeasure (recStepCF zero step) g n hg := by
 induction f generalizing g n with
 | zero=>exact False.elim (Nat.not_lt_zero _ hf)
 | succ f ih=>
   cases g with
   | zero=>exact False.elim (Nat.not_lt_zero _ hg)
   | succ g=>
     rw [goSucc,goSucc]
     by_cases h:n=0
     · rw [dif_pos h,dif_pos h]
     · rw [dif_neg h,dif_neg h]
       exact congrArg (fun y:motive (n>>>1)=>congrArg motive (bitRecon n) ▸ step (lowTag n) (n>>>1) y) (ih g (n>>>1) (Nat.lt_of_lt_of_le (bitMeasureDecrease n h) (Nat.le_of_lt_succ hf)) (Nat.lt_of_lt_of_le (bitMeasureDecrease n h) (Nat.le_of_lt_succ hg)))

theorem recFuel {motive:Nat→Sort u} (zero:motive 0) (step:∀ b n,motive n→motive (Nat.bit b n)) (fuel n:Nat) (h:bitMeasure n<fuel):
 binaryRecCF zero step n=WellFounded.Nat.fix.go bitMeasure (recStepCF zero step) fuel n h := by
 unfold binaryRecCF WellFounded.Nat.fix
 exact goCongr _ _ _ _ _ _ _

theorem recZero {motive:Nat→Sort u} (zero:motive 0) (step:∀ b n,motive n→motive (Nat.bit b n)):
 binaryRecCF zero step 0=zero := (recFuel zero step 1 0 (Nat.zero_lt_succ _)).trans rfl

theorem recNonzero {motive:Nat→Sort u} (zero:motive 0) (step:∀ b n,motive n→motive (Nat.bit b n)) (n:Nat) (h:n≠0):
 binaryRecCF zero step n=congrArg motive (bitRecon n) ▸ step (lowTag n) (n>>>1) (binaryRecCF zero step (n>>>1)) := by
 have e:=recFuel zero step (bitMeasure n+1) n (Nat.lt_succ_self _)
 rw [goSucc,dif_neg h] at e
 exact e.trans (congrArg (fun y:motive (n>>>1)=>congrArg motive (bitRecon n) ▸ step (lowTag n) (n>>>1) y) (recFuel zero step (bitMeasure n) (n>>>1) (bitMeasureDecrease n h)).symm)

theorem invalidBitZero (b:Bool) (n:Nat) (h:¬(n=0→b=true)):Nat.bit b n=0 := by
 cases n with
 | zero=>cases b with
   | false=>rfl
   | true=>exact False.elim (h (fun _=>rfl))
 | succ n=>exact False.elim (h (fun e=>Nat.noConfusion e))

def primeStepCF {motive:Nat→Sort u} (zero:motive 0) (step:∀ b n,(n=0→b=true)→motive n→motive (Nat.bit b n)) (b:Bool) (n:Nat) (ih:motive n):motive (Nat.bit b n) :=
 if h:n=0→b=true then step b n h ih else congrArg motive (invalidBitZero b n h) ▸ zero

def binaryRecPrimeCF {motive:Nat→Sort u} (zero:motive 0) (step:∀ b n,(n=0→b=true)→motive n→motive (Nat.bit b n)) (n:Nat):motive n:=
 binaryRecCF zero (primeStepCF zero step) n

theorem bitOne (b:Bool) (n:Nat) (h:n=0→b=true) (h':n=0):Nat.bit b n=Nat.bit true 0 := by
 cases h';rw [h rfl]

def oneStepCF {motive:Nat→Sort u} (one:motive 1) (step:∀ b n,n≠0→motive n→motive (Nat.bit b n)) (b:Bool) (n:Nat) (h:n=0→b=true) (ih:motive n):motive (Nat.bit b n):=
 if h':n=0 then congrArg motive (bitOne b n h h') ▸ one else step b n h' ih

def binaryRecOneCF {motive:Nat→Sort u} (zero:motive 0) (one:motive 1) (step:∀ b n,n≠0→motive n→motive (Nat.bit b n)) (n:Nat):motive n:=
 binaryRecPrimeCF zero (oneStepCF one step) n

abbrev BitQuotLaw:=∀ n b q:Nat,NLe b 1→nQuot (2*n+b) 2 q→q=n
abbrev BitRemLaw:=∀ n b r:Nat,NLe b 1→nRem (2*n+b) 2 r→r=b
abbrev BitZeroNLaw:=∀ n b:Nat,2*n+b=0→n=0
abbrev BitZeroBLaw:=∀ n b:Nat,2*n+b=0→b=0
abbrev BitCert:=NPair BitQuotLaw (NPair BitRemLaw (NPair BitZeroNLaw BitZeroBLaw))
theorem withBitLaws (c:BitCert) (h:BitQuotLaw→BitRemLaw→BitZeroNLaw→BitZeroBLaw→False):False:=c (fun q p=>p (fun r p=>p (fun zn zb=>h q r zn zb)))

theorem quotBit (c:BitCert) (b:Bool) (n:Nat):Nat.bit b n>>>1=n := by
 change Nat.bit b n/2=n
 rw [Peanlib.BitView.codeBit]
 exact Decidable.byContradiction (fun no=>withBitLaws c (fun law _ _ _=>no (law n b.toNat _ ((nLeIff _ _).mpr (Peanlib.BitView.codeBound b)) ((ndivIff _ _ _).mpr rfl))))

theorem remBit (c:BitCert) (b:Bool) (n:Nat):Nat.bit b n%2=b.toNat := by
 rw [Peanlib.BitView.codeBit]
 exact Decidable.byContradiction (fun no=>withBitLaws c (fun _ law _ _=>no (law n b.toNat _ ((nLeIff _ _).mpr (Peanlib.BitView.codeBound b)) ((nmodIff _ _ _).mpr rfl))))

theorem tagBit (c:BitCert) (b:Bool) (n:Nat):lowTag (Nat.bit b n)=b := (Peanlib.BitView.codeEq _ _).mpr ((lowTagCode _).trans (remBit c b n))

theorem bitZero (c:BitCert) (b:Bool) (n:Nat) (h:Nat.bit b n=0):n=0∧b=false := by
 have e:2*n+b.toNat=0:=(Peanlib.BitView.codeBit b n).symm.trans h
 have en:n=0:=Decidable.byContradiction (fun no=>withBitLaws c (fun _ _ law _=>no (law n b.toNat e)))
 have eb:b.toNat=0:=Decidable.byContradiction (fun no=>withBitLaws c (fun _ _ _ law=>no (law n b.toNat e)))
 exact ⟨en,(Peanlib.BitView.codeEq _ _).mpr eb⟩

theorem casesBit (c:BitCert) {motive:Nat→Sort u} (step:∀ b n,motive (Nat.bit b n)) (b:Bool) (n:Nat):bitCasesCF (Nat.bit b n) step=step b n := by
 change (congrArg motive (bitRecon (Nat.bit b n)) ▸ step (lowTag (Nat.bit b n)) (Nat.bit b n>>>1))=step b n
 generalize congrArg motive (bitRecon (Nat.bit b n))=e
 revert e
 rw [tagBit c b n,quotBit c b n]
 intro e;rfl

theorem recEq (c:BitCert) {motive:Nat→Sort u} (zero:motive 0) (step:∀ b n,motive n→motive (Nat.bit b n)) (b:Bool) (n:Nat)
 (h:step false 0 zero=zero∨(n=0→b=true)):binaryRecCF zero step (Nat.bit b n)=step b n (binaryRecCF zero step n) := by
 by_cases hn:Nat.bit b n=0
 · obtain ⟨e1,e2⟩:=bitZero c b n hn
   subst n;subst b
   have hs:step false 0 zero=zero:=h.elim id (fun e=>False.elim (Bool.noConfusion (e rfl)))
   change binaryRecCF zero step 0=step false 0 (binaryRecCF zero step 0)
   rw [recZero]
   exact hs.symm
 · rw [recNonzero zero step (Nat.bit b n) hn]
   generalize congrArg motive (bitRecon (Nat.bit b n))=e
   revert e
   rw [tagBit c b n,quotBit c b n]
   intro e;rfl

theorem recOne (c:BitCert) {motive:Nat→Sort u} (zero:motive 0) (step:∀b n,motive n→motive (Nat.bit b n)):binaryRecCF zero step 1=step true 0 zero :=
 (recEq c zero step true 0 (Or.inr (fun _=>rfl))).trans (congrArg (step true 0) (recZero zero step))

theorem recPrimeEq (c:BitCert) {motive:Nat→Sort u} (zero:motive 0) (step:∀ b n,(n=0→b=true)→motive n→motive (Nat.bit b n)) (b:Bool) (n:Nat) (h:n=0→b=true):
 binaryRecPrimeCF zero step (Nat.bit b n)=step b n h (binaryRecPrimeCF zero step n) := by
 unfold binaryRecPrimeCF
 rw [recEq c zero (primeStepCF zero step) b n (Or.inr h)]
 unfold primeStepCF
 rw [dif_pos h]

theorem recPrimeOne (c:BitCert) {motive:Nat→Sort u} (zero:motive 0) (step:∀ b n,(n=0→b=true)→motive n→motive (Nat.bit b n)):
 binaryRecPrimeCF zero step 1=step true 0 (fun _=>rfl) zero :=
 (recPrimeEq c zero step true 0 (fun _=>rfl)).trans (congrArg (step true 0 (fun _=>rfl)) (recZero zero (primeStepCF zero step)))

theorem recFromOneEq (c:BitCert) {motive:Nat→Sort u} (zero:motive 0) (one:motive 1) (step:∀ b n,n≠0→motive n→motive (Nat.bit b n)) (b:Bool) (n:Nat) (h:n≠0):
 binaryRecOneCF zero one step (Nat.bit b n)=step b n h (binaryRecOneCF zero one step n) := by
 unfold binaryRecOneCF
 rw [recPrimeEq c zero (oneStepCF one step) b n (fun e=>False.elim (h e))]
 unfold oneStepCF
 rw [dif_neg h]

theorem recFromOneOne (c:BitCert) {motive:Nat→Sort u} (zero:motive 0) (one:motive 1) (step:∀ b n,n≠0→motive n→motive (Nat.bit b n)):
 binaryRecOneCF zero one step 1=one := by
 unfold binaryRecOneCF
 rw [recPrimeOne c zero (oneStepCF one step)]
 rfl
end Peanlib.NatBinaryRecExact
#print axioms Peanlib.ScopeListSum.bitMeasureDecrease
#print axioms Peanlib.NatBinaryRecExact.lowTag
#print axioms Peanlib.NatBinaryRecExact.landOne
#print axioms Peanlib.NatBinaryRecExact.lowTagCode
#print axioms Peanlib.NatBinaryRecExact.bitRecon
#print axioms Peanlib.NatBinaryRecExact.bitCasesCF
#print axioms Peanlib.NatBinaryRecExact.recStepCF
#print axioms Peanlib.NatBinaryRecExact.binaryRecCF
#print axioms Peanlib.NatBinaryRecExact.goSucc
#print axioms Peanlib.NatBinaryRecExact.goCongr
#print axioms Peanlib.NatBinaryRecExact.recFuel
#print axioms Peanlib.NatBinaryRecExact.recZero
#print axioms Peanlib.NatBinaryRecExact.recNonzero
#print axioms Peanlib.NatBinaryRecExact.invalidBitZero
#print axioms Peanlib.NatBinaryRecExact.primeStepCF
#print axioms Peanlib.NatBinaryRecExact.binaryRecPrimeCF
#print axioms Peanlib.NatBinaryRecExact.bitOne
#print axioms Peanlib.NatBinaryRecExact.oneStepCF
#print axioms Peanlib.NatBinaryRecExact.binaryRecOneCF
#print axioms Peanlib.NatBinaryRecExact.withBitLaws
#print axioms Peanlib.NatBinaryRecExact.quotBit
#print axioms Peanlib.NatBinaryRecExact.remBit
#print axioms Peanlib.NatBinaryRecExact.tagBit
#print axioms Peanlib.NatBinaryRecExact.bitZero
#print axioms Peanlib.NatBinaryRecExact.casesBit
#print axioms Peanlib.NatBinaryRecExact.recEq
#print axioms Peanlib.NatBinaryRecExact.recOne
#print axioms Peanlib.NatBinaryRecExact.recPrimeEq
#print axioms Peanlib.NatBinaryRecExact.recPrimeOne
#print axioms Peanlib.NatBinaryRecExact.recFromOneEq
#print axioms Peanlib.NatBinaryRecExact.recFromOneOne
open Lean Elab Command in
run_cmd liftTermElabM do
 let env ← getEnv
 for (raw,clean) in [(`Nat.bitCasesOn,`Peanlib.NatBinaryRecExact.bitCasesCF),(`Nat.binaryRec,`Peanlib.NatBinaryRecExact.binaryRecCF),(`Nat.binaryRec',`Peanlib.NatBinaryRecExact.binaryRecPrimeCF),(`Nat.binaryRecFromOne,`Peanlib.NatBinaryRecExact.binaryRecOneCF)] do
   let .ok true := Kernel.isDefEq env {} (mkConst raw [Level.param `u]) (mkConst clean [Level.param `u]) | throwError "kernel rejected clean native binary recursor {raw}"
 IO.println "kernel four native Nat binary recursor definitional identities"