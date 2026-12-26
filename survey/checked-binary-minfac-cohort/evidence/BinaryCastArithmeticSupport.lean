import BinaryGcdSizeSupport
namespace Peanlib.CheckedBinaryCast
open Peanlib.BinaryNat Peanlib.CheckedBinaryCompare Peanlib.CheckedBinaryDiv Peanlib.CheckedBinaryGcd Peanlib.BitView Peanlib.ScopeListSum Peanlib.Compare
structure CastCert : Prop where
 g : GcdCert
 succOdd : ∀ a : Nat,(a+1)+(a+1)=a+a+1+1
 addEE : ∀ a b : Nat,(a+b)+(a+b)=(a+a)+(b+b)
 addEO : ∀ a b : Nat,(a+b)+(a+b)+1=(a+a)+(b+b+1)
 addOE : ∀ a b : Nat,(a+b)+(a+b)+1=(a+a+1)+(b+b)
 addOO : ∀ a b : Nat,(a+b+1)+(a+b+1)=(a+a+1)+(b+b+1)
 mulE : ∀ a b : Nat,a*b+a*b=a*(b+b)
 mulO : ∀ a b : Nat,a*b+a*b+a=a*(b+b+1)
 double : ∀ a : Nat,2*a=a+a

theorem pSuccCF (C:CastCert) : ∀ a : PosNum,pVal (PosNum.succ a)=pVal a+1
 | .one => rfl
 | .bit0 a => rfl
 | .bit1 a => by
   change pVal (PosNum.succ a)+pVal (PosNum.succ a)=pVal a+pVal a+1+1
   rw [pSuccCF C a]
   exact C.succOdd _
theorem pAddCF (C:CastCert) : ∀ a b : PosNum,pVal (a+b)=pVal a+pVal b
 | .one,b => (pSuccCF C b).trans (Nat.add_comm _ _)
 | .bit0 a,.one => pSuccCF C (.bit0 a)
 | .bit1 a,.one => pSuccCF C (.bit1 a)
 | .bit0 a,.bit0 b => by
   change pVal (a+b)+pVal (a+b)=(pVal a+pVal a)+(pVal b+pVal b)
   rw [pAddCF C a b];exact C.addEE _ _
 | .bit0 a,.bit1 b => by
   change pVal (a+b)+pVal (a+b)+1=(pVal a+pVal a)+(pVal b+pVal b+1)
   rw [pAddCF C a b];exact C.addEO _ _
 | .bit1 a,.bit0 b => by
   change pVal (a+b)+pVal (a+b)+1=(pVal a+pVal a+1)+(pVal b+pVal b)
   rw [pAddCF C a b];exact C.addOE _ _
 | .bit1 a,.bit1 b => by
   change pVal (PosNum.succ (a+b))+pVal (PosNum.succ (a+b))=(pVal a+pVal a+1)+(pVal b+pVal b+1)
   rw [pSuccCF C,pAddCF C a b];exact C.addOO _ _
theorem pMulCF (C:CastCert) (a:PosNum) : ∀ b:PosNum,pVal (a*b)=pVal a*pVal b
 | .one => (Nat.mul_one _).symm
 | .bit0 b => by
   change pVal (a*b)+pVal (a*b)=pVal a*(pVal b+pVal b)
   rw [pMulCF C a b];exact C.mulE _ _
 | .bit1 b => by
   change pVal (PosNum.bit0 (a*b)+a)=pVal a*(pVal b+pVal b+1)
   rw [pAddCF C]
   change pVal (a*b)+pVal (a*b)+pVal a=pVal a*(pVal b+pVal b+1)
   rw [pMulCF C a b];exact C.mulO _ _
theorem nSuccPCF (C:CastCert) (a:Num) : pVal (Num.succ' a)=nVal a+1 := by
 cases a with
 | zero => rfl
 | pos a => exact pSuccCF C a
theorem nSuccCF (C:CastCert) (a:Num) : nVal (Num.succ a)=nVal a+1 := nSuccPCF C a
theorem nAddCF (C:CastCert) (a b:Num) : nVal (Num.add a b)=nVal a+nVal b := by
 cases a with
 | zero => exact (Nat.zero_add _).symm
 | pos a => cases b with
   | zero => rfl
   | pos b => exact pAddCF C a b
theorem nMulCF (C:CastCert) (a b:Num) : nVal (Num.mul a b)=nVal a*nVal b := by
 cases a with
 | zero => exact (Nat.zero_mul _).symm
 | pos a => cases b with
   | zero => rfl
   | pos b => exact pMulCF C a b
theorem pBitCF (C:CastCert) (b:Bool) (a:PosNum) : pVal (PosNum.bit b a)=Nat.bit b (pVal a) := by
 cases b with
 | false => exact (C.double _).symm
 | true => exact congrArg Nat.succ (C.double _).symm
theorem nBitCF (C:CastCert) (b:Bool) (a:Num) : nVal (Num.bit b a)=Nat.bit b (nVal a) := by
 cases b with
 | false => exact (nBit0 a).trans (C.double _).symm
 | true => exact (nBit1 a).trans (congrArg Nat.succ (C.double _).symm)
theorem pEqNatCF (C:CastCert) (a b:PosNum) : pVal a=pVal b↔a=b := by
 have e:=pEqCF C.g.cmp a b
 have f:=ordEq C.g.cmp _ (pCmpNat C.g.cmp a b)
 exact f.symm.trans e
theorem nEqNatCF (C:CastCert) (a b:Num) : nVal a=nVal b↔a=b := by
 have e:=nEqCF C.g.cmp a b
 have f:=ordEq C.g.cmp _ (nCmpNat C.g.cmp a b)
 exact f.symm.trans e
theorem pLtCmpCF (C:CastCert) (a b:PosNum) : pLt a b↔pCmpClean a b=.lt := (pLtCF C.g.cmp a b).symm.trans (ordLt C.g.cmp _ (pCmpNat C.g.cmp a b))
theorem nLtCmpCF (C:CastCert) (a b:Num) : nLt a b↔nCmpClean a b=.lt := (nLtCF C.g.cmp a b).symm.trans (ordLt C.g.cmp _ (nCmpNat C.g.cmp a b))
theorem pPosCF (C:CastCert) (a:PosNum) : 0<pVal a := by
 cases a with
 | one => exact Nat.zero_lt_one
 | bit0 a => have h:=bitPos C.g.cmp a 0;exact Nat.lt_of_succ_lt h
 | bit1 a => exact Nat.succ_pos _

def recNumStep (n:Nat) (rec:(q:Nat)→InvImage (fun a b:Nat=>a<b) bitMeasure q n→Num) : Num :=
 if hn : n=0 then .zero else cond (cleanLand 1 n != 0) Num.bit1 Num.bit0 (rec (n>>>1) (bitMeasureDecrease n hn))
def ofNatClean (n:Nat) : Num := WellFounded.Nat.fix bitMeasure recNumStep n
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let env ← getEnv
 let .ok true := Kernel.isDefEq env {} (mkConst ``Num.ofNat') (mkConst ``ofNatClean) | throwError "raw Num.ofNat' not defeq to clean recursion"
 unless (← collectAxioms ``ofNatClean).isEmpty do throwError "clean Num conversion uses axioms"
theorem lowBit (n:Nat) : (cleanLand 1 n != 0) = decide (n%2=1) := by
 cases n with
 | zero => rfl
 | succ n =>
   change ((if _h : (decide ((n+1)%2=1))=true then 1 else 0) != 0)=decide ((n+1)%2=1)
   cases decide ((n+1)%2=1) <;> rfl
theorem bitSplit (C:CastCert) (n:Nat) : Nat.bit (decide (n%2=1)) (n>>>1)=n := by
 have h:=splitNat (Nat.succ_pos 1) n
 have hlt:=Nat.mod_lt n (Nat.succ_pos 1)
 cases e:n%2 with
 | zero =>
   rw [e,Nat.add_zero] at h
   exact h
 | succ r =>
   cases r with
   | zero => rw [e] at h;exact h
   | succ r => rw [e] at hlt;exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) hlt)
theorem ofNatGoCF (C:CastCert) : ∀ f n (h:bitMeasure n<f), nVal (WellFounded.Nat.fix.go bitMeasure recNumStep f n h)=n := by
 intro f
 induction f with
 | zero => intro n h;exact False.elim (Nat.not_lt_zero _ h)
 | succ f ih =>
   intro n h
   by_cases hn:n=0
   · subst n;rfl
   · change nVal (if h' : n=0 then .zero else cond (cleanLand 1 n != 0) Num.bit1 Num.bit0 (WellFounded.Nat.fix.go bitMeasure recNumStep f (n>>>1) (Nat.lt_of_lt_of_le (bitMeasureDecrease n h') (Nat.le_of_lt_succ h))))=n
     rw [dif_neg hn,lowBit]
     generalize hb : decide (n%2=1)=b
     have eq:=bitSplit C n
     rw [hb] at eq
     cases b with
     | false =>
       change nVal (Num.bit0 _)=n
       rw [nBit0,ih]
       exact (C.double _).symm.trans eq
     | true =>
       change nVal (Num.bit1 _)=n
       rw [nBit1,ih]
       exact (congrArg Nat.succ (C.double _).symm).trans eq
theorem ofNatCF (C:CastCert) (n:Nat) : nVal (ofNatClean n)=n := ofNatGoCF C _ _ _
theorem ofNatInverseCF (C:CastCert) (a:Num) : ofNatClean (nVal a)=a := (nEqNatCF C _ _).mp (ofNatCF C _)
theorem ofNatBitCF (C:CastCert) (b:Bool) (n:Nat) : ofNatClean (Nat.bit b n)=cond b Num.bit1 Num.bit0 (ofNatClean n) := by
 apply (nEqNatCF C _ _).mp
 rw [ofNatCF C]
 cases b with
 | false => exact (nBitCF C false (ofNatClean n)).trans (congrArg (Nat.bit false) (ofNatCF C n)) |>.symm
 | true => exact (nBitCF C true (ofNatClean n)).trans (congrArg (Nat.bit true) (ofNatCF C n)) |>.symm
theorem ofNatSuccCF (C:CastCert) (n:Nat) : ofNatClean (n+1)=Num.add (ofNatClean n) 1 := by
 apply (nEqNatCF C _ _).mp
 rw [ofNatCF C,nAddCF C,ofNatCF C]
 rfl
theorem ofNatAddCF (C:CastCert) (a b:Nat) : ofNatClean (a+b)=Num.add (ofNatClean a) (ofNatClean b) := by
 apply (nEqNatCF C _ _).mp
 rw [ofNatCF C,nAddCF C,ofNatCF C,ofNatCF C]
theorem ofNatInjCF (C:CastCert) (a b:Nat) : ofNatClean a=ofNatClean b↔a=b := by
 constructor
 · intro h
   exact (ofNatCF C a).symm.trans ((congrArg nVal h).trans (ofNatCF C b))
 · exact congrArg ofNatClean
theorem pOfNatInverseCF (C:CastCert) (a:PosNum) : ofNatClean (pVal a)=Num.pos a := ofNatInverseCF C (.pos a)
theorem pPredCF (C:CastCert) (a:PosNum) (h:pLt .one a) : pVal a.pred=Nat.pred (pVal a) := by
 have hn:1<pVal a := (pLtCF C.g.cmp .one a).mpr h
 cases a with
 | one => exact False.elim (Nat.not_lt_of_ge (Nat.le_refl 1) hn)
 | bit0 a => exact predValue C.g.bin (.bit0 a)
 | bit1 a => exact predValue C.g.bin (.bit1 a)
theorem pDvdCF (C:CastCert) (a b:PosNum) : pVal a ∣ pVal b↔∃ t:PosNum,b=a*t := by
 constructor
 · intro h
   obtain ⟨t,ht⟩:=h
   cases t with
   | zero => exact False.elim (Nat.not_lt_zero 0 ((ht.trans (Nat.mul_zero _)) ▸ pPosCF C b))
   | succ t =>
     let q:=Num.succ' (ofNatClean t)
     have hq:=nSuccPCF C (ofNatClean t)
     rw [ofNatCF C] at hq
     exact ⟨q,(pEqNatCF C _ _).mp (ht.trans ((congrArg (fun n=>pVal a*n) hq).symm.trans (pMulCF C a q).symm))⟩
 · intro ⟨t,h⟩
   exact ⟨pVal t,(congrArg pVal h).trans (pMulCF C a t)⟩
def ofIntClean : Int→ZNum
 | .ofNat n => (ofNatClean n).toZNum
 | .negSucc n => (ofNatClean (n+1)).toZNumNeg
theorem ofIntCF (C:CastCert) (n:Int) : zInt (ofIntClean n)=n := by
 cases n with
 | ofNat n =>
   change zInt (ofNatClean n).toZNum=Int.ofNat n
   rw [zToVal,ofNatCF C]
 | negSucc n =>
   change zInt (ofNatClean (n+1)).toZNumNeg=Int.negSucc n
   rw [zToNegVal,ofNatCF C]
   rfl
theorem ofIntInverseCF (C:CastCert) (n:ZNum) : ofIntClean (zInt n)=n := (zIntInjCF C.g _ _).mp (ofIntCF C _)
theorem ofIntNegCF (C:CastCert) (n:Int) : ofIntClean (-n) = ZNum.zNeg (ofIntClean n) := by
 apply (zIntInjCF C.g _ _).mp
 rw [ofIntCF C]
 cases h:ofIntClean n with
 | zero =>
   have e:=ofIntCF C n
   rw [h] at e
   rw [← e]
   rfl
 | pos a =>
   have e:=ofIntCF C n
   rw [h] at e
   rw [← e]
   rfl
 | neg a =>
   have e:=ofIntCF C n
   rw [h] at e
   rw [← e]
   change -zInt (.neg a)=zInt (.pos a)
   rw [zNegVal C.g,zPosVal,pPredInvCF C.g]
   rfl
theorem absToZCF (C:CastCert) (n:Num) : (n.toZNum).abs=n := by
 apply (nEqNatCF C _ _).mp
 rw [absCF C.g,zToVal]
 rfl
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let env ← getEnv
 let .ok true := Kernel.isDefEq env {} (mkConst ``ZNum.ofInt') (mkConst ``ofIntClean) | throwError "raw ZNum.ofInt' not defeq"
 unless (← collectAxioms ``ofIntClean).isEmpty do throwError "clean signed conversion uses axioms"
abbrev posCoord := Peanlib.CheckedBinaryCompare.zP
abbrev negCoord := Peanlib.CheckedBinaryCompare.zN
open Peanlib.CheckedQuad.Difference in
theorem zAddCF (C:CastCert) (a b:ZNum) : zInt (ZNum.add a b)=zInt a+zInt b := by
 rw [zIntVal a,zIntVal b,← add]
 cases a <;> cases b
 · rfl
 · rename_i a
   change zInt (.pos a)=value (0+pVal a) (0+0)
   rw [zIntVal];change value (pVal a) 0=value (0+pVal a) 0
   rw [Nat.zero_add]
 · rename_i a
   change zInt (.neg a)=value (0+0) (0+pVal a)
   rw [zIntVal];change value 0 (pVal a)=value 0 (0+pVal a)
   rw [Nat.zero_add]
 · rename_i a
   change zInt (.pos a)=value (pVal a+0) (0+0)
   exact zIntVal (.pos a)
 · rename_i a b
   change zInt (.pos (a+b))=value (pVal a+pVal b) 0
   rw [zIntVal];change value (pVal (a+b)) 0=value (pVal a+pVal b) 0
   rw [pAddCF C]
 · rename_i a b
   change zInt (Num.sub' (.pos a) (.pos b))=value (pVal a+0) (0+pVal b)
   rw [zSubVal C.g,Nat.zero_add]
   rfl
 · rename_i a
   change zInt (.neg a)=value (0+0) (pVal a+0)
   exact zIntVal (.neg a)
 · rename_i a b
   change zInt (Num.sub' (.pos b) (.pos a))=value (0+pVal b) (pVal a+0)
   rw [zSubVal C.g,Nat.zero_add]
   rfl
 · rename_i a b
   change zInt (.neg (a+b))=value 0 (pVal a+pVal b)
   rw [zIntVal]
   change value 0 (pVal (a+b))=value 0 (pVal a+pVal b)
   rw [pAddCF C]
open Peanlib.CheckedQuad.Difference in
theorem zMulCF (C:CastCert) (a b:ZNum) : zInt (ZNum.mul a b)=zInt a*zInt b := by
 rw [zIntVal a,zIntVal b,← mul]
 cases a <;> cases b
 · rfl
 · rename_i b
   change value 0 0=value (0*pVal b+0*0) (0*pVal b+0*0)
   repeat first | rw [Nat.zero_mul] | rw [Nat.mul_zero] | rw [Nat.zero_add] | rw [Nat.add_zero] | rw [pMulCF C]
 · rename_i b
   change value 0 0=value (0*0+0*pVal b) (0*0+0*pVal b)
   repeat first | rw [Nat.zero_mul] | rw [Nat.mul_zero] | rw [Nat.zero_add] | rw [Nat.add_zero] | rw [pMulCF C]
 · rfl
 · rename_i a b
   rw [zIntVal]
   change value (pVal (a*b)) 0=value (pVal a*pVal b+0*0) (0*pVal b+pVal a*0)
   repeat first | rw [Nat.zero_mul] | rw [Nat.mul_zero] | rw [Nat.zero_add] | rw [Nat.add_zero] | rw [pMulCF C]
 · rename_i a b
   rw [zIntVal]
   change value 0 (pVal (a*b))=value (pVal a*0+0*pVal b) (0*0+pVal a*pVal b)
   repeat first | rw [Nat.zero_mul] | rw [Nat.mul_zero] | rw [Nat.zero_add] | rw [Nat.add_zero] | rw [pMulCF C]
 · rfl
 · rename_i a b
   rw [zIntVal]
   change value 0 (pVal (a*b))=value (0*pVal b+pVal a*0) (pVal a*pVal b+0*0)
   repeat first | rw [Nat.zero_mul] | rw [Nat.mul_zero] | rw [Nat.zero_add] | rw [Nat.add_zero] | rw [pMulCF C]
 · rename_i a b
   rw [zIntVal]
   change value (pVal (a*b)) 0=value (0*0+pVal a*pVal b) (pVal a*0+0*pVal b)
   repeat first | rw [Nat.zero_mul] | rw [Nat.mul_zero] | rw [Nat.zero_add] | rw [Nat.add_zero] | rw [pMulCF C]
theorem addToZCF (C:CastCert) (a b:Num) : (Num.add a b).toZNum=ZNum.add a.toZNum b.toZNum := by
 apply (zIntInjCF C.g _ _).mp
 rw [zToVal,zAddCF C,zToVal,zToVal,nAddCF C]
 rfl
theorem ofIntSuccCF (C:CastCert) (n:Int) : ofIntClean (n+1)=ZNum.add (ofIntClean n) 1 := by
 apply (zIntInjCF C.g _ _).mp
 rw [ofIntCF C,zAddCF C,ofIntCF C]
 rfl
theorem nDvdCF (C:CastCert) (a b:Num) : nVal a∣nVal b↔numDvd a b := by
 constructor
 · intro ⟨k,h⟩
   exact ⟨ofNatClean k,(nEqNatCF C _ _).mp (h.trans ((congrArg (nVal a*·) (ofNatCF C k).symm).trans (nMulCF C a _).symm))⟩
 · intro ⟨k,h⟩
   exact ⟨nVal k,(congrArg nVal h).trans (nMulCF C a k)⟩
theorem zDvdCF (C:CastCert) (a b:ZNum) : zInt a∣zInt b↔∃ k:ZNum,b=ZNum.mul a k := by
 constructor
 · intro ⟨k,h⟩
   exact ⟨ofIntClean k,(zIntInjCF C.g _ _).mp (h.trans ((congrArg (zInt a*·) (ofIntCF C k).symm).trans (zMulCF C a _).symm))⟩
 · intro ⟨k,h⟩
   exact ⟨zInt k,(congrArg zInt h).trans (zMulCF C a k)⟩
noncomputable abbrev ofZClean := Peanlib.CheckedBinaryDiv.ofZClean
theorem ofZNumCF (C:CastCert) (a:ZNum) : nVal (ofZClean a)=Int.toNat (zInt a) := by
 cases a with
 | zero => rfl
 | pos a => change pVal a=Int.toNat (zInt (.pos a));rw [zPosVal];rfl
 | neg a => change 0=Int.toNat (zInt (.neg a));rw [zNegVal C.g];rfl
theorem ofZNumOptCF (C:CastCert) (a:ZNum) : Option.map nVal (Num.ofZNum' a)=Int.toNat? (zInt a) := by
 cases a with
 | zero => rfl
 | pos a => change some (pVal a)=Int.toNat? (zInt (.pos a));rw [zPosVal];rfl
 | neg a => change none=Int.toNat? (zInt (.neg a));rw [zNegVal C.g];rfl
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let env ← getEnv
 let .ok true := Kernel.isDefEq env {} (mkConst ``Num.ofZNum) (mkConst ``ofZClean) | throwError "raw Num.ofZNum not defeq"
 unless (← collectAxioms ``ofZClean).isEmpty do throwError "clean truncation uses axioms"
def intCastClean : Int→ZNum
 | .ofNat n => (ofNatClean n).toZNum
 | .negSucc n => ZNum.zNeg ((ofNatClean (n+1)).toZNum)
theorem intCastEqCF (C:CastCert) (a:Int) : intCastClean a=ofIntClean a := by
 apply (zIntInjCF C.g _ _).mp
 cases a with
 | ofNat n => rfl
 | negSucc n =>
   change zInt (ZNum.zNeg (ofNatClean (n+1)).toZNum)=zInt (ofNatClean (n+1)).toZNumNeg
   cases ofNatClean (n+1) <;> rfl
theorem castNegCF (C:CastCert) (a:Int) : intCastClean (-a)=ZNum.zNeg (intCastClean a) := by
 rw [intCastEqCF C,intCastEqCF C,ofIntNegCF C]
theorem castToIntCF (C:CastCert) (a:Int) : zInt (intCastClean a)=a := by
 rw [intCastEqCF C,ofIntCF C]
theorem castFromIntCF (C:CastCert) (a:ZNum) : intCastClean (zInt a)=a := by
 rw [intCastEqCF C,ofIntInverseCF C]
end Peanlib.CheckedBinaryCast
#print axioms Peanlib.CheckedBinaryCast.pSuccCF
#print axioms Peanlib.CheckedBinaryCast.pAddCF
#print axioms Peanlib.CheckedBinaryCast.pMulCF
#print axioms Peanlib.CheckedBinaryCast.nEqNatCF
#print axioms Peanlib.CheckedBinaryCast.ofNatClean
