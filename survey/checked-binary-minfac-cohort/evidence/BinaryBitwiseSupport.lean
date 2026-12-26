import BinaryCastArithmeticSupport
namespace Peanlib.CheckedBinaryBits
open Peanlib.BinaryNat Peanlib.CheckedBinaryCompare Peanlib.CheckedBinaryDiv Peanlib.CheckedBinaryGcd Peanlib.CheckedBinaryCast Peanlib.ScopeListSum Peanlib.Compare

theorem divBit (C:CastCert) (a:Nat) (b:Bool) : (Nat.bit b a)/2=a ∧ (Nat.bit b a)%2=(if b then 1 else 0) := by
 cases b with
 | false =>
   have e := (nDivIff _ _ _ _).mp (C.g.sizeDiv a 0 ((nltIff _ _).mpr (by decide : (0:Nat)<2)))
   have h:= (nDivIff _ _ _ _).mpr ⟨Nat.mod_lt (a+a+0) (Nat.succ_pos 1),splitNat (Nat.succ_pos 1) (a+a+0)⟩
   have z:=(nAndIff Iff.rfl Iff.rfl).mp (C.g.bin.unique _ _ _ _ _ _ h ((nDivIff _ _ _ _).mpr e))
   rw [show Nat.bit false a=a+a+0 from C.double a]
   exact z
 | true =>
   have h:= (nDivIff _ _ _ _).mpr ⟨Nat.mod_lt (a+a+1) (Nat.succ_pos 1),splitNat (Nat.succ_pos 1) (a+a+1)⟩
   have z:=(nAndIff Iff.rfl Iff.rfl).mp (C.g.bin.unique _ _ _ _ _ _ h (C.g.sizeDiv a 1 ((nltIff _ _).mpr (by decide : (1:Nat)<2))))
   rw [show Nat.bit true a=a+a+1 from congrArg Nat.succ (C.double a)]
   exact z
theorem pShiftCF (C:CastCert) (n:Nat) (p:PosNum) : pVal (PosNum.shiftl p n)=Nat.shiftLeft (pVal p) n := by
 induction n generalizing p with
 | zero => rfl
 | succ n ih =>
   change pVal (PosNum.shiftl p.bit0 n)=Nat.shiftLeft (2*pVal p) n
   rw [ih]
   exact congrArg (fun a=>Nat.shiftLeft a n) (C.double _).symm
theorem nShiftCF (C:CastCert) (p:Num) (n:Nat) : nVal (Num.shiftl p n)=Nat.shiftLeft (nVal p) n := by
 cases p with
 | zero =>
   induction n with
   | zero => rfl
   | succ n ih => exact ih
 | pos p => exact pShiftCF C n p
theorem shiftLeftNext (C:CastCert) (a n:Nat) : Nat.shiftLeft a n.succ=Nat.shiftLeft a n+Nat.shiftLeft a n := by
 induction n generalizing a with
 | zero => exact C.double a
 | succ n ih => exact ih (2*a)
theorem pShiftNextCF (C:CastCert) (p:PosNum) (n:Nat) : PosNum.shiftl p n.succ=PosNum.bit0 (PosNum.shiftl p n) := by
 apply (pEqNatCF C _ _).mp
 rw [pShiftCF C]
 change Nat.shiftLeft (pVal p) n.succ=pVal (PosNum.shiftl p n)+pVal (PosNum.shiftl p n)
 rw [pShiftCF C,shiftLeftNext C]
theorem shiftRightStep (a n:Nat) : Nat.shiftRight (a/2) n=Nat.shiftRight a n.succ := by
 induction n with
 | zero => rfl
 | succ n ih => exact congrArg (·/2) ih
theorem zeroShiftRight (C:CastCert) (n:Nat) : Nat.shiftRight 0 n=0 := by
 induction n with
 | zero => rfl
 | succ n ih => exact (congrArg (·/2) ih).trans (divBit C 0 false).1
theorem pShiftrCF (C:CastCert) (n:Nat) (p:PosNum) : nVal (PosNum.shiftr p n)=Nat.shiftRight (pVal p) n := by
 induction n generalizing p with
 | zero => cases p <;> rfl
 | succ n ih =>
   cases p with
   | one =>
     change 0=Nat.shiftRight 1 n.succ
     rw [← shiftRightStep]
     change 0=Nat.shiftRight 0 n
     exact (zeroShiftRight C n).symm
   | bit0 p =>
     change nVal (PosNum.shiftr p n)=Nat.shiftRight (pVal p+pVal p) n.succ
     rw [ih,← shiftRightStep]
     have e:= (divBit C (pVal p) false).1
     change (2*pVal p)/2=pVal p at e
     rw [C.double _] at e
     rw [e]
   | bit1 p =>
     change nVal (PosNum.shiftr p n)=Nat.shiftRight (pVal p+pVal p+1) n.succ
     rw [ih,← shiftRightStep]
     have e:= (divBit C (pVal p) true).1
     change (2*pVal p+1)/2=pVal p at e
     rw [C.double _] at e
     rw [e]
theorem nShiftrCF (C:CastCert) (p:Num) (n:Nat) : nVal (Num.shiftr p n)=Nat.shiftRight (nVal p) n := by
 cases p with
 | zero => exact (zeroShiftRight C n).symm
 | pos p => exact pShiftrCF C n p

def cleanTest (a i:Nat) := cleanLand 1 (Nat.shiftRight a i) != 0
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let env ← getEnv
 let .ok true := Kernel.isDefEq env {} (mkConst ``Nat.testBit) (mkConst ``cleanTest) | throwError "testBit not definitionally clean"
 unless (← collectAxioms ``cleanTest).isEmpty do throwError "clean testBit leaks axioms"
theorem pTestCF (C:CastCert) (p:PosNum) (n:Nat) : PosNum.testBit p n=cleanTest (pVal p) n := by
 induction n generalizing p with
 | zero =>
   cases p with
   | one => rfl
   | bit0 a =>
     change false=(cleanLand 1 (pVal a+pVal a) != 0)
     rw [lowBit]
     have e:=(divBit C (pVal a) false).2
     change (2*pVal a)%2=0 at e
     rw [C.double _] at e
     rw [e];rfl
   | bit1 a =>
     change true=(cleanLand 1 (pVal a+pVal a+1) != 0)
     rw [lowBit]
     have e:=(divBit C (pVal a) true).2
     change (2*pVal a+1)%2=1 at e
     rw [C.double _] at e
     rw [e];rfl
 | succ n ih =>
   cases p with
   | one =>
     change false=(cleanLand 1 (Nat.shiftRight 1 n.succ) != 0)
     rw [← shiftRightStep]
     change false=(cleanLand 1 (Nat.shiftRight 0 n) != 0)
     rw [zeroShiftRight C]
     rfl
   | bit0 a =>
     change PosNum.testBit a n=(cleanLand 1 (Nat.shiftRight (pVal a+pVal a) n.succ) != 0)
     rw [← shiftRightStep]
     have e:=(divBit C (pVal a) false).1
     change (2*pVal a)/2=pVal a at e
     rw [C.double _] at e
     rw [e];exact ih a
   | bit1 a =>
     change PosNum.testBit a n=(cleanLand 1 (Nat.shiftRight (pVal a+pVal a+1) n.succ) != 0)
     rw [← shiftRightStep]
     have e:=(divBit C (pVal a) true).1
     change (2*pVal a+1)/2=pVal a at e
     rw [C.double _] at e
     rw [e];exact ih a
theorem nTestCF (C:CastCert) (p:Num) (n:Nat) : Num.testBit p n=cleanTest (nVal p) n := by
 cases p with
 | zero => change false=(cleanLand 1 (Nat.shiftRight 0 n) != 0);rw [zeroShiftRight C];rfl
 | pos p => exact pTestCF C p n
abbrev BGo (g:Bool→Bool→Bool) (f a b:Nat) (h:a<f) := WellFounded.Nat.fix.go bitPairMeasure (cleanBitwiseStep g) f ⟨a,b⟩ h

theorem goZeroL (g:Bool→Bool→Bool) (f b:Nat) (h:0<f) : BGo g f 0 b h=if g false true=true then b else 0 := by
 cases f with
 | zero => exact False.elim (Nat.not_lt_zero _ h)
 | succ f => rfl
theorem goZeroR (g:Bool→Bool→Bool) (f a:Nat) (h:a<f) : BGo g f a 0 h=if g true false=true then a else 0 := by
 cases f with
 | zero => exact False.elim (Nat.not_lt_zero _ h)
 | succ f =>
   cases a with
   | zero => rw [goZeroL];cases g false true <;> cases g true false <;> rfl
   | succ a => rfl
theorem goPos (g:Bool→Bool→Bool) (f a b:Nat) (h:a<f+1) (ha:a≠0) (hb:b≠0) :
 BGo g (f+1) a b h = if g (decide (a%2=1)) (decide (b%2=1))=true then
   (BGo g f (a/2) (b/2) (Nat.lt_of_lt_of_le (digitDecrease (Nat.le_refl 2) (Nat.pos_of_ne_zero ha)) (Nat.le_of_lt_succ h))) * 2 + 1 else
   (BGo g f (a/2) (b/2) (Nat.lt_of_lt_of_le (digitDecrease (Nat.le_refl 2) (Nat.pos_of_ne_zero ha)) (Nat.le_of_lt_succ h))) * 2 := by
 let v:=BGo g f (a/2) (b/2) (Nat.lt_of_lt_of_le (digitDecrease (Nat.le_refl 2) (Nat.pos_of_ne_zero ha)) (Nat.le_of_lt_succ h))
 change (if ha':a=0 then if g false true=true then b else 0 else if b=0 then if g true false=true then a else 0 else if g (decide (a%2=1)) (decide (b%2=1))=true then _ else _) = _
 rw [dif_neg ha,if_neg hb]
 change (if g (decide (a%2=1)) (decide (b%2=1))=true then v+v+1 else v+v) = if g (decide (a%2=1)) (decide (b%2=1))=true then v*2+1 else v*2
 cases g (decide (a%2=1)) (decide (b%2=1)) <;> rw [show v*2=v+v from (Nat.mul_succ v 1).trans (congrArg (·+v) (Nat.mul_one v))]
theorem goCongr (g:Bool→Bool→Bool) : ∀ f k a b (hf:a<f) (hk:a<k), BGo g f a b hf=BGo g k a b hk := by
 intro f
 induction f with
 | zero => intro k a b hf hk;exact False.elim (Nat.not_lt_zero _ hf)
 | succ f ih =>
   intro k a b hf hk
   cases k with
   | zero => exact False.elim (Nat.not_lt_zero _ hk)
   | succ k =>
     by_cases ha:a=0
     · subst a;rw [goZeroL,goZeroL]
     · by_cases hb:b=0
       · subst b;rw [goZeroR,goZeroR]
       · rw [goPos g f a b hf ha hb,goPos g k a b hk ha hb]
         rw [ih k (a/2) (b/2)]
theorem cleanAsGo (g:Bool→Bool→Bool) (a b:Nat) : cleanNatBitwise g a b=BGo g (a+1) a b (Nat.lt_succ_self _) := by
 unfold cleanNatBitwise WellFounded.Nat.fix
 apply goCongr
theorem cleanZeroL (g:Bool→Bool→Bool) (b:Nat) : cleanNatBitwise g 0 b=if g false true=true then b else 0 := (cleanAsGo g 0 b).trans (goZeroL g 1 b (Nat.zero_lt_one))
theorem cleanZeroR (g:Bool→Bool→Bool) (a:Nat) : cleanNatBitwise g a 0=if g true false=true then a else 0 := (cleanAsGo g a 0).trans (goZeroR g a.succ a (Nat.lt_succ_self _))
theorem cleanStep (g:Bool→Bool→Bool) (a b:Nat) (ha:a≠0) (hb:b≠0) : cleanNatBitwise g a b = Nat.bit (g (decide (a%2=1)) (decide (b%2=1))) (cleanNatBitwise g (a/2) (b/2)) := by
 rw [cleanAsGo g a b,goPos g a a b _ ha hb]
 rw [goCongr g a ((a/2)+1) (a/2) (b/2),← cleanAsGo]
 unfold Nat.bit
 cases g (decide (a%2=1)) (decide (b%2=1)) <;> rw [Nat.mul_comm] <;> rfl
 exact Nat.lt_succ_self _
theorem cleanPositiveBits (C:CastCert) (g:Bool→Bool→Bool) (a b:Nat) (e f:Bool) (ha:Nat.bit e a≠0) (hb:Nat.bit f b≠0) :
 cleanNatBitwise g (Nat.bit e a) (Nat.bit f b)=Nat.bit (g e f) (cleanNatBitwise g a b) := by
 rw [cleanStep g _ _ ha hb,(divBit C a e).1,(divBit C b f).1,(divBit C a e).2,(divBit C b f).2]
 cases e <;> cases f <;> rfl

theorem sparse5One : Peanlib.CheckedBinaryCompare.cleanHasNotBit 5 1 := by intro h;change 0=1 at h;exact Nat.noConfusion h
noncomputable def pSparse5 {motive:PosNum→Sort u} (x:PosNum) (one:motive .one) (bit0:∀ a,motive (.bit0 a)) : ((h:Peanlib.CheckedBinaryCompare.cleanHasNotBit 5 (PosNum.ctorIdx x))→motive x)→motive x :=
 PosNum.rec (motive:=fun t=>((h:Peanlib.CheckedBinaryCompare.cleanHasNotBit 5 (PosNum.ctorIdx t))→motive t)→motive t)
   (fun _=>one) (fun a _ e=>e sparse5One) (fun a _ _=>bit0 a) x
theorem sparse4Zero : Peanlib.CheckedBinaryCompare.cleanHasNotBit 4 0 := by intro h;change 0=1 at h;exact Nat.noConfusion h
theorem sparse4One : Peanlib.CheckedBinaryCompare.cleanHasNotBit 4 1 := by intro h;change 0=1 at h;exact Nat.noConfusion h
noncomputable def pSparse4 {motive:PosNum→Sort u} (x:PosNum) (bit0:∀ a,motive (.bit0 a)) : ((h:Peanlib.CheckedBinaryCompare.cleanHasNotBit 4 (PosNum.ctorIdx x))→motive x)→motive x :=
 PosNum.rec (motive:=fun t=>((h:Peanlib.CheckedBinaryCompare.cleanHasNotBit 4 (PosNum.ctorIdx t))→motive t)→motive t)
   (fun e=>e sparse4Zero) (fun a _ e=>e sparse4One) (fun a _ _=>bit0 a) x
abbrev BP (x:PosNum) := @PosNum.below.{1} (fun _=>PosNum→PosNum) x
abbrev BN (x:PosNum) := @PosNum.below.{1} (fun _=>PosNum→Num) x
noncomputable def pLorStep (x:PosNum) (f:BP x) (y:PosNum) : PosNum :=
 (PosNum.casesOn (motive:=fun x=>BP x→PosNum) x
  (pSparse5 (motive:=fun _=>BP .one→PosNum) y (fun _=>.one) (fun a _=>.bit1 a) (fun _ _=>y))
  (fun a=>PosNum.casesOn (motive:=fun _=>BP (.bit1 a)→PosNum) y (fun _=>.bit1 a) (fun b h=>.bit1 (h.1 b)) (fun b h=>.bit1 (h.1 b)))
  (fun a=>PosNum.casesOn (motive:=fun _=>BP (.bit0 a)→PosNum) y (fun _=>.bit1 a) (fun b h=>.bit1 (h.1 b)) (fun b h=>.bit0 (h.1 b)))) f
noncomputable def pLandStep (x:PosNum) (f:BN x) (y:PosNum) : Num :=
 (PosNum.casesOn (motive:=fun x=>BN x→Num) x
  (pSparse5 (motive:=fun _=>BN .one→Num) y (fun _=>1) (fun _ _=>0) (fun _ _=>1))
  (fun a=>PosNum.casesOn (motive:=fun _=>BN (.bit1 a)→Num) y (fun _=>1) (fun b h=>Num.bit1 (h.1 b)) (fun b h=>Num.bit0 (h.1 b)))
  (fun a=>PosNum.casesOn (motive:=fun _=>BN (.bit0 a)→Num) y (fun _=>0) (fun b h=>Num.bit0 (h.1 b)) (fun b h=>Num.bit0 (h.1 b)))) f
noncomputable def pLdiffStep (x:PosNum) (f:BN x) (y:PosNum) : Num :=
 (PosNum.casesOn (motive:=fun x=>BN x→Num) x
  (pSparse4 (motive:=fun _=>BN .one→Num) y (fun _ _=>1) (fun _ _=>0))
  (fun a=>PosNum.casesOn (motive:=fun _=>BN (.bit1 a)→Num) y (fun _=>.pos (.bit0 a)) (fun b h=>Num.bit0 (h.1 b)) (fun b h=>Num.bit1 (h.1 b)))
  (fun a=>PosNum.casesOn (motive:=fun _=>BN (.bit0 a)→Num) y (fun _=>.pos (.bit0 a)) (fun b h=>Num.bit0 (h.1 b)) (fun b h=>Num.bit0 (h.1 b)))) f
noncomputable def pLorClean (a b:PosNum) : PosNum := @PosNum.brecOn.{1} (fun _=>PosNum→PosNum) a pLorStep b
noncomputable def pLandClean (a b:PosNum) : Num := @PosNum.brecOn.{1} (fun _=>PosNum→Num) a pLandStep b
noncomputable def pLdiffClean (a b:PosNum) : Num := @PosNum.brecOn.{1} (fun _=>PosNum→Num) a pLdiffStep b
noncomputable def nLorClean (a b:Num) : Num := Num.casesOn (motive:=fun _=>Num) a b (fun a=>Num.casesOn (motive:=fun _=>Num) b (.pos a) (fun b=>.pos (pLorClean a b)))
noncomputable def nLandClean (a b:Num) : Num := Num.casesOn (motive:=fun _=>Num) a .zero (fun a=>Num.casesOn (motive:=fun _=>Num) b .zero (fun b=>pLandClean a b))
noncomputable def nLdiffClean (a b:Num) : Num := Num.casesOn (motive:=fun _=>Num) a .zero (fun a=>Num.casesOn (motive:=fun _=>Num) b (.pos a) (fun b=>pLdiffClean a b))
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let env ← getEnv
 for (raw,saved) in [(``PosNum.lor,``pLorClean),(``PosNum.land,``pLandClean),(``PosNum.ldiff,``pLdiffClean),(``Num.lor,``nLorClean),(``Num.land,``nLandClean),(``Num.ldiff,``nLdiffClean)] do
   let .ok true := Kernel.isDefEq env {} (mkConst raw) (mkConst saved) | throwError "raw bitwise operation not definitionally clean: {raw}"
   unless (← collectAxioms saved).isEmpty do throwError "bitwise operation leaks axioms: {saved}"
   logInfo m!"exact clean bitwise: {raw}"
theorem condVal (b:Bool) (n:Num) : nVal (cond b n 0)=if b=true then nVal n else 0 := by cases b <;> rfl
theorem bitNonzero (C:CastCert) (b:Bool) (p:PosNum) : Nat.bit b (pVal p)≠0 := by
 rw [← pBitCF C b p]
 exact Nat.ne_of_gt (pPosCF C (PosNum.bit b p))
theorem pBitwiseCF (C:CastCert) (g:Bool→Bool→Bool) (p:PosNum→PosNum→Num)
 (p11:p .one .one=cond (g true true) 1 0)
 (p1b:∀ b n,p .one (PosNum.bit b n)=Num.bit (g true b) (cond (g false true) (.pos n) 0))
 (pb1:∀ a m,p (PosNum.bit a m) .one=Num.bit (g a true) (cond (g true false) (.pos m) 0))
 (pbb:∀ a b m n,p (PosNum.bit a m) (PosNum.bit b n)=Num.bit (g a b) (p m n)) :
 ∀ a b:PosNum, nVal (p a b)=cleanNatBitwise g (pVal a) (pVal b) := by
 intro a
 induction a with
 | one =>
   intro b
   cases b with
   | one =>
     change nVal (p .one .one)=cleanNatBitwise g (Nat.bit true 0) (Nat.bit true 0)
     rw [cleanPositiveBits C g 0 0 true true (by decide) (by decide),cleanZeroL,p11]
     cases g false true <;> cases g true true <;> rfl
   | bit0 b =>
     change nVal (p .one (PosNum.bit false b))=cleanNatBitwise g (Nat.bit true 0) (pVal (PosNum.bit false b))
     rw [p1b,nBitCF C,pBitCF C]
     rw [cleanPositiveBits C g 0 _ true false (by decide) (bitNonzero C false b),cleanZeroL,condVal]
     cases g false true <;> rfl
   | bit1 b =>
     change nVal (p .one (PosNum.bit true b))=cleanNatBitwise g (Nat.bit true 0) (pVal (PosNum.bit true b))
     rw [p1b,nBitCF C,pBitCF C]
     rw [cleanPositiveBits C g 0 _ true true (by decide) (bitNonzero C true b),cleanZeroL,condVal]
     cases g false true <;> rfl
 | bit0 a ih =>
   intro b
   cases b with
   | one =>
     change nVal (p (PosNum.bit false a) .one)=cleanNatBitwise g (pVal (PosNum.bit false a)) (Nat.bit true 0)
     rw [pb1,nBitCF C,pBitCF C]
     rw [cleanPositiveBits C g _ 0 false true (bitNonzero C false a) (by decide),cleanZeroR,condVal]
     cases g true false <;> rfl
   | bit0 b =>
     change nVal (p (PosNum.bit false a) (PosNum.bit false b))=cleanNatBitwise g (pVal (PosNum.bit false a)) (pVal (PosNum.bit false b))
     rw [pbb,nBitCF C,pBitCF C,pBitCF C,cleanPositiveBits C g _ _ false false (bitNonzero C false a) (bitNonzero C false b),ih]
   | bit1 b =>
     change nVal (p (PosNum.bit false a) (PosNum.bit true b))=cleanNatBitwise g (pVal (PosNum.bit false a)) (pVal (PosNum.bit true b))
     rw [pbb,nBitCF C,pBitCF C,pBitCF C,cleanPositiveBits C g _ _ false true (bitNonzero C false a) (bitNonzero C true b),ih]
 | bit1 a ih =>
   intro b
   cases b with
   | one =>
     change nVal (p (PosNum.bit true a) .one)=cleanNatBitwise g (pVal (PosNum.bit true a)) (Nat.bit true 0)
     rw [pb1,nBitCF C,pBitCF C]
     rw [cleanPositiveBits C g _ 0 true true (bitNonzero C true a) (by decide),cleanZeroR,condVal]
     cases g true false <;> rfl
   | bit0 b =>
     change nVal (p (PosNum.bit true a) (PosNum.bit false b))=cleanNatBitwise g (pVal (PosNum.bit true a)) (pVal (PosNum.bit false b))
     rw [pbb,nBitCF C,pBitCF C,pBitCF C,cleanPositiveBits C g _ _ true false (bitNonzero C true a) (bitNonzero C false b),ih]
   | bit1 b =>
     change nVal (p (PosNum.bit true a) (PosNum.bit true b))=cleanNatBitwise g (pVal (PosNum.bit true a)) (pVal (PosNum.bit true b))
     rw [pbb,nBitCF C,pBitCF C,pBitCF C,cleanPositiveBits C g _ _ true true (bitNonzero C true a) (bitNonzero C true b),ih]

theorem lorCF (C:CastCert) (a b:Num) : nVal (nLorClean a b)=cleanNatBitwise or (nVal a) (nVal b) := by
 cases a with
 | zero => exact (cleanZeroL or (nVal b)).symm
 | pos a => cases b with
   | zero => exact (cleanZeroR or (pVal a)).symm
   | pos b =>
     exact pBitwiseCF C or (fun a b=>Num.pos (pLorClean a b)) rfl
       (fun d n=>by cases d <;> rfl) (fun d n=>by cases d <;> rfl) (fun d e m n=>by cases d <;> cases e <;> rfl) a b
theorem landCF (C:CastCert) (a b:Num) : nVal (nLandClean a b)=cleanNatBitwise and (nVal a) (nVal b) := by
 cases a with
 | zero => exact (cleanZeroL and (nVal b)).symm
 | pos a => cases b with
   | zero => exact (cleanZeroR and (pVal a)).symm
   | pos b =>
     exact pBitwiseCF C and pLandClean rfl
       (fun d n=>by cases d <;> rfl) (fun d n=>by cases d <;> rfl) (fun d e m n=>by cases d <;> cases e <;> rfl) a b
def diffBool (a b:Bool) := a && !b
theorem ldiffCF (C:CastCert) (a b:Num) : nVal (nLdiffClean a b)=cleanNatBitwise diffBool (nVal a) (nVal b) := by
 cases a with
 | zero => exact (cleanZeroL diffBool (nVal b)).symm
 | pos a => cases b with
   | zero => exact (cleanZeroR diffBool (pVal a)).symm
   | pos b =>
     exact pBitwiseCF C diffBool pLdiffClean rfl
       (fun d n=>by cases d <;> rfl) (fun d n=>by cases d <;> rfl) (fun d e m n=>by cases d <;> cases e <;> rfl) a b
theorem xorCF (C:CastCert) (a b:Num) : nVal (Num.lxor a b)=cleanNatBitwise xor (nVal a) (nVal b) := by
 cases a with
 | zero => exact (cleanZeroL xor (nVal b)).symm
 | pos a => cases b with
   | zero => exact (cleanZeroR xor (pVal a)).symm
   | pos b =>
     exact pBitwiseCF C xor PosNum.lxor rfl
       (fun d n=>by cases d <;> rfl) (fun d n=>by cases d <;> rfl) (fun d e m n=>by cases d <;> cases e <;> rfl) a b
end Peanlib.CheckedBinaryBits
#print axioms Peanlib.CheckedBinaryBits.divBit
#print axioms Peanlib.CheckedBinaryBits.nShiftCF
#print axioms Peanlib.CheckedBinaryBits.nShiftrCF
#print axioms Peanlib.CheckedBinaryBits.nTestCF
#print axioms Peanlib.CheckedBinaryBits.pShiftNextCF
