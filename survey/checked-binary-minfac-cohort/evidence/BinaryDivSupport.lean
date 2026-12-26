import BinaryNat
import BinaryGraphHost
import BinaryCleanLand
import Mathlib.Data.Num.ZNum
namespace Peanlib.CheckedBinaryDiv
open Peanlib.BinaryNat Peanlib.Compare
abbrev nSub (a b c:Nat) := nPair (nle b a→b+c=a) (nle a b→c=0)
abbrev nDiv (a d q r:Nat) := nPair (nle r.succ d) (d*q+r=a)
abbrev nEx (P:Nat→Prop) := (∀ x,P x→False)→False
abbrev nMod (m a b:Nat) := nEx fun u=>nEx fun v=>a+m*u=b+m*v
structure BinaryCert : Prop where
 shift : ∀ (a b p n e f P N:Nat),a+n=b+p→(p+p+e)+N=(n+n+f)+P→(a+a+e)+N=(b+b+f)+P
 subPositive : ∀ (a b p:Nat),b+p=a→nSub a b p
 subNegative : ∀ (a b n:Nat),a+n=b→nSub a b 0
 auxSmall : ∀ (a d q r:Nat),r+d*(q+q)=a→nle r.succ d→nDiv a d (q+q) r
 auxLarge : ∀ (a d q r t:Nat),r+d*(q+q)=a→nle r.succ (2*d)→d+t=r→nDiv a d (q+q).succ t
 append : ∀ (a d q r e:Nat),nle r.succ d→d*q+r=a→nle e 1→nPair (a+a+e=(r+r+e)+d*(q+q)) (nle (r+r+e).succ (2*d))
 total : ∀ (a d:Nat),nle 1 d→nEx fun q=>nEx fun r=>nDiv a d q r
 unique : ∀ (a d q r p z:Nat),nDiv a d q r→nDiv a d p z→nPair (q=p) (r=z)
 predCancel : ∀ (a b:Nat),a+1=b+1→a=b
 dvdMod : ∀ (d a:Nat),nPair (nMod d a 0→nDvd d a) (nDvd d a→nMod d a 0)
 quotZero : ∀ a:Nat,nQuot a 0 0
 remZero : ∀ a:Nat,nRem a 0 a
 predInverse : ∀ a p:Nat,nSub a 1 p→nle 1 a→p+1=a
def zP : ZNum→Nat
 | .zero => 0
 | .pos p => pVal p
 | .neg _ => 0
def zN : ZNum→Nat
 | .zero => 0
 | .pos _ => 0
 | .neg p => pVal p
theorem pPred : ∀ a : PosNum, nVal (PosNum.pred' a)+1=pVal a
  | .one => rfl
  | .bit0 a => by
    have h := pPred a
    unfold PosNum.pred'
    cases he : PosNum.pred' a with
    | zero =>
      rw [he] at h
      change 1=pVal a at h
      change pVal PosNum.one+1=pVal a+pVal a
      rw [←h]
      rfl
    | pos b =>
      rw [he] at h
      change pVal b+1=pVal a at h
      change (pVal b+pVal b+1)+1=pVal a+pVal a
      rw [←h]
      exact Nat.add_add_add_comm (pVal b) (pVal b) 1 1
  | .bit1 a => rfl
theorem toZP (a:Num) : zP a.toZNum=nVal a := by cases a <;> rfl
theorem toZN (a:Num) : zN a.toZNum=0 := by cases a <;> rfl
theorem toZNegP (a:Num) : zP a.toZNumNeg=0 := by cases a <;> rfl
theorem toZNegN (a:Num) : zN a.toZNumNeg=nVal a := by cases a <;> rfl
theorem shift0 (z:ZNum) : (zP z+zP z+0)+zN z.bit0=(zN z+zN z+0)+zP z.bit0 := by
 cases z with
 | zero => rfl
 | pos p =>
   change pVal p+pVal p=0+(pVal p+pVal p)
   exact (Nat.zero_add _).symm
 | neg p =>
   change 0+(pVal p+pVal p)=pVal p+pVal p
   exact Nat.zero_add _
theorem shift1 (z:ZNum) : (zP z+zP z+1)+zN z.bit1=(zN z+zN z+0)+zP z.bit1 := by
 cases z with
 | zero => rfl
 | pos p =>
   change pVal p+pVal p+1=0+(pVal p+pVal p+1)
   exact (Nat.zero_add _).symm
 | neg p =>
   have h:=pPred p
   change 1+pVal (Num.casesOn (PosNum.pred' p) 1 PosNum.bit1)=pVal p+pVal p
   cases e:PosNum.pred' p with
   | zero =>
     rw [e] at h
     change 1=pVal p at h
     change 1+1=pVal p+pVal p
     rw [←h]
   | pos q =>
     rw [e] at h
     change pVal q+1=pVal p at h
     change 1+(pVal q+pVal q+1)=pVal p+pVal p
     rw [←h]
     calc
      1+(pVal q+pVal q+1) = (pVal q+pVal q+1)+1 := Nat.add_comm _ _
      _ = (pVal q+pVal q)+(1+1) := Nat.add_assoc _ _ _
      _ = (pVal q+1)+(pVal q+1) := Nat.add_add_add_comm _ _ _ _
theorem shiftM1 (z:ZNum) : (zP z+zP z+0)+zN z.bitm1=(zN z+zN z+1)+zP z.bitm1 := by
 cases z with
 | zero => rfl
 | neg p =>
   change 0+(pVal p+pVal p+1)=pVal p+pVal p+1
   exact Nat.zero_add _
 | pos p =>
   have h:=pPred p
   change pVal p+pVal p=1+pVal (Num.casesOn (PosNum.pred' p) 1 PosNum.bit1)
   cases e:PosNum.pred' p with
   | zero =>
     rw [e] at h
     change 1=pVal p at h
     change pVal p+pVal p=1+1
     rw [←h]
   | pos q =>
     rw [e] at h
     change pVal q+1=pVal p at h
     change pVal p+pVal p=1+(pVal q+pVal q+1)
     rw [←h]
     calc
      (pVal q+1)+(pVal q+1)=(pVal q+pVal q)+(1+1) := Nat.add_add_add_comm _ _ _ _
      _ = (pVal q+pVal q+1)+1 := (Nat.add_assoc _ _ _).symm
      _ = 1+(pVal q+pVal q+1) := Nat.add_comm _ _
theorem subOne (a:PosNum) : a.sub' .one=(PosNum.pred' a).toZNum := by cases a <;> rfl
theorem pSubBal (C:BinaryCert) : ∀ a b:PosNum,pVal a+zN (a.sub' b)=pVal b+zP (a.sub' b)
 | a,.one => by
   rw [subOne]
   change pVal a+zN (PosNum.pred' a).toZNum=1+zP (PosNum.pred' a).toZNum
   rw [toZN,toZP,Nat.add_zero,Nat.add_comm 1]
   exact (pPred a).symm
 | .one,.bit0 b => by
   change 1+zN (PosNum.pred' (.bit0 b)).toZNumNeg=pVal (.bit0 b)+zP (PosNum.pred' (.bit0 b)).toZNumNeg
   rw [toZNegN,toZNegP,Nat.add_zero,Nat.add_comm 1]
   exact pPred (.bit0 b)
 | .one,.bit1 b => by
   change 1+zN (PosNum.pred' (.bit1 b)).toZNumNeg=pVal (.bit1 b)+zP (PosNum.pred' (.bit1 b)).toZNumNeg
   rw [toZNegN,toZNegP,Nat.add_zero,Nat.add_comm 1]
   exact pPred (.bit1 b)
 | .bit0 a,.bit0 b => C.shift (pVal a) (pVal b) (zP (a.sub' b)) (zN (a.sub' b)) 0 0 _ _ (pSubBal C a b) (shift0 _)
 | .bit0 a,.bit1 b => C.shift (pVal a) (pVal b) (zP (a.sub' b)) (zN (a.sub' b)) 0 1 _ _ (pSubBal C a b) (shiftM1 _)
 | .bit1 a,.bit0 b => C.shift (pVal a) (pVal b) (zP (a.sub' b)) (zN (a.sub' b)) 1 0 _ _ (pSubBal C a b) (shift1 _)
 | .bit1 a,.bit1 b => by
   have h:=C.shift (pVal a) (pVal b) (zP (a.sub' b)) (zN (a.sub' b)) 0 0 _ _ (pSubBal C a b) (shift0 _)
   change (pVal a+pVal a+1)+zN (a.sub' b).bit0=(pVal b+pVal b+1)+zP (a.sub' b).bit0
   rw [Nat.add_right_comm (pVal a+pVal a) 1,Nat.add_right_comm (pVal b+pVal b) 1]
   exact congrArg (·+1) h
theorem nSubBal (C:BinaryCert) (a b:Num) : nVal a+zN (a.sub' b)=nVal b+zP (a.sub' b) := by
 cases a with
 | zero =>
   cases b with
   | zero => rfl
   | pos b => exact (Nat.zero_add _).trans (Nat.add_zero _).symm
 | pos a =>
   cases b with
   | zero => exact (Nat.add_zero _).trans (Nat.zero_add _).symm
   | pos b => exact pSubBal C a b
def cleanHasNotBit (m n:Nat) : Prop := Peanlib.ScopeListSum.cleanLand 1 (Nat.shiftRight m n) ≠ 1
theorem zeroNotBit : cleanHasNotBit 2 0 := by
 intro h; change 0=1 at h; exact Nat.noConfusion h
theorem negNotBit (p:PosNum) : cleanHasNotBit 2 (ZNum.ctorIdx (.neg p)) := by
 intro h; change 0=1 at h; exact Nat.noConfusion h
noncomputable def ofZClean (z:ZNum) : Num :=
 (ZNum.rec (motive := fun t => (cleanHasNotBit 2 (ZNum.ctorIdx t) → Num) → Num)
    (fun e => e zeroNotBit)
    (fun p _=>.pos p)
    (fun p e=>e (negNotBit p))
    z) (fun _=>.zero)
noncomputable def subClean (a b:Num) : Num := ofZClean (a.sub' b)
theorem subCF (C:BinaryCert) (a b:Num) : nVal (subClean a b)=nVal a-nVal b := by
 have h:=nSubBal C a b
 unfold subClean
 cases e:a.sub' b with
 | zero =>
   rw [e] at h
   have h' : nVal a=nVal b := h
   exact (nsubIff _ _ _).mp (C.subPositive _ _ 0 h'.symm)
 | pos p =>
   rw [e] at h
   exact (nsubIff _ _ _).mp (C.subPositive _ _ (pVal p) h.symm)
 | neg p =>
   rw [e] at h
   exact (nsubIff _ _ _).mp (C.subNegative _ _ (pVal p) h)
theorem nDivIff (a d q r:Nat) : nDiv a d q r ↔ r<d ∧ d*q+r=a :=
  nAndIff (nltIff _ _) Iff.rfl
theorem auxCF (C:BinaryCert) (n d:PosNum) (q r:Num) (h:nVal r+pVal d*(nVal q+nVal q)=pVal n) (hr:nVal r<2*pVal d) :
    nVal (PosNum.divModAux d q r).2+pVal d*nVal (PosNum.divModAux d q r).1=pVal n ∧ nVal (PosNum.divModAux d q r).2<pVal d := by
 have sb:=nSubBal C r (.pos d)
 unfold PosNum.divModAux
 cases e:r.sub' (.pos d) with
 | zero =>
   rw [e] at sb
   have h':pVal d+0=nVal r := sb.symm
   have div: nDiv (pVal n) (pVal d) (nVal q+nVal q).succ 0 := C.auxLarge _ _ _ _ 0 h ((nltIff _ _).mpr hr) h'
   have di:0<pVal d ∧ pVal d*(nVal q+nVal q).succ+0=pVal n := (nDivIff _ _ _ _).mp div
   change nVal Num.zero+pVal d*nVal (Num.bit1 q)=pVal n ∧ nVal Num.zero<pVal d
   rw [nBit1]
   exact ⟨(Nat.add_comm _ _).trans di.2,di.1⟩
 | pos p =>
   rw [e] at sb
   have h':pVal d+pVal p=nVal r := sb.symm
   have div:=C.auxLarge (pVal n) (pVal d) (nVal q) (nVal r) (pVal p) h ((nltIff _ _).mpr hr) h'
   have di: pVal p<pVal d ∧ pVal d*(nVal q+nVal q).succ+pVal p=pVal n := (nDivIff _ _ _ _).mp div
   change pVal p+pVal d*nVal (Num.bit1 q)=pVal n ∧ pVal p<pVal d
   rw [nBit1]
   exact ⟨(Nat.add_comm _ _).trans di.2,di.1⟩
 | neg p =>
   rw [e] at sb
   have he:nVal r+pVal p=pVal d := sb
   have rlt:nVal r<pVal d := by rw [←he]; exact Nat.add_le_add_left (pPositive p) _
   have div:=C.auxSmall (pVal n) (pVal d) (nVal q) (nVal r) h ((nltIff _ _).mpr rlt)
   have di:nVal r<pVal d ∧ pVal d*(nVal q+nVal q)+nVal r=pVal n := (nDivIff _ _ _ _).mp div
   change nVal r+pVal d*nVal (Num.bit0 q)=pVal n ∧ nVal r<pVal d
   rw [nBit0]
   exact ⟨(Nat.add_comm _ _).trans di.2,di.1⟩
theorem divRec (C:BinaryCert) (d:PosNum) : ∀ n:PosNum,nDiv (pVal n) (pVal d) (nVal (PosNum.divMod d n).1) (nVal (PosNum.divMod d n).2)
 | .one => by
   have hr:1<2*pVal d := by
     have h:=Nat.mul_le_mul_left 2 (pPositive d)
     rw [Nat.mul_one] at h
     exact h
   have h0 : nVal (Num.pos PosNum.one)+pVal d*(nVal Num.zero+nVal Num.zero)=pVal PosNum.one := by
     change 1+pVal d*0=1
     rw [Nat.mul_zero]
   have a:=auxCF C .one d .zero (.pos .one) h0 hr
   change nDiv _ _ (nVal (PosNum.divModAux d .zero (.pos .one)).1) (nVal (PosNum.divModAux d .zero (.pos .one)).2)
   exact (nDivIff _ _ _ _).mpr ⟨a.2,(Nat.add_comm _ _).trans a.1⟩
 | .bit0 n => by
   have ih:=divRec C d n
   unfold PosNum.divMod
   cases e:PosNum.divMod d n with
   | mk q r =>
     rw [e] at ih
     have h: nVal r<pVal d ∧ pVal d*nVal q+nVal r=pVal n := (nDivIff _ _ _ _).mp ih
     have a:=C.append (pVal n) (pVal d) (nVal q) (nVal r) 0 ((nltIff _ _).mpr h.1) h.2 ((nleIff _ _).mpr (Nat.zero_le 1))
     have aa : pVal n+pVal n+0=nVal r+nVal r+0+pVal d*(nVal q+nVal q) ∧ nVal r+nVal r+0<2*pVal d :=
       (nAndIff Iff.rfl (nltIff _ _)).mp a
     have ff:=auxCF C (.bit0 n) d q (Num.bit0 r)
       (by rw [nBit0]; exact aa.1.symm) (by rw [nBit0]; exact aa.2)
     exact (nDivIff _ _ _ _).mpr ⟨ff.2,(Nat.add_comm _ _).trans ff.1⟩
 | .bit1 n => by
   have ih:=divRec C d n
   unfold PosNum.divMod
   cases e:PosNum.divMod d n with
   | mk q r =>
     rw [e] at ih
     have h: nVal r<pVal d ∧ pVal d*nVal q+nVal r=pVal n := (nDivIff _ _ _ _).mp ih
     have a:=C.append (pVal n) (pVal d) (nVal q) (nVal r) 1 ((nltIff _ _).mpr h.1) h.2 ((nleIff _ _).mpr (Nat.le_refl 1))
     have aa : pVal n+pVal n+1=nVal r+nVal r+1+pVal d*(nVal q+nVal q) ∧ nVal r+nVal r+1<2*pVal d :=
       (nAndIff Iff.rfl (nltIff _ _)).mp a
     have ff:=auxCF C (.bit1 n) d q (Num.bit1 r)
       (by rw [nBit1]; exact aa.1.symm) (by rw [nBit1]; exact aa.2)
     exact (nDivIff _ _ _ _).mpr ⟨ff.2,(Nat.add_comm _ _).trans ff.1⟩
theorem divModCF (C:BinaryCert) (d n:PosNum) : pVal n/pVal d=nVal (PosNum.divMod d n).1 ∧ pVal n%pVal d=nVal (PosNum.divMod d n).2 := by
 have hpos:=pPositive d
 have h : nDiv (pVal n) (pVal d) (pVal n/pVal d) (pVal n%pVal d) := (nDivIff _ _ _ _).mpr ⟨Nat.mod_lt _ hpos, splitNat hpos _⟩
 exact (nAndIff Iff.rfl Iff.rfl).mp (C.unique _ _ _ _ _ _ h (divRec C d n))

def numDivClean : Num→Num→Num
 | .zero,_ => .zero
 | .pos _,.zero => .zero
 | .pos n,.pos d => PosNum.div' n d
def numModClean : Num→Num→Num
 | .zero,_ => .zero
 | .pos n,.zero => .pos n
 | .pos n,.pos d => PosNum.mod' n d
theorem zeroSplit (C:BinaryCert) (d:Nat) (hp:0<d) : 0/d=0 ∧ 0%d=0 := by
 have h0:nDiv 0 d 0 0 := (nDivIff _ _ _ _).mpr ⟨hp,by rw [Nat.mul_zero]⟩
 have hx:nDiv 0 d (0/d) (0%d) := (nDivIff _ _ _ _).mpr ⟨Nat.mod_lt 0 hp,splitNat hp 0⟩
 exact (nAndIff Iff.rfl Iff.rfl).mp (C.unique _ _ _ _ _ _ hx h0)
theorem numDivCF (C:BinaryCert) (a b:Num) : nVal (numDivClean a b)=nVal a/nVal b := by
 cases a with
 | zero =>
   cases b with
   | zero => exact (ndivIff _ _ _).mp (C.quotZero 0)
   | pos b => exact (zeroSplit C (pVal b) (pPositive b)).1.symm
 | pos a =>
   cases b with
   | zero => exact (ndivIff _ _ _).mp (C.quotZero (pVal a))
   | pos b => exact (divModCF C b a).1.symm
theorem numModCF (C:BinaryCert) (a b:Num) : nVal (numModClean a b)=nVal a%nVal b := by
 cases a with
 | zero =>
   cases b with
   | zero => exact (nmodIff _ _ _).mp (C.remZero 0)
   | pos b => exact (zeroSplit C (pVal b) (pPositive b)).2.symm
 | pos a =>
   cases b with
   | zero => exact (nmodIff _ _ _).mp (C.remZero (pVal a))
   | pos b => exact (divModCF C b a).2.symm
theorem predValue (C:BinaryCert) (a:PosNum) : nVal (PosNum.pred' a)=Nat.pred (pVal a) := by
 have h := C.subPositive (pVal a) 1 (nVal (PosNum.pred' a)) ((Nat.add_comm _ _).trans (pPred a))
 have e := (nsubIff _ _ _).mp h
 have eqP (n:Nat):n-1=Nat.pred n := by cases n <;> rfl
 exact e.trans (eqP _)
theorem predSuccCF (C:BinaryCert) (a:Num) : PosNum.pred' (Num.succ' a)=a := by
 apply nInj
 exact C.predCancel _ _ ((pPred (Num.succ' a)).trans (nSucc' a))
theorem succPredCF (C:BinaryCert) (a:PosNum) : Num.succ' (PosNum.pred' a)=a := by
 apply pInj
 exact (nSucc' _).trans (C.predInverse (pVal a) (nVal (PosNum.pred' a)) (C.subPositive _ 1 _ ((Nat.add_comm _ _).trans (pPred a))) ((nltIff _ _).mpr (pPositive a)))
theorem numPredCF (C:BinaryCert) (a:Num) : nVal (Num.pred a)=Nat.pred (nVal a) := by
 cases a with
 | zero => rfl
 | pos a => exact predValue C a
theorem numPpredCF (C:BinaryCert) (a:Num) : Option.map nVal (Num.ppred a)=Nat.ppred (nVal a) := by
 cases a with
 | zero => rfl
 | pos a =>
   have h:=predValue C a
   have hp:=C.predInverse (pVal a) (nVal (PosNum.pred' a)) (C.subPositive _ 1 _ ((Nat.add_comm _ _).trans (pPred a))) ((nltIff _ _).mpr (pPositive a))
   change some (nVal a.pred')=Nat.ppred (pVal a)
   rw [← hp]
   rfl
theorem numValSurj (a:Nat) : ∃ n:Num,nVal n=a := by
 induction a with
 | zero => exact ⟨.zero,rfl⟩
 | succ a ih =>
   obtain ⟨n,h⟩ := ih
   exact ⟨n.succ,(nSucc n).trans (congrArg (·+1) h)⟩
abbrev numDvd (a b:Num) := ∃ k:Num,b=Num.mul a k
theorem numDvdIff (a b:Num) : numDvd a b ↔ nVal a∣nVal b := by
 constructor
 · intro h
   obtain ⟨k,h⟩ := h
   exact ⟨nVal k,(congrArg nVal h).trans (nMul a k)⟩
 · intro h
   obtain ⟨k,h⟩ := h
   obtain ⟨q,hq⟩ := numValSurj k
   exact ⟨q,nInj _ _ (h.trans ((congrArg (nVal a*·) hq.symm).trans (nMul a q).symm))⟩
theorem dvdModCF (C:BinaryCert) (a b:Num) : numDvd a b ↔ numModClean b a=.zero := by
 let m:=nVal a
 let n:=nVal b
 have h : (sameMod m n 0→m∣n) ∧ (m∣n→sameMod m n 0) :=
   (nAndIff (imp_congr (nModEqIff _ _ _) (nDvdIff _ _)) (imp_congr (nDvdIff _ _) (nModEqIff _ _ _))).mp (C.dvdMod m n)
 have hz:0%m=0 := by
   cases m with
   | zero => rfl
   | succ m => exact (zeroSplit C _ (Nat.succ_pos _)).2
 have eqv : m∣n ↔ n%m=0 :=
   ⟨fun hd=>(h.2 hd).trans hz,fun he=>h.1 (he.trans hz.symm)⟩
 refine (numDvdIff a b).trans (eqv.trans ?_)
 constructor
 · intro e; apply nInj; exact (numModCF C b a).trans e
 · intro e; exact (numModCF C b a).symm.trans (congrArg nVal e)

theorem numDivZeroCF (C:BinaryCert) (a:Num) : numDivClean a .zero=.zero :=
 nInj _ _ ((numDivCF C a .zero).trans ((ndivIff _ _ _).mp (C.quotZero (nVal a))).symm)
theorem numModZeroCF (C:BinaryCert) (a:Num) : numModClean a .zero=a :=
 nInj _ _ ((numModCF C a .zero).trans ((nmodIff _ _ _).mp (C.remZero (nVal a))).symm)
end Peanlib.CheckedBinaryDiv
#print axioms Peanlib.CheckedBinaryDiv.pPred
#print axioms Peanlib.CheckedBinaryDiv.shift0
#print axioms Peanlib.CheckedBinaryDiv.shift1
#print axioms Peanlib.CheckedBinaryDiv.shiftM1
#print axioms Peanlib.CheckedBinaryDiv.pSubBal
#print axioms Peanlib.CheckedBinaryDiv.subCF
#print axioms Peanlib.CheckedBinaryDiv.auxCF
#print axioms Peanlib.CheckedBinaryDiv.divRec
#print axioms Peanlib.CheckedBinaryDiv.divModCF

#print axioms Peanlib.CheckedBinaryDiv.numDivCF
#print axioms Peanlib.CheckedBinaryDiv.numModCF
#print axioms Peanlib.CheckedBinaryDiv.predValue
#print axioms Peanlib.CheckedBinaryDiv.predSuccCF
#print axioms Peanlib.CheckedBinaryDiv.succPredCF
#print axioms Peanlib.CheckedBinaryDiv.numPredCF
#print axioms Peanlib.CheckedBinaryDiv.numPpredCF
#print axioms Peanlib.CheckedBinaryDiv.dvdModCF

#print axioms Peanlib.CheckedBinaryDiv.numDivZeroCF
#print axioms Peanlib.CheckedBinaryDiv.numModZeroCF
