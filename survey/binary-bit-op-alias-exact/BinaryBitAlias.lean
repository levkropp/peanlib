import Replay
import BitwiseInterpretation
import BinaryNat
import Mathlib.Data.Num.Bitwise
import Lean.Elab.Command
import Lean.Util.CollectAxioms
namespace Peanlib.BinaryBitAlias
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.BitwiseView Peanlib.BitView Peanlib.BinaryNat
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
abbrev Pow (a k x:Nat):=nTrace (fun _ x=>x*a) k x
abbrev Total := ∀ a k:Nat,nEx (Pow a k)
abbrev Unique := ∀ f0 f1 f2 f3 n m z w:Nat,BWGraphPA f0 f1 f2 f3 n m z→BWGraphPA f0 f1 f2 f3 n m w→z=w
abbrev EvenDiv := ∀ a:Nat,nPair (nle 1 2) (2*a+0=a+a)
abbrev OddDiv := ∀ a:Nat,nPair (nle 2 2) (2*a+1=a+a+1)
abbrev Bundle := nPair Total (nPair Unique (nPair EvenDiv OddDiv))
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
  let ty:=mkConst `Peanlib.BinaryBitAlias.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "binary bitwise PA bundle mismatch"
  addDecl (.thmDecl {name:=`Peanlib.BinaryBitAlias.laws,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})
theorem total : Total := fun a k no=>laws (fun v _=>v a k no)
theorem uniqueBit : Unique := by
  intro f0 f1 f2 f3 n m z w hz hw;apply Decidable.byContradiction;intro no
  exact laws (fun _ r=>r (fun v _=>no (v f0 f1 f2 f3 n m z w hz hw)))
theorem evenDiv : EvenDiv := fun a no=>laws (fun _ r=>r (fun _ s=>s (fun v _=>v a no)))
theorem oddDiv : OddDiv := fun a no=>laws (fun _ r=>r (fun _ s=>s (fun _ v=>v a no)))

theorem doubleCF (a:Nat):2*a=a+a := (Nat.mul_comm _ _).trans ((Nat.mul_succ a 1).trans (congrArg (·+a) (Nat.mul_one a)))
theorem bitFormula (b:Bool) (a:Nat):Nat.bit b a=a+a+b.toNat := by
  cases b with
  | false=>exact (doubleCF a).trans (Nat.add_zero _).symm
  | true=>exact congrArg Nat.succ (doubleCF a)

theorem bitDiv (a:Nat) (b:Bool):(Nat.bit b a)/2=a∧(Nat.bit b a)%2=(if b then 1 else 0) := by
  cases b with
  | false=>
    have h:0<2 ∧ 2*a+0=a+a := (nAndIff (nltIff _ _) Iff.rfl).mp (evenDiv a)
    rw [bitFormula];change (a+a)/2=a∧(a+a)%2=0
    exact splitUnique (Nat.mod_lt _ (Nat.succ_pos 1)) h.1 ((splitNat (Nat.succ_pos 1) (a+a)).trans h.2.symm)
  | true=>
    have h:1<2 ∧ 2*a+1=a+a+1 := (nAndIff (nltIff _ _) Iff.rfl).mp (oddDiv a)
    rw [bitFormula];change (a+a+1)/2=a∧(a+a+1)%2=1
    exact splitUnique (Nat.mod_lt _ (Nat.succ_pos 1)) h.1 ((splitNat (Nat.succ_pos 1) (a+a+1)).trans h.2.symm)
theorem pBitCF (b:Bool) (p:PosNum):pVal (PosNum.bit b p)=Nat.bit b (pVal p) := by cases b with | false=>exact (pBit0 p).trans (bitFormula false (pVal p)).symm | true=>exact (pBit1 p).trans (bitFormula true (pVal p)).symm
theorem nBitCF (b:Bool) (p:Num):nVal (Num.bit b p)=Nat.bit b (nVal p) := by cases b with | false=>exact (nBit0 p).trans (bitFormula false (nVal p)).symm | true=>exact (nBit1 p).trans (bitFormula true (nVal p)).symm
theorem bitNonzero (b:Bool) (p:PosNum):Nat.bit b (pVal p)≠0 := by
  rw [←pBitCF];exact Nat.ne_of_gt (pPositive _)
theorem bitsStep (g:Bool→Bool→Bool) (a b:Nat) (e f:Bool) (ha:Nat.bit e a≠0) (hb:Nat.bit f b≠0):
    cleanNatBitwise g (Nat.bit e a) (Nat.bit f b)=Nat.bit (g e f) (cleanNatBitwise g a b) := by
  rw [bwStep g _ _ ha hb,(bitDiv a e).1,(bitDiv b f).1]
  unfold digit;rw [(bitDiv a e).2,(bitDiv b f).2,doubleCF]
  cases e <;> cases f <;> exact (bitFormula _ _).symm

def cleanHasNotBit (m n:Nat):Prop := cleanLand 1 (Nat.shiftRight m n)≠1
theorem sparse5One : cleanHasNotBit 5 1 := by intro h;change 0=1 at h;exact Nat.noConfusion h
noncomputable def pSparse5 {motive:PosNum→Sort u} (x:PosNum) (one:motive .one) (bit0:∀ a,motive (.bit0 a)) : ((h:cleanHasNotBit 5 (PosNum.ctorIdx x))→motive x)→motive x :=
 PosNum.rec (motive:=fun t=>((h:cleanHasNotBit 5 (PosNum.ctorIdx t))→motive t)→motive t)
   (fun _=>one) (fun a _ e=>e sparse5One) (fun a _ _=>bit0 a) x
theorem sparse4Zero : cleanHasNotBit 4 0 := by intro h;change 0=1 at h;exact Nat.noConfusion h
theorem sparse4One : cleanHasNotBit 4 1 := by intro h;change 0=1 at h;exact Nat.noConfusion h
noncomputable def pSparse4 {motive:PosNum→Sort u} (x:PosNum) (bit0:∀ a,motive (.bit0 a)) : ((h:cleanHasNotBit 4 (PosNum.ctorIdx x))→motive x)→motive x :=
 PosNum.rec (motive:=fun t=>((h:cleanHasNotBit 4 (PosNum.ctorIdx t))→motive t)→motive t)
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

theorem condVal (b:Bool) (n:Num) : nVal (cond b n 0)=if b=true then nVal n else 0 := by cases b <;> rfl

theorem pBitwiseCF (g:Bool→Bool→Bool) (p:PosNum→PosNum→Num)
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
     rw [bitsStep g 0 0 true true (by decide) (by decide),bwLeftZero,p11]
     cases g false true <;> cases g true true <;> rfl
   | bit0 b =>
     change nVal (p .one (PosNum.bit false b))=cleanNatBitwise g (Nat.bit true 0) (pVal (PosNum.bit false b))
     rw [p1b,nBitCF,pBitCF]
     rw [bitsStep g 0 _ true false (by decide) (bitNonzero false b),bwLeftZero,condVal]
     cases g false true <;> rfl
   | bit1 b =>
     change nVal (p .one (PosNum.bit true b))=cleanNatBitwise g (Nat.bit true 0) (pVal (PosNum.bit true b))
     rw [p1b,nBitCF,pBitCF]
     rw [bitsStep g 0 _ true true (by decide) (bitNonzero true b),bwLeftZero,condVal]
     cases g false true <;> rfl
 | bit0 a ih =>
   intro b
   cases b with
   | one =>
     change nVal (p (PosNum.bit false a) .one)=cleanNatBitwise g (pVal (PosNum.bit false a)) (Nat.bit true 0)
     rw [pb1,nBitCF,pBitCF]
     rw [bitsStep g _ 0 false true (bitNonzero false a) (by decide),bwRightZero,condVal]
     cases g true false <;> rfl
   | bit0 b =>
     change nVal (p (PosNum.bit false a) (PosNum.bit false b))=cleanNatBitwise g (pVal (PosNum.bit false a)) (pVal (PosNum.bit false b))
     rw [pbb,nBitCF,pBitCF,pBitCF,bitsStep g _ _ false false (bitNonzero false a) (bitNonzero false b),ih]
   | bit1 b =>
     change nVal (p (PosNum.bit false a) (PosNum.bit true b))=cleanNatBitwise g (pVal (PosNum.bit false a)) (pVal (PosNum.bit true b))
     rw [pbb,nBitCF,pBitCF,pBitCF,bitsStep g _ _ false true (bitNonzero false a) (bitNonzero true b),ih]
 | bit1 a ih =>
   intro b
   cases b with
   | one =>
     change nVal (p (PosNum.bit true a) .one)=cleanNatBitwise g (pVal (PosNum.bit true a)) (Nat.bit true 0)
     rw [pb1,nBitCF,pBitCF]
     rw [bitsStep g _ 0 true true (bitNonzero true a) (by decide),bwRightZero,condVal]
     cases g true false <;> rfl
   | bit0 b =>
     change nVal (p (PosNum.bit true a) (PosNum.bit false b))=cleanNatBitwise g (pVal (PosNum.bit true a)) (pVal (PosNum.bit false b))
     rw [pbb,nBitCF,pBitCF,pBitCF,bitsStep g _ _ true false (bitNonzero true a) (bitNonzero false b),ih]
   | bit1 b =>
     change nVal (p (PosNum.bit true a) (PosNum.bit true b))=cleanNatBitwise g (pVal (PosNum.bit true a)) (pVal (PosNum.bit true b))
     rw [pbb,nBitCF,pBitCF,pBitCF,bitsStep g _ _ true true (bitNonzero true a) (bitNonzero true b),ih]

theorem lorCF (a b:Num) : nVal (nLorClean a b)=cleanNatBitwise or (nVal a) (nVal b) := by
 cases a with
 | zero => exact (bwLeftZero or (nVal b)).symm
 | pos a => cases b with
   | zero => exact (bwRightZero or (pVal a)).symm
   | pos b =>
     exact pBitwiseCF or (fun a b=>Num.pos (pLorClean a b)) rfl
       (fun d n=>by cases d <;> rfl) (fun d n=>by cases d <;> rfl) (fun d e m n=>by cases d <;> cases e <;> rfl) a b
theorem landCF (a b:Num) : nVal (nLandClean a b)=cleanNatBitwise and (nVal a) (nVal b) := by
 cases a with
 | zero => exact (bwLeftZero and (nVal b)).symm
 | pos a => cases b with
   | zero => exact (bwRightZero and (pVal a)).symm
   | pos b =>
     exact pBitwiseCF and pLandClean rfl
       (fun d n=>by cases d <;> rfl) (fun d n=>by cases d <;> rfl) (fun d e m n=>by cases d <;> cases e <;> rfl) a b
def diffBool (a b:Bool) := a && !b

theorem xorCF (a b:Num) : nVal (Num.lxor a b)=cleanNatBitwise xor (nVal a) (nVal b) := by
 cases a with
 | zero => exact (bwLeftZero xor (nVal b)).symm
 | pos a => cases b with
   | zero => exact (bwRightZero xor (pVal a)).symm
   | pos b =>
     exact pBitwiseCF xor PosNum.lxor rfl
       (fun d n=>by cases d <;> rfl) (fun d n=>by cases d <;> rfl) (fun d e m n=>by cases d <;> cases e <;> rfl) a b


theorem pLorVal (p q:PosNum):pVal (pLorClean p q)=cleanNatBitwise or (pVal p) (pVal q) :=
  pBitwiseCF or (fun a b=>Num.pos (pLorClean a b)) rfl (fun d n=>by cases d <;> rfl) (fun d n=>by cases d <;> rfl) (fun d e m n=>by cases d <;> cases e <;> rfl) p q
theorem pLandVal (p q:PosNum):nVal (pLandClean p q)=cleanNatBitwise and (pVal p) (pVal q) :=
  pBitwiseCF and pLandClean rfl (fun d n=>by cases d <;> rfl) (fun d n=>by cases d <;> rfl) (fun d e m n=>by cases d <;> cases e <;> rfl) p q
theorem pXorVal (p q:PosNum):nVal (PosNum.lxor p q)=cleanNatBitwise xor (pVal p) (pVal q) :=
  pBitwiseCF xor PosNum.lxor rfl (fun d n=>by cases d <;> rfl) (fun d n=>by cases d <;> rfl) (fun d e m n=>by cases d <;> cases e <;> rfl) p q

abbrev BG (f:Bool→Bool→Bool) (n m z:Nat) := BWGraphPA (f false false).toNat (f false true).toNat (f true false).toNat (f true true).toNat n m z
theorem nativeGraph (f:Bool→Bool→Bool) {a b z:Nat} (h:z=cleanNatBitwise f a b):BG f a b z := h.symm ▸ bwGraphPA total f a b
theorem graphEq (f:Bool→Bool→Bool) {a b z w:Nat} (hz:BG f a b z) (hw:BG f a b w):z=w := uniqueBit _ _ _ _ _ _ _ _ hz hw

noncomputable def pOrCF (p q:PosNum):PosNum := @OrOp.or PosNum (⟨pLorClean⟩ : OrOp PosNum) p q
noncomputable def pAndCF (p q:PosNum):Num := @HAnd.hAnd PosNum PosNum Num (⟨pLandClean⟩ : HAnd PosNum PosNum Num) p q
noncomputable def nOrCF (p q:Num):Num := @OrOp.or Num (⟨nLorClean⟩ : OrOp Num) p q
noncomputable def nAndCF (p q:Num):Num := @AndOp.and Num (⟨nLandClean⟩ : AndOp Num) p q

theorem exactPLor : ∀ p q:PosNum,pLorClean p q=pOrCF p q := by
  intro p q;apply pInj _ _
  exact graphEq or (nativeGraph or (pLorVal p q)) (nativeGraph or (pLorVal p q))
theorem exactPLand : ∀ p q:PosNum,pLandClean p q=pAndCF p q := by
  intro p q;apply nInj _ _
  exact graphEq and (nativeGraph and (pLandVal p q)) (nativeGraph and (pLandVal p q))
theorem exactPXor : ∀ p q:PosNum,PosNum.lxor p q=@HXor.hXor PosNum PosNum Num (⟨PosNum.lxor⟩ : HXor PosNum PosNum Num) p q := by
  intro p q;apply nInj _ _
  exact graphEq xor (nativeGraph xor (pXorVal p q)) (nativeGraph xor (pXorVal p q))
theorem exactNLor : ∀ p q:Num,nLorClean p q=nOrCF p q := by
  intro p q;apply nInj _ _
  exact graphEq or (nativeGraph or (lorCF p q)) (nativeGraph or (lorCF p q))
theorem exactNLand : ∀ p q:Num,nLandClean p q=nAndCF p q := by
  intro p q;apply nInj _ _
  exact graphEq and (nativeGraph and (landCF p q)) (nativeGraph and (landCF p q))
theorem exactNXor : ∀ p q:Num,Num.lxor p q=p^^^q := by
  intro p q;apply nInj _ _
  exact graphEq xor (nativeGraph xor (xorCF p q)) (nativeGraph xor (xorCF p q))
#print axioms bitDiv
#print axioms pBitwiseCF
#print axioms pLorClean
#print axioms pLandClean
#print axioms exactPLor
#print axioms exactPLand
#print axioms exactPXor
#print axioms exactNLor
#print axioms exactNLand
#print axioms exactNXor
end Peanlib.BinaryBitAlias


