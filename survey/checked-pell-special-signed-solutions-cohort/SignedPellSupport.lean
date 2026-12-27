import PellSpecialSignedFormal
import PellSolutionSupport
import ZsqrtdMulSupport
namespace Peanlib.SpecialSignedPell
open Peanlib.Compare Peanlib.SignedEncoding Peanlib.ZsqrtdMulSupport
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellSolution
set_option maxHeartbeats 0
def qOne {d:Int}:Zsqrtd d := ⟨1,0⟩
def qSub {d:Int}(a b:Zsqrtd d):Zsqrtd d := ⟨a.re-b.re,a.im-b.im⟩
def qLe {d:Nat}(a b:Zsqrtd (Int.ofNat d)):Prop := Zsqrtd.Nonneg (qSub b a)
def shiftR (r:Code):Code := ⟨r.pos+1,r.neg⟩
def normPos (d:Nat)(r b:Code):Nat := ((r.pos+1)*(r.pos+1)+r.neg*r.neg)+d*(b.pos*b.neg+b.neg*b.pos)
def normNeg (d:Nat)(r b:Code):Nat := (r.pos+1)*r.neg+r.neg*(r.pos+1)+d*(b.pos*b.pos+b.neg*b.neg)
def normCode (d:Nat)(r b:Code):Code := ⟨normPos d r b,normNeg d r b⟩
abbrev NormSign (d:Nat)(r b:Code):Prop := normPos d r b=(r.pos+1)*r.neg+r.neg*(r.pos+1)+(d*(b.pos*b.pos+b.neg*b.neg)+1)
abbrev Closed := ∀ a d rp rn bp bn:Nat,nle 2 a→a*a=d+1→Normal ⟨rp,rn⟩→Normal ⟨bp,bn⟩→
 NG d 1 ⟨rp,rn⟩ ⟨bp,bn⟩→NormSign d ⟨rp,rn⟩ ⟨bp,bn⟩→
 nPair (rn=0) (nPair (bn=0) (nEx fun n=>nPell a d n (rp+1) bp))
theorem checked : Closed := Peanlib.PellSpecialSignedFormal.exportedNegative
theorem lft {P Q:Prop}[Stable P](h:nPair P Q):P:=Stable.take (fun no=>h (fun p _=>no p))
theorem rgt {P Q:Prop}[Stable Q](h:nPair P Q):Q:=Stable.take (fun no=>h (fun _ q=>no q))
private theorem shuffleFour (a b c d:Nat) : (a+b)+(c+d)=(a+d)+(b+c) := by
  calc
    _ = ((a+b)+c)+d := (Nat.add_assoc _ _ _).symm
    _ = (a+(b+c))+d := congrArg (fun z=>z+d) (Nat.add_assoc _ _ _)
    _ = (a+d)+(b+c) := Nat.add_right_comm _ _ _

private theorem natAddMul (a b c:Nat) : (a+b)*c=a*c+b*c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Nat.mul_succ,Nat.mul_succ a,Nat.mul_succ b,ih]
    exact Nat.add_add_add_comm _ _ _ _

private theorem natMulAssoc (a b c:Nat) : (a*b)*c=a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Nat.mul_succ,Nat.mul_succ b,Nat.mul_add,ih]

theorem rawMulAssocCF (a b c:Code) :
  rawMul (rawMul a b) c = rawMul a (rawMul b c) := by
  cases a with | mk ap an =>
  cases b with | mk bp bn =>
  cases c with | mk cp cn =>
  change Code.mk (((ap*bp+an*bn)*cp)+((an*bp+ap*bn)*cn))
    (((an*bp+ap*bn)*cp)+((ap*bp+an*bn)*cn)) =
    Code.mk ((ap*(bp*cp+bn*cn))+(an*(bn*cp+bp*cn)))
    ((an*(bp*cp+bn*cn))+(ap*(bn*cp+bp*cn)))
  have p : ((ap*bp+an*bn)*cp)+((an*bp+ap*bn)*cn) =
      (ap*(bp*cp+bn*cn))+(an*(bn*cp+bp*cn)) := by
    rw [natAddMul,natAddMul,Nat.mul_add,Nat.mul_add,natMulAssoc,natMulAssoc,natMulAssoc,natMulAssoc]
    exact shuffleFour _ _ _ _
  have n : ((an*bp+ap*bn)*cp)+((ap*bp+an*bn)*cn) =
      (an*(bp*cp+bn*cn))+(ap*(bn*cp+bp*cn)) := by
    rw [natAddMul,natAddMul,Nat.mul_add,Nat.mul_add,natMulAssoc,natMulAssoc,natMulAssoc,natMulAssoc]
    exact shuffleFour _ _ _ _
  rw [p,n]

theorem intMulAssocCF (a b c:Int) : (a*b)*c=a*(b*c) := by
  have e:=congrArg decode (rawMulAssocCF (encode a) (encode b) (encode c))
  simp only [rawMul_correct,decode_encode] at e
  exact e
theorem intAddAssocCF (a b c:Int) : (a+b)+c=a+(b+c) := by
  have e : rawAdd (rawAdd (encode a) (encode b)) (encode c)=rawAdd (encode a) (rawAdd (encode b) (encode c)) :=
    congrArg₂ Code.mk (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _)
  have f:=congrArg decode e
  simp only [rawAdd_correct,decode_encode] at f
  exact f
theorem decodePC (d:Nat):decode (pc d)=Int.ofNat d := Peanis.Analysis.Difference.pos d

theorem shiftDecode (r:Code):decode (shiftR r)=decode r+1 := by
 have e:shiftR r=rawAdd r (pc 1) := by cases r; rfl
 rw [e,rawAdd_correct,decodePC]
 rfl
theorem subOneAdd (z:Int):z-1+1=z := by
 rw [Int.sub_eq_add_neg,intAddAssocCF]
 change z+0=z
 exact Int.add_zero _
theorem shiftReal (z:Int):decode (shiftR (encode (z-1)))=z :=
 (shiftDecode _).trans ((congrArg (fun t=>t+1) (decode_encode _)).trans (subOneAdd _))
theorem normRawEq (d:Nat)(r b:Code):
 rawAdd (rawMul (shiftR r) (shiftR r)) (rawNeg (rawMul (pc d) (rawMul b b)))=normCode d r b := by
 apply congrArg₂ Code.mk
 · change ((r.pos+1)*(r.pos+1)+r.neg*r.neg)+(0*(b.pos*b.pos+b.neg*b.neg)+d*(b.neg*b.pos+b.pos*b.neg))=_
   rw [Nat.zero_mul,Nat.zero_add,Nat.add_comm (b.neg*b.pos)]
   rfl
 · change (r.neg*(r.pos+1)+(r.pos+1)*r.neg)+(d*(b.pos*b.pos+b.neg*b.neg)+0*(b.neg*b.pos+b.pos*b.neg))=_
   rw [Nat.zero_mul,Nat.add_comm (r.neg*(r.pos+1))]
   exact congrArg (fun k => (r.pos+1)*r.neg+r.neg*(r.pos+1)+k) (Nat.add_zero _)
theorem normDecode {d:Nat}(b:Zsqrtd (Int.ofNat d)):
 decode (normCode d (encode (b.re-1)) (encode b.im))=b.re*b.re-Int.ofNat d*b.im*b.im := by
 rw [←normRawEq,rawAdd_correct,rawNeg_correct,rawMul_correct,rawMul_correct,rawMul_correct,
     shiftReal,decode_encode,decodePC,Int.sub_eq_add_neg,intMulAssocCF]
theorem normGraph {d:Nat}(b:Zsqrtd (Int.ofNat d))(hp:Pell.IsPell b):NormSign d (encode (b.re-1)) (encode b.im) := by
 have h:Eqv (normCode d (encode (b.re-1)) (encode b.im)) (pc 1) :=
   (eqv_iff _ _).mpr ((normDecode b).trans (hp.trans (Peanis.Analysis.Difference.pos 1).symm))
 change normPos d (encode (b.re-1)) (encode b.im)+0=normNeg d (encode (b.re-1)) (encode b.im)+1 at h
 rw [Nat.add_zero] at h
 exact h.trans (Nat.add_assoc _ _ _)
theorem subZeroInt (z:Int):z-0=z := by
 rw [Int.sub_eq_add_neg]
 change z+0=z
 exact Int.add_zero _
theorem orderGraph {d:Nat}(b:Zsqrtd (Int.ofNat d))(h:qLe qOne b):NG d 1 (encode (b.re-1)) (encode b.im) := by
 change Zsqrtd.Nonnegg d 1 (b.re-1) (b.im-0) at h
 rw [subZeroInt] at h
 exact (graphIff d 1 _ _).mpr h
theorem exactSigned (a:Nat)(a1:1<a)(b:Zsqrtd (Int.ofNat (a*a-1)))(h:qLe qOne b)(hp:Pell.IsPell b):∃ n,b=pellZdClean a a1 n := by
 let r:=encode (b.re-1);let i:=encode b.im
 have C:=checked a (a*a-1) r.pos r.neg i.pos i.neg ((nleIff 2 a).mpr a1) (paramCF a a1) (encode_normal _) (encode_normal _) (orderGraph b h) (normGraph b hp)
 have rn:=lft C
 have bn:=lft (rgt C)
 have existsGraph:=rgt (rgt C)
 have hx:b.re=Int.ofNat (r.pos+1) := by
   have e:=shiftReal b.re
   change decode ⟨r.pos+1,r.neg⟩=b.re at e
   rw [rn] at e
   exact e.symm.trans (Peanis.Analysis.Difference.pos _)
 have hy:b.im=Int.ofNat i.pos := by
   have e:=decode_encode b.im
   change decode ⟨i.pos,i.neg⟩=b.im at e
   rw [bn] at e
   exact e.symm.trans (Peanis.Analysis.Difference.pos _)
 let p : Nat→Prop := fun n=>b.re=Int.ofNat (xnClean a a1 n) ∧ b.im=Int.ofNat (ynClean a a1 n)
 have dec:∀ n,Decidable (p n):=fun n=>inferInstanceAs (Decidable (_=_ ∧ _=_))
 cases boundedDec p dec (r.pos+1) with
 | inl h=>obtain ⟨n,_,hn⟩:=h;exact ⟨n,ext hn.1 hn.2⟩
 | inr no=>
   apply False.elim
   apply existsGraph
   intro n hn
   have q:=readPell hn
   have eqx:r.pos+1=xnClean a a1 n:=congrArg Prod.fst q
   have eqy:i.pos=ynClean a a1 n:=congrArg Prod.snd q
   have nLe:n≤r.pos+1:=Nat.le_trans (Nat.le_succ n) (eqx ▸ pairBound a (a*a-1) a1 n)
   exact no n nLe ⟨hx.trans (congrArg Int.ofNat eqx),hy.trans (congrArg Int.ofNat eqy)⟩
end Peanlib.SpecialSignedPell
#print axioms Peanlib.SpecialSignedPell.checked
#print axioms Peanlib.SpecialSignedPell.exactSigned

#print axioms Peanlib.SpecialSignedPell.normGraph
#print axioms Peanlib.SpecialSignedPell.shiftReal
#print axioms Peanlib.SpecialSignedPell.orderGraph
