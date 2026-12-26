import FinParityExact
namespace Peanlib.FinParitySignExact
open Peanlib.FinParityExact
set_option linter.unusedVariables false

theorem signStep {R:Type u} [Monoid R] [HasDistribNeg R] (n:Nat):(-1:R)^(n+1) = -((-1:R)^n) :=
 (Monoid.npow_succ n (-1:R)).trans ((HasDistribNeg.mul_neg ((-1:R)^n) (1:R)).trans (congrArg (fun x:R=>-x) (MulOneClass.mul_one _)))

theorem signDouble {R:Type u} [Monoid R] [HasDistribNeg R] (n:Nat):(-1:R)^(n+n)=1 := by
 induction n with
 | zero=>exact Monoid.npow_zero (-1:R)
 | succ n ih=>
   have e:n.succ+n.succ=(n+n+1)+1:=(Nat.succ_add n n.succ).trans (congrArg Nat.succ (Nat.add_succ n n))
   have step1:=signStep (R:=R) (n+n)
   have step2:=signStep (R:=R) (n+n+1)
   exact (congrArg (fun k:Nat=>(-1:R)^k) e).trans (step2.trans ((congrArg (fun x:R=>-x) step1).trans ((InvolutiveNeg.neg_neg _).trans ih)))

theorem signEven {R:Type u} [Monoid R] [HasDistribNeg R] (n:Nat) (h:Even n):(-1:R)^n=1 := by
 obtain ⟨k,e⟩:=h
 exact (congrArg (fun i:Nat=>(-1:R)^i) e).trans (signDouble k)

theorem signOdd {R:Type u} [Monoid R] [HasDistribNeg R] (n:Nat) (h:oddNat n):(-1:R)^n = -1 := by
 obtain ⟨k,e⟩:=h
 have en: n=k+k+1:=e.trans (congrArg (fun x:Nat=>x+1) (Nat.two_mul k))
 exact (congrArg (fun i:Nat=>(-1:R)^i) en).trans ((signStep _).trans (congrArg (fun x:R=>-x) (signDouble k)))

theorem deletionSign (c:Cert) {R:Type u} [Monoid R] [HasDistribNeg R] {n:Nat} (i:Fin (n+1)) (j:Fin n):
 (-1:R)^((succAboveCF i j).val+(predAboveCF j i).val) = -((-1:R)^(i.val+j.val)) := by
 let a:Nat:=(succAboveCF i j).val+(predAboveCF j i).val
 let b:Nat:=i.val+j.val
 have h:Even a↔oddNat b:=deletionParity c i j
 change (-1:R)^a = -((-1:R)^b)
 cases parityCases c b with
 | inl eb=>
   have oa:oddNat a:=oddOfNotEven c a (fun ea=>notOddOfEven c b eb (h.mp ea))
   exact (signOdd (R:=R) a oa).trans (congrArg (fun x:R=>-x) (signEven (R:=R) b eb)).symm
 | inr ob=>
   have ea:Even a:=h.mpr ob
   exact (signEven (R:=R) a ea).trans ((InvolutiveNeg.neg_neg (1:R)).symm.trans (congrArg (fun x:R=>-x) (signOdd (R:=R) b ob)).symm)
end Peanlib.FinParitySignExact
#print axioms Peanlib.FinParitySignExact.signStep
#print axioms Peanlib.FinParitySignExact.signDouble
#print axioms Peanlib.FinParitySignExact.signEven
#print axioms Peanlib.FinParitySignExact.signOdd
#print axioms Peanlib.FinParitySignExact.deletionSign