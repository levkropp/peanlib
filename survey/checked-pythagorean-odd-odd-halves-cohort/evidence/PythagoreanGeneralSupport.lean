import PythagoreanPrimitiveSupport
namespace Peanlib.PythagoreanPA
open Peanlib.Compare Peanlib.CheckedQuad.Signed
structure GeneralCert : Prop where
 prim : ParamCert
 diffIdentity : ∀ a b d:Nat,b+d=a → d*d+4*(a*b)=(a+b)*(a+b)
 twiceSquare : ∀ a b:Nat,(2*(a*b))*(2*(a*b))=4*((a*a)*(b*b))
 negMul : ∀ ap an bp bn:Nat,Eqv (rawMul (rawNeg ⟨ap,an⟩) ⟨bp,bn⟩) (rawNeg (rawMul ⟨ap,an⟩ ⟨bp,bn⟩))
 sqInject : ∀ a b:Nat,a*a=b*b → a=b

def FullClassified (a b c:Int) : Prop := ∃ k m n:Int,
 (a=k*(sqPow m-sqPow n)∧b=k*(2*m*n)∨a=k*(2*m*n)∧b=k*(sqPow m-sqPow n)) ∧
 (c=k*(sqPow m+sqPow n)∨c=(-k)*(sqPow m+sqPow n))
open Peanlib.CheckedQuad.Difference in
theorem diffAbsSplit (a b:Nat) : a=b+(value a b).natAbs∨b=a+(value a b).natAbs := by
 cases Nat.le_total b a with
 | inl h =>
   obtain ⟨d,e⟩:=Nat.le.dest h
   have r:value a b=value d 0 := (eq _ _ _ _).mpr ((Nat.add_zero _).trans e.symm)
   rw [r,pos]
   exact Or.inl e.symm
 | inr h =>
   obtain ⟨d,e⟩:=Nat.le.dest h
   have r:value a b=value 0 d := (eq _ _ _ _).mpr (e.trans (Nat.add_zero _).symm)
   rw [r,negative,ofNatAbsNeg]
   exact Or.inr e.symm

theorem parameterTripleCF (C:GeneralCert) (m n:Int) : ZTriple (sqPow m-sqPow n) (2*m*n) (sqPow m+sqPow n) := by
 let p:=m.natAbs*m.natAbs
 let q:=n.natAbs*n.natAbs
 let d:=(Peanlib.CheckedQuad.Difference.value p q).natAbs
 apply (tripleIff _ _ _).mpr
 have eh : (2*m*n).natAbs=2*(m.natAbs*n.natAbs) := by
   rw [absMul,absMul]
   exact mulAssoc 2 m.natAbs n.natAbs
 have es : (sqPow m+sqPow n).natAbs=p+q := by
   rw [squarePowAbs,squarePowAbs]
   rfl
 have ed : (sqPow m-sqPow n).natAbs=d := by
   rw [squarePowAbs,squarePowAbs,diffNat]
 rw [ed,eh,es]
 change d*d+(2*(m.natAbs*n.natAbs))*(2*(m.natAbs*n.natAbs))=(p+q)*(p+q)
 rw [C.twiceSquare]
 change d*d+4*(p*q)=(p+q)*(p+q)
 cases diffAbsSplit p q with
 | inl e => exact C.diffIdentity p q d e.symm
 | inr e =>
   rw [Nat.mul_comm p q,Nat.add_comm p q]
   exact C.diffIdentity q p d e.symm

theorem negMulCF (C:GeneralCert) (a b:Int) : (-a)*b=-(a*b) := by
 have e:=C.negMul (encode a).pos (encode a).neg (encode b).pos (encode b).neg
 exact (eqBridge _ _ (mul_correct _ _ (neg_correct _ (decode_encode a)) (decode_encode b)) (neg_correct _ (mul_correct _ _ (decode_encode a) (decode_encode b)))).mp e

theorem eqOrNegOfSqCF (C:GeneralCert) (a b:Int) (h:a*a=b*b) : a=b∨a=-b := by
 have e:=C.sqInject _ _ (Int.ofNat.inj ((sqAbs a).symm.trans (h.trans (sqAbs b))))
 cases a <;> cases b
 · exact Or.inl (congrArg Int.ofNat e)
 · exact Or.inr (congrArg Int.ofNat e)
 · exact Or.inr (congrArg Int.negOfNat e)
 · exact Or.inl (congrArg Int.negOfNat e)
theorem negThird {a b c:Int} (h:ZTriple a b c) : ZTriple a b (-c) := by
 apply (tripleIff _ _ _).mpr
 rw [Int.natAbs_neg]
 exact (tripleIff _ _ _).mp h

theorem scaledParamCF (C:GeneralCert) (k m n:Int) : ZTriple (k*(sqPow m-sqPow n)) (k*(2*m*n)) (k*(sqPow m+sqPow n)) := scaleCF C.prim.cls.div.base (parameterTripleCF C m n) k

theorem fullClassificationCF (C:GeneralCert) (a b c:Int) : ZTriple a b c↔FullClassified a b c := by
 constructor
 · intro h
   obtain ⟨k,m,n,e,_⟩:=classifiedCF C.prim h
   have basic:=scaledParamCF C k m n
   refine ⟨k,m,n,e,?_⟩
   cases e with
   | inl e =>
     rw [← e.1,← e.2] at basic
     have eq := h.symm.trans basic
     cases eqOrNegOfSqCF C c (k*(sqPow m+sqPow n)) eq with
     | inl e => exact Or.inl e
     | inr e => exact Or.inr (e.trans (negMulCF C k _).symm)
   | inr e =>
     rw [← e.2,← e.1] at basic
     have s:=commCF C.prim.cls.div.base basic
     have eq := h.symm.trans s
     cases eqOrNegOfSqCF C c (k*(sqPow m+sqPow n)) eq with
     | inl e => exact Or.inl e
     | inr e => exact Or.inr (e.trans (negMulCF C k _).symm)
 · intro h
   obtain ⟨k,m,n,e,f⟩:=h
   have basic:=scaledParamCF C k m n
   have zneg:=negThird basic
   rw [← negMulCF C k _] at zneg
   cases e with
   | inl e =>
     rw [← e.1,← e.2] at basic zneg
     exact Or.elim f (fun eq=>eq.symm ▸ basic) (fun eq=>eq.symm ▸ zneg)
   | inr e =>
     rw [← e.2,← e.1] at basic zneg
     exact Or.elim f (fun eq=>eq.symm ▸ commCF C.prim.cls.div.base basic) (fun eq=>eq.symm ▸ commCF C.prim.cls.div.base zneg)
end Peanlib.PythagoreanPA
#print axioms Peanlib.PythagoreanPA.diffAbsSplit
#print axioms Peanlib.PythagoreanPA.parameterTripleCF
#print axioms Peanlib.PythagoreanPA.fullClassificationCF
