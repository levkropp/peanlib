import PythagoreanDivSupport
import QuadSemantic
namespace Peanlib.PythagoreanPA
open Peanlib.Compare Peanlib.CheckedQuad.Signed
structure ClassCert : Prop where
 div : DivCert
 assoc : ∀ ap an bp bn cp cn:Nat, Eqv (rawMul (rawMul ⟨ap,an⟩ ⟨bp,bn⟩) ⟨cp,cn⟩) (rawMul ⟨ap,an⟩ (rawMul ⟨bp,bn⟩ ⟨cp,cn⟩))
 one : ∀ ap an:Nat, Eqv (rawMul (natCode 1) ⟨ap,an⟩) ⟨ap,an⟩
 gcdZero : ∀ a,NGcd 0 a a

def sqPow (a:Int) := Int.pow a 2
def Classified (a b:Int) : Prop := ∃ k m n:Int,
 (a=k*(sqPow m-sqPow n) ∧ b=k*(2*m*n) ∨ a=k*(2*m*n) ∧ b=k*(sqPow m-sqPow n)) ∧ Int.gcd m n=1
def Primitive (a b:Int) : Prop := ∃ m n:Int,
 (a=sqPow m-sqPow n ∧ b=2*m*n ∨ a=2*m*n ∧ b=sqPow m-sqPow n) ∧ Int.gcd m n=1 ∧ (m%2=0∧n%2=1∨m%2=1∧n%2=0)

theorem mulAssocCF (C:ClassCert) (a b c:Int) : (a*b)*c=a*(b*c) := by
 have e:=C.assoc (encode a).pos (encode a).neg (encode b).pos (encode b).neg (encode c).pos (encode c).neg
 have h1:=mul_correct (rawMul (encode a) (encode b)) (encode c) (mul_correct _ _ (decode_encode a) (decode_encode b)) (decode_encode c)
 have h2:=mul_correct (encode a) (rawMul (encode b) (encode c)) (decode_encode a) (mul_correct _ _ (decode_encode b) (decode_encode c))
 exact (eqBridge _ _ h1 h2).mp e
theorem oneMulCF (C:ClassCert) (a:Int) : 1*a=a := by
 have e:=C.one (encode a).pos (encode a).neg
 exact (eqBridge _ _ (mul_correct _ _ (natCode_correct 1) (decode_encode a)) (decode_encode a)).mp e
theorem mulClassCF (C:ClassCert) {a b:Int} (k:Int) (h:Classified a b) : Classified (k*a) (k*b) := by
 obtain ⟨l,m,n,h,hg⟩:=h
 refine ⟨k*l,m,n,?_,hg⟩
 cases h with
 | inl h =>
   exact Or.inl ⟨(congrArg (k*·) h.1).trans (mulAssocCF C _ _ _).symm,(congrArg (k*·) h.2).trans (mulAssocCF C _ _ _).symm⟩
 | inr h =>
   exact Or.inr ⟨(congrArg (k*·) h.1).trans (mulAssocCF C _ _ _).symm,(congrArg (k*·) h.2).trans (mulAssocCF C _ _ _).symm⟩
theorem primitiveToClassCF (C:ClassCert) {a b:Int} (h:Primitive a b) : Classified a b := by
 obtain ⟨m,n,h,hg,_⟩:=h
 refine ⟨1,m,n,?_,hg⟩
 cases h with
 | inl h => exact Or.inl ⟨h.1.trans (oneMulCF C _).symm,h.2.trans (oneMulCF C _).symm⟩
 | inr h => exact Or.inr ⟨h.1.trans (oneMulCF C _).symm,h.2.trans (oneMulCF C _).symm⟩
theorem mulDivExactNat (a:Int) (g:Nat) (h:g∣a.natAbs) : Int.ofNat g*(a/Int.ofNat g)=a := by
 cases g with
 | zero =>
   obtain ⟨k,e⟩:=h
   have hz:=absZero a (e.trans (Nat.zero_mul _))
   rw [hz]
   rfl
 | succ g =>
   have e:=absDivExact a g.succ (Nat.succ_pos _) h
   cases a with
   | ofNat a => exact congrArg Int.ofNat e
   | negSucc a => exact congrArg Int.negOfNat e
theorem normPrimitiveToClassCF (C:ClassCert) {a b:Int} (h:Primitive (a/Int.ofNat (Int.gcd a b)) (b/Int.ofNat (Int.gcd a b))) : Classified a b := by
 let g:=Int.gcd a b
 have hg:greatest a.natAbs b.natAbs g:=(greatestIff _ _ _).mpr rfl
 have e:=mulClassCF C (Int.ofNat g) (primitiveToClassCF C h)
 rw [mulDivExactNat a g hg.1,mulDivExactNat b g hg.2.1] at e
 exact e
theorem primitiveZeroLeftCF (C:ClassCert) {a b:Int} (hc:Int.gcd a b=1) (ha:a=0) : Primitive a b := by
 subst a
 have hg: b.natAbs=Nat.gcd 0 b.natAbs := (nGcdIff _ _ _).mp (C.gcdZero _)
 have e: b.natAbs=1 := hg.trans hc
 cases b with
 | ofNat b =>
   change b=1 at e
   subst b
   exact ⟨1,0,Or.inr ⟨rfl,rfl⟩,rfl,Or.inr ⟨rfl,rfl⟩⟩
 | negSucc b =>
   change b+1=1 at e
   have h:b=0:=Nat.succ.inj e
   subst b
   exact ⟨0,1,Or.inr ⟨rfl,rfl⟩,rfl,Or.inl ⟨rfl,rfl⟩⟩
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let env ← getEnv
 for (n,clean) in [(``PythagoreanTriple.IsClassified,``Classified),(``PythagoreanTriple.IsPrimitiveClassified,``Primitive)] do
   unless (← collectAxioms clean).isEmpty do throwError "classification normalization leaks axioms {clean}"
end Peanlib.PythagoreanPA
#print axioms Peanlib.PythagoreanPA.Classified
#print axioms Peanlib.PythagoreanPA.Primitive
#print axioms Peanlib.PythagoreanPA.mulAssocCF
#print axioms Peanlib.PythagoreanPA.mulClassCF
#print axioms Peanlib.PythagoreanPA.primitiveToClassCF
#print axioms Peanlib.PythagoreanPA.normPrimitiveToClassCF
#print axioms Peanlib.PythagoreanPA.primitiveZeroLeftCF
