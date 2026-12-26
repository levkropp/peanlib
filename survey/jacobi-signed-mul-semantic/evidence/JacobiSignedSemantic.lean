import JacobiSignedNative
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
namespace Peanlib.JacobiSignedSemantic
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.ZModBridge Peanlib.ZModExtBridge Peanlib.QuadraticHost Peanlib.QRNative Peanlib.LegendreGateway Peanlib.JacobiNative Peanlib.LegendreSignedNative Peanlib.JacobiSignedNative
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
set_option linter.style.haveILetI false
theorem rawListProduct (a : Int) (l : List Nat) (hp : ∀ p∈l, factorPrime p) :
    decode3 (prodNat (l.map (fun p=>code p a))) =
       (l.pmap (fun p pp=>@legendreSym p ⟨pp⟩ a) hp).prod := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have pp : factorPrime p := hp p (.head l)
    letI : Fact (factorPrime p) := ⟨pp⟩
    change decode3 (code p a * prodNat (l.map (fun p=>code p a))) =
      Int.mul (@legendreSym p ⟨pp⟩ a)
        ((l.pmap (fun q hq=>@legendreSym q ⟨hq⟩ a) (fun q hq=>hp q (.tail p hq))).prod)
    rw [decodeMul, codeDecode p pp a, semantic_character p a, ih _]

theorem rawJacobiCode (a : Int) (b : Nat) : decode3 (signedJacobiCode a b)=jacobiSym a b := by
  by_cases hb : b=0
  · rw [hb]
    simp only [signedJacobiCode,cleanFactorsZero,List.map_nil,jacobiSym.zero_right] <;> rfl
  · unfold signedJacobiCode jacobiSym
    have hprod : (cleanPrimeFactorsList b).prod=b := factorProduct hb
    have hpr : ∀ p∈cleanPrimeFactorsList b, Nat.Prime p := fun _ h=>factorMemberPrime h
    have perm := Nat.primeFactorsList_unique hprod hpr
    have mapped := (perm.map (fun p=>code p a)).prod_eq
    exact (congrArg decode3 mapped).trans (rawListProduct a b.primeFactorsList (fun _ h=>Nat.prime_of_mem_primeFactorsList h))
def rawTarget : Prop := ∀ (a b:Int) (n:Nat), jacobiSym (a*b) n=jacobiSym a n * jacobiSym b n
theorem closedSemanticEquivalence : rawTarget ↔ Peanlib.JacobiSignedNative.codedTarget := by
  constructor
  · intro raw a b n
    rw [rawJacobiCode (Int.mul a b) n,rawJacobiCode a n,rawJacobiCode b n]
    exact raw a b n
  · intro coded a b n
    rw [←rawJacobiCode (a*b) n,←rawJacobiCode a n,←rawJacobiCode b n]
    exact coded a b n
theorem rawToCoded : rawTarget → Peanlib.JacobiSignedNative.codedTarget := closedSemanticEquivalence.mp
theorem codedToRaw : Peanlib.JacobiSignedNative.codedTarget → rawTarget := closedSemanticEquivalence.mpr
theorem rawProof : rawTarget := codedToRaw Peanlib.JacobiSignedNative.codedProof
end Peanlib.JacobiSignedSemantic
#print axioms Peanlib.JacobiSignedSemantic.rawListProduct
#print axioms Peanlib.JacobiSignedSemantic.rawJacobiCode
#print axioms Peanlib.JacobiSignedSemantic.closedSemanticEquivalence
#print axioms Peanlib.JacobiSignedSemantic.rawToCoded
#print axioms Peanlib.JacobiSignedSemantic.codedToRaw
#print axioms Peanlib.JacobiSignedSemantic.rawProof
