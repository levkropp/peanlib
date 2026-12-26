import JacobiNative
-- Isolated source-shape probe only.
def syntheticJacobiSym (a : Int) (b : Nat) : Int :=
  (b.primeFactorsList.pmap (fun p pp=>@legendreSym p ⟨pp⟩ a)
    (fun _ pf=>Nat.prime_of_mem_primeFactorsList pf)).prod
namespace Peanlib.JacobiSemantic
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.ZModBridge Peanlib.ZModExtBridge Peanlib.QuadraticHost Peanlib.QRNative Peanlib.LegendreGateway Peanlib.JacobiNative
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
set_option linter.style.haveILetI false
theorem rawListProduct (a : Nat) (l : List Nat) (hp : ∀ p∈l, factorPrime p) :
    decode3 (prodNat (l.map (signCode a))) =
       (l.pmap (fun p pp=>@legendreSym p ⟨pp⟩ (Int.ofNat a)) hp).prod := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have pp : factorPrime p := hp p (.head l)
    letI : Fact (factorPrime p) := ⟨pp⟩
    change decode3 (signCode a p * prodNat (l.map (signCode a))) =
      Int.mul (@legendreSym p ⟨pp⟩ (Int.ofNat a))
        ((l.pmap (fun q hq=>@legendreSym q ⟨hq⟩ (Int.ofNat a)) (fun q hq=>hp q (.tail p hq))).prod)
    rw [decodeMul, decodeSign a p pp, semantic_character p (Int.ofNat a), ih _]

theorem rawJacobiCode (a b : Nat) (hb : b≠0) : decode3 (jacobiCode a b)=syntheticJacobiSym (Int.ofNat a) b := by
  unfold jacobiCode syntheticJacobiSym
  have hprod : (cleanPrimeFactorsList b).prod=b := factorProduct hb
  have hpr : ∀ p∈cleanPrimeFactorsList b, Nat.Prime p := fun _ h=>factorMemberPrime h
  have perm := Nat.primeFactorsList_unique hprod hpr
  have mapped := (perm.map (signCode a)).prod_eq
  exact (congrArg decode3 mapped).trans (rawListProduct a b.primeFactorsList (fun _ h=>Nat.prime_of_mem_primeFactorsList h))

theorem oddEquiv (a : Nat) : Odd a ↔ OddN a := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := h
    exact ⟨k,hk.trans (congrArg (fun q=>q+1) (Nat.two_mul k))⟩
  · intro h
    obtain ⟨k,hk⟩ := h
    exact ⟨k,hk.trans (congrArg (fun q=>q+1) (Nat.two_mul k).symm)⟩

def rawTarget : Prop := ∀ (a b:Nat), Odd a→Odd b→
  syntheticJacobiSym (Int.ofNat a) b=(-1)^(a/2*(b/2))*syntheticJacobiSym (Int.ofNat b) a
theorem closedSemanticEquivalence : rawTarget ↔ Peanlib.JacobiNative.codedTarget := by
  constructor
  · intro raw a b ha hb
    rw [rawJacobiCode a b (oddNonzero hb),rawJacobiCode b a (oddNonzero ha)]
    exact raw a b ((oddEquiv a).mpr ha) ((oddEquiv b).mpr hb)
  · intro coded a b ha hb
    rw [←rawJacobiCode a b (oddNonzero ((oddEquiv b).mp hb)),←rawJacobiCode b a (oddNonzero ((oddEquiv a).mp ha))]
    exact coded a b ((oddEquiv a).mp ha) ((oddEquiv b).mp hb)
theorem rawToCoded : rawTarget → Peanlib.JacobiNative.codedTarget := closedSemanticEquivalence.mp
theorem codedToRaw : Peanlib.JacobiNative.codedTarget → rawTarget := closedSemanticEquivalence.mpr
theorem rawProof : rawTarget := codedToRaw Peanlib.JacobiNative.codedProof
end Peanlib.JacobiSemantic
#print axioms Peanlib.JacobiSemantic.rawListProduct
#print axioms Peanlib.JacobiSemantic.rawJacobiCode
#print axioms Peanlib.JacobiSemantic.oddEquiv
#print axioms Peanlib.JacobiSemantic.closedSemanticEquivalence
#print axioms Peanlib.JacobiSemantic.rawToCoded
#print axioms Peanlib.JacobiSemantic.codedToRaw
#print axioms Peanlib.JacobiSemantic.rawProof
