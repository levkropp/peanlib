import QRFormalLinks
import QuadraticHost
namespace Peanlib.QRNative
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.ZModBridge Peanlib.ZModExtBridge Peanlib.QuadraticHost
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
abbrev EvenPA (n:Nat) := NEx fun k=>n=k+k
abbrev SquareIff (p q:Nat) := NPair (SquarePA p q → SquarePA q p) (SquarePA q p → SquarePA p q)
abbrev Relation (p q l m:Nat) :=
  NPair (EvenPA (l*m) → SquareIff p q) (SquareIff p q → EvenPA (l*m))
abbrev ReciprocityLaw :=
  ∀ p q:Nat, PrimePA p→PrimePA q→p≠2→q≠2→p≠q→
    NEx fun l=>NEx fun m=>NPair (nQuot p 2 l) (NPair (nQuot q 2 m) (Relation p q l m))
theorem checkedReciprocity : ReciprocityLaw := Peanlib.QRLinks.exportedNegative

theorem squareNatTo (p a:Nat)(hp:0<p)(ha:cleanSquare p (zcast p a)) : SquarePA p a := by
  obtain ⟨r,e⟩ := ha
  intro reject
  have h : zcast p (r.val*r.val)=zcast p a := (mulVals p hp r r).trans e.symm
  exact reject r.val ((nModEqIff _ _ _).mpr (castEq.mp h))
theorem squareNatFrom (p a:Nat)(hp:0<p)(ha:SquarePA p a) : cleanSquare p (zcast p a) := by
  apply squareStable p hp (zcast p a)
  intro reject
  apply ha
  intro r hr
  have h : zcast p (r*r)=zcast p a := castEq.mpr ((nModEqIff _ _ _).mp hr)
  exact reject ⟨zcast p r,h.symm.trans (zcastProduct p r r hp)⟩

theorem relation (p q:Nat) [hp:Fact (factorPrime p)] [hq:Fact (factorPrime q)]
    (hp2:p≠2)(hq2:q≠2)(hpq:p≠q) : Relation p q (p/2) (q/2) := by
  intro reject
  apply checkedReciprocity p q (primePAFromValue _ hp.out) (primePAFromValue _ hq.out) hp2 hq2 hpq
  intro l hl;apply hl;intro m hm;apply hm
  intro hl rest;apply rest;intro hm rel
  have eL:l=p/2 := (ndivIff _ _ _).mp hl
  have eM:m=q/2 := (ndivIff _ _ _).mp hm
  cases eL;cases eM
  exact rel reject

theorem squareParity (p q:Nat) [hp:Fact (factorPrime p)] [hq:Fact (factorPrime q)]
    (hp2:p≠2)(hq2:q≠2)(hpq:p≠q) :
    twiceNat (p/2*(q/2)) ↔ (cleanSquare p (zcast p q) ↔ cleanSquare q (zcast q p)) := by
  have pp:0<p := Nat.lt_trans (Nat.zero_lt_succ _) (factorPrimeLower _ hp.out)
  have qp:0<q := Nat.lt_trans (Nat.zero_lt_succ _) (factorPrimeLower _ hq.out)
  constructor
  · intro he
    constructor
    · intro hs
      apply squareNatFrom q p qp
      intro reject
      apply relation p q hp2 hq2 hpq
      intro forward _
      apply forward ((nEvenIff _).mpr he)
      intro pq _
      exact pq (squareNatTo p q pp hs) reject
    · intro hs
      apply squareNatFrom p q pp
      intro reject
      apply relation p q hp2 hq2 hpq
      intro forward _
      apply forward ((nEvenIff _).mpr he)
      intro _ qp
      exact qp (squareNatTo q p (Nat.lt_trans (Nat.zero_lt_succ _) (factorPrimeLower _ hq.out)) hs) reject
  · intro hs
    apply (nEvenIff _).mp
    intro reject
    apply relation p q hp2 hq2 hpq
    intro _ backward
    apply backward
    · intro rejectIff
      exact rejectIff (fun h=>squareNatTo q p qp (hs.mp (squareNatFrom p q pp h)))
        (fun h=>squareNatTo p q pp (hs.mpr (squareNatFrom q p qp h)))
    · exact reject
end Peanlib.QRNative
#print axioms Peanlib.QRNative.checkedReciprocity
#print axioms Peanlib.QRNative.squareNatTo
#print axioms Peanlib.QRNative.squareNatFrom
#print axioms Peanlib.QRNative.relation
#print axioms Peanlib.QRNative.squareParity
