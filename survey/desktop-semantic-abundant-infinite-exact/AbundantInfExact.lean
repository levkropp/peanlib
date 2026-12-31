import AbundantInfHost
import DivisorFoldExact
import Lean.Util.CollectAxioms
namespace Peanlib.SemanticUpgrade.AbundantInf
open Peanlib.SemanticUpgrade.DivisorFold Peanlib.Compare

theorem exactEven : ¬Finite {n:Nat // cleanEven n ∧ cleanAbundant n} := by
  intro fin
  obtain ⟨b,hb⟩:=finiteBound fin
  apply Peanlib.AbundantInf.codedEvenInfTarget b
  intro p pp;apply pp;intro hgt hpair;apply hpair;intro heven hab
  exact Nat.not_lt_of_ge (hb p ⟨(nEvenIff p).mp heven,codedToAbundantClean p hab⟩) ((nltIff _ _).mp hgt)

theorem exactOdd : ¬Finite {n:Nat // cleanOdd n ∧ cleanAbundant n} := by
  intro fin
  obtain ⟨b,hb⟩:=finiteBound fin
  apply Peanlib.AbundantInf.codedOddInfTarget b
  intro p pp;apply pp;intro hgt hpair;apply hpair;intro hodd hab
  exact Nat.not_lt_of_ge (hb p ⟨(nOddIff p).mp hodd,codedToAbundantClean p hab⟩) ((nltIff _ _).mp hgt)

#print axioms Peanlib.AbundantInf.certified
#print axioms Peanlib.AbundantInf.codedEvenInfTarget
#print axioms Peanlib.AbundantInf.codedOddInfTarget
#print axioms Peanlib.SemanticUpgrade.DivisorFold.codedToAbundantClean
#print axioms Peanlib.SemanticUpgrade.DivisorFold.finiteBound
#print axioms exactEven
#print axioms exactOdd
end Peanlib.SemanticUpgrade.AbundantInf