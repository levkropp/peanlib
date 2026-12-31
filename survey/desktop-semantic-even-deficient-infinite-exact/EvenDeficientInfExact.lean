import EvenDefHost
import DivisorFoldExact
import Lean.Util.CollectAxioms
namespace Peanlib.SemanticUpgrade.EvenDeficientInf
open Peanlib.SemanticUpgrade.DivisorFold Peanlib.Compare

theorem exact : ¬Finite {n:Nat // cleanEven n ∧ cleanDeficient n} := by
  intro fin
  obtain ⟨b,hb⟩:=finiteBound fin
  apply Peanlib.EvenDefInf.codedEvenInfTarget b
  intro p pp;apply pp;intro hgt hpair;apply hpair;intro heven hdef
  exact Nat.not_lt_of_ge (hb p ⟨(nEvenIff p).mp heven,codedToDeficientClean p hdef⟩) ((nltIff _ _).mp hgt)

#print axioms Peanlib.EvenDefInf.certified
#print axioms Peanlib.EvenDefInf.codedEvenInfTarget
#print axioms Peanlib.SemanticUpgrade.DivisorFold.codedToDeficientClean
#print axioms Peanlib.SemanticUpgrade.DivisorFold.finiteBound
#print axioms exact
end Peanlib.SemanticUpgrade.EvenDeficientInf