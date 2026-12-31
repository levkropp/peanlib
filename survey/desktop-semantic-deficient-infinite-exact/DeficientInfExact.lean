import InfHost
import DivisorFoldExact
import Lean.Util.CollectAxioms
namespace Peanlib.SemanticUpgrade.DeficientInf
open Peanlib.SemanticUpgrade.DivisorFold Peanlib.Compare

theorem exactDeficient : ¬Finite {n:Nat // cleanDeficient n} := exactGiven Peanlib.DeficientInf.codedInfTarget

theorem exactOddDeficient : ¬Finite {n:Nat // cleanOdd n ∧ cleanDeficient n} := by
  intro fin
  obtain ⟨b,hb⟩:=finiteBound fin
  apply Peanlib.DeficientInf.codedOddInfTarget b
  intro p pp;apply pp;intro hgt hpair;apply hpair;intro hodd hdef
  exact Nat.not_lt_of_ge (hb p ⟨(nOddIff p).mp hodd,codedToDeficientClean p hdef⟩) ((nltIff _ _).mp hgt)

#print axioms Peanlib.DeficientInf.certified
#print axioms Peanlib.DeficientInf.codedInfTarget
#print axioms Peanlib.DeficientInf.codedOddInfTarget
#print axioms exactDeficient
#print axioms exactOddDeficient
end Peanlib.SemanticUpgrade.DeficientInf