import FactorView
import Mathlib.NumberTheory.SmoothNumbers
import Lean.Util.CollectAxioms
namespace Peanlib.SmoothFilterPilot
open Peanlib.ScopeListSum
abbrev CleanSmooth (n m:Nat) := m≠0 ∧ ∀ p∈cleanPrimeFactorsList m,p<n
def smoothDec (n m:Nat) : Decidable (CleanSmooth n m) := @instDecidableAnd _ _ inferInstance (@List.decidableBAll Nat (fun p=>p<n) (fun p=>Nat.decLt p n) (cleanPrimeFactorsList m))
def roughDec (n m:Nat) : Decidable (m≠0 ∧ ¬CleanSmooth n m) := @instDecidableAnd _ _ inferInstance (@instDecidableNot _ (smoothDec n m))
def smoothList (N k:Nat) : List Nat := (List.range (N+1)).filter (fun m=>@decide _ (smoothDec k m))
def roughList (N k:Nat) : List Nat := (List.range (N+1)).filter (fun m=>@decide _ (roughDec k m))
end Peanlib.SmoothFilterPilot
