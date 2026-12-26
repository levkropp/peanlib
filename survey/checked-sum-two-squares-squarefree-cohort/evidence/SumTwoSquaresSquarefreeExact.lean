import SumTwoSquaresSquarefreeFormal
import SumTwoSquaresDivisorFormal
import SumTwoSquaresRootView
import PrimeSetMembershipView
import Lean.Util.CollectAxioms
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
namespace Peanlib.SumTwoSquaresSquarefreeExact
open Peanlib.Compare Peanlib.QuadraticHost Peanlib.ZModBridge Peanlib.ZModExtBridge Peanlib.SumTwoSquaresRootView Peanlib.ScopeListSum
abbrev cleanPrimeSetMem := Peanlib.PrimeSetView.cleanPrimeSetMem
theorem primeMemIff (n p:Nat) : cleanPrimeSetMem n p ↔ factorPrime p ∧ p∣n ∧ n≠0 :=
  Peanlib.PrimeSetView.cleanPrimeSetMemIff n p
theorem exact_bad_prime {p n : Nat} (hp : cleanPrimeSetMem n p) (hs : cleanSquare n (zneg n (zone n))) :
    p%4≠3 := by
  have f := (primeMemIff n p).mp hp
  intro bad
  exact Peanlib.SumTwoSquaresSquarefreeFormal.exportedNegative (fun l _=>
    l p n (primePAFromValue p f.1) ((nDvdIff p n).mpr f.2.1) (rootTo n hs) ((nModEqIff 4 p 3).mpr bad))
theorem exact_prime_criterion {n : Nat} (hn : cleanSquarefree n) :
    cleanSquare n (zneg n (zone n)) ↔ ∀ q : Nat, cleanPrimeSetMem n q → q%4≠3 := by
  constructor
  · intro hs q hp
    exact exact_bad_prime hp hs
  · intro H
    apply rootFrom n
    intro deny
    exact Peanlib.SumTwoSquaresSquarefreeFormal.exportedNegative (fun _ r=>
      r n (sfToPA hn) (fun q qp qd bad=>
        H q ((primeMemIff n q).mpr ⟨primePAValue q qp,(nDvdIff q n).mp qd,sfNonzero hn⟩) ((nModEqIff 4 q 3).mp bad)) deny)
theorem exact_divisor_criterion {n : Nat} (hn : cleanSquarefree n) :
    cleanSquare n (zneg n (zone n)) ↔ ∀ {q : Nat}, q∣n → q%4≠3 := by
  constructor
  · intro h q hd bad
    exact Peanlib.SumTwoSquaresDivisorFormal.exportedNegative n (sfToPA hn)
      (fun l _ => l (rootTo n h) q ((nDvdIff q n).mpr hd) ((nModEqIff 4 q 3).mpr bad))
  · intro H
    apply rootFrom n
    intro deny
    exact Peanlib.SumTwoSquaresDivisorFormal.exportedNegative n (sfToPA hn)
      (fun _ r=>r (fun q d bad=>H ((nDvdIff q n).mp d) ((nModEqIff 4 q 3).mp bad)) deny)
end Peanlib.SumTwoSquaresSquarefreeExact
#print axioms Peanlib.SumTwoSquaresSquarefreeExact.primeMemIff
#print axioms Peanlib.SumTwoSquaresSquarefreeExact.exact_bad_prime
#print axioms Peanlib.SumTwoSquaresSquarefreeExact.exact_prime_criterion
#print axioms Peanlib.SumTwoSquaresSquarefreeExact.exact_divisor_criterion
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  for (source,proof) in [(`Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one,`Peanlib.SumTwoSquaresSquarefreeExact.exact_bad_prime),(`ZMod.isSquare_neg_one_iff_forall_mem_primeFactors_mod_four_ne_three,`Peanlib.SumTwoSquaresSquarefreeExact.exact_prime_criterion),(`ZMod.isSquare_neg_one_iff',`Peanlib.SumTwoSquaresSquarefreeExact.exact_divisor_criterion)] do
    let s ← getConstInfo source
    let t ← getConstInfo proof
    let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "type mismatch {source}: {s.type} vs {t.type}"
    let ax ← collectAxioms proof
    unless ax.isEmpty do throwError "Axioms {source}: {ax}"
    logInfo m!"exact zero-axiom: {source}"
