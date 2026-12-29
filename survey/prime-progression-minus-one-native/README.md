# Prime progression count native references (noncredit infrastructure)

Machine-checked PA proof references for primes in the three −1 residue classes modulo 3, 4 and 6. The exact closed arithmetic target states that every natural requested count t is attained by some finite prefix L, using the complete Gödel beta-coded count graph of primes p<L in the given class. Its accepted Peanis v0.0.3 receipt and independent official stock Lean 4.33.1 Replay.lean are under count-receipt/. The independent canonical beta_append receipt under append-receipt/ uses the same source/task/proof as the historical beta append artifact, reverified with checked stock Peanis v0.0.3.

Reusable native Lean exports in host/ProgressionNative.lean:

- `Peanlib.PrimeProgressionNative.count_mod_three_two_surjective`
- `Peanlib.PrimeProgressionNative.count_mod_four_three_surjective`
- `Peanlib.PrimeProgressionNative.count_mod_six_five_surjective`

Each states the literal specialized `Function.Surjective (Nat.count (fun p => p.Prime ∧ p ≡ r [MOD m]))`, with (m,r) = (3,2),(4,3),(6,5). The matching zero-axiom PA export references are `coded3`, `coded4`, `coded6`, and `codedAll`. The `equiv3`, `equiv4`, `equiv6` theorems transport both directions. Independent host interpretation of the exact balanced modular congruence relation and exact recursive beta count graph is in ProgressionGraph.lean, using explicit `AppendLaw` only for witness realization; its comparator never assumes the closed surjectivity result.

FreshNative.lean independently elaborates the complete literal native specialized propositions, stock-kernel-checks their typed assignments and exact iff assignments, checks through both types and all opaque bodies that no original general Dirichlet or previously credited +1 progression theorem is a dependency, checks the actual checked PA count export and verification reachable from native proof, and verifies the independent beta append root. The PA proofs and all coded exports have zero axioms; native graph interpretation, equivalences and specialized native proofs use exactly the standard Lean host axioms [propext, Classical.choice, Quot.sound]. No sorry or additional axiom. All six named stock replay declarations in each accepted receipt were independently accepted.

Pinned Mathlib source scan found only general Dirichlet statements with arbitrary coprime modulus/residue and earlier +1 specialization; there is no dedicated original Mathlib theorem corresponding exactly to these three specialized count-surjectivity statements. Hence this is **noncredit reusable infrastructure**, no exact or semantic source-ledger credit, and emphatically not the generic Dirichlet theorem or a novelty claim.

To reproduce using pinned Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474 and Lean 4.33.1, set LEAN_PATH for its built packages then run check-stock.ps1. No compiled objects are in this source package. Exact accepted proof files are copied unchanged; host/Replay.lean is the canonical checked beta append replay, and host/CountReplay.lean is the exact count receipt replay body (same whole stock checked kernel prelude, namespace Replay renamed to CountReplay). 

