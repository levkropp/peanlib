# Semantic-only Multiset membership equivalence pilot

**Not an exact-source ledger entry or exact coverage increment.** The raw source proposition is the full actual pinned Mathlib theorem type of `Nat.ModEq.multisetSum_zero` in Mathlib.Algebra.BigOperators.ModEq. The source includes all moduli (including zero), all arbitrary multisets of natural numbers, and the universally quantified condition on every member. No specialization is used.

## Source-to-coded interpretation

The raw source is:
```lean
∀ {n : Nat} {s : Multiset Nat},
  (∀ x ∈ s, Nat.ModEq n x 0) → Nat.ModEq n s.sum 0
```

The coded target is the actual first-order PA formula exported as the negative translation of the sum component of task.json. It universally quantifies input code/stride a,b; tally code/stride c,d; finite length n; modulus m; prefix k; and tally value y. Cell(a,b,i,x) is x < 1+(i+1)*b and ∃q, a=q*(1+(i+1)*b)+x. ModRel(m,x,start) is ∃u,v, x+m*u=start+m*v, including m=0. The target says: given initial tally zero, every step adds the uniquely coded input, and every coded input below length n is congruent to zero, every coded prefix tally at k ≤ n is congruent to zero. Every variable in the PA formula is a natural number. Its PA generator is plan-listmod.mjs; this exact certificate additionally bundles beta-append and the analogous product law. The sum projection is named `Peanlib.MultisetSemantic.codedTarget`. The projection and entire standalone stock PA replay are zero-axiom.

Raw-to-coded: given arbitrary natural code parameters, read each concrete beta-cell by remainder, construct the finite list of its first k values, interpret every marked entry premise as the raw modular condition, and apply the raw source proposition as a hypothesis to that list's multiset. The ordinary finite tally computation and uniqueness of beta-cells identify the exact coded result. This does not invoke the source theorem proof.

Coded-to-raw: given the PA sum trace law as hypothesis, eliminate an arbitrary raw quotient multiset to its representative list using stock quotient induction, construct the input/tally tables by the independently PA-proven beta-append law, and apply the coded target to the complete finite fold. Computations of membership and sum on the representative reduce natively. This uses no chosen multiset or bounded special case. Both directions retain the full original universal proposition.

The raw native membership predicate is `Multiset.Mem s a = Quot.liftOn s (fun l => a ∈ l) ...`. Its permutation-invariance proof equates propositions and has a propext dependency. Replacing it by an arbitrary quotient of Boolean membership is not definitionally equal for an arbitrary quotient variable. This is why the source is **semantic-only**, not a current exact normalized theorem.

## Trust and fresh checks

- Original pinned raw type dependencies: exactly propext, independently reconstructed in RawTypeAudit.lean importing only the original Mathlib source module and stock Lean meta APIs.
- Both interpretation directions and the closed equivalence: exactly propext. No Quot.sound, Classical.choice, or sorryAx.
- Actual coded target and PA proof replay: zero axioms.
- FreshSemantic.lean imports the proof afresh, compares actual source proposition against the stored raw proposition via Kernel.isDefEq, checks the entire Iff type against exact raw source proposition and coded target, checks a raw typed let via Kernel.check, reports raw/equivalence/coded dependency sets, and verifies the original source theorem does not occur transitively in the proof body.
- Original source proof is used nowhere. Only its proposition type is read. The raw-to-coded direction assumes the raw statement, not its proof constant.
- All artifact hashes are in semantic-evidence.json; task/proof/replay hashes are the original PA evidence hashes as well.

## Reproduce with stock Lean 4.33.1

Run on a stock Lean environment with Mathlib pinned to 0df444a360eaa60ab8c11dca51a86af692955474 and its existing build dependencies available:

```powershell
./verify-stock.ps1 -MathlibWorkspace C:/path/to/mathlib-workspace
```

The script first checks SHA256 hashes, pinned revision, and Lean version; runs Replay without Mathlib imports; independently audits the original raw source type; compiles the minimal clean bridge modules; and performs fresh equivalence checks. The PA proof JSON and generator are included for independent Peanis checking. Use the existing stock Peanis checker, not slean. The generator uses the Peanlib tools folder relative to its original survey location; copy it under survey/fin-functions or adjust relative module paths when regenerating. The frozen task/proof/Replay are independently reproducible without regenerating planner syntax.


The independent fresh source-exclusion traversal explicitly includes stored theorem and opaque values via Lean ConstantInfo.value? true, rather than the default definition-only accessor. It also traverses both the equivalence type and proof expression.
