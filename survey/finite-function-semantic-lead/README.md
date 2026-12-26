# Semantic-only arbitrary finite function equality pilot

**Not an exact-source ledger entry and no exact coverage increment.** The complete original pinned Mathlib source proposition is `Fin.accumulate_injective` in Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem. The source has all natural domain and codomain sizes n,m with n≤m, and all actual arbitrary functions `Fin n → Nat`. Its conclusion is equality of those functions, not merely another bound or a specialization.

## Exact source and interpretation

Original full source type:
```lean
∀ {n m : Nat}, n ≤ m → Function.Injective (Fin.accumulate n m)
```
Native `Fin.accumulate n m` is an additive homomorphism whose scalar output at index i is the sum over all domain indices at least i. The source conclusion is equality of the two input functions from equality of the two output functions.

The coded target is the first-order negative translation named `Peanlib.FiniteFunctionSemantic.CodedInject`, with all variables natural numbers. It universally quantifies four arbitrary beta input/output tables (input F, output F, input G, output G), each with natural code and stride; plus domain n and codomain m. For each input/output pair it imposes three trace laws:

1. For every input index i<n such that i+1<m, the output cell at i equals the input cell at i plus the next output cell.
2. For every i<n where i+1=m, the output cell at i equals the input cell (last boundary).
3. Every output cell with n≤i<m is zero.

Given n≤m and pointwise equality of the full output tables over all i<m (not equality of code numbers), the target concludes pointwise equality of all input table entries over i<n. Equality is therefore arithmetic equality of decoded cell values. The PA proof compares adjacent output cells and cancels the shared next tail, or uses the last boundary. Ordinary beta-table and tail sum proof components from the existing verified Fin sum cohort are bundled with the injection proof in task.json. PA generator plan-function-semantic.mjs assembles the exact two-component formula from plan-sum.mjs and the new PA coded injection proof; no input Fin function or concrete values are selected.

Raw-to-coded: read the arbitrary beta cells by remainder and define the actual full finite functions `Fin n → Nat`. By independent backward induction on the gap to n, the three supplied arithmetic trace laws uniquely identify every coded tail output with the actual clean arithmetic tail sum. Native Mathlib accumulate scalar outputs definitionally reduce to the clean finite fold. Pointwise equality of all coded outputs gives equality of the two raw output functions by host funext; the raw source proposition is assumed as a hypothesis and applied to the two decoded functions; its resulting input function equality yields equality at every input cell. No source theorem proof is used.

Coded-to-raw: the given arbitrary raw functions and their computed tail sums are encoded by the independently PA-proven beta append theorem. Their traces satisfy the complete three-part recurrence through the already PA-certified finite tail sum recursion and zero law. Equality of the raw output functions supplies arithmetic output-point equality. Applying the given coded target yields pointwise input equality; host function extensionality gives equality of the actual raw input functions. There is no restriction to a selected function, no extra arithmetic premise, and no claim that beta codes themselves must be identical.

## Trust and independent fresh checks

- Raw source-type dependencies are independently reconstructed by RawTypeAudit.lean from the pinned Mathlib module: propext, Classical.choice, Quot.sound (proof fields in the native wrapper and finite enumeration).
- Both raw-to-coded and coded-to-raw interpretation directions and the closed full equivalence have exactly the same disclosed host dependencies: propext, Classical.choice, Quot.sound. Host function extensionality uses quotient soundness as part of source-level recovery. No sorryAx or additional assumptions.
- Every beta-read, arithmetic tail graph realization, and backward trace decoding lemma is separately zero-axiom. The actual CodedInject target projection and all standalone PA replay declarations have zero axioms.
- FreshSemantic.lean reconstructs the exact original raw source proposition and uses Kernel.isDefEq and Kernel.check on the complete equivalence typed against its actual raw source and coded target. It also verifies absence of the original source theorem proof transitively, reports raw/equivalence/coded dependency arrays, and rejects unexpected dependencies.
- This semantic-equivalence evidence is intentionally separate from exact raw/normalized source coverage. The raw theorem proof does not meet that stricter zero-axiom source-level requirement. Its PA counterpart nevertheless has a genuine checked proof and a complete separately checked interpretation.

## Reproduce

With stock Lean 4.33.1 and Mathlib pinned to 0df444a360eaa60ab8c11dca51a86af692955474 (local package build available), run:

```powershell
./verify-stock.ps1 -MathlibWorkspace C:/path/to/mathlib-workspace
```

The script checks artifact SHA256 hashes and pin; runs the standalone PA replay without Mathlib imports; independently checks the actual raw source type; compiles clean realization and interpretation files; and imports the equivalence afresh for full kernel and transitive-source-proof checks. Metadata and checker evidence include exact PA task/proof/replay hashes and the full arithmetic formula. The frozen PA proof files are independently reproducible. The generators use relative Peanlib tools paths from their original survey/fin-functions location and write plans under .work/fin-functions; when regenerating, use that original location or adjust imports. The current generator expects the existing plan-sum.mjs to have generated .work/fin-functions/plans-sum.json first. Use stock Lean/Peanis, not slean.


The independent fresh source-exclusion traversal explicitly includes stored theorem and opaque values via Lean ConstantInfo.value? true, rather than the default definition-only accessor. It also traverses both the equivalence type and proof expression.
