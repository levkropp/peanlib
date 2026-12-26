# Prime progression: elementary first-order PA derivation

Actual target: `Nat.exists_prime_gt_modEq_one`, for all natural k > 0 and all natural n, asserting some prime p > n with p congruent to 1 modulo k. This is not a specialization of the theorem and no original Mathlib theorem is used as a proof dependency.

## Proof construction

Choose f = n!, R = 2^k, W = 2^R, and a = k*f*(W+1). For distinct prime divisors of k, consider the products A and B of a^(k/product(S))-1 over even and odd subsets S respectively. Encode their computation by finite first-order PA beta tables, avoiding any set/sequence object in the arithmetic statement. The cell at prefix i and divisor d of k stores six natural coordinates: even/odd factor product, even/odd exponent sum, and even/odd factor count. When the next eligible prime r divides d, the recursion combines the previous d and d/r cells in opposite parity, with multiplication for products and addition for sums and counts. Otherwise the cell is copied. Checked PA induction constructs a full row/history and proves pointwise access, uniqueness and recurrence.

The even exponent sum strictly exceeds the odd exponent sum; the number of factors is bounded by 2^k. Since a is sufficiently large, checked arithmetic growth inequalities force A > B. For every prime p dividing either product, p divides a^k-1 and does not divide a or k. Its least positive power period o divides k. For an exponent e dividing k, p divides a^e-1 precisely when o divides e; furthermore the p-adic valuation of a^e-1 is constant over such e that are multiples of o. The latter follows from a checked geometric quotient and prime-power divisibility invariant.

If no p has period k, choose a prime q dividing k/o. Pair the two parity branches at the q step; the p-valuations agree for every such prime and thereafter. Checked factorization uniqueness of positive natural numbers entails A = B, contradicting strict growth. Thus a prime p with exact period k exists and p <= a^k-1. The checked first-order FLT and least-period divisor law imply k divides p-1, and f divides a so such p cannot be <= n. This is a finite arithmetic proof, not a cyclotomic, analytic, or host-language set proof.

The pure PA statement explicitly includes the finite witness bound and the power and factorial existence graph premises. `NatPrimeProgressExact.lean` realizes those graphs in stock Lean, uses constructive bounded search to extract the PA witness, and proves the clean natural-primality formulation. The standard raw source type is separately compared using actual kernel definitional equality and typed assignment; raw type dependencies, transitive opaque-inclusive source-proof exclusion, and zero-axiom proof diagnostics are recorded in the normal packet evidence.

## Reproduction

Only released Peanis and stock Lean 4.33.1 are used. The PA task and linked proof are immutable evidence; use the same pinned stock validation command as other exact-source packets. To regenerate the planner from repository root, run `prepare-primitive-progression-helpers.mjs` and then `plan-nat-primeprogress-exact.mjs` from this cohort. The preparatory script verifies and copies published checked prime cyclicity and FLT helper sources. All local first-order proof generator stages are included in this cohort. The valuation and factorization helper sources are already tracked under `survey/nat-factorization-range-product-exact/` and `survey/nat-valuation-more/`. The factorization extension script retains the original published scalar factorization uniqueness construction with only relative import path adaptation and unused imports removed.

Task ID: `natprimeprogress_9e3b7a9507e83fc7`.
Expanded planner SHA-256: `9238aa330f24bdfd9ca9862d97384f0a268e784aa594d82a5c30fa0d9f00e446`.

Intermediate PA stages do not contribute any Mathlib source count. The complete source gate is the only credited theorem.

## Checked implication DAG

The ordinary monolithic released checker accepted the full PA task. Ordinary duplicate verification of its 5.31 MB linked proof remained pre-emission, so the reproducible checked DAG proves the identical complete PA statement via smaller independently verified conditional receipts. The candidate monolithic proof is deliberately not counted or packaged as a second proof. The preserved `expected-full-task.json` is its exact full statement.

The original checked split generator `primitive-split-stage-v2.mjs` produces ten implication components. The V3 compact generator preserves those task bytes while removing unused antecedents, but the actual official 4 GiB stock-checker memory limit prevented verified receipts for two large valuation components. The `primitive-split-stage-v7cancel.mjs` names scaling and cancellation base/step inductions. Its cancellation branch and final formulas retain exactly the original cancellation conclusion. For scaling, a legacy verifier run on the large direct induction approached the machine memory limit and was stopped. The final `primitive-split-stage-v8projected.mjs` instead projects the exact six-coordinate beta history to the first two products via `PCell(H,G,i,d,x,y) := exists t, Cell(H,G,i,d,pair(x,pair(y,t)))`. Independently PA-proved projection laws recover base, step, uniqueness and positivity from the same actual history. The valuation induction then needs only those two product coordinates per row, and the full original six-coordinate scaling conclusion is recovered by explicit witnesses of the remaining tail. Every original fully discharged PA conclusion is unchanged, and all non-scaling V7 task and draft bytes are unchanged. `split-input-manifest.json` retains each actually selected task SHA-256, draft proof SHA-256, selected generator version, and exact dependency names. The six previously stock-verified prerequisite receipts are retained as components, not independently counted Mathlib source ports. All PA formula ASTs and actual linked proof bytes are retained under `composed/`.

`primitive-split-render.py` takes the prior immutable receipt directory, checked component directory, cut manifest, output location, and the preserved full task; it independently matches complete antecedent ASTs and the terminal fully discharged target. It copies the existing exact receipt bytes, only renames replay command namespaces against the byte-identical Peanis shared stock kernel, and constructs the unconditional derivation with `Derives.app`. `primitive-compile-composed.py` rechecks each linked component, the pinned legacy helper, and the complete formal derivation from stock Lean 4.33.1. The formal source proves `PrimitiveFormal.fullDerivation : Derives .pa [] fullTarget`, `fullTargetExact` by structural equality to the independently rendered original task, `fullPA`, and `exportedNegative` without axioms. The native `PrimitiveExact.lean` and a separate `FreshPrimitiveExact.lean` then verify the actual original Mathlib declaration and all raw type dependencies. See the packet's actual logs and component manifest for concrete proof bytes and gate outcomes.


For a direct independent stock recompilation after publication, run from repository root:

```sh
python survey/fin-functions-v137/primitive-compile-composed.py survey/fin-functions-v137/composed .work/prime-progression-rebuild --lean lean --jobs 2 --memory-mib 8192
```

To regenerate the original draft components, the six earlier proof receipts are available verbatim in `composed/<external key>/`; copy them to `.work/primitive-progression-stage/<id>/` using `split-input-manifest.json`'s external mapping. Run the pinned helper preparation script, then the V2, V7 and V8 split generators. The portable verifier checks exact selected draft hashes and requires the explicitly chosen official checked V3 or older legacy stock receipt path; it never silently substitutes a provider or overwrites prior evidence. The original conditional receipt task is not the final claim: only `PrimitiveFormal.fullTarget` with no remaining assumptions is used by the native proof.


