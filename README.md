# Peanlib

**Reusable proofs in first-order Peano arithmetic, with standalone Lean verification.**

Every Peanlib theorem has a PA certificate and a standalone Lean proof. The checker is [Peanis v0.0.1](https://github.com/levkropp/peanis/tree/eeb77c79c5cb80abfa709301af9cc02f0c346081). Find a lemma, specialize it, link the proof dependencies and check the result against an immutable task. The PA checker has no Mathlib dependency. The optional Mathlib comparison consumes the checked results in a separate direction.

[Coverage map](docs/index.html) · [Library explorer](docs/library.html) · [Guide](docs/guide.html) · [MCP reference](docs/mcp.html) · [Proof agent instructions](AGENTS.md)

## Check one proof now

Install Lean 4.33.1 and run this from the repository root. No Lake build, Peanis checkout, network access or additional package is needed for the standalone file.

```sh
lean replays/nat_dist_triangle_inequality.lean
```

The replay contains the target and certificate, the released Peanis checker, the relevant Lean metatheory and an additional [PA audit](tools/PA.lean.inc). A successful run reports six declarations with zero axiom dependencies.

| Lean declaration | What it establishes |
| --- | --- |
| `Replay.verified` | The Peanis checker accepts this exact certificate and target under `.pa`. |
| `Replay.paProof` | The target is closed, first-order and derivable from no hypotheses in the PA calculus. |
| `Replay.paSound` | The target holds in the checker’s negative interpretation in every environment. |
| `Replay.paConsistent` | In Lean, falsehood has no derivation in this calculus. |
| `Replay.exportedNegative` | An unconditional Lean proof of the negative translation. |
| `Replay.exported` | The ordinary statement, sometimes with a visible argument `∀ P : Prop, P ∨ ¬P`. |

Lean proves consistency **externally**. The claim is relative to the Lean kernel and the specified calculus. PA does not certify its own consistency here. An axiom-free proof of an implication may still take an explicit premise. Read `ordinaryExportPremise` in the JSON evidence. No proof uses `Classical.choice`, an admitted result or a native decision oracle.

Peanis also accepts ACA₀ derivations. Peanlib rejects ACA₀ tasks and submissions. If a first-order result starts in ACA₀, use the released conservation operation separately, then supply a verified PA certificate with its own PA pin.

## Explore the library

### Optional faster stock verifier (v0.0.2)

Existing receipts stay pinned to Peanis v0.0.1. An independently tested stock-only
[Peanis v0.0.2](https://github.com/levkropp/peanis/releases/tag/v0.0.2)
provides a faster certificate-specific proof producer, preserving all six legacy
theorem types. Build that separate exact release 5ec2bb3e7d589dc418d246a1c425bdadf5f21fb0
checkout with official Lean 4.33.1, and set PEANIS_FAST_ROOT to it to opt in
for larger new PA submissions. Keep PEANIS_ROOT (or the normal sibling checkout)
at the existing v0.0.1 pin for historical evidence and the trial service. Default
verification stays unchanged. The new explicit receipt schema peanis/checked-pa/v1
records its true checker revision; the independently compiled standalone Lean
proof and fresh exact Mathlib source bridge are still required. Small or unsupported
proofs use the original checker. Compound module assembly keeps its legacy
receipt layout (checked-stock receipts are portable standalone proofs). No
native CakeML or slean result is authorized by
this setting.

For the separate stock [v0.0.3 combined release](https://github.com/levkropp/peanis/releases/tag/v0.0.3),
build exact revision 0635186e36a48abecdb8b6631ecef31db10b353a and set
PEANIS_FAST_ROOT_V3 while retaining PEANIS_FAST_ROOT for v0.0.2.
The combined producer reads the task/proof once and returns the same
linked stock verification report plus the unchanged self-contained
standalone source. Independent official stock replay is still mandatory.
The receipt records its actual checker revision and the
verify-emit-checked producer command. Replaying records selects the
historical version explicitly; an unavailable checker pin fails closed.

<!-- progress:start -->
**1104 standalone PA library lemmas** · 58 predicate templates · **11794 verified Mathlib source types** (626 canonical + 11168 supplementary exact ports).

Within the frozen pinned source inventory v2 (extended policy; v1 historical denominator 202064), 11794 / 221667 indexed possible theorem slots gives a conservative floor of **5.32059%**. The canonical grammar has 626 exact matches (620 distinct pinned formulas). The scanner recognizes 648 arithmetic targets. Every source-indexed theorem slot is classified: 598 are first-order statements about Nat outside the current grammar, 220415 require interpretation beyond the current Nat grammar, and 6 names remain unresolved. Classification describes the current inventory grammar, not PA provability.

**6146** verified source ports use axiom-free normalized theorems at definitionally equal original types (139 canonical + 6007 supplementary). 4 PA translations await exact comparison. 1 recognized targets await a PA proof. Only exact matches count toward the percentage.

**193** separately verified PA semantic equivalents; each has a complete original proposition equivalence and zero-axiom PA target, but is excluded from the exact-port percentage.
<!-- progress:end -->

### Evidence-aware research scope

The [landmark tracker](https://levkropp.github.io/peanlib/landmarks.html) separates arithmetic formulation, exact PA proof and documented logical strength for all 100 classic theorems, the Top 500 ranked problems, and limits of first-order arithmetic. See [methodology](survey/landmarks/README.md).


See the [research scope explorer](docs/scope.html) and [scope methodology](survey/SCOPE.md). The first source audit reconciled 257,452 declaration slots (202,064 theorem slots and 55,388 other declarations), with a **42,334-theorem source-only research queue**. The historical v1 elaborated Lean type audit matched all 257,446 resolved declarations, expanding that historical review queue to **54,087 theorem slots**. The versioned v2 scope explorer uses the regenerated source and footprint index. The queue is not a proven PA-eligible denominator. Supplementary exact ports are independently replayed and fresh-imported without axioms; see [scope proofs](survey/scope-proofs/README.md) and [signed/rational proofs](survey/signed-rational/README.md). The generated global coverage above automatically includes supplementary source matches without double-counting canonical ports. `node tools/library.mjs build` refreshes the generated README and website after a successful proof audit; `node tools/progress.mjs --write` refreshes the same output after an independent comparison-ledger change. GitHub Pages publishes the updated docs on each push. The existing exact proof coverage above remains independent of candidate encodings, external equivalences, and local PA certificate checks.

**Separate verified-equivalence research:** [Nat.ModEq.multisetSum_zero](survey/multiset-semantic-lead/README.md)
has a full first-order PA proof and a machine-checked bidirectional
interpretation of the complete original Mathlib multiset proposition.
The coded target and PA replay are axiom-free; the equivalence uses
exactly propext in the stock Lean host. This is a verified semantic
equivalence, not a definitionally exact source port, and adds zero
to the exact-coverage numerator. A second full equivalence,
[Fin.accumulate_injective](survey/finite-function-semantic-lead/README.md),
uses propext, Quot.sound and Classical.choice in the host bridge while
retaining a zero-axiom PA target. The verified equivalents, including the complete
[multinomial cons identity](survey/finite-data/multinomial-multiset-closed-cons-semantic/README.md), are
displayed in a separate automatically validated source explorer tier.


The library includes order and arithmetic, truncated subtraction, distance, divisibility, quotient and remainder, modular congruence, parity, GCD, LCM, coprimality, Euler’s totient, natural powers, factorials, Fibonacci numbers, binomial coefficients, selections with repetition, rising and falling factorials, integer square roots, floor and ceiling logarithms, finite maps and permutations, coded arrays, sums, products and matrix indexing, signed integers and rational code arithmetic. A predicate is a formula template. It carries no implicit existence or uniqueness assumption.

The [Bézout proof](replays/bezout.lean) uses two natural coefficients on each side of the identity. Its [bounded congruence solution](replays/solve_linear_congruence.lean) supports the [two-generator Frobenius bound](replays/nat_frobenius.lean). The [digit lemma](replays/remainder_of_quotient.lean) relates remainders to quotients and handles division by zero explicitly.

- [`pa.json`](pa.json) contains portable local library rows. Every dependency is checked, including unused rows.
- [`index.json`](index.json) gives parameters, direct dependencies, receipt locations and proof hashes. [`formulas.json`](formulas.json) lists predicates.
- [Tasks](tasks), [proofs](proofs), [evidence](evidence) and [standalone replays](replays) share each lemma’s ID.
- Open [`docs/index.html`](docs/index.html) directly in a browser. The source map and specialization tool work offline. Mathlib source links point to the pinned Git revision.

Use Node.js 22 or later. There are no npm dependencies. Discovery and standalone Lean checks work without a local Peanis build.

```sh
node peanlib.mjs status
node peanlib.mjs search distance
node peanlib.mjs show nat_dist_comm
node peanlib.mjs formula distance '[2,5,3]'
node peanlib.mjs specialize nat_dist_triangle_inequality '[3,5,8]'
node peanlib.mjs mathlib Nat.dist.triangle_inequality
node peanlib.mjs mathlib Nat.odd_iff
node tools/verify.mjs --standalone --jobs 2
```

## Compose a new proof

Use a clean, built Peanis checkout at the pinned revision. The default location is a sibling directory named `peanis`. Set `PEANIS_ROOT` to an absolute path to use another location. If you already have a checkout, verify its commit and build there. For a fresh sibling checkout use the following commands.

```sh
git clone https://github.com/levkropp/peanis.git ../peanis
cd ../peanis
git switch --detach eeb77c79c5cb80abfa709301af9cc02f0c346081
lake build
lake env lean Audit.lean
cd ../peanlib
```

[The example](examples/twice.draft.json) uses the triangle inequality and monotonicity of addition to bound twice the distance. The original [task](examples/twice.task.json) has `"?"` in the proof field. Only that field may change.

```sh
node peanlib.mjs verify examples/twice.task.json examples/twice.draft.json first-result
lean first-result/Replay.lean
```

The verifier creates a **new** directory with `task.json`, `proof.json`, `evidence.json` and `Replay.lean`. Omit the output directory to get a JSON report only. `node peanlib.mjs emit TASK DRAFT` returns verified Lean source on stdout. `link TASK DRAFT [FILE]` checks the linked draft and reports `kernel:false`. Use `verify` or `emit` for kernel verification. The CLI exits 0 on success, 1 for a rejected candidate and 2 on input or execution errors.

Start the local MCP server with `node mcp/server.mjs`. The [MCP reference](docs/mcp.html) covers the tools, resources and JSON-RPC examples. The same operations are available through `node peanlib.mjs call TOOL JSON_OR_DASH`. A dash reads JSON from stdin. The server exposes no file-path or shell arguments.

## Reuse an exact Mathlib source certificate

The canonical lemma registry and the verified Mathlib source inventory are
distinct. Search supplementary sources separately or retrieve an already
verified exact source's portable PA certificate by its original name:

    node peanlib.mjs search Nat.div2 supplementary
    node peanlib.mjs source-certificate Nat.div2_val
    node peanlib.mjs source-certificate Nat.div2_val exported
    lean exported/Replay.lean

The export writes the unchanged pinned task, linked proof, standalone replay
and recorded evidence into a new directory, with a separate source-match
manifest. It audits the recorded PA and exact source evidence; it does not
claim a new kernel or Mathlib import check. Pending sources remain searchable
as awaiting match, but cannot be exported as verified exact source
certificates. Use MCP `peanlib_source_certificate` with `artifacts: "full"`
to retrieve the exact artifact text without writing to a file.

For a **composed** certificate (such as `ZMod.euler_criterion`), the top-level
`task.json` and `Replay.lean` are the exact *conditional terminal receipt*.
The `composedProof` metadata identifies the unconditional PA target, every
component's canonical task/proof/replay and explicit antecedents, and the
axiom-free formal derivation. Full export also writes all these immutable
sources under `composition/`. Recheck the complete PA derivation (not merely
the terminal conditional) with:

    node tools/audit-source-certificates.mjs --mode pa-replay --name ZMod.euler_criterion

The auditor rebuilds the shared standalone PA prelude, every linked proof
object and the actual unconditional `Derives .pa [] fullTarget` in stock Lean.

For a newly checked reusable **PA-only** Lean module from an already exact
source, run:

    node peanlib.mjs module source-module --source-certificate Nat.div2_val

or use MCP `peanlib_module` with `sourceName`. Peanlib independently rechecks
the original linked PA receipt and preserves its proof hashes; the fresh
module exposes `Peanlib.Checked.submission`. This does not automatically
register a canonical library lemma or recreate the recorded supplementary
Mathlib host alias. Use the source-match manifest's original evidence paths
and cohort instructions for that separate exact proof.

## Rewrite a proposition

In [this task](examples/rewrite.task.json) the goal is ∀ n, ∃ m, n = m ∧ (¬Even n ↔ Odd m). Replace ¬Even n by Odd n. Now choose m = n and prove the two implications by identity. Peanlib builds a PA certificate for the **original** formula.

```sh
node peanlib.mjs rewrite examples/rewrite.task.json examples/rewrite.preview.json
node peanlib.mjs rewrite examples/rewrite.task.json examples/rewrite.plan.json Result
lean Result/Replay.lean
```

A [preview](examples/rewrite.preview.json) has just `steps`. It checks every generated branch except the single remaining hole. It returns `status: "preview"`, `kernel: false`, the new `obligation` and the editable `draft`. To finish, add a `proof` of that obligation as in [the complete plan](examples/rewrite.plan.json). The new directory contains the plan, draft, unchanged task, linked proof, Lean replay and evidence. Only the completed plan can write a result.

Each `{name,path,terms}` step specializes a PA lemma to an unconditional `iff`. The path starts at the current goal. Follow child 1 or 2 of `imp`, `and` or `iff` and child 1 of `not`, `all` or `ex`. Use `[]` for the whole goal. Terms use the number slots at the occurrence. Here `[1,1,2,1]` reaches ¬Even n and `["v",1]` selects n under m. The matching side determines the direction. Steps run in order.

[The general Lean construction](tools/Rewriting.lean.inc) derives both directions in every such context. An implication reverses the direction in its hypothesis. A quantifier lifts the variables when the proof is specialized. `Peanlib.Rewriting.Context.accept_back` proves that a checked solution of the rewritten formula gives an accepted certificate for the closed original goal. See [Rewriting.lean](examples/Rewriting.lean) with any generated module. The CLI and `peanlib_rewrite` construct ordinary proof terms outside the checker. Every finished result goes through the same verification as `verify`.

## Count ordered selections

The four new templates put the result last. They expand into the existing binomial and factorial graphs. Subtraction stops at zero.

| Predicate | Value | Example |
| --- | --- | --- |
| `multichoose n k z` | Choose k items with repetition from n types | `multichoose 3 4 15` |
| `central_binom n z` | Choose n out of 2n | `central_binom 4 70` |
| `asc_factorial n k z` | Multiply k consecutive naturals starting at n | `asc_factorial 2 4 120` |
| `desc_factorial n k z` | Multiply k consecutive naturals descending from n | `desc_factorial 3 4 0` |

PA proves [the recurrence for selection with repetition](replays/nat_multichoose_succ_succ.lean), [divisibility of the central coefficient by n + 1](replays/nat_succ_dvd_central_binom.lean) and [the product formula for adjacent intervals](replays/nat_asc_factorial_mul_asc_factorial.lean). Try `node peanlib.mjs formula multichoose '[3,4,15]'` to see the expanded goal. A formula alone gives no proof.

## Count coprime residues

`coprime_count n k z` means that exactly `z` indices below `k` are coprime to `n`. The formula `totient n z` fixes `k = n`. For example, 1, 5, 7 and 11 are the four residues counted for 12. Display either expanded formula with the CLI.

```sh
node peanlib.mjs formula coprime_count '[12,12,4]'
node peanlib.mjs formula totient '[12,4]'
```

PA proves that [the table exists](replays/coprime_count_total.lean) and [the result is unique](replays/coprime_count_unique.lean). [Periodic counts](replays/coprime_count_block.lean) give the prime-factor steps used in [multiplicativity](replays/nat_totient_mul.lean), [the general GCD formula](replays/nat_totient_gcd_mul_totient_mul.lean) and [evenness above two](replays/nat_totient_even.lean). The [counting helper](tools/counting.mjs) accepts a fixed arithmetic predicate and generates PA certificates for its recurrence. Every generated instance is checked separately.

## Solve a linear task

[The tree balance example](examples/linear.task.json) asks whether `2(b+c) ≤ 9a+3` and `b < 2c` imply `b < 3a+1` for all naturals. Generate the proof from the task alone and replay it with stock Lean.

```sh
node peanlib.mjs linear examples/linear.task.json linear-result
lean linear-result/Replay.lean
```

`linear TASK` without a directory returns a verified summary and an editable `draft`. The MCP tool `peanlib_linear` accepts `{task}`. Set `artifacts` to `"draft"` for the proof steps or `"full"` for the linked certificate and Lean source too. Even the summary requires kernel verification and independent replay.

Write leading `all` binders followed by zero or more `imp` premises. Each relation is `le`, `lt` or `=`. The conclusion can also be `"bot"`. Terms use natural literals, variables, successor, addition and multiplication by a constant expression. Search uses Fourier–Motzkin elimination to find a contradiction in the premises and the negated conclusion. PA proofs of monotonicity, arithmetic normalization and a strict inequality justify every result.

Search is deliberately incomplete. The integer implication `2x = 1 → ⊥` can escape rational elimination. The current budget permits 16 binders, 24 premises and at most 512 term nodes. Coefficient growth and intermediate rows have separate limits. A response of `unsupported`, `limit`, `not_found` or `rejected` is not evidence against the theorem. Use a different proof of the same pinned goal.

## Get a theorem about ordinary natural numbers

A successful verification always supplies a PA certificate and a Lean proof. Many tasks also yield a direct theorem about `Nat` with no extra logical premise. For instance, [this bounded search](examples/bounded.task.json) proves that for every n there is a k ≤ n such that every j < k+1 is at most n.

```sh
node peanlib.mjs verify examples/bounded.task.json examples/bounded.draft.json bounded-result
```

When `arithmetic` is present in the report, the verifier has also checked `Arithmetic.lean` against `Replay.lean`. The directory includes `arithmetic.json` with the theorem, source hash and audit. The companion imports only the replay and adds three results.

| Lean declaration | Guarantee |
| --- | --- |
| `Replay.arithmeticEncoding` | The new syntax reduces to the exact checked target. |
| `Replay.arithmeticEquivalent` | Its natural-number statement is equivalent to the checked interpretation. |
| `Replay.arithmetic` | The natural-number statement follows from the PA certificate, with no excluded-middle parameter. |

[The general proof](tools/Arithmetic.lean.inc) covers comparisons of natural terms, falsity, negation, implication, conjunction, equivalence and universal quantification. For `∃ k, k < n ∧ P k` and `∃ k, k ≤ n ∧ P k` the bound must be independent of k and P must admit finite search. An unbounded universal can occur outside such a search. A separate small-witness theorem covers `∃ k, t(k) = n` in either order when n is independent of k. The term t uses the natural PA operations. If any solution exists, there is one at most n. This covers divisibility and parity without assuming a general witness extractor.

Recheck both files from the output directory with Lean 4.33.1. Use `lean --root=. -o Replay.olean Replay.lean` followed by `LEAN_PATH=. lean Arithmetic.lean` in a POSIX shell. In PowerShell, set `$env:LEAN_PATH=(Get-Location).Path` for the second command and run `lean Arithmetic.lean`.

An `arithmetic` value of `null` leaves the standard replay and its guarantees intact. Always read `ordinaryExportPremise` for `Replay.exported`. A separate `Replay.arithmetic` or an exact Mathlib port can provide a premise-free statement even when that field reports excluded middle.

## Import Peanlib in a Lean project

Build one reusable Lean module from a selection of PA results. A second Lean process imports the compiled module, checks a `PAResult` for each target and audits the public declarations. The default build needs only this checkout, Node.js 22+ and stock Lean 4.33.1.

```sh
node peanlib.mjs module ProofKit Nat.even_add Nat.dist_comm
LEAN_PATH=ProofKit lean examples/Use.lean
```

In PowerShell use `$env:LEAN_PATH = (Resolve-Path ProofKit).Path` for the second command, then run `lean examples/Use.lean`. Or include `ProofKit/Peanlib.lean` in your source tree. See [the complete example](examples/Use.lean).

```lean
import Peanlib
open Peanlib.Checked

example (a : Nat) : ∃ k : Nat, a + a = k + k :=
  (nat_even_add.original a a).mpr Iff.rfl

example : Peanlib.PAResult nat_even_add.target :=
  Peanlib.certify nat_even_add.verified
```

[The general theorems](tools/Guarantee.lean.inc) apply to arbitrary PA certificates. `Peanlib.accepted_iff` characterizes acceptance by some certificate. `Peanlib.certify` proves closure, first-order syntax, derivability, soundness and the export guarantees. `Peanlib.consistentPA` and `Peanlib.noAcceptedFalse` rule out a derivation and an accepted certificate of falsehood, respectively.

- Use library IDs or exact Mathlib names. Each result lives under `Peanlib.Checked.ID`. Only exact matches have `equivalent` and `original`. The latter has no excluded-middle argument. A new theorem composed in Lean needs its own Peanis certificate before it can count as a PA proof.
- Powers and factorials are finite arithmetic tables in PA. The library proves their [existence](replays/power_total.lean) and [uniqueness](replays/power_unique.lean) by induction and checks each [factorial step](replays/factorial_step.lean). [Fibonacci numbers](replays/fib_total.lean) use consecutive pairs of entries. The [binomial graph](replays/choose_total.lean) uses factorials and an explicit out-of-range case. PA proves [Pascal’s identity](replays/choose_pascal.lean), [the middle coefficient bound](replays/nat_choose_le_middle.lean) and [the GCD identity for Fibonacci numbers](replays/nat_fib_gcd.lean). The Lean correspondence can also need a separate totality theorem. The module builder includes each such proof once and lists its ID in `needs`. A component marked `auxiliary` earns no extra source credit.
Use `--linear TASK` to solve and import a linear problem directly. This command also checks the reloaded module with a separate Lean process.

```sh
node peanlib.mjs module LinearKit --linear examples/linear.task.json
```

With `LinearKit` on `LEAN_PATH`, run `lean examples/Arithmetic.lean`. The example uses the high-level conclusion and the general certificate theorem.

```lean
import Peanlib

open Peanlib.Checked

example (a b c : Nat) (h : 2 * (b+c) ≤ 9*a+3) (k : b < 2*c) :
    b < 3*a+1 :=
  submission.arithmetic a b c h k
```

- Use `--draft TASK DRAFT` to include a new checked result under `Peanlib.Checked.submission`. The module folder retains that proof's pinned task, linked submission, independent replay and evidence.
- Use `--all` to include the entire library. Use `--peanis` when your project already imports the pinned Peanis package. It reuses the package definitions and requires a clean, built checkout. Both builds verify the same PA certificates.
- `module.json` lists all the namespaces, task and proof hashes, ordinary premises and audited declarations. `Check.lean` reproduces the import check. Use a new output directory for each build.
- The MCP tool `peanlib_module` accepts up to eight names and an optional task and draft pair. It returns the verified standalone sources without writing to a caller-specified path.

### A prime divisor of a product

[This task](examples/eleven.task.json) asks for a proof that if 11 divides a product and does not divide the first factor, it divides the second. The [draft](examples/eleven.draft.json) combines [primality of 11](replays/nat_prime_eleven.lean) with [Euclid’s lemma](replays/nat_prime_dvd_mul.lean). The former uses the [square-root criterion](replays/nat_prime_def_le_sqrt.lean). Build in a new folder, then use the result in [ordinary Lean](examples/Eleven.lean).

```sh
node peanlib.mjs module PrimeKit --draft examples/eleven.task.json examples/eleven.draft.json
LEAN_PATH=PrimeKit lean examples/Eleven.lean
```

In PowerShell use `$env:LEAN_PATH = (Resolve-Path PrimeKit).Path` and then `lean examples/Eleven.lean`. The generated `PrimeKit/Replay.lean` also works on its own. Lean checks both `elevenChecked`, which records the PA result, and `elevenDivides`, which uses ordinary divisibility on natural numbers. Neither requires a classical argument or a Mathlib import.

## Pinned Mathlib source inventory coverage

The [inventory](sources/mathlib.json) covers all 8,311 tracked source files under `Mathlib/` at [0df444a3](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib). We intersect source positions in the compiler’s `.ilean` files with declaration kinds and elaborated theorem signatures. The [scanner](survey/Scan.lean) never uses theorem bodies. The catalog retains file paths, Git blobs, direct imports, declaration names and source lines.

There is no general decision procedure for PA provability, and abstract statements do not come with unique encodings. The exact PA-portable denominator is unknown. Our conservative floor counts every source-indexed theorem and unresolved name as a possible target. It is confined to this named inventory. The [public dashboard](https://levkropp.github.io/peanlib/) tracks the active 10% indexed coverage milestone (22,167 verified source slots in v2), derived from this combined numerator and the versioned indexed theorem denominator. The 5% milestone remains an intermediate benchmark. [Historical v1](sources/catalog-history/v1-mathlib.json) had 202,064 possible slots (5% target 10,104). Version 2 has 221,667 (5% target 11,084), adding 379 handwritten theorem names, 4,797 explicitly named alias theorems, and 14,427 generated additive/dual translation names. The [independent omission/range audit](survey/finite-data/catalog-v2-proposal/README.md) verifies each actual name, owning module, and source range. This is not an exhaustive Mathlib theorem census. Aliases and generated declaration names are source slots, not distinct mathematical statements or new PA proof credits. Newly indexed names require the same fresh exact proof gate; out-of-inventory names earn no exact credit. The arithmetic-grammar counts are retained for research triage, not presented as an alternative coverage percentage. This coverage does not measure proof effort or the proportion of a particular research project completed.

[Proposed targets](sources/targets.json) are closed PA formulas accepted with a single proof hole. For each nonprimitive operation the [translator](survey/translate.mjs) introduces a graph result local to the atom. Some graph definitions remain proposals. The grammar omits many arithmetic encodings. Every non-recognized source-indexed theorem slot is classified by the scanner: `nat` means a first-order statement about natural numbers outside the current grammar, and `outside` means its type involves another data type, a higher-order object, typeclasses or functions. Unresolved source-indexed names remain a small separate class. This explains the inventory grammar, not PA provability.

The [translation ledger](sources/counterparts.json) holds proved PA translations awaiting an exact match. Every such lemma has the same PA checks and independent Lean replay. It earns no source credit until Lean proves the correspondence and checks the original type.

### Avoiding axioms in the source notation

Lean [erases proofs from executable code](https://lean-lang.org/theorem_proving_in_lean4/Axioms-and-Computation/). The kernel still checks those proofs and reports their axioms. PA has no equality between propositions. Its [equivalence rewrite](#rewrite-a-proposition) covers substitutions in first-order formulas. General transport across dependent Lean types is outside that rule.

Run `node peanlib.mjs mathlib Nat.odd_iff`. The [type audit](sources/type-dependencies.json) traces the constants in the original Lean signature. The semiring instance in `Odd` depends on `propext`, which turns an equivalence of propositions into an equality. Peanlib uses `∃ k, n = 2*k + 1` and works with equivalences directly. For `Nat.Prime`, an [axiom-free instance](survey/PrimeView.lean.inc) uses the same operations and independently proved laws. Lean checks definitional equality against the **unmodified elaborated type** and checks assignment of the actual theorem at that type. If either check fails, no exact credit is possible.

For `Nat.totient`, the original type reaches `propext`, `Quot.sound` and `Classical.choice` through finite set operations. Peanlib [counts coprime indices](survey/Totient.lean.inc) by filtering a list. Lean checks that the result is definitionally equal to Mathlib’s totient at a variable input. No equation is assumed. The alias must use the PA-derived theorem. The audit rejects a direct reference to the original proof.

For `Nat.multichoose`, the [Lean comparison](survey/Selections.lean.inc) proves the recursive equations by well-founded induction and relates them to the PA formula for choosing k out of n + k − 1. The original source type reaches `Quot.sound` and `propext` through its recursion machinery. The PA-derived alias uses neither.

With the pinned Mathlib environment described below, build both modules in a fresh directory.

```sh
node peanlib.mjs module View --mathlib Nat.odd_iff Nat.prime_two Nat.dist_comm Nat.totient_two Nat.multichoose_one_right
```

`Peanlib.lean` stays independent. `AsMathlib.lean` imports it and supplies exact aliases such as `Peanlib.AsMathlib.nat_prime_two`. A fresh process imports `AsMathlib.olean`, rechecks the types and verifies zero axiom dependencies. See [MathlibView.lean](examples/MathlibView.lean). Add `--lean-path` to use an existing Mathlib search path. The MCP equivalent is `peanlib_module` with `mathlib` set to `lake` or `lean-path`.

Inspect `mathlibTypeAxioms` and `exact.axioms` separately. A downstream theorem restated literally as `Nat.Prime 2` inherits the dependencies of that spelling. Inspect the saved alias with `#print axioms Peanlib.AsMathlib.nat_prime_two`. The conversion check never erases axioms from a proof term that used them.

Only [checked comparisons](sources/comparisons.json) count as ports. For example, all 21 theorem signatures in [Data/Nat/Dist.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Nat/Dist.lean) are matched. All 34 theorem signatures in [Data/Nat/Sqrt.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Nat/Sqrt.lean) also match. The PA square-root graph uses the bounds `r*r ≤ n < (r+1)*(r+1)`. Its [totality](replays/sqrt_total.lean), [uniqueness](replays/sqrt_unique.lean) and [Lean correspondence](survey/Roots.lean.inc) are separate proofs.

For distance, PA separately checks [totality](replays/distance_total.lean), [uniqueness](replays/distance_unique.lean) and [the formula using both truncated differences](replays/distance_def.lean). Stock Lean proves a two-way correspondence to the familiar statement, then derives it from `exportedNegative`. In another compilation the kernel checks that theorem at the original Mathlib type. The resulting declaration has zero axioms and no extra premises. The metric covers named theorems. Definitions, tooling, dependency files and polymorphic generalizations receive no automatic credit.

## Reproduce the checks

```sh
node tools/test.mjs --quick
node tools/test.mjs
node survey/compare.mjs --pure
```

The quick suite checks the whole portable library, task pins, source and display data, linked kernel replay, MCP and adversarial requests. The full suite also checks the pinned Peanis audit, regenerates all submissions in memory, calls the checker and kernel for every theorem and repeats the standalone replays and pure Lean comparisons. Independent Node checks run concurrently; set `PEANLIB_TEST_JOBS` between 1 and 16 to bound them. Set `PEANLIB_JOBS` between 1 and 16 to bound simultaneous checker and Lean workers. Both default to the number of available CPUs, capped at 16. Use `tests/browser.html` from a local HTTP server to test the static application.

For the optional signature inventory and exact-type check, use a clean, built checkout of the pinned Mathlib with all `.ilean` files. Set `MATHLIB_ROOT` to its absolute path. If this is a Lake dependency, set `MATHLIB_WORKSPACE` to its parent project. Alternatively pass `--lean-path` to each of the commands below when `LEAN_PATH` already resolves the pinned modules.

```sh
node survey/run.mjs
node survey/type-dependencies.mjs
node survey/compare.mjs
node tests/mathlib.mjs
```

For quick iteration use `node survey/compare.mjs --only Nat.sqrt_pos` or specify a Peanlib ID. Repeat `--only` for a group. Add `--pure` for stock Lean alone. The selected build includes the required supporting PA replays, writes into a separate directory and never changes coverage. It rejects `--write`. To check or record all ports, omit `--only`.

The comparison writes its sources to `.work/comparison/`. Stock Lean first verifies `PeanlibShared.lean`, including supporting PA proofs. Up to 32 independent groups import that base. Each checks every certificate and both directions of its correspondence. A separate process imports all groups in `PeanlibPure.lean`. `AsMathlib.lean` checks the resulting constants against the pinned Mathlib types. `CheckImport.lean` re-imports and audits them. `PEANLIB_JOBS` controls concurrency without changing any source hash. For an additional single-file replay use `lean .work/comparison/Combined.lean`. Inspect or regenerate them without compilation with `node survey/compare.mjs --generate`. Only a full successful comparison can refresh the record with `--write`. See [AGENTS.md](AGENTS.md) for the contribution workflow. The static site is ready to serve from `docs/` on the owner’s chosen branch.

To audit supplementary source certificates in batches without updating coverage:

```sh
node tools/audit-source-certificates.mjs --mode source-host-records --cohort scope-proofs --limit 10
node tools/audit-source-certificates.mjs --mode pa-replay --name Nat.div2_zero --name Int.natAbs_surjective --jobs 2
```

Each result separates archived source-host evidence from freshly rechecked PA
proofs. Identical PA byte lineages are verified once, with every distinct source
match preserved. No report creates coverage credit. See [AGENTS.md](AGENTS.md)
for selectors, paging, bounds and the independent replay test.

For a source with separately recorded supporting PA receipts, add
`--include-supports` (for example, `--name Dioph.div_dioph`). The auditor
validates each support's exact task, proof and replay hashes and replays
every unique primary/supporting proof lineage once. It preserves each
source's primary and supporting receipt references; it never adds coverage
or substitutes a prior audit for a fresh `pa-replay` check. The [two-receipt benchmark](survey/support-aware-audit-benchmark/README.md) measured 83.685 s for two ordinary passes versus 35.254 s for one support-aware pass (2.37× for that workload, with the same two distinct PA roots checked).

For reuse in Diophantine witness construction, see the
[checked existential arithmetic gateway](survey/diophantine-compiler/README.md).
This is a source-only host proof constructor over the verified PA roots,
not a new Mathlib slot or decision procedure.

## Provenance

The [foundation lock](sources/foundation.json) records the original proof and task hashes imported from the earlier local Peanis library branch. The necessary files are included here. That historical branch is unnecessary for verification. The checker and logo come from Peanis. The generated catalog is derived from the Mathlib community’s source index and compiled signatures, organized and annotated here for Peanlib. See the [upstream Mathlib license](sources/MATHLIB-LICENSE).

### Reuse previously checked PA facts

`node peanlib.mjs pa-search NAME_OR_PA_TARGET_ID` discovers exact normalized PA constructor target groups, canonical library names and supplementary/source aliases without giving new proof credit. A host Mathlib alias may refer to a PA support bundle; consult the object target before reusing it. A formal composed root is distinct from its conditional terminal receipt; semantic source equivalence remains a separate host bridge.

`node peanlib.mjs import-pa SOURCE NEW_DIRECTORY [--target PA_TARGET_ID] [--local NAME] [--semantic PATH] [--new-proof-receipt legacy|checked] [--plan]` prepares an ordinary named Peanis object proof from an existing fully audited PA receipt. Use `import-pa PA_TARGET_ID NEW_DIRECTORY --source SOURCE ...` to pin a requested exact target and explicit prior source lineage. `--local` selects one original closed library row plus its transitive closure; `--semantic` explicitly selects a registered semantic-only source's coded PA basis. The ordinary default performs fresh approved stock Lean verification and independent standalone replay; `--plan` only produces candidate files with no checked-import marker. No canonical library generation or source coverage changes. New verified import directory contains `pa-import.json`, `library.json`, task/proof/evidence/standalone replay; original archived proof IDs/hashes remain immutable. Object import is not a claim that an arbitrary Lean source type is first-order PA. Explicit `--new-proof-receipt legacy|checked` selects only the new independent object proof output; the default remains strict checked when the approved V3 checkout is configured, otherwise legacy. Every old input receipt is still audited under its original schema and pinned checker revision. Checked failure is never silently converted to legacy. The output records the actual fresh schema/revision and requires the same normalized PA target and independent standalone six-declaration zero-axiom audit. A 48-row composed Pell import candidate was planned from both historical component receipts but its fresh checked verification failed closed; no reusable result is registered. The explicit legacy route has not yet independently checked that Pell candidate.

Use `node peanlib.mjs pa-link TASK DRAFT NEW_LINKED_JSON IMPORT_DIRECTORY ...` to assemble dependency-minimal ordinary proof rows from checked import packages; drafts refer to the import's `reusableName` via `use`. The linked output is **not** yet a proof of the new theorem: `node peanlib.mjs verify TASK NEW_LINKED_JSON NEW_RESULT_DIRECTORY` runs the normal unchanged task-pinned stock verification. Canonical `use` names continue to work unchanged. The import package is separately audited at current bytes; its saved receipt never authorizes a new proof without the existing checker. The independently verified small direct, granular and semantic imports and a new two-fact PA theorem exercise the ordinary link/verify path; the large formal composed import is not yet an independently verified reusable package. No source coverage changes.

PA-only proof packets with no Mathlib source claim are also discoverable by explicitly registered aliases, for example:

```sh
node peanlib.mjs pa-search pa_only_prime_minus_one_progression_bundle
node peanlib.mjs import-pa pa_only_prime_minus_one_progression_bundle Result
```

The alias imports the entire nine-result PA conjunction, not a single prime progression theorem. To select just the checked mod-3 infinitude row, use the same alias with `--local scope_prime_minus_one_mod_3_infinite --target pa:d0a600c1235e383dacc63f90486905f71927a160ddae7ce268df5d189043e818`. A fresh object import and downstream checked projection are exercised by `node tests/pa-only-registry-stock.mjs`. These packet aliases do not affect either Mathlib coverage count. Before staging a new semantic record, `node tools/semantic-slot-preflight.mjs SOURCE ...` checks the current record digests and rejects duplicate source slots; this metadata check does not grant proof credit or restrict exact upgrades.

Use `node peanlib.mjs pa-search Goodstein --research` for the documented external formulation and separate metatheoretic references. A landmark research result (including known PA-unprovability) cannot be imported, used as a trusted premise, or counted as a PA proof. The identified universal Goodstein termination statement is distinct from bounded instances or other arithmetic facts that might be individually provable. Standard-model faithfulness alone does not prove PA nonprovability.

### Append compressed proof storage

The storage manifest can append verified PNC4 representations without altering existing receipt or proof identities. First preserve the task, original linked proof, standalone replay, and receipt in an independently read-back evidence packet. The plan contains the packet root and an array of entries, each with the logical proof path, the four original SHA-256 digests, and either an immutable public commit containing the exact original raw proof or an explicit null for materialize-only provenance.

```sh
node tools/stage-new-artifact-storage.mjs --apply-additive PLAN PLAN_SHA256 BEFORE_MANIFEST_SHA256 > STAGE_REPORT
node tools/audit-new-artifact-storage.mjs PLAN PLAN_SHA256 BEFORE_MANIFEST BEFORE_MANIFEST_SHA256 STAGE_REPORT
```

The append tool never removes raw files. It checks original receipt reconstruction, exact raw/packed roundtrips, and manifest compare-and-swap under a lock. The independent audit also accepts a verified packed-only checkout; remove a duplicate raw working-tree file only after preserving its exact original bytes, checking the immutable archive or materialization route, and completing the release checks. A compressed representation grants no proof credit. Reconstruct an archived proof with `node peanlib.mjs unpack-artifact LOGICAL_PATH NEW_FILE`.

## License

Peanlib is licensed under the [Apache License, Version 2.0](LICENSE).
Material derived from Mathlib and other upstream projects retains its original
licenses and attribution notices. See [upstream notices](NOTICE) and the
[original Mathlib license](sources/MATHLIB-LICENSE).
