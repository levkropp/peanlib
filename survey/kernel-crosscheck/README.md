# Independent slean compatibility probe

**Release trust policy:** the official pinned Lean 4.33.1 implementation remains
Peanlib's verifier. Do not treat an alternative kernel's successful replay,
matching stdout, fuzz tests or a benchmark as a theorem of its soundness.

On 2026-12-25, in an isolated Linux x86_64 cloud workspace, we downloaded
[slean 1.16.0 for Lean 4.33.1](https://github.com/vjeux/slean/releases/tag/v4.33.1-slean.1.16.0), checked its release archive SHA-256, and left the
official toolchain and project pins unchanged. Three existing standalone
Peanlib proofs were checked twice per kernel in alternating order, with
SLEAN_CDN=0 and the exact same source bytes. All passed and emitted identical
zero-axiom audit stdout. The medium (153,593 bytes) and large (592,175 bytes)
replays were 1.97x and 2.00x faster; the small replay did not benefit.
The timing is exploratory: other proof workers were active, and the first
slean invocation may prime caches; two samples per toolchain are not a formal
statistical comparison.

The Peanis pin `eeb77c79c5cb80abfa709301af9cc02f0c346081` was separately
exported from Git into two pristine directories. Under each toolchain,
`lake build`, `lake env lean Audit.lean`, `node scripts/test-interface.mjs`,
`node scripts/test-self.mjs` and the 24-example CLI batch all succeeded.
The audit was byte-for-byte identical (1,076 project theorems with zero
axiom dependencies, 127 rule projections); the CLI batch reports were also
byte-for-byte identical. One clean build completed in 94.0s (stock) vs 22.3s
(slean), on the same cloud machine subject to workload variation.
The immutable timing and output hashes are in
[slean-1.16.0-benchmarks.json](slean-1.16.0-benchmarks.json).

To repeat the standalone comparison, separately provide both pinned binaries
without altering the project's toolchain configuration:

```sh
node tools/benchmark-kernels.mjs --stock /path/to/official/lean --slean /path/to/slean/lean
# Short focused sample (optional): --rounds 1 --file PATH/Replay.lean
```

The runner checks the versions and alternative marker, isolates LEAN_PATH,
and compares successful audit output hashes; it never alters evidence,
counts, installed toolchains or the existing verification gate. For a clean
Peanis build, use two independent source copies from the pinned revision,
placing only the corresponding toolchain's bin directory first on PATH.

## Formal assurance target (open)

A suitable acceptance-refinement theorem would state that for every allowed
closed proof and valid environment in the Peanis fragment, the actual slean
kernel accepting it implies a derivation of that very proposition in the
specified official Lean core theory, with no forbidden axiom dependencies.
A proof about a detached model of an algorithm is not proof about the shipped
Rust binary: the code-to-model refinement, import/serialization validation,
axiom-dependency audit, and build trust assumptions must be explicit. The
external verification can use standard Lean axioms without adding those
axioms to any PA certificates. Existing Peanis stock-checked soundness then
transfers relative to this refinement; neither a full independent consistency
proof of unbounded Lean nor a new proof of each old PA theorem is required.

This research is tracked separately from source coverage. The old stock gate
remains mandatory until the actual implementation guarantee exists. Related
work: [Lean4Lean](https://arxiv.org/abs/2403.14064) and the official Lean
reference on [independent external kernels](https://lean-lang.org/doc/reference/latest/External-Kernels/).

The [first refinement research milestone](refinement-m1/README.md) records
stock-kernel-checked model soundness lemmas for the universe-level guard and
the actual Peanis proof-term dependency inventory. Its source-execution
assumption is explicit and not yet discharged for the shipped Rust kernel.
Finite upstream trace tests passed but are not a universal correctness proof.

The [second milestone](refinement-m2/README.md) mechanically extracts a
pinned Rust universe-guard path and proves a checker-specific conditional
soundness theorem plus fail-closed validation of its modeled data. The
actual pointer/atomic arena invariant, broader type checker, extraction
trust and binary correspondence are still open. This is not a release gate.

The [third milestone](refinement-m3/README.md) contains an isolated research
patch to the actual Rust theorem guard, a source-tied checked model and
integrated tests. The modified prototype rejects malformed modeled rows and
conservatively declines on fuel exhaustion; it is **not** an upstream-ready
behavior-preserving full checker or proof of the shipped binary. Pointer and
publication semantics, intended data binding, full inferences and the
serialization/axiom closure acceptance path remain open.

The [fourth milestone](refinement-m4/README.md) separately implements a
restricted serialized-checking wrapper with complete offered-byte binding,
full declaration policy checks, a Rust-native source tie and formal
worklist/closure model proofs. It passes positive and negative real Rust
fixtures on the unmodified baseline checker. The actual operational
worklist/decoder/arena refinements and typechecking soundness remain open,
so this is a promising restricted mode, not a replacement release verifier.

The [fifth milestone](refinement-m5/README.md) formalizes independent
first-order monomorphic nondependent typing, mechanically recognizes actual
source application/lookup paths, and proves soundness for a concrete
executable normal-fragment model. Its closed theorem assumes a well-formed
signature, not an oracle for typing or conversion. The actual Rust runtime
refinement, dependent typing, inductive/recursor and full Peanis coverage
remain unproved; an accepted diagnostic identity example is not an actual
full Peanis certificate. Stock Lean remains the sole release verifier.

The [sixth milestone](refinement-m6/README.md) implements a real fail-closed
restricted normal-fragment research checker, tied to the independent M5
judgment and authenticated serialized inputs. It has no fallback to the
unverified ordinary evaluator. A [measured syntax inventory](refinement-m6/Coverage.log)
shows it admits **zero** of the 1,076 actual audited Peanis theorem types and
proof bodies; 1,033 contain dependent Pi and 937 contain universe arguments.
Those measurements identify the next verification obligations, not proof
coverage. The model/runtime boundaries, dependent typing, universe
substitution, and real inductive/recursor paths remain open. This narrow
research mode cannot yet accelerate Peanlib and is not a release gate.

The complementary [M6 decoder milestone](refinement-m6-decoder/README.md)
contains three authenticated proof closures exported independently by the
stock-built lean4export v4.33.0 at the pinned Lean 4.33.1 toolchain. The
real restricted slean decoder and actual kernel accepted all three. Formal
sequential event, graph binding, closure and typed schema model proofs pass
stock Lean. The Rust decoder/allocator/accessor and lexical codec semantics
remain explicit trust boundaries, and this result does not prove full
actual typechecking soundness or permit stock gate replacement.

The [M7 dependent typing milestone](refinement-m7/README.md) uses the
upstream Lean4Lean declarative dependent type relation and proves a
structural dependent checker sound under its supplied environment. It also
source-links selected Rust universe substitution and ordinary environment
operations, with explicit computational representation premises. In a
stock proof-term inventory, 91 of 1,076 project theorem targets pass that
structural checker **conditional on a trusted stock signature**, not full
serialized closure checking. The next practical target is an authenticated,
independently stock-validated immutable baseline plus a verified checker for
new declarations. Actual Rust runtime/refinement and reduction support remain
open. This is not a Peanlib coverage count or a release trust change.

The [M6b lexical and typed writer milestone](refinement-m6b-lexical/README.md)
proves canonical escaping, decimal and record framing injectivity and full
typed schema byte identity in a stock-checked source model. The Rust
implementation-to-model, allocation/decoder and compiler assumptions remain.
The [M8 baseline experiment](refinement-m8-baseline/README.md) compares
exact pre-hash canonical declaration bytes across genuine exported proof
closures and provides a checked compact Nat model. The observed binder-name
differences are diagnostic only: alpha-canonicalization and preservation of
bound-variable identity/sharing must be proved before using such a cache.
Actual receipt-specific definitions must be independently verified before
reuse. No new slean verifier has been authorized for Peanlib certification.

The complementary [M8b alpha-identity milestone](refinement-m8b-alpha/README.md)
proves canonical DAG equality iff structural binder-name alpha equivalence
in the admitted syntax, including dependency, range, lift/substitution and
independent dependent-checker semantic invariance. A Rust diagnostic uses
exact collision-resolving descriptor interning across authenticated exports
and compares full remapped declaration fields, not hashes. Actual runtime
source-to-model and complete baseline validation, new-definition typing and
reduction, and whole-checker soundness remain separate obligations.

The [M9 proof-carrying conversion milestone](refinement-m9-conversion/README.md)
extends the independent dependent checker with typed delta/beta conversion,
application congruence and semantic universe-sort equality. Eleven actual
receipt-specific definitions were admitted sequentially without unchecked
receipt-specific equations. The genuine receipt proof terms still fail at
computational conversion of the checked Boolean result. The imported
baseline, source-to-model binding and reduction rules must be authenticated
and verified before any production use; timings are diagnostic only.

The [M10 baseline-binding milestone](refinement-m10-baseline/README.md)
independently rebuilt pinned Peanis with stock Lean and byte-for-byte
re-exported a fixed 338-name baseline. All 338 exact structured names
were independently stock audited with zero axioms. The formal fixed
topology test uses ordinary stock Lean decide; actual Rust tests compare
full declaration identity and reject changed, forward/self-dependent
and unauthorized baseline data. New constants and inductive groups
must be independently checked, including the target even if a stock
name already exists. This is an authenticated reuse mechanism, not a
proof of the candidate new checker or the shipped slean kernel.

The complementary [M10 typed iota milestone](refinement-m10-iota/README.md)
contains 44 generic stock-checked zero-axiom definitional equations and a
proof-producing rule specialist, compact Nat normalization and compositional
reduction. It reduces an actual receipt Block.passed computation into its
Boolean conjunction but has not completed the real theorem, and the naive
implementation is not faster. Rule authority, efficient checked memoization,
whole runtime refinement and acceptance of real new proofs remain open.

The [M11 cache and fixed-rule projection milestone](refinement-m11-cache/README.md)
stock-checks proof-bearing exact arena/context/expression key lookup and
explicit environment-extension validity. Ordinary decide establishes
the 44 actual exported reflexivity rule projections; their authenticated
source and runtime identity remain separate requirements. Wrong-key
cache tests are not a full implementation soundness proof, and the
high-performance evaluator is not yet integrated.

The [M11 stable Replay baseline and rule authority milestone](refinement-m11-replay-baseline/README.md)
independently stock-builds the immutable reusable prelude, all closure
declarations and 44 exact reflexive rule bodies. The runtime fixed union
contains 570 distinct identities. On both genuine Replay fixtures,
candidate-new inductive groups disappear; all 34/35 new declarations
remain untrusted. Optimized binding-only tests take under 0.09 seconds
per warmed receipt, not including full proof checking. No proof release
trust is changed.

The [M12 constructor-data binding](refinement-m12-data-binding/README.md)
and [M13 genuine target-only authority](refinement-m13-target-only/README.md)
with [independent verifier proofs](refinement-m13-verifier/README.md) study
an alternative specialized PA certificate path rather than full slean
kernel correctness. A new certificate was accepted in 0.163–0.255 seconds
without prior stock compilation of the candidate proof; independently
stock-proved exact task authorization is fixed, while certificate bytes
are untrusted. Hole, unrelated valid theorem and target-substitution
cases reject. The compiled executable's decoder/runtime/compiler
faithfulness is still a trust assumption. The separate direct stock
Derives witness experiment preserves stock kernel authority and is not
yet a release method. No source coverage or production trust changes
follow from this research.

The [M14 direct stock witness milestone](refinement-m14-direct-stock/README.md)
constructs an actual shared PA derivation expression, independently
checked by ordinary official stock Lean, with no trust in the untrusted
term producer. Four exact original semantic theorem types and the
actual witness value were independently checked with zero axioms.
Same-candidate wall timings were about 1.58x faster than conventional
replay using the same precompiled stable baseline, and 2.14x versus
standalone compilation, with the explicit limitation that the old
Boolean verified theorem was not separately produced. Larger receipt
tests also succeed under a 4 GiB cap. Future Peanis integration and
same-proof stock-vs-slean benchmarking remain separate research;
current Peanlib release gates and v0.0.1 pins are unchanged.

The [controlled M14 cloud benchmark](refinement-m14-cloud-benchmark/README-results.md)
compares identical direct proof input under unmodified official pinned
stock and slean releases, with separate stable-support builds and four
fresh-process repetitions per method/toolchain. Direct stock median
3.495s versus slean 2.884s (1.21x wall speedup); active addDecl
1111ms versus 455ms (2.44x). Legacy stock versus direct slean was
2.40x overall. The identical axiom output and 22,970 expression
nodes are finite compatibility results, not a proof of the slean
implementation. Raw benchmark input, scripts, output and source-only
archives are retained.

M15 source-pinned [direct codec](refinement-m15-direct-codec/README-M15.md)
and [ordinary iota](refinement-m15-direct-iota/README.md) research retains
stock-checked reference invariants and exact recursor rule witnesses.
[M16](refinement-m16-loader/README.md) integrates an immutable,
stock-matched fixed-authority loader and registration path in the actual
research worker. [M17](refinement-m17-verified-policy/README.md) adds
machine-checked executable Rust policy primitives with independently
stock-Lean checked corresponding models. These are source-level partial
assurance results and a fixed already-stock-verified fixture recheck,
not a formal proof of native conversion, the shipped binary, or any
arbitrary fresh theorem. Production remains official stock Lean.
Local temporary path prefixes in diagnostic logs are redacted.

[M18](refinement-m18-cache/README.md) restricts actual cache keys to
exact value identity and audits every stored support mask of the fixed
direct-witness closure, with machine-checked source models and verified
policy primitives. Its ordinary iota diagnostic recorded 41,984 events.
[M19](refinement-m19-projection/README.md) binds the ordinary primitive
projection branches and dependent projection-type telescope selection
to stock-checked source-model lemmas and eight actual zero-axiom stock
projection expressions. Native dynamic arena, WHNF, conversion and
compiler refinement remain separate obligations; these are not a
production guarantee.

[M20](refinement-m20-conversion/README.md) source-ties eight conversion
functions and proves typed dependent application congruence, finite
paired-argument comparisons, Nat offset readback and typed proof
irrelevance/eta lemmas in stock Lean. The proofs deliberately do not
rely on admitted Lean4Lean uniqueness/injectivity lemmas; recursive
typed equality transport and full native conversion remain explicit
unproved contracts.

[M20 overlay](refinement-m20-overlay/README.md) adds actual checked
arena access, bounded exact interner probes and conservative environment
and closure readback guards. It reproduced the fixed stock-verified
fixture with over 5.18 million independent environment reads, and
stock Lean proved 25 supporting source-model statements. This does
not verify every native evaluator path, dependency ABI/unsafe code,
or the compiled binary and is not fresh-proof authorization.

[M21](refinement-m21-binder/README.md) source-ties typed binder context
direction, fresh local/eta readback and rank-aware level valuation, with
two exact stock PProd projection witnesses. [M22 delta](refinement-m22-delta/README.md)
binds seventeen actual stock Nat equations and proves their universal
typed instantiation, restricted lazy unfolding and source-shaped u64
carrying addition. [M22 fresh native](refinement-m22-fresh-native/README.md)
authorizes only the immutable independently checked target proposition
and baseline, then accepts two distinct new candidate proof values in
the actual restricted native worker before stock compiles either
candidate. Independent stock wire proof checks afterward confirm zero
axioms; five adversarial variants are rejected. This demonstrates
target-only operation on fresh proof bytes, not general native
acceptance soundness or a proof of the shipped kernel.

[M23 certificate-specific stock](refinement-m23-certificate-stock/README.md)
is an isolated Peanis v0.0.2 candidate preserving the exact legacy
certificate acceptance theorem and all five other semantic outputs,
independently compared in stock Lean. A separate dual-provenance pilot
rechecks both a raw exact and a normalized Mathlib theorem without
rewriting old receipts. Experimental hybrid CLI and stock-only receipt
schema pass the reported tests; no release or production pin change.

[M23 typing trace](refinement-m23-typing-trace/README.md) captures
actual nested checks, argument-domain child comparisons and native
definitional-equality dependencies. The instrumented research worker
requires the exact frame and memo dependencies before registration;
independent full trace replay and corruption tests pass. Stock Lean
compositional theorems are conditional on real typed semantic leaf
evidence. This is a substantial structural acceptance-path audit,
not full native conversion soundness.

[M23 typed trace subset](refinement-m23-typed-trace-subset/README.md)
uses independently authenticated stock signatures and a typed
proof-producing trace model. It reconstructs the selected 3,404
unique closed constructor/literal argument/type pairs, covering
16,549 actual argument events of the source trace. The full subset
is executable-model checking plus soundness metatheorem, with a
smaller ordinary stock-checked prefix; it is not full actual native
conversion or a stock proof of every event.

[M24](refinement-m24-permits/README.md) reconstructs and verifies
956 distinct actual selected conversion pairs, involving Bool.true and
PA formula permissibility, from finite exact stock rule authority and
structured raw readback. [M24b](refinement-m24b-batched/README.md)
rechecks all 956 pairs in 15 independent ordinary stock Lean batches,
rather than rely on a single large reduction. The original bounded
monolithic attempt timed out; the batched supplement discharged its
selected cases. This is verified coverage of specific native
conversion events, not a proof of all native success paths.

[Linked stock candidate](refinement-m24-linked-stock/README.md) preserves
the exact checked proof body while reusing pinned precompiled support
for the first official stock verification. The independent standalone
artifact is still separately checked. A public source candidate branch
and explicit opt-in dual-provenance route are available; the historical
default and all existing receipt checker pins remain unchanged.

[M25](refinement-m25-sub/README.md) and [M25b](refinement-m25b-batched/README.md)
verify the selected native term substitution conversions (2,053 distinct
pairs) using independently stock-checked rule authority and 33 bounded
stock Lean batches. [M26](refinement-m26-eq/README.md) and
[M26b](refinement-m26b-batched/README.md) similarly check 956 selected
equality/Boolean conversions. [M27](refinement-m27-form/README.md) and
[M27b](refinement-m27b-batched/README.md) check all 858 selected formula
conversion pairs in fourteen ordinary stock batches. These are finite
audited cases and compositional model proofs, not a full native-kernel
correctness theorem or authorization for new Peanlib proof receipts.

[M28](refinement-m28-derives/README.md): 732 selected native Derives/Prop
conversion pairs were checked by the typed ordered-context model and exact
raw DAG readback; the initial prefix of 14 ordinary stock checks passed.
This proves selected equality evidence, not truth of arbitrary
propositions or soundness of every native acceptance path. [M28b](refinement-m28b-dag-checked/README.md) subsequently checked all 732 distinct pairs in 46 bounded ordinary-stock Lean batches (standard metatheory dependencies only).

The [independent M28b aggregate](refinement-m28b-dag-aggregate/README.md)
combines all 46 ordinary stock proofs with exact raw adapter counts
and typed equality evidence for the same 732 selected pairs. It
does not prove every native acceptance path or authorize new proofs.

[M29](refinement-m29-eval/README.md) source-pins the restricted closed,
nonbinding native evaluator and raw arena/spine/cache readback, with
general checked semantic transport and 512 actual source-bound native
events checked by the verified model and ordinary stock Lean. The
larger raw instrumentation trace remains separate. This is not full
binder/typechecker/native-machine soundness; it grants no Peanlib
source proof credit.

[Combined official-stock producer](refinement-m30-combined-stock/README-evidence.md):
a distinct source candidate pinned at 0635186e36a48abecdb8b6631ecef31db10b353a
shares task/proof parsing and checked body serialization while exposing
the same report and standalone source bytes. Four balanced runs on a
real 81,875-byte proof compare 13.729 s separate verification+emission
against 10.765 s combined, approximately 21.6% producer elapsed savings;
including independent standalone replay, 29.210 to 26.904 s (7.90%).
The exact source and report match the historical checker, but the
recorded producer revision is distinct. No native trust shortcut.

[M30 closure](refinement-m30-closure/README.md) adds general checked
ordinary binder-environment readback and dependent instantiation.
The compact actual native source-bound fixture has independently stock
verified 25 Lam/Pi closures, 24 BVar entries and two instantiation
observations with both matching creation/instantiation witnesses. This
strengthens a restricted component model; no whole native checker or
machine-code soundness theorem is claimed.

[M31 typed trace composition](refinement-m31-typing/README.md) verifies
all 23 actual source-bound native dependent typing/conversion frames
for one concrete stock-exported theorem, with seven independently
checked auxiliary annotations. The final ordinary stock theorem proves
the exact authenticated declaration header and proof typing in the
independent model. General native success, unsupported reduction rules,
source-observer fidelity and machine-code correctness are not proved.
This is a fail-closed model milestone, not production proof credit.

[M32 restricted lazy-delta conversion](refinement-m32-delta/README.md)
checks a complete seven-frame actual native conversion subtree with
independent exact stock `id`, `Unit` and PUnit singleton authority. Its
stock proof establishes the exact source root equality and rejects five
tampered cases. The rest of the native theorem trace and general native
acceptance remain unproved; the carry trace identifies ordinary recursor
and iota reduction as remaining high-value targets. No production credit.

[M33 restricted typed recursor iota](refinement-m33-iota/README.md)
checks the actual native Nat.rec successor and zero reductions, composes
six observed conversion frames and proves their exact source root
equality in ordinary stock Lean. Seven tampered cases reject. This does
not verify the rest of the native trace or the machine checker; actual
PA receipt profiles identify Form.rec and Term.rec as the next useful
restricted targets. No production credit.

[M34 restricted Term/Form recursor replay](refinement-m34-formterm/README.md)
checks all eleven stock recursor equations at their exact rule types,
seven actual native iota events, two independently proved conversion-root
equalities and fourteen rejected mutations via modular stock proof terms.
In a prior genuine PA trace these recursor families account for
35,784 of 41,984 ordinary iota events; that is a workload statistic, not
coverage or a speed guarantee. Whole native acceptance remains unproved.

[M35 genuine Peanlib conversion roots](refinement-m35-genuine/README.md)
uses a committed `product_no_zero_right` certificate, independently bound
stock source and exact native trace. Twelve delta and seven iota events
are independently checked; two of fifty successful conversion roots are
proved by explicit stock equality witnesses, including a changed major
via primitive projection. All 372 observed frames are closed-context,
which makes a bounded whole-target witness plausible. This is not a
whole-target native soundness or performance guarantee.

[M36 whole genuine closed receipt witness](refinement-m36-whole/README.md)
independently verifies all 372 authenticated native source frames for
`product_no_zero_right`, with exact original type and proof readback.
The stock proof declarations replay the exact source target with zero
axioms, and fourteen tampered cases reject. The hardened witness
validation took 643 ms in one research run; this is not a general native
soundness theorem or comparable end-to-end performance benchmark.

[M37 proof-absent reusable stock witness](refinement-m37-generic/README.md)
checks two distinct genuine receipts, with 372 and 5,268 successful
source frames, discarding 266 unsuccessful comparison probes. Both
independent verifier environments exclude the original candidate proof.
Three matched runs show the current complete research pipeline slower
than stock direct checks (median 10.265 vs 1.691 s and 37.033 vs 1.780 s).
The native trace is only a small part; reusable soundness and compact
kernel-evaluable checking are still necessary. No production speed claim.
[M43 universal packed metadata and closure guard](refinement-m43-metadata/README.md)
proves exact finite-width range decoding with conservative saturation and the
closure-check implication across every supported expression and level shape.
Twelve metatheorems were independently rebuilt in official stock Lean 4.33.1;
standard Lean metatheory dependencies are disclosed. The source tie authenticates
pinned slean code and reviewed constructor dispatch, but actual arena/readback
agreement, publication invariants, complete native kernel rules and executable
correspondence remain open. This is not a complete native checker proof or a
production speed claim, and grants no Peanlib source coverage.

[M44 exact loose-variable support and sparse publication](refinement-m44-support-arena/README.md)
proves universal support-mask and range correctness, closure soundness, and
preservation of a mathematical sparse publication invariant from an all-hole
table through arbitrary accepted replay. Fast binder and trim read-preservation
branches are covered. All 34 theorem audits were independently rebuilt in
stock Lean 4.33.1 and matched the archived dependency records. These are
source-tied mathematical models with standard metatheory dependencies, not a
verified Rust or machine-code execution relation. Native memory, actual
publication, slow and wide support branches, and whole kernel soundness
remain open. No production speed claim or Peanlib coverage is awarded.

[M45 direct mutual inductive positivity](refinement-m45-inductive-positivity/README.md)
proves exact occurrence, application-spine, parameter and universe-list guards,
with a strict positivity theorem conditional on typed WHNF and valid freshness.
All 20 stock metatheorems match the independent rebuild.
[M46 constructor universe and complete parameter-return checks](refinement-m46-constructor/README.md)
composes these guards with the pinned upstream level proofs and proves that
an accepted FVar-free raw direct constructor must cross its required parameter
locals. All 42 recorded audit lines (including unchanged M45 and upstream
results) match the independent stock rebuild. Typed WHNF, defeq, local context,
full recursor/nested inductive validation and executable correspondence remain
explicitly unproved. These proof packages grant no production authority or PA
source coverage.

[M47 elimination, binder abstraction and recursor-rule model](refinement-m47-recursor/README.md)
proves large-elimination and K-target guards, exact local abstraction/opening
and generated rule closure, arities and type-preservation under explicit typed
oracle contracts. All 60 audit lines (prior and new) were independently rebuilt.
[M48 mechanically parsed actual Rust level functions](refinement-m48-parsed-rust-level-arena/README.md)
consumes the exact pinned Rust function bytes in an executable Lean parser for
two complete pure level operations. The universal interpreter proofs and
checked dense ID publication replay establish zero/positive universe semantics
for every successful returned result. All 23 stock audit lines match the
independent rebuild. Restricted source-language semantics are formal; actual
Rust interner, memory layout, publication, compiler and binary correspondence
remain open. Neither archive authorizes native production checking or adds
Mathlib source coverage.

[M49 parsed expression metadata and closure checks](refinement-m49-parsed-rust-metadata-closed/README.md)
consumes six complete pinned Rust functions, including the packed word builder,
range, flags, and full closure-guard control path. The parser and interpreter
are connected to finite-word and sparse publication proofs, establishing
closure soundness for every successfully reached checked logical row. All 54
stock audit lines independently reproduced, including 24 new local results.
Actual native row construction, memory and compiled execution remain open;
this is not authority to substitute slean for stock Lean.

[M50 parsed application and binder builders](refinement-m50-parsed-rust-builders/README.md)
parses six more actual pinned function byte spans, including application and
binder metadata construction and all relevant word-range/support helpers.
Source-parsed branches compose with the previous closure guard through arbitrary
logical sparse publication replay. All 69 audit lines independently match stock
Lean, including 15 new results. Other shape disjunctions, actual runtime memory,
compiled source equivalence and full kernel safety remain separate obligations.

[M51 all parsed expression-shape builders](refinement-m51-parsed-all-shape-metadata/README.md)
checks the pinned complete build_other source and dispatcher as contiguous
actual byte spans with parsed branch metadata. The universal theorem composes
all source-shape local pack formulas, actual parsed helper calls and closure
guard through checked sparse publication from all holes, including the
private representation-bit projection. All 103 stock audit lines match an
independent rebuild (34 new local results). Actual native ID/level-table
readback, allocation/concurrency and compiler correspondence remain open.

[M52 parsed level-list source and genuine closure](refinement-m52-parsed-level-lists-genuine-closure/README.md)
parses actual LevelNode construction and level-list iterator flag operations,
proving that checked interleaved publication from all holes establishes the
metadata of genuine decoded universe trees and lists. The combined source
closure theorem removes the earlier arbitrary level flag input in the logical
model. All 145 stock audited theorem lines independently reproduced, including
33 new local results. The concrete runtime's memory, loader and compiled
execution correspondence, and the full typed kernel semantics remain open.

[M53 canonical byte and theorem target gate](refinement-m53-stock-byte-gate/README.md)
combines the previous checked logical metadata replay with independently
verified canonical JSON byte identity and exact structured theorem-name/type/
value row binding. A genuine 717-byte tiny stock lean4export fixture is matched
by the stock byte-encoding proof; wrong requested name and swapped type/value
are rejected. All 183 stock theorem audit lines independently reproduced and
six archived lexical source hashes match. This demonstrates byte and closure
binding, not proof typing, axiom-free environment acceptance, native execution
correspondence or a production speed guarantee.

[M54 source-parsed universe scope and exact cache checks](refinement-m54-stock-scope-cache/README.md)
models accepted declaration-mode level queries from checked publication and
fresh reset, proving the decoded universe parameter names belong to the exact
published declaration parameter list. Full-key cache hits and the unused
sentinel are distinguished; hash collision alone is not authority. The 35 new
stock theorem audit lines independently rebuilt with the previously verified
183 source-identical modules; the complete 218-line stock rebuild is archived.
The logical model does not prove the actual native memory layout or compiler,
nor the entire kernel's typing and consistency.

[M55 constant use and universe substitution](refinement-m55-stock-constant-substitution/README.md)
parses actual constant use restrictions, universe-list scope control, and
substitution source operations. The logical model entails exact declaration,
universe arity and safety conditions and proves universe substitution and
full-key ID cache invariants. All 31 new stock audited theorems were independently
rebuilt using the 218 byte-identical previously checked source facts. Full
native readback, runtime execution and complete typed conversion remain open.

[M56 typed Sort rule and portable checked memo](refinement-m56-stock-typed-sort-memo/README.md)
checks the parsed native Sort-arm model against the independent pinned
Lean4Lean declarative typing relation under exact universe scope. The typed
memo contract is discharged for this real fragment; the exact u64 counter
wrap bound remains explicit. All 36 new stock audit lines and 26 upstream
independent theory modules reproduced, using 249 source-identical prior
verified proof modules. This is not full native kernel correspondence or
verification of its executable, and grants no Peanlib coverage by itself.

[M57 source-bound exact theorem typing](refinement-m57-source-bound-theorem-typing/README.md)
preserves the complete expression payload and authenticates theorem-only input
streams from an empty environment against independent Lean4Lean judgments.
Two genuine pinned stock-exported fixture streams verify the original named
theorems, including a dependent application of a previous theorem; reordered
input is rejected. All 15 new modules and 63 new stock audit lines were
independently rebuilt using the 84 byte-identical previous proof texts and
previously verified upstream theory modules. The standard metatheoretic
dependencies are explicit. This remains a restricted logical source model:
native Rust checking, runtime/store correspondence and whole-kernel conversion
are open, and no Peanlib production verification switch is authorized.

[M58 typed source-linked universe normalization and Sort/Const equivalence](refinement-m58-stock-universe-defeq/README.md)
proves normalization preserves semantics under an explicit ordering contract,
and binds actual Sort/Const source-model comparison to the independent
Lean4Lean typed definitional-equality judgment and exact memo invariants.
The eight new modules and 54 additional audit lines were independently
rebuilt with 100 byte-identical prior proof texts. Logical u32 offset depth
is bounded. The native sort, readback, evaluator and compiler correspondence
remain open; this is not production checker approval.

[M59 typed Const inference and exact universe substitution](refinement-m59-stock-typed-const/README.md)
links actual named theorem signatures, parsed constant-use safety, full
universe substitution and the exact logical constant-type memo contract with
the independent Lean4Lean HasType derivation. Eleven new modules, three
additional pinned upstream theory files and 39 new dependency audit lines
were independently rebuilt over 108 unchanged earlier theorem-source texts.
The genuine TinyChain constant miss, hit and missing-prior-signature rejection
are checked. Native evaluator/runtime correspondence remains open.

[M60 dependent application, binder typing and inst memo](refinement-m60-dependent-app/README.md)
authenticates actual application, argument-check and binder source grammar;
proves dependent application and context typing with explicit source
correspondence obligations, unread substitution and the full-key dirty-clear
memo invariant. The actual TinyChain.second source readback is typed
compositionally. Nine new stock modules and 62 dependency audits independently
rebuilt over 122 byte-identical prior source proofs. Native runtime/readback,
general conversion and complete kernel fidelity remain open.

[M61 logical closure substitution and exact readback](refinement-m61-closure-readback/README.md)
links the admitted partial evaluator to simultaneous substitution, proves
capture-independent supported mask trimming and exact logical environment
key invariants. The genuine TinyChain source body readback is checked.
Nine new modules and 46 new stock audit lines independently rebuilt.
Native execution/compiler and unrestricted conversion remain open.

[M62 source-shaped eval memo](refinement-m62-eval-memo/README.md) checks
actual eval cache key/source policy and reachable logical hit/miss semantics,
closed-environment elision and rejection of absent input. Seven added
modules and 34 new stock dependency audits independently rebuilt. The
physical Rust runtime correspondence and full kernel verification are
separate open requirements.

[M63 physical memo map model](refinement-m63-physical-memo/README.md) binds
actual map source and logical probing, insertion, growth and reachable
cache behavior. Ten added official stock Lean modules and 50 dependency
audit lines independently rebuilt; physical allocator/native readback
and compiler correspondence remain open.

[M64 typed structural comparison and full memo keys](refinement-m64-defeq-keys/README.md)
connects source-shaped comparison and exact full-key memo behavior.
Eleven new modules and 54 stock dependency audit lines independently
rebuilt, cumulative 687. This does not verify unrestricted native defeq.

[M65 source core proof irrelevance and typed transport](refinement-m65-typed-core/README.md)
adds restricted source-path proof irrelevance, beta/application/binder
transport and genuine TinyChain proof-type fixtures. Nine new modules and
52 dependency audit lines independently rebuilt, cumulative 739. General
native execution, complete conversion/inductive checking, and executable
correspondence remain unproved. Stock Lean remains the production verifier.

[M66 inductive blocks](refinement-m66-inductive-block/README.md) checks
actual ordinary recursive Tree export bytes, structural positivity,
constructor/recursor metadata and independent expected generated rule types.
Fourteen new modules and 69 new stock dependency lines independently rebuilt
(808 cumulative). It does not establish full inductive environment consistency.

[M67 ordinary inductive generation](refinement-m67-ordinary-induction/README.md)
checks restricted single-type direct-recursive generation, exact ordered typing
and both actual Tree recursor equation schemas. Ten modules and 46 new audits
independently rebuilt (854 cumulative).

[M68–M69 ordinary typed iota and safe delta](refinement-m69-typed-iota-delta/README.md)
checks exact source-shaped recursor reduction, dependent beta substitution,
restricted typed iota equations, and safe polymorphic definition publication and
reduction. Seventeen new modules and 76 new audits independently rebuilt;
[complete clean stock replay](refinement-m69-clean-verification/README.md)
confirms all 930 cumulative standard-metatheory audit lines. These are
source-model results, not a native executable correctness theorem.

[M70 let/zeta and bounded replacement](refinement-m70-zeta-replace/README.md)
checks exact source grammar, genuine stock-exported let fixture, safe named
replacement and restricted logical memo/readback. Twelve new modules and 37
new audits independently rebuilt, cumulative 967. Physical native runtime,
allocator and compiler correspondence and general remaining kernel branches are
still open; stock Lean remains production verification.

[M71 quotient primitive package and typed reductions](refinement-m71-quotient/README.md)
checks the exact genuine stock quotient primitive export and Eq prerequisite,
restricted typed constructor reduction and independently verified beta transport.
Fifteen new modules and 70 dependency audit lines independently rebuilt, 1,037
cumulative source-model audits (through M69: complete clean replay; M70/M71:
independent new-module replay). No source Quot.sound credit and no complete
native-kernel or executable correspondence claim.

[M72–M75 completed quotient-selection and restricted reduction model](refinement-m75-quot-primitive/README.md)
adds [spine selection](refinement-m72-quot-select-complete/README.md),
[typed cold head normalization](refinement-m73-quot-major-whnf/README.md),
[dependent transport](refinement-m74-quot-major-transport/README.md), and
concrete independently checked quotient reductions. Forty-seven additional
source-model statements are recorded with stock dependency audit logs.

[M76–M78 segmented representations and slot-level correspondence](refinement-m78-idtable/README.md)
adds [segmented arena selection](refinement-m76-quot-arena/README.md),
[representation-preserving append](refinement-m77-quot-alloc/README.md), and
restricted exact lookup/intern/growth correspondence. Sixty-seven further
source-model statements were audited with official stock Lean, cumulative
1,151. Their standard metatheory assumptions are disclosed; this is not a
full native executable verification.

[M79 paired-word storage representation](refinement-m79-paired-word-storage/README.md)
adds fourteen independently replayed statements connecting bounded contiguous
word-array reads and writes to the abstract slot representation, including
exact bounded probe equality under a capacity-closed index advance, plus
lossless encode/read roundtrip and write/re-encoding correspondence. One
probe correspondence theorem is axiom-free; the remaining source-model
proofs disclose their standard metatheory dependencies. Cumulative 1,165
audited source-model statements. The actual native Rust execution and
compiled executable refinement, complete unrestricted kernel conversion
and validation, and the full no-axiom target boundary still remain open.
Stock Lean remains the sole production verification gate.

[M80 paired IdTable bridge](refinement-m80-paired-idtable-bridge/README.md)
adds five checked model theorems directly linking the M79 word-array probe
to the exact projected M78 named lookup and its hit, vacancy, bounded
termination and write-followed-by-lookup properties. Full source and slice
hashes are pinned; previously verified declarations are not counted twice.
Cumulative 1,170 audited source-model statements. The native execution and
trusted compilation correspondence remains open; production remains stock.

[M81 paired rehash refinement](refinement-m81-paired-rehash/README.md)
adds five checked mathematical theorems connecting actual prior modeled
rehash and growth definitions to the explicit paired-word array, including
empty-pair handling, complete finite reinsertion, representation and exact
new word count. Cumulative 1,175 audited source-model statements. Actual
Rust allocation/runtime/compiler and full acceptance soundness remain open;
production stays stock Lean.

[M82 paired insertion refinement](refinement-m82-paired-insert/README.md)
adds five checked source-model statements linking both threshold-selected
insert branches to prior lookup, storage and growth proofs, with exact
representation, size and length properties. Cumulative 1,180 audited
mathematical statements; actual native decoder/runtime/compiler and full
acceptance soundness still open. Production remains stock Lean.

## Native verification gate

The production switch requires a different claim from the incremental
source-model results above. For a pinned slean build, every successful
check of a specific Peanis artifact must imply that the same artifact and
original target were accepted by a formally sound checking semantics, with
its complete declaration dependencies satisfying the intended no-axiom
policy. Rejected valid artifacts are permitted for this soundness direction.

The proof must link the real input decoder and executable operations to the
abstract representation, then link every used inference and reduction to
the independently specified typing and equality judgments. The proof must
cover the actual runtime representation and trusted compilation boundary,
not merely a hand-translated pure model or matching benchmark outputs. The
current model lemmas are reusable toward this obligation, but they do not
yet discharge it.

The [Lean4Lean project](https://arxiv.org/abs/2403.14064) provides an independent
declarative reference for many of these relations. The
[official external-kernel overview](https://lean-lang.org/doc/reference/latest/External-Kernels/)
also records the formal soundness result for con-leche. Neither result by
itself verifies slean’s distinct native implementation. Aeneas’s
[documented Rust translation scope](https://github.com/AeneasVerif/aeneas)
is a possible method for safe sequential Rust fragments, not a turnkey
proof of all native runtime behavior. These are reference approaches, not
new production dependencies or authorization to switch verifiers.
