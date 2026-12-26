# Scope audit: which parts of Mathlib can be ported?

The versioned catalog is a named, pinned source-index inventory, not an exhaustive
Mathlib theorem census or an assessment of PA expressibility. Keep its syntax classes for compatibility and
layer an evidence-based scope review on top. In particular, `outside` means
outside the current first-order Nat scanner, **not** outside Peanis, ACA0 or PA.

## Independent axes

1. **Source declaration:** theorem, proposition-valued definition, other
   definition/structure, or unresolved name. Definitions are encoding work,
   not theorem proofs; retain them as a separate denominator.
2. **Encoding route:** direct Nat grammar; direct arithmetic with missing
   operations; signed or rational numbers; finite objects (lists, arrays,
   finite sums, finite groups/graphs/matrices); effective/representable
   countable objects; analytic statement with an explicit arithmetical
   reformulation; general second-order objects; arbitrary types, powersets,
   higher universes or structures; or unassessed. A route is a review candidate,
   not a claim that every declaration in the family is translatable.
3. **Evidence:** unreviewed; proposed encoding; reviewed structural encoding;
   pin plus host-verified equivalence (record exact theorem, hash, assumptions
   and all axioms); choice-free bridge; PA certificate accepted; exact source
   type import. Keep these facts independent: a semantic bridge is not a PA
   derivation, and a PA derivation need not have an exact Mathlib import.
4. **Foundation:** first-order PA, ACA0 with conservation applied when
   appropriate, stronger assumptions required by a particular proof, or unknown.
   A proof that uses choice or comprehension is evidence about that proof,
   not a lower bound on the strength required for the theorem.

Never use 'equivalent to True' obtained merely from the existing Mathlib proof
as an encoding. A correspondence must preserve the mathematical content,
parameters and quantifiers in scope. A finite specialization of a theorem over
arbitrary structures is useful, but is not the original theorem in full
mathematical generality. Label the specialization, and never count it as exact.

## Denominators and metrics

Historical catalog v1 contains 202,064 theorem slots (202,058 resolved and
six unresolved), plus 55,388 other declarations. The versioned v2 extended
repair preserves every v1 source row, adding 379 handwritten theorem names,
4,797 explicitly named alias theorems and 14,427 generated additive/dual
translated names. Its denominator is 221,667 indexed possible theorem slots
(221,661 resolved and six unresolved), with 648 arithmetic grammar targets,
598 Nat grammar-gap theorems and 220,415 outside-grammar theorems. The 5%
indexed target is 11,084 exact source names; the historical v1 target was
10,104. All numbers refer to the same Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`.

This is a named source-slot lower bound, not a count of PA-provable theorems
or independent mathematical results. Aliases and generated translations are
separately tagged declaration names, not proof credit for their origin. The
independent source-location and server-extension evidence is documented in
the [v2 migration audit](finite-data/catalog-v2-proposal/README.md).
Every new exact credit still requires its full standalone PA replay and fresh
original source-type verification. Other internal/generated theorem constants
remain unadmitted absent explicit reviewed source provenance.

Publish separate measures:

- source inventory reviewed / fixed source universe;
- explicit arithmetic encodings / reviewed source theorem slots;
- source theorem slots with a checked PA certificate / evidenced, pinned
  theorem targets;
- exact original-type imports / evidenced, pinned theorem targets;
- definition encodings / reviewed definitions (separate from proofs).

A target only enters the evidenced theorem denominator after a specific
arithmetic statement and corresponding source-level mapping have been recorded;
heuristic queue labels do not enter it. Track unique source declarations and
unique arithmetic pins independently. Keep the fixed-universe lower-bound
percentage alongside the evolving eligible-target metrics, and expose open
and unassessed classes. There is no general algorithm that computes the exact
PA-provable subset of arbitrary presentations of mathematics. For this finite
inventory we can improve the lower bound by verified encodings and certificates,
but we must not infer impossibility merely from a failed parser or proof search.

## Reproduce local evidence

`ScopeAudit.lean` is an optional scanner of elaborated expression types and
proposition-valued definition bodies. It does not inspect theorem proofs and
never modifies the existing catalog. It emits syntactic domain-head and constant
footprints to `.work/scope-footprints.ndjson` when run in the pinned Mathlib
Lean environment. Use these footprints for classification, never for proof
acceptance.

`ScopeExamples.lean` independently checks four definitional equivalences for
`Nat.div2`. Each was accepted in Lean 4.33.1 with zero axiom dependencies; their
original source names were in the old `nat` bucket. All four arithmetic PA certificates, standalone replays and exact source-type fresh imports are checked with zero axioms in `survey/scope-proofs/`. The earlier propext dependency was eliminated using Peanlib’s recursive division/remainder proof. These are supplementary exact ports (not yet integrated in the canonical grammar/comparison ledger). The RH definition in Mathlib is a distinct example: the
sibling riemann-peano project has an actual arithmetic equivalence theorem, but
its analytic bridge uses propext, Classical.choice and Quot.sound, and the
pinned Mertens goal remains open in PA. See `sources/scope-evidence.json` for
concrete reviewed entries.
The historical v1 source-only audit queued 42,334 theorem slots; its elaborated footprints from all 257,446 resolved source declarations expanded the prioritized review queue to 54,087 theorem slots. The v2 research scope is regenerated from the versioned catalog. These lane counts are heuristics, not an eligible denominator.

## Parallel encoding tranches

The first parallel milestone batch added 97 distinct exact source types: 29
Nat/Fin definitional and guarded arithmetic ports (18 PA pins), 34 positive
natural ports (21 PA pins), 14 finite interval-list and filter ports (14 PA
pins), and 20 signed integer ports (19 PA pins). Each exact port is backed by
a PA checker receipt, standalone Lean replay, and independent exact-type and
fresh-import audits with no axioms or extra premises. Shared pins still count
each distinct original theorem slot only once. See the reproduction notes in
[Fin/Nat](fin-linear/README.md), [PNat](pnat/README.md),
[finite data](finite-data/README.md), and [Int](int-tranche-one/README.md).
These are supplementary exact ports, not additional registered reusable
library lemmas. The global inventory is regenerated from the combined
evidence ledger; no candidate or specialization receives exact credit.
The second parallel tranche added another 97 verified source types: 46
Fin logical/order types, 29 PNat gcd/lcm and coprime types, 11 finite sequence
transformations, and 11 Int magnitude/order types. Reproduction details:
[Fin logical](fin-logical/README.md), [PNat gcd](pnat-gcd/README.md),
[finite data](finite-data/README.md), [Int magnitude](int-tranche-two/README.md).
The third parallel tranche contributed 87 net new exact source slots:
19 Fin/Nat bounded and subtraction-graph ports (five normalized exact
imports retain separately reported original source type dependencies),
27 non-duplicate PNat prime/capped arithmetic/division ports, 14 finite
filter/antidiagonal ports, 13 automated Int sign-case ports and 14 automated
binary-natural ports. One independently checked interval-disjointness PA
certificate for bag intersection awaits a faithful exact import and earns
no exact credit; an overlapping PNat coercion proof is retained but counted
only once. The updated private, optional replay artifact handoff preserves
the checker and independent replay audit and avoids duplicate compilation
before the exact host check. Audit and timing details appear in each cohort
README and in AGENTS.md.
The fourth parallel release adds 107 exact source types: 54 from the
arithmetic Nat/Fin graph scanner (seven direct, 47 normalized), 32 ZMod
full-domain residue/operation theorems (normalized), 14 signed-binary
theorems and seven finite natural-list fold proofs (six normalized). This
push crosses 1,000 exact source ports. A source-type dependency sweep also
identified earlier normalized proofs whose original type-spelling axiom
dependencies need separate display metadata; these saved proofs remain
axiom-free and are undergoing additional typed-let and raw-dependency
report audits, without changing the source count. The signed-binary
receipt premise field is extracted from actual standalone source rather
than guessed; the affected certificate and all exact/fresh imports were
rerun on pinned local Lean. No conditional ordinary theorem is treated as
unconditional.
The fifth parallel release adds 92 exact source theorem types: 56 signed
integer congruence/divisibility sources produced by an automatic
polynomial-ideal witness solver (55 PA pins), 19 automatic natural/Fin
arithmetic sources, 12 digit Horner-fold sources, and five structural Nat
monotonicity aliases. The first 78 earlier source-spelling audit corrections
are complete, with old PA certificates and stored proof sources unchanged.
All 485 supplementary exact source types were independently checked in the
pinned Mathlib environment against their raw type-dependency metadata:
196 dependencies-bearing normalized types and zero metadata discrepancies.
The new supplemental-type-dependencies release gate is mandatory for new
cohorts and does not establish PA proof acceptance by itself.
The sixth parallel release adds 92 exact source theorem types: 36 signed
integer cancellation/division/parity ports, 36 rational and nonnegative
rational representation/order ports, 12 new structural Nat power/binomial
bounds, and eight new digit reconstruction/modular ports. An overlap on
Nat.ofDigits_singleton was retained as independent evidence but not counted
twice. All 577 supplementary source types were independently audited against
their recorded raw type dependencies, with 246 normalized types and no
metadata discrepancies. See [the fixed holdout](scope-holdout/README.md) for
a diagnostic of remaining encoding gaps (40 targeted names, not an
estimate of total arithmetizability and not proof credit). The proof
pipeline now supports read-only receipt reuse and opt-in Replay-only
handoff for graph certificates; no historical proof hash was changed by
these improvements. The initial explorer uses a prehydrated source shard
without loading the entire default-directory catalog.The seventh parallel release contributes 83 distinct exact source slots:
18 signed-integer magnitude/sign or completion sources, 37 rational and
nonnegative rational normalization/product sources, 22 structural natural
number prime-power/difference/monotonicity sources, and six digit inversion
and membership-bound sources. The rational product operation now has a
PA-checked cross-gcd cancellation proof for its reducedness fields, not an
assumption that the original Mathlib operation is already choice-free.
The digit inverse corollaries share a checked reconstruction certificate;
its mathematical content is reused, not counted as additional PA pins.
Supplementary exact proof details are now loaded on demand from versioned
source-directory shards; the CLI/MCP source-certificate export provides the
underlying portable proof, separately from the exact original-type host
comparison. It does not imply that the host comparison itself is portable.

An independent literal-alias diagnostic at 1,286 verified source slots
found zero uncovered indexed theorem types alpha-equivalent to any current
port in the full imported Mathlib environment. Checking the narrower set
of 26 remaining source types sharing constant/domain footprints (37 pairs)
also found zero kernel-definitional matches. See
[the snapshot](scope-holdout/source-similarity-1286.json) and reproduce with
`node survey/source-similarity.mjs` using pinned Mathlib; the optional
footprint phase consumes the previously generated footprint inventory.
This only tests simple reuse, not mathematical equivalence or proof
search, and awards no exact source credit.

The eighth parallel release contributes 92 distinct exact source slots:
21 signed magnitude, divisibility and quotient/remainder sources, 29 rational
field division and addition/subtraction sources, 28 valuation and prime-power
sources, and 14 finite digit/range sources. A separate reusable valuation
graph gateway proves joint/scalar totality and functionality using seven
standalone PA receipts; it bridges the actual pinned maxPowDvdDiv,
padicValNat and divMaxPow computations through zero-axiom clean views. It
has no source-slot credit by itself. The source-certificate batch auditor
now independently replays unique portable receipts without conflating host
source equivalence with a fresh PA check. A separate
[slean differential benchmark](kernel-crosscheck/README.md) demonstrates
potential throughput gains but is not an implementation soundness proof.
The official pinned Lean implementation remains mandatory for all release
verification.

The ninth parallel release adds 90 distinct exact source slots: 39 extended
natural number sources (the full finite/infinite sentinel encoding), 15
signed gcd/lcm sources, 10 further valuation sources, 19 scalar natural
factorization sources, three finite-index list enumeration sources, and four
bit-index construction sources. Separate factorization and bitwise encoding
work establishes clean computational views; the factorization gateway has
independent PA totality/functionality receipts and is not counted as a source
port itself. The extended naturals include original full-domain top/finite
laws and arithmetic/order conversions, not finite specializations of generic
WithTop theorems. All counted proofs are checked using pinned stock Lean.

The tenth parallel release adds 86 exact source slots: 37 extended natural
arithmetic and power sources, including multiplication by infinity and zero
and both finite and extended exponents; 20 Fin structural order, injection,
involution and cast sources; 14 additional scalar factorization sources;
10 signed bit/division source types; and five binary index shift, order,
and full weighted reconstruction sources. All original types and explicit
raw dependency closure claims passed independent pinned stock-Lean checks.
The shared clean Nat/Int bitwise computational view is reusable gateway
support. It earns no source-slot credit apart from separately exact imports.

The eleventh parallel release adds 122 distinct exact source slots: 37 signed
bitwise/shift and power-spelling sources, 46 full Fin.succAbove and predAbove
finite-hole embedding/inverse/order sources, 25 scalar factorization and
Legendre-style factorial valuation sources, eight quantified ENat sources over
its complete sentinel domain, and six binary index sources. All 15 indexed
Nat.bitIndices source theorem slots now have exact ports. Four separate Int
function-equality sources have a verified zero-axiom pointwise reformulation
with an audited exact original-type iff using propext and Quot.sound; their
original equality is not kernel-definitional to the pointwise proposition.
They are transparently recorded as reviewed PA-only awaiting exact import,
not four additional exact source slots. A separate raw source dependency
audit confirms their recorded [propext] closure; no gate is weakened.

The twelfth parallel release adds 86 distinct exact source slots: 34 Fin
modular/cast/embedding/quantified parity sources; 20 concrete scalar natural
minimum-factor/valuation division sources; 12 prime-factor-list product,
member primality/divisibility and sortedness sources; all seven indexed
Mathlib BitVec source theorem slots; and 13 signed ZMod cast/congruence
sources with the original modulus-zero integer case preserved. The clean
minimum-factor existence/uniqueness graph gateway is separate from credited
source theorems. All accepted sources use pinned stock Lean, and no candidate
or duplicate proof slot is credited.

The thirteenth parallel release adds 99 distinct exact source slots: 25
signed ZMod representative arithmetic, parity and centered least-absolute
value theorems; 48 concrete Fin range, surjectivity, modular-residue, casting
and ordered-bound sources; 12 scalar minimum-factor and quantified lower
bound sources; and 14 prime-factor-list membership, unique factorization,
multiplicative and subset sources. The actual full source type and recorded
raw-dependency audit are retained for each; shared PA receipts are reused
without double-counting independent arithmetic pins. Stock Lean remains the
only release verifier.

The fourteenth parallel release adds 95 distinct exact source slots: 49
Fin cast, composition, signed/modular arithmetic, reversal, hole
injections and order sources; ten remaining centered least-absolute
ZMod residue sources (24 out of 24 related theorems in ValMinAbs);
ten concrete natural prime-counting sources, including both full
surjectivity forms; eight scalar valuation, factorization, and logarithm
sources; and 18 prime-factor-list and squarefree factorization sources.
All 35 theorem names containing primeFactorsList in the pinned
Data/Nat/Factors file are now exact, not the entire file. The separate
prime-counting constructive bounded-witness gateway and slean experiments
do not add source credit. All release gates still use official stock Lean.

The fifteenth parallel release crosses the one-percent lower bound with
84 net new distinct exact source slots from 85 verified supplementary evidence records: 28 ZMod representatives, modular
powers and coprimality sources (including every theorem slot in
Data/ZMod/ValMinAbs and Data/ZMod/Coprime); five final concrete Fin
conditional sources; 21 positive-natural-number arithmetic sources;
nine additional scalar factorization, prime-power and valuation
bound sources; and 22 prime-factor-list, scalar extensionality and
factor-count cardinality sources. The pinned Data/Nat/Factors module
now has 38 of 38 exact source theorem slots. One of the 22 factor family
evidence records (Nat.four_dvd_or_exists_odd_prime_and_dvd_of_two_lt)
was already counted through the canonical route and adds no net credit. Noncredit clean gateways
and separate slean metatheory experiments do not count as sources.
The denominator remains fixed and release verification is stock Lean.

The sixteenth parallel release adds 86 net new exact source slots from
88 independently verified supplementary records: 27 positive-natural
source statements including extended-GCD polynomial invariants and
bounded prime divisor existence; 27 nonnegative-rational source
statements using actual clean coordinates and order; 29 modular
inverse/unit and natural extended-GCD statements; and five scalar
logarithm, binomial valuation, prime-count interval bound and
distinct-prime cardinality statements. Two evidence records already
have canonical exact credit (Nat.exists_mul_mod_eq_gcd and
ZMod.coprime_mod_iff_coprime); neither is counted twice. Official stock
Lean remains the only release gate.

The seventeenth parallel release adds 105 net new exact source slots
from 109 independently verified supplementary evidence records:
16 modular/prime source records, 21 nonnegative-rational arithmetic
and order sources, 37 divisor membership and antidiagonal sources,
15 binomial-valuation and prime-power sources, and 20 extended-natural
arithmetic/order statements. Four Nat.Prime source records already
have canonical exact credit (dvd_mul, not_dvd_mul, coprime_iff_not_dvd,
dvd_mul_of_dvd_ne), so add no net credit. The new landmark tracker
has its own topical inventory and uses the existing audited source
ledger; external mechanization or a proposed encoding adds no coverage.

The eighteenth parallel release adds 96 net new exact theorem slots:
36 extended-natural lift and nested sentinel results; 26 divisor-sum,
perfect-number and prime-factor-set source statements; six scalar
prime-power characterization statements; and 28 nonnegative and signed
rational arithmetic sources. All independently audited in official stock
Lean. The landmark tracker now additionally contains the original 500
ranked ProofAtlas/Konsti topics (a frozen reported-status snapshot),
separated from the 100 classic topics and the exact global Mathlib
source coverage. External claims and candidate encodings earn no PA
proof credit, and overlap between topic lists earns no extra source credit.

The nineteenth parallel release adds 95 net new exact source theorem
slots: ten extended-natural power statements, three final scanned
scalar natural prime-power characterizations, eighteen signed rational
statements, twelve natural divisor/prime-set statements, eight signed
integer divisor statements, eleven signed Fibonacci statements, and
thirty-three natural bit/Boolean/shift statements. The denominator is
unchanged; each exact source identity has independent stock Lean type
and proof evidence. Slean M15-M17 research is separate, with no
production verifier change or coverage credit.

The twentieth parallel release adds 92 net new exact source theorem
slots: seven signed Fibonacci, seven signed square-root/order, thirty-six
signed rational, ten finite binomial/Fibonacci/combinatorial sum,
seven signed extended-gcd/Bézout and twenty-five natural bit-size/fill/
testBit statements. The extra exact Int.ne_zero_of_gcd result duplicates
an earlier source slot and earns no new coverage. Descriptions on 73
finite-data entries are corrected without altering any proof, source
identity or artifact hash. All distinct new ports use official stock
Lean; separately archived restricted-kernel research does not affect
proof credit. The landmark tracker has 603 entries after consolidation.

The twenty-first parallel release adds 177 net new exact source
theorem slots: 113 concrete signed integer unit, parity, negative-one
power and normalization/GCD/LCM/associated statements; 37 signed and
nonnegative rational power/floor/ceil/sqrt and arithmetic statements;
14 natural bitwise statements including the full Boolean truth-table
function; and 13 finite binomial, alternating, totient and Gauss sums.
Two additional exact parity results repeat previously credited source
names and do not increase coverage. All counted slots have independently
audited official stock Lean evidence. M21-M23 slean and Peanis stock
certificate-specific optimization remain research-only archives;
the legacy public proof checker pin and source evidence remain unchanged.

The twenty-second parallel release adds 89 net new exact source
theorem slots: 23 signed integer interval and congruence statements,
12 natural bitwise algebra/parity/order statements, 26 full arbitrary
finite-function/finite-predicate search and encoding statements, and
28 concrete squarefree and signed Möbius statements. The exact original
source types remain independently audited in official stock Lean.
Verification avoids one redundant check subprocess while retaining the
independent initial trial, task-pinned verified report, original input
byte checks, standalone stock proof, and fresh source import. Valid
source names with internal question/exclamation marks are now safely
constructed as explicit Lean.Name values; unsafe strings remain
rejected. Dedicated checker and slean conversion research are separate
from production proof credit.

## Separate verified semantic-equivalence evidence

A first pilot, [Nat.ModEq.multisetSum_zero](multiset-semantic-lead/README.md),
has a complete original source proposition and a PA-coded counterpart,
with the actual stock Lean kernel verifying both directions of logical
equivalence. The bridge uses exactly propext; the coded target itself and
standalone PA replay have zero axiom dependencies. The original source
proof is not used. The frozen packet includes fresh raw type checks,
receipt hashes, and reproducible stock build instructions. This result
does not count as an exact source port because the raw and coded types
are not definitionally equal, and it grants no exact coverage credit.

## Exact fragment integration

For new, already fresh-verified exact theorem fragments, the append-only
helper checks only the candidate artifact and source-mode records, rejects
already credited source names (including canonical matches), requires both
explicit original-type dependency lists, and compares the unchanged ledger
snapshot before replacing it. This speeds small batches without removing
the mandatory whole-ledger release audit.

```sh
node tools/merge-scope-evidence.mjs --write --names .work/new-source-names.json survey/cohort/entries.json
node survey/supplemental-type-dependencies.mjs --check --require-explicit --names-file .work/new-source-names.json
node tools/progress.mjs --write
node tools/test.mjs --quick
node survey/supplemental-type-dependencies.mjs --check
```

Omit --write for a dry run. The helper does not promote pending or semantic
records, cannot modify existing evidence, and is not a substitute for
fresh stock proof/PA replay or actual original-source compilation.

The [fixed-length digit cardinality](fixed-length-digits-card-semantic/README.md)
pilot adds another complete source-level equivalence: a noncomputably
defined finite set in Mathlib is interpreted by a first-order PA pair of
power/cardinality traces. Host uses the audited standard Lean axioms;
the PA projection itself has zero axioms. This semantic result remains
separate from exact coverage.

The [irrationality of √2](sqrt-two-irrational-semantic/README.md) is
a fully verified arithmetic equivalence for landmark #1. The original
Irrational statement is equivalent, with disclosed standard host axioms,
to the unrestricted first-order PA theorem that no natural square equals
2. The PA proof and coded target are axiom-free. This semantic proof
changes the landmark's formulation/proof status, not the exact source
coverage percentage.

A newly checked encoding boundary is arbitrary native Finset data: the
stock Finset carrier itself has a proof-bearing Nodup field whose
dependencies include propext and Quot.sound. A clean scalar projection
alone does not make a full original theorem over an arbitrary Finset
binder definitionally equal to a new clean carrier. Such source types
are a semantic-equivalence research frontier (for example, finite
cardinality via explicit coded representatives), not evidence of PA
unprovability. Scalar Multiset-to-Nat quotient lifts are instead sometimes
definitionally normalizable and can earn exact credit after the actual
source kernel gate.
