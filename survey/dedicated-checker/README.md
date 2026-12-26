# Dedicated native Peanis checker research

Goal: increase verified Peanlib throughput, not replace its first-order
PA foundation or admit any new trusted axioms. Production uses the
official stock Lean checker and independently checked Mathlib bridges.

The first direct reference is the existing Peanis.check and Peanis.accept
with the official stock Lean check_correct and accept_sound theorems.
The compact typed proof trace in lean-reference/TraceCore.lean is a
separate experimental representation. It checks exact indexed prior
judgments, rejects forward/wrong-context references, implements the
nine PA proof rules and reconstructs the exact original certificate.
The actual evaluator and verifiedIsPA/verifiedSound report zero axioms
in stock Lean. It excludes the ACA0-only proof operations. It is not a
verified compiled executable: proof fields erase during compilation,
and the underlying runtime still needs a refinement guarantee.

All three existing small, medium and large input data fixtures passed
exact reconstructed-constructor-data checks and adverse examples.
Measurements within Lean showed direct compiled acceptance below the
1ms timer resolution, while the redundant trace context checks and
reconstruction took 219ms (2734 rows) and 1806ms (6976 rows).
Consequently the preferred native executable path is the direct compact
typed input decoder plus recursive PA checker, not a context-heavy
proof trace unless a more efficient verified interning scheme warrants
one. These are individual exploratory measurements, not total port
throughput measurements.

## Planned executable assurance

Use the HOL4/CakeML verified compiler pipeline as the leading path to
machine code assurance. Candle is an end-to-end verified HOL Light
implementation; Peanis does not require a generic higher-order logic
kernel. Instead verify the particular PA proof checker, exact
constructor stream decoder, target binding and failure behavior
against the independent PA specification, then obtain a verified
translation and compilation result linking the actual executable
binary to that checker. Require that accepted proof certificates have
a valid PA derivation; reject type mismatches, malformed encodings,
forward/cyclic references, invalid proof rules, extra input and wrong
authorized targets. No compiled Boolean output or unverified translation
is entitled to proof credit.

Even a fully verified PA-native checker cannot by itself certify the
unmodified Mathlib source type. Preserve an official stock-Lean
standalone proof and exact fresh-in-source comparison. A genuinely
independent verified native checker may eventually replace redundant
PA verification passes while preserving both independent validation
and the source-bridge proof. Existing historical receipts and exact
checker provenance remain bound to their original pin.

## Automated alias exploration

alias-discovery/AliasScan.lean is an untrusted candidate search against
the pinned compiled Mathlib environment, not a checker or evidence
generator. With 2737 known distinct existing/queued source types,
it inspected 199317 uncredited indexed theorem names (2 names missing
from the imported environment) and found zero new matches under its
raw alpha/binder-insensitive structural fingerprint followed by stock
kernel definitional equality. This is not a proof that no further
definitionally equivalent or arithmetizable theorem exists; it only
rules out a cheap additional raw-type alias batch under this specific
fingerprint. No credit is granted.

## CakeML verified-compilation route

The [HOL4/CakeML checkpoint](cakeml-hol4-checkpoint/README-research.md)
contains all tested source theories, typed input semantics, hand-written
CakeML prototype and benchmark scripts. At the exact official release
HOL4 pin, the source theorem proves accepted canonical bytes select an
exact PA derivation and a truth under all standard natural-number
valuations; the separate authorized-target gate requires the exact
expected formula. The [addendum](cakeml-hol4-addendum/ADDENDUM.md)
supplies the verified persistent integer-map decoder refinement and an
independently stock-verified exact target literal. It does not yet
connect the hand-translated CakeML executable benchmark to the HOL4
logical theorem via a proof-producing translator. Native acceptance
alone remains research, not production credit. The minimal native Lean
benchmark is a fairer comparison than a binary with irrelevant imports.

# Actual checked-stock source pilot

The first independently verified new source declaration is
Nat.isStrongDvdSequence_fib, with the original full raw source type and
no source-type axioms. Its PA replay uses the explicit checked-stock
receipt and a separately compiled, namespaced historical-stock Fibonacci
totality auxiliary. It does not join incompatible standalone preludes.
The independent re-replay audit in this directory regenerated the exact
original task, proof and standalone replay bytes under the candidate pin
and passed the six ordinary Lean zero-axiom declarations.

A single run on the same immutable task/proof recorded 75.462 s for
the checked route and 82.294 s for the legacy route (8.3% wall-time
reduction). The legacy replay is 427107 bytes; the checked replay 440295
bytes. This is a real paired input comparison, not a repeated benchmark
or a claim about all proofs. Both use official Lean 4.33.1.

The [full proof-producing translation checkpoint](cakeml-translated-checkpoint/TRANSLATED-CHECKPOINT.md)
now contains the actual HOL-to-CakeML theorem for the entire authorized
byte checker, including exact parsing and target binding. Its certified
AST and official parser round trip were produced by the actual pinned
translator. The source-only theorem is a substantial additional result;
the compiled executable still lacks the application-level I/O and
machine-code correctness theorem. It must not authorize any source credit.
The exact official regression build requires substantially more RAM for
the full backend/bootstrap theorem chain than the current cloud machine
has. Targeted I/O and reusable host-pinned authority parsing remain
research work; production continues to use stock Lean.

[Reusable authorized-target translation](cakeml-generic-checkpoint/GENERIC_CHECKPOINT.md):
the generic authority-prefix parser and complete proof-stream target gate
are now mechanically verified, and the actual HOL-generated native
program ran the same executable with multiple separately pinned targets.
This establishes reusable verified source/AST logic rather than compiling
once per source theorem. The application I/O and actual machine-code
theorem remain unverified; stock Lean continues to authorize Peanlib
receipts.

The [concrete authority audit](cakeml-authority-addendum/HOL4-GenericFixtureAudit.log)
then proved the exact 1,322 bytes of one real pinned target decode to
the independently stock-audited PA formula. It is an input-binding
theorem, not a machine-code correctness claim.

[Fair reusable native benchmark](cakeml-generic-benchmark/BENCHMARK_GENERIC.md):
two balanced runs of 24 fresh processes per language and input, both
using the same authority, proof, exact target gate and complete output
record. On the realistic 9,956-row proof, child CPU medians were 30.29 ms
for CakeML and 20.04 ms for minimal native stock Lean (CakeML about 1.51x
slower). CakeML launched faster for tiny examples, but no large-proof
throughput gain was demonstrated. Hence the stock proof producer and
proof reuse remain the practical acceleration priorities; the dedicated
checker research is valuable for independent verification, not an
assumed performance win.

## Verified application I/O source checkpoint

The [actual TextIO source proof](cakeml-textio-source-proof/TEXTIO_CHECKPOINT.md)
now gives a checked characteristic-formula theorem for the real CakeML
`pa_main` closure, including modeled stdin consumption and exact stdout
record; the actual application declaration AST and official logical compiler
input serialization are also bound. Eight ordinary HOL4 theorem reloads
passed with zero extra axioms or hypotheses. This closes the earlier
application-function I/O source boundary, not the whole-program FFI,
installation, compiler-output or native machine-byte boundaries. It does
not retroactively certify the previously benchmarked executable. Production
uses the official stock Lean v0.0.3 producer and independent Lean replay;
no source coverage credit is awarded for alternate checker research.
