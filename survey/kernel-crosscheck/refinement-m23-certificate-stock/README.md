# Certificate-specific stock Peanis v0.0.2 research candidate

Research only; no production pin, public Peanis version or slean change.
The original frozen Peanis source revision remains eeb77c79c5cb80abfa709301af9cc02f0c346081.
The isolated local candidate source commit is 7470659aed1d47b803bc0f8935e942a853078b94;
candidate.patch reconstructs its source changes from the exact base, and
candidate.commit.txt records the local commit object. No compiled objects
are archived. Build and test with official Lean 4.33.1.

CertificateRules.lean is the independent experimental check-proof
producer. Ten constructor-rule helpers prove the original check
Boolean acceptance equation and the certificate-specific accept
equation, all without axioms. The untrusted producer builds shared
constructor code and an actual stock-kernel checked proof at the exact
input target and certificate type; kernel checks, not its native result,
establish acceptance. Full stock independent import audit confirms
identical actual raw target/certificate expressions and six old output
types, including rechecking the ACTUAL new verified theorem proof value,
for small, medium and large real fixtures. All zero axioms; hole and
wrong-target rejected. benchmark.json holds three alternating same-input
stock run timings. Median medium legacy 6470ms vs checked 3381ms
(1.91x), large 14470ms vs 5010ms (2.89x). Small proofs favor the old
route. This is not a slean or generic compiled-binary correctness result.

The isolated actual CLI adds verify-checked/emit-checked (forced PA) and
verify-fast/emit-fast (hybrid threshold 256 primitive proof nodes).
All require task pins; exact new receipt schema peanis/checked-pa/v1
has verifiedBool true and actual emitCommand. Old defaults and unsupported
ACA0/estimate paths are retained. 115 build jobs incl Audit and Tests
passed; unchanged 1076 zero-axiom project theorems, 127 rule projections.
Twelve CLI regression cases and independently compiled standalone small
and medium checked receipts passed. See cli-summary.json.

## Dual provenance and actual end-to-end pipeline

Do NOT replace the old global pin; it identifies historical artifacts
as well as the currently approved production checker. The separate
checked-receipt.mjs is a research-only explicitly pinned schema gate.
It verifies source/import structure, exact historical task and proof
hashes, task pin, theory, independent preflight, exact six stdout and
standalone audit lines, and existing export-premise shape. It leaves all
historical receipts untouched. test-checked-receipt.mjs reconstructed
the original legacy evidence byte-semantically and rejected 13
adversarial schema/provenance/receipt mutations. This is metadata
validation, not a replacement for running official stock Lean.

checked-provenance-pilot.py pilots both receipt paths on the same
immutable existing source corpus
survey/nat-rootlane-bits/evidence/struct_ea79627a2fa88d0f,
with one full exact raw theorem Nat.bit_mod_two and one exact normalized
Nat.bodd_bit, each recompiled from its unchanged comparison and fresh
import sources against the pinned Mathlib revision. Both routes produced
identical fresh reports and historical file hashes remained unchanged.
PilotReplay.lean, research-receipt.json and actual logs retain the new
receipt separately. One full paired pipeline measurement showed
check+verify+emit+independent standalone 8.781s legacy vs 7.438s checked,
and full bridge + exact/fresh comparison 19.343s vs 19.157s. Host
comparisons dominate this particular proof; do NOT extrapolate the
large isolated-proof median speedups to total Peanlib throughput.

To rerun, rebuild the isolated exact candidate in .work/peanis-v002-checked-candidate3
and the existing old Peanis checkout. The Windows pilot script assumes
the sibling Mathlib workspace landau-windows/lean, and runs from Peanlib
root. Then execute the separate Node gate test. The local candidate
revision is deliberately not added to the production legacy allowlist.
The next work is dual-provenance routing for future source cohorts and
a dedicated independently verified native PA checker; stock production
proof generation and source correspondence remain unchanged.
