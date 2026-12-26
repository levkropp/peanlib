# M42 combined small safe stock grouped throughput improvements

Source-only review packet. No production changes, no native trust, no
persistent support object cache, no new source proof credit. Both flags
are default OFF. Stock Lean 4.33.1 819816b2e0a3bf405af45ae5c7af2491d8f5bee6,
pinned Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Entire stock PA
and source fresh import correctness policy unchanged. Parent independently
validates the full merged ledger for any release.

## Patch versions

- append/inline-plus-append.patch applies to both current original
  scope-grouped runner versions; includes the two shared helper modules.
- append/append-only.patch enables only incremental metadata helper
  against original versions.
- append/append-after-inline.patch adds the incremental metadata helper to
  the previously tested inline version.
- inline-evidence/reproduction/inline-typeprobe-v2.patch adds inline
  classification only. Original inline packet manifest SHA
  0c65ef9f1a0c4b50c14f484873303dc232b6d369973783cb889d9b62f00eb449.
- candidate-combined contains exact source files for both opt-ins.

All candidate JavaScript files syntax checked. git apply --check succeeded
on active original repository for combined and append-only, and for
append-after-inline on exact private candidate inline sources. No patch
applied to active files by research worker. Root should review and test
flags on new cohorts after current numeric validator release.

## Opt-in 1: classification inside mandatory stock Port

PEANLIB_INLINE_TYPE_PROBE=1 only for new/uncredited groups with expected
normal import host syntax. Existing source entries forced legacy source
bytes and original standalone probe. Actual original TypeProbe commands,
dependency array and clean theorem audit output retained; now evaluated
inside mandatory fresh stock GroupedPort compile, no extra Mathlib import.
Raw/normalized mode-specific fresh stock imports remain separate and
source-identical, including exact Kernel.isDefEq, raw deps equality,
empty saved axioms, raw addDecl or normalized typed let, opaque-inclusive
source exclusion. No classification result itself confers credit.

Three alternating repeat pairs, 48 real existing source slots as
independent benchmark only:
- 29 list-vector-indexes: classification median12.703 ->8.263s,
  total incl common fresh stock Replay28.297 ->24.465s, 1.157x.
- 19 list-rotate-slow: classification11.300 ->6.404s,
  total incl common fresh stock Replay36.256 ->30.997s, 1.170x.
Exact same actual per-source observed type dependencies, same raw/
normalized fresh source hashes and fresh audit output bytes in all runs.
Actual helper source generation exactly matches tested inline sources;
legacy byte identity, existing source guard and 18 negative actual log/
identity tests all checked. Prior inline packet detailed logs retained.

## Opt-in 2: worker disjoint append metadata validation

PEANLIB_INCREMENTAL_APPEND_AUDIT=1 runs one actual full existing-ledger
supplementalCoverage (same catalog and exact source/receipt audits), then
runs exactly the same validator on only additional rows whose source names
are disjoint from the entire existing ledger. Every new exact receipt,
actual source/bridge/import artifact/hash, raw/normalized dependency
metadata and source name still independently checked by the normal
validator. No persistent cache or trust in previous metrics. Duplicate
proposed source, mismatched existing row, missing/pending/new identity
mismatch rejected. If no new rows, full existing ledger audit still runs.
No existing artifact writes between current old base and merged scan; this
optimization uses the same stable-snapshot/normal worker assumption. Full
merged release audit remains mandatory independently. Default legacy
continues original full base + merged validation.

Actual committed 3,524-entry snapshot SHA
55e4dd4df335f9f84a3c1dc8028cb2207b8a1e3d3cb1501923a3755c26b0ecaf.
Removed 48 actual existing group aliases from test base to simulate a new
disjoint append, without editing production ledger or artifacts.
Same normal full existing base 3,476 rows: 8,003.329ms; actual complete
full merged 3,524 rows 8,314.571ms; exact 48 fresh rows 68.305ms.
Legacy metadata wall16,317.900ms vs incremental8,071.634ms (8,246.266ms
saved, 2.02x metadata stage only). Complete 3,518 exact and 5 pending output
rows deepEqual to actual full merged audit, including row metadata order.
Catalog load382.232ms common. One actual snapshot trial, not general
whole-pipeline 2x claim. Five negative identity/source cases reject,
including actual fresh receipt SHA mismatch; pure helper tests verify
default full base+merged, opt-in actual base+fresh call sequence, no-new
full base and changed existing refusal.

Reproduce on existing pinned stock/mathlib/Peanlib environment. Previous
inline source benchmark scripts and exact source/log hashes in
inline-evidence. Run append/append_benchmark.mjs in private directory
with candidate helper path as in original experiment (adjust repo paths
and module import location to your local research layout); it snapshots
current committed ledger via git show HEAD and selects actual 48 known
exact group cases. This is read-only. append/append_helper_test.mjs
exercises default and opt-in call patterns. Exact benchmark snapshot
counts/timings in append/append-audit-measurement.json. No compiled
objects or private executable caches delivered.
