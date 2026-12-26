# M42 stock grouped source throughput: inline type classification probe

No production edits made by research worker, no new source credit. Exact
stock Lean 4.33.1 commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 and
pinned Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Current grouped
runners compile portable Replay, compile GroupedPort (with saved theorem
axiom audits), start another fresh stock process TypeProbe to determine
actual raw type dependencies, then independently run separate raw and
normalized fresh imports. The classification probe is not proof credit.
Optional patch performs the exact same TypeProbe commands in the already
mandatory GroupedPort compilation and extracts the same actual observed
dependency+zero-axiom lines after original clean theorem audit prefix.
Fresh raw/normalized imports and their source code, stock kernel
conversion/type checks, actual raw dependency equality, zero-axiom
saved theorem audit and opaque-inclusive source-theorem exclusion
remain byte-identical/mandatory. No predicted dependency metadata used.

Candidate patch inline-typeprobe-v2.patch, shared type-probe-plan.mjs and
both candidate grouped stock runner sources. The patch was node --check
validated and git apply --check successful on active repository without
applying it. Default OFF; explicit PEANLIB_INLINE_TYPE_PROBE=1 enables
only new uncredited grouped source slots and compatible import host source.
Any existing source entry or unsupported host uses the original separate
probe and identical original comparison/probe source bytes. No change to
existing receipt hashes or credit. Failed/malformed classification aborts
before fresh source credit. Current release validation remains mandatory.

Actual exact-source benchmark: two real previously committed large
same-receipt source groups, 29 list-vector-indexes (18 raw,11 normalized)
and 19 list-rotate-slow (all raw) using shared list-rotate-compose PA
receipt. Exact source/path/hash lineage independently read from verified
ledger, original committed artifact bytes verified. Probe blocks
reconstructed by removing only fresh-mode-specific blocks from actual
committed fresh source, using the actual existing runner's common probe
code. Canonical original port source theorem definitions preserved.
Both variants share same freshly stock-built immutable independent complete
Replay baseline. Every actual Port compilation new process, same exact
dependency output lines and saved theorem axioms in both variants; actual
mode-specific fresh imports separate stock processes and exact byte
identical output/source. Three alternating pairs each cohort, actual
stock port object bytes deterministic per variant across repeats.
Immutable baseline and objects rehashed before and after use.

Medians:
- 29 sources: classification port+probe12.703s -> inline port8.263s;
  host wall25.317 ->21.470s, incl common Replay28.297 ->24.465s
  (1.157x, ~13.5% time saved).
- 19 sources: classification11.300 ->6.404s; host wall17.951->12.685s,
  total incl common Replay36.256->30.997s (1.170x, ~14.5% saved).
48 distinct exact source slots were independently checked in these
benchmarks; none newly credited. First 29-source pair had noisy later
fresh imports and negative total; repeated alternating medians separate
classification stage savings and whole measured path. Not a broad 2x claim.

Shared helper actual-source test generated exactly the tested inline Port
source bytes in both cohorts, preserved legacy source and probe bytes,
forced existing-source and unsupported-host legacy, validated exact
actual stock classification rows against every existing fresh source log.
18 negative identity/log shape cases rejected: duplicate source/proof,
wrong saved axiom line, malformed/duplicate dependency list, absent,
truncated, unexpected probe or wrong prefix. Fresh audits unchanged.

Reproduce from original clean pinned Peanlib and actual Mathlib workspace:
scripts expect user home peanlib and landau-windows Lean workspace; set or
adapt path constants for another computer. Run in a new private output
directory with stock Lean 4.33.1 selected:
  python benchmark.py
  python repeat.py
  node test_helper.mjs
Only source, logs, manifests, actual measurements included; no .olean or
compiler binaries. Patch only after reviewing exact current runner versions;
existing stock production default remains unchanged in this packet.
