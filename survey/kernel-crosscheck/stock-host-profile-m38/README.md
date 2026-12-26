# Stock host-stage profile and grouped source audit research (M38)

The official stock Lean kernel remains the only accepted proof gate. This
packet contains no new credited source declarations, no production changes,
no compiled proof objects, and no native checker trust change.

Pins: released Peanis v0.0.3 `0635186e36a48abecdb8b6631ecef31db10b353a`;
stock Lean 4.33.1 `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`; Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`. The tested Windows executable
was copied from the independently built frozen official checkout into a
separate fresh exact-tag clone. No original pinned Peanis or production
Peanlib files were changed.

## Whole source path

Nine fresh-process runs (three distinct exact receipts, three rounds). Their
portable emitted Replay bytes were identical to the committed receipts,
and all six independent zero-axiom export lines were identical. The stock
standalone compiler produced Replay.olean under an empty LEAN_PATH; separate
actual Mathlib host support, exact comparison, and fresh import used the
pinned Mathlib build. First versus repeat processes measure file-cache
warming, not true power-on cold cache. Timing excludes gaps between
subprocess stages and does not isolate other machine workload. Three medians
in seconds, proof-file bytes 3,092 / 81,875 / 332,566:

- Pell polynomial: full 39.27, fresh host 27.04.
- odd-square: full 31.59, fresh host 19.20.
- Pell second recurrence: full 49.76, fresh host 27.14.

The 3,092-byte packet expands into 9,842 constructor rows after linking;
input JSON length is not a standalone complexity measure. Source host
import/compile is the majority, not just the producer.

## Same-case grouping

All source names, saved theorem bodies, existing exact outputs, axiom
lists and fresh modes match. The odd-square grouped source removes only
repeated import declarations, leaving exact original theorem and audit
blocks. Pell second recurrence uses the already authored grouped and
individual original source files. Both methods share exactly the same
freshly stock-built, hash-bound Replay and support artifacts within the
private benchmark session. No source-credit count changes.

- Odd-square, 3 normalized sources: separate six Port/Fresh subprocesses
  50.02s, grouped two subprocesses 15.04s, 3.33x on exact source gates.
  Including 23.95s common stock baseline: 73.97 -> 38.99s (1.90x).
- Pell second recurrence, 6 sources (5 raw, 1 normalized): separate twelve
  subprocesses 74.37s, grouped three subprocesses 20.63s, 3.60x on exact
  gates. Including 30.32s shared stock baseline: 104.68 -> 50.95s (2.05x).
  Actual independent raw and normalized imports remained distinct.

## Reusable opt-in stock group helper

`reproduction/grouped-exact.mjs` with `GroupedAudit.lean.inc` is an isolated
opt-in integration prototype, not production enabled. Trusted caller must
independently authorize the PA receipt and exact source identity list; it
cannot derive trusted authorization from untrusted case metadata. It
rebuilds the portable Replay under stock Lean, checks identical expected
six-line log, exact task/proof/replay/evidence bytes, builds support from
authorized source bytes, privately binds object/source hashes, and runs
each generated exact port plus isolated fresh raw / normalized sources.

Actual stock test passed both genuine groups (nine source declarations in
all). Raw type includes actual universe mapping, source-defining module
identity, actual imported saved proof's module identity, exact dependency
array, empty saved theorem axioms, opaque-inclusive reachable theorem
exclusion across all original source targets, and transitive negative PA
export requirement. Raw uses new exact theorem addDecl; normalized uses an
explicit typed-let Kernel.check of the original raw source type, without
marking it as raw axiom-free. Grouped mode unsupported syntax is rejected;
individual mode is an explicit same-stock-gate fallback, never a weaker
receipt verifier. The original producer and exact receipt authorization
remain mandatory outside this source helper.

Fourteen rejection tests passed: duplicate source, duplicate named saved
proof, source identity/module mismatch, mode mismatch, modified theorem body
for both actual groups, plus wrong actual source defining module rejected
by fresh stock Lean for both. Test asserts actual error diagnostic; result
summary retains final log line. Opaque-inclusive traversal is checked Lean
code; a separate dynamic explicit-opaque alias test harness is included
but not yet run in this frozen packet. The saved source and imported module
binding use actual Env.getModuleIdxFor? and Env.getModuleIdx? and source
type equality is stock Kernel.isDefEq.

## Cross-receipt support cache v1 (negative performance result)

Three distinct receipts (parameter, recurrence, invariant), 19 original
source declarations, with distinct stock standalone Replay for each and
identical actual independently audited source output. Exact stock external
import closure from Lean.importModules: 2,858 modules, 17,159 executable,
library and build artifacts, 2,788,354,217 bytes. Verified initial full
closure and SHA setup 30.676s, final SHA pass 4.995s. Private process-local
support key includes compiler/kernel build, pinned Mathlib closure, exact
module/options/source bytes, recursive imported support key/object bytes.
No Replay import permitted in reusable support. Source/object hashes before
and after handoff and actual fresh comparison logs checked. Five genuine
cache hits; six adverse probes rejected. The overly frequent imported-file
identity checks erased the gain: 99.07s fresh host vs 99.66s cached host
before startup overhead. This is **not an accelerator** at three receipts.
A second receipt-level external guard experiment is being prepared separately.

The external manifest path strings have been redacted for distribution, but
hashes and recorded original path-dependent key remain; reproduce by
running against your own exact pinned environment. The private cache is
session-only, not authority across processes or arbitrary file changes.
Ordinary stock trust model assumes no hostile concurrent file mutation;
not a kernel or compiler binary correctness proof.

## Reproduce

Use a separate fresh pinned Peanis v0.0.3 clone with official stock build
(`lake build`) and a clean pinned Mathlib workspace. Put reproduction
scripts inside the research clone (they determine their root from their own
filepath); profile scripts use the original Windows Peanlib path, adjust
those path constants for another location. Set MATHLIB_ROOT and
MATHLIB_WORKSPACE to the actual clean pinned mathlib checkout/workspace.
Run from a shell with stock Lean 4.33.1 selected:

    python profile.py
    python host-profile.py
    python group-profile.py
    python support-cache-profile.py
    node grouped-exact-test.mjs

The last test verifies checked-in artifact bytes against git HEAD. Keep
artifacts and per-case evidence independent, and do not change the
production pin or ledger. The optional opaque/incorrect-proof adverse
harness `node grouped-exact-adverse.mjs` uses the actual generic-group test
output in the same fresh private directory. On unsupported cases keep
using original source verification, never count a failed grouped request
as verified evidence.
