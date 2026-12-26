# Final stock-only grouped source checking prototype, M39

Source only; no .olean/.ilean/compiler binary; no production code or ledger
change; no adoption of the experimental shared support cache.

## Exact pins and boundary

Official stock Lean 4.33.1 commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6.
The wrapper explicitly selects ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1 and
checks this exact version and release commit. Pinned Mathlib
0df444a360eaa60ab8c11dca51a86af692955474 with the existing workspace
validator and actual pinned build import paths. Checked PA receipt revisions
accepted in this prototype only: v0.0.2 5ec2bb3e7d589dc418d246a1c425bdadf5f21fb0
and released v0.0.3 0635186e36a48abecdb8b6631ecef31db10b353a, schema
peanis/checked-pa/v1. Exact six replay axiom declarations, receipt
checker flags, actual source/linked proof/replay/evidence byte hashes,
and independently stock compiled Replay are mandatory. This is an opt-in
source-stage helper; exact PA producer/authorization from the normal
Peanlib workflow remains mandatory. It does not itself credit the ledger,
reconstruct a receipt, use native_decide, or trust shipped slean.

Tool: reproduction/grouped-exact.mjs with GroupedAudit.lean.inc.
API: prepareStockAuthority({repo,work,receipt,supports,authority,cases})
returns a private live token. runCheckedGroups(token,{mode:'grouped'})
checks all same-receipt cases in one stock Port compilation and separate
fresh raw/normalized import processes. Explicit mode:'individual' uses
the same exact stock source gates, one source at a time; no weaker
fallback and no silent group failure credit. For unsupported syntax,
historical receipt or missing authoritative metadata, use existing stock
source verification. Caller must be a trusted source-port producer with
independently fixed target names/module identities and receipt authority;
untrusted proof blocks/path metadata do not authorize themselves.

## Hardened guarantees and actual tests

Opaque-inclusive transitive traversal uses actual env ConstantInfo
value? (allowOpaque := true) plus used constants from dependent types.
Every original source theorem in the cohort is forbidden transitively
from every saved proof; actual negative replay export required, empty
saved theorem axioms, direct actual source type/level substitution,
kernel exact conversion. Fresh raw cases independently addDecl of the
original raw statement and collectAxioms; normalized cases independently
Kernel.check the typed-let original raw statement and retain the exact
nonempty raw dependency array. Source theorem declaration's actual module
and saved theorem's actual GroupedExactPort module are checked through
Env.getModuleIdxFor? / Env.getModuleIdx?. The stock Lean source audit also
resolves actual module object paths through findOLean + canonical real
paths and checks them against wrapper-controlled private baseline/Port
and the actual pinned Mathlib library. All support modules, Replay and
the imported Port are path-bound in each real process. Strict private
manifest rejects nonregular entries and compares all local artifact
bytes before and after each handoff; explicit compiler executable hash
and exact stock release version enforced.

Actual fresh stock grouped test on nine real exact Mathlib source slots:
- odd-square: 3 normalized, each raw [propext]. Port and independent
  fresh normalized wall 13.113s. Same hardened individual fallback
  verified the same three sources in 39.934s. Shared stock standalone /
  support baseline 12.749s, unchanging. This is a single paired sample,
  not a broad machine-independent speed guarantee.
- Pell second recurrence: 6 sources, 5 raw and 1 normalized [propext].
  Actual grouped Port plus separate fresh raw and normalized wall 19.156s.
- 22 rejection tests in the main actual harness: duplicate source/proof,
  source/module/mode/body mismatch, injected metaprogram, foreign live
  authority, nonregular support directory, private bound Replay object
  tampering, and actual fresh source defining module mismatch in each
  real fixture.
- Four further actual stock negative tests independently reject a wrong
  source module, wrong real existing GroupedExactPort object path (same
  module name, different genuine receipt), wrong saved proof's raw source
  type, and an explicit opaque alias of Nat.eight_dvd_sq_sub_one_of_odd.
  The opaque probe confirms saved theorem directly references only an
  actual .opaqueInfo hidden alias whose value references forbidden source;
  stock opaque-inclusive traversal rejects it. Raw diagnostics included.

Independent actual imported Env inspection on the hardened group artifacts:
2,709 modules odd-square and 2,864 Pell. All actual resolved module paths
under authorized private baseline/Port or pinned search roots; actual
source declarations in Mathlib.NumberTheory.Multiplicity / PellMatiyasevic,
all nine saved proofs in the exact actual private GroupedExactPort
artifact, actual Replay.exportedNegative in exact distinct private Replay.
Raw closure logs path-redacted for distribution; all names retained.

## Prior measured throughput

M38 source-only packet manifest SHA 60c8a40d5afd74f4b9e167a849ef446532751ebf9124a21e4fd6a5e56dbdce21.
Actual v0.0.3 9-run whole source-stage profile and alias-group evidence:
same three-source stock gate 50.02 -> 15.04s (1.90x total incl common
stock baseline, 73.97 -> 38.99s); six-source source gate 74.37 -> 20.63s,
2.05x total incl common baseline, 104.68 -> 50.95s. The source stage
was the largest actual end-to-end component, not producer-only.
These same-source group experiments preserve independent exact fresh
source gates and source credit; no duplicated source declarations counted.

## Experimental cross-receipt support cache v2 (not accepted production)

Same three distinct source-certified Pell receipts, 19 exact source slots,
each distinct standalone stock Replay. Actual official import closure
2,858 modules / 17,159 runtime/build files / 2.788GB. Same-process
private support key includes exact compiler/toolchain and external
artifact SHA set, exact source module/command options/source bytes,
recursive imported support object hashes. No Replay imports permitted.
Full external bytes SHA initially and finally, actual resolved file
identities before/after each receipt; same stock/no hostile concurrent
filesystem modification model. Private support artifact bytes checked
on every install, bound local dependency object hashes, no arbitrary
disk cache. Fresh/cached support .olean/source/log bytes identical,
actual distinct grouped exact-source fresh audit logs identical. Five
cache hits and seven rejected adverse probes.

Single warmed-pair actual host stages: 80.903s fresh, 62.893s cached.
Include external closure+hash 10.243s and final complete rehash 3.373s:
76.509s cached net. Add same 29.985s standalone for all 3 receipts:
110.887 -> 106.494s (1.041x net, only 4.39s saving). Earlier colder
v1 external setup 30.676s and per-module guard overhead eliminated win.
Do **not** adopt as default; the cache remains experimental. Larger
actual repeated-receipt batch could amortize setup but not yet proved.
No external byte hash shortcuts represented as native proof guarantees.

## Reproduce

Use the existing clean pinned Peanlib + Mathlib workspace. In a shell set
ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1, MATHLIB_ROOT to actual Mathlib
checkout, MATHLIB_WORKSPACE to its working Lake project. Put these
reproduction scripts in a new private writable research directory
(they generate their own temporary files there). The fixture harness
expects Peanlib at HOME/peanlib; adapt that path for another machine.
The actual checked fixtures are verified against git HEAD, current
explicit source ledger metadata, and saved source artifact bytes.

    node grouped-exact-test.mjs
    node grouped-exact-adverse.mjs
    node grouped-exact-closure.mjs

The first tests grouped and explicit individual stock modes. The second
and third use its private research output and actual .olean objects;
source-only package deliberately does not ship those compiler objects.
Optional standalone check of audit code: lean GroupedAuditCheck.lean.
For prior v0.0.3 profiling/experimental cache, see M38 instructions:
place profile scripts in a separate exact-tag Peanis release clone
with prebuilt official stock executable, use frozen receipt inputs, and
run python support-cache-profile-v2.py only as research, not production.

Artifact manifests list actual checked object/source hashes but never
ship compiled objects. A failed, unsupported, changed or mismatched case
cannot be credited; use existing stock verification instead.
