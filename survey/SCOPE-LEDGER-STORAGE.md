# Scope evidence: lossless sharded storage

This is a storage format change only. The logical scope ledger and its existing
version-1 exact source evidence schema are unchanged. There is no change to
proof artifacts, source coverage credit, catalog denominator, generated UI,
or stock-Lean validation. The canonical path `sources/scope-evidence.json`
is now a small format-tagged manifest. Each ordered shard is an immutable
canonical JSON array under `sources/scope-ledger/<sha256>.json`, at most 8 MiB.
Its digest, byte length, row count, and the logical complete prior ledger digest
and count are verified by the reader. All original row fields, including
arithmetic formulas, source matches, pending rows, and all evidence paths and
hashes, are preserved without rewriting proof bytes. Do not load the manifest
as if it contained an entries array.

## Migration on an arbitrary current legacy revision

From a clean isolated checkout of the intended latest proof commit, after
applying the **code-only** storage patch:

    node tools/scope-ledger.mjs inspect
    node tools/scope-ledger.mjs migrate EXPECTED_PHYSICAL_SHA256_FROM_INSPECT
    node tools/scope-ledger.mjs inspect
    node tools/scope-ledger.mjs export .work/scope-evidence-legacy.json

The required digest is a compare-and-swap guard for the actual current
monolithic file. The migrator refuses pre-sharded input and stale snapshots,
requires exact byte identity of the legacy serialization, and preserves its
logical SHA. Compare the two inspect outputs' logical SHA/count and export
bytes; only the physical SHA changes. Stage the manifest and all referenced
shards together with the code-only patch. Do not use shards made from another
revision: rerun migration from that revision's actual legacy bytes.

## Current workflow

- `tools/environment.mjs` `json('sources/scope-evidence.json')` transparently
  returns all complete logical rows. `read(...)` returns the exact historical
  one-entry-per-line legacy serialization, including the final newline.
  It verifies the immutable physical shard digests first.
- `tools/merge-scope-evidence.mjs --write ...` remains the only canonical
  append path. Its ordinary proof coverage audit is unchanged, and the full
  release and actual raw Mathlib source checks still run. Storage appends
  only new immutable shards, then publishes a new manifest with an exclusive
  writer lock and compare-and-swap check against the checked snapshot.
  Never write the manifest with a historical generator's JSON serializer.
  The environment save helper rejects writes to the canonical path.
- `node survey/supplemental-type-dependencies.mjs --require-explicit
  --names-file .work/new-names.json` uses the logical default and accepts a
  separate explicit monolithic export with `--ledger`.
- `tools/release-regressions.mjs` snapshots physical manifest and all shard
  hashes, as well as the other release inputs. Existing source-certificate
  and receipt audits retain the same logical ledger SHA field.
- Recovery/checkpoint bundling must archive the actual manifest and **every
  referenced shard** (ordered inventory returned by `scope-ledger.mjs inspect`).
  After restoring, rerun inspect and verify both logical SHA and all physical
  hashes; never archive a legacy export as if it were the canonical manifest.
  The export lives in ignored scratch, not Git.

## Historical reproduction and remote Git reads

Many archived survey generators were frozen before sharding; do not edit
their historical proof/evidence files. Generators reading through the standard
environment helper work transparently. For direct Python/Node file reads use
the explicit untracked legacy export, adapting only the scratch run's input
path. For a historical generator that used `git show REF:sources/scope-evidence.json`,
export the ref's logical snapshot from the same repository; all shards are
read at the resolved immutable Git commit, with the same validation:

    node tools/scope-ledger.mjs export-git ../peanlib-public origin/main .work/historical-scope.json

Point the scratch generator at that export rather than interpreting the
manifest as rows. For a legacy reproduction that cannot accept a path
override, put the exported legacy JSON at the expected path in a separate
disposable scratch copy (never in the active release checkout). Do not stage
that compatibility file; it exists solely for archived proof-generation
reproduction. Any old direct writer must emit its proof fragment and use the
strict current appender, not overwrite the canonical manifest. A historical
raw file consumer now fails closed rather than reading a partial compatibility
index with misleading theorem counts.

## Integrity and tests

`node tests/scope-ledger-storage.mjs` covers legacy-byte roundtrip, multi-shard
append, immutable old shard bytes, stale append, duplicate source, lock,
manifest path/size/count/pin/digest/order corruption, shard-byte corruption,
export refusal at the manifest path, and Git-ref legacy and sharded exports.
Then run all normal repository release regressions; generated proof/UI assets
should be byte-identical in this storage-only migration. If an interrupted
append left an unreferenced immutable shard, it is harmless and uncredited;
remove only after verifying which manifest is active and that no writer is
running. A stale lock must be investigated rather than automatically bypassed.
