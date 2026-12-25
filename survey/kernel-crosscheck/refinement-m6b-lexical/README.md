# M6b — canonical lexical and typed NDJSON writer identity

Research proof packet for exact slean v4.33.1-slean.1.16.0, upstream commit a4a914958b8daf0f66f02625f6a7455b61d6ac00, with M6 sequential restricted decoder patch. This is a stock Lean 4.33.1 metatheory packet, **not** a Peanlib proof port or a soundness proof of all Rust or slean.

* Bytes.lean: arbitrary natural-valued byte-list escape model, left inverse; actual ASCII-special byte-position/prefix-copy loop modeled relationally and proved equivalent to bytewise encoding. Non-ASCII bytes unchanged. UTF-8 is a subset; splitting at an ASCII byte is safe for valid Rust &str.
* Decimal.lean: exact repeated quotient/remainder decimal recurrence; evaluates to original n, injection, 20-byte u64 stack buffer sufficiency and ASCII-digit property.
* Tokens.lean: prefix uniqueness across strings, decimal naturals, boolean, punctuation tokens under legal number boundaries.
* Frame.lean: all these bytes contain no raw LF; split-line is a left inverse; framed record sequence identity.
* Tree.lean: complete ordered JSON tree grammar for canonical restricted NDJSON, comprising byte strings, nonnegative integer numbers, booleans, arrays, and objects (ordered field lists). Proved all trees automatically have legal numeric boundaries, exact whole-tree byte injection, and exact JSON record-stream identity. Negative/fractional numbers, null and whitespace are not in this canonical writer's admitted subset.
* Rows.lean: explicit actual writer key ordering, nested object/array schemas and types for metadata; names; universe levels; expressions incl. binderInfo, singleton literal forms, empty metadata; axiom/def/theorem/opaque/quot declarations; tagged inductive blocks. Proved Row.byte_identity for all such schema values.
* InductiveRows.lean: exact typed fields for inductive type, ctor, recursor, recursor rule, including array order and all flags/counters; proved IndBlock.byte_identity.
* source_tie.rs: exact HEAD and Git blob pins for Rust json.rs, write.rs and M6 restricted.rs; checks exact complete source bodies of escape, string, u64, num; checks reviewed writer families exist. This is a narrow source recognizer and auditable manual source-to-model mapping, not a general Rust/MIR proof. In particular, Rust standard string UTF-8 validity, iterator behavior, byte slices, Vec append, integer shifts/modulo and memory/runtime semantics are assumed faithful. Schema definitions have been independently translated from the pinned writer's actual ordered field templates; exact blob pin prevents unnoticed upstream source changes, not a mechanical compiler-to-model simulation. Num::Digits requires the model precondition that it is the canonical decimal encoding of the corresponding natural. Stock exporter authenticates canonical bytes; M6 compares actual readback including internal big natural/prefix text normalization. Arbitrary verbatim metadata is excluded; M6 accepts only an empty metadata object. No collision-resistance proof is needed for identity: actual equality uses full bytes, not digest. Hashes are provenance/pinning only.
* Actual independent stock exporter v4.33.0 commit 15f6055e299ad5b89345e533cc2192f4cc00f659, official Lean 4.33.1, accepted three genuine Peanis raw exports by actual M6 decoder + slean kernel; logs and raw bytes in separate M6-decoder packet. This is actual fixture compatibility, not universal stock-to-Rust exporter correctness.

Composition: use the M6 actual sequential decoder's independent frozen-view reencode check and this packet's canonical writer byte injectivity to remove its lexical ambiguity hypothesis for the modeled rows. Full equivalence still requires the explicitly identified source mapping and implementation assumptions, including trusted source exporter semantics and Rust standard/memory/compiler/binary behavior; no claim that fast decoder, arbitrary JSON, all expressions, or kernel inference are verified.

Run (stock Lean 4.33.1):
```powershell
$env:LEAN_PATH=(Get-Location).Path
foreach($n in @('Bytes','Decimal','Tokens','Frame','Tree','Rows','InductiveRows')) {
  lean -o "$n.olean" "$n.lean"
  if ($LASTEXITCODE -ne 0) { throw "$n failed" }
}
rustc source_tie.rs -o source_tie.exe
.\source_tie.exe <exact-investigation-checkout>
```
All theorem audits use standard stock Lean axioms only (propext, Quot.sound, occasionally Classical.choice); no sorry or additional axioms. Research metatheory permits those standard axioms; not claimed Peanis PA.

