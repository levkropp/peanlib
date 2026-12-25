# Optional receipt reuse for new PA batch workers

The task-hash receipt index is a read-only, process-local shortcut when a
new source candidate has **exactly the same immutable PA task bytes** as a
previously checked certificate. It can locate both canonical library
receipts and supplementary receipts, including PA-only records awaiting an
exact Mathlib match. It does not confer a new PA kernel result or source
coverage credit.

```js
import {createReceiptIndex} from './tools/receipt-index.mjs'

const index = createReceiptIndex()
const hit = index.lookup(task)  // original [ "pa", goal, "?" ] pinned task
if (hit && !hit.ambiguousProofLineage) {
  const receipt = hit.receipts.find(r => r.evidencePath === hit.preferredEvidencePath)
  // Use the existing taskPath, proofPath, replayPath, evidencePath and hashes
  // in the NEW source alias's evidence. Do not copy or overwrite the old pins.
  // Compile/import its PA replay as usual and independently complete the
  // new source's exact Mathlib type check, raw source dependency audit,
  // zero-axiom saved proof and separate fresh-import check.
}
```

A task object is serialized using the project line format; a task string
must match the original project LF text exactly. A supplied expected SHA-256
is checked against those actual bytes. Different valid proofs of the same
task can produce several independently audited matches. The result sets
`ambiguousProofLineage` and leaves `preferredEvidencePath` null when distinct
proof/replay lineages exist. The worker must explicitly choose a lineage
or continue searching, never silently take the first candidate. Every lookup
re-reads and audits all matching task/proof/replay/receipt artifacts with
`reportReplay`; candidates are not proof credit, and a changed or conflicting
receipt rejects the lookup rather than silently selecting another one. The
index cannot be saved as a trusted cache. Build a new index when the
underlying source ledger changes.

The command-line diagnostic accepts a repository-relative pinned task file:

    node tools/receipt-index.mjs tasks/nat_dist_comm.json

The regression test exercises canonical, shared, pending, conflicting and
changed receipt artifacts:

    node tests/receipt-index.mjs

For a nonmatch, continue ordinary PA proof search. For a mismatch or audit
failure, investigate the evidence; never reuse the affected receipt until it
passes. Keep the exact Mathlib source checks independent of PA certificate reuse.
