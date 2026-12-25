# Candidate v0.0.3: task-pinned combined stock verification and emission

Opt in with:

    .lake/build/bin/peanis verify-emit-checked PROOF.json TASK.json

Both mandatory paths refer to the exact submission and authorized task. The
command parses them once; mismatched mode/normalized goal, invalid input,
incomplete proof and failed verification do not return emittedSource.
The successful certificate-stock branch uses the same linked checker
support, official Lean process and complete six-theorem zero-axiom audit
as verify-checked. It generates the identical linked and self-contained
source forms from one serialization of the certificate-specific body.
No native proof shortcut or new object-language axiom is introduced.

The command returns one JSON object, the exact existing verify-checked
report plus emittedSource (a JSON string) on success:

- ok, kernel, taskPinned, verifiedBool are true only for the corresponding
  successful route.
- engine=certificate-stock, receiptSchema=peanis/checked-pa/v1,
  verificationSource=linked-stock-v1, emitCommand=emit-checked identify
  the supported PA checked route; checked, normalizedGoal, stdout and stderr
  retain their exact verify-checked semantics.
- emittedSource is *not* itself an independent verification result.
  Write its decoded UTF-8 bytes unchanged as Replay.lean, then independently
  run the pinned stock Lean 4.33.1 executable on that exact self-contained
  file, with no checker imports or external LEAN_PATH, requiring all six
  exact axiom-audit lines and clean exit. Hash/task-pin both actual input files
  and the source separately, and verify re-read bytes still match.
- If the checked route is unsupported or fails, the existing legacy fallback
  may succeed; the report then labels the actual legacy receipt schema and
  emitCommand=emit. The source is the matching legacy raw source, never
  falsely marked as checked. Do not count it under the checked provenance.
- A failure response contains no emittedSource. Missing task is
  task_required, mismatched normalized theory/goal is task_mismatch.
  Existing verify-checked, emit-checked, verify-fast and legacy CLI modes
  retain the original report and exact emitted source byte contracts.

This is a distinct research candidate and not an overwrite of v0.0.2.
A downstream consumer must explicitly opt in to the new exact checker
revision, preserve prior receipt pins and separately validate receipt
version handling. Its response must not be attributed to the old checkout.
The MCP tool contract is otherwise unchanged. Independent standalone
kernel checking remains mandatory and is never skipped by combining commands.
