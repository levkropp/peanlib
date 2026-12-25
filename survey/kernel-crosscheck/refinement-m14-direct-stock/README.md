# M14 – stock direct proof witness, research for possible Peanis v0.0.2
Pinned official Lean 4.33.1 githash 819816b2. Existing Peanis stable prelude
stock source SHA 515a1eaf23d830c3068c330903da576d8e0df7ec1a00f46a533b558d19373e19.
Do not change current pinned Peanis/Peanlib production policies.

Unlike M12/M13 native proof-erased verification, this route constructs an
actual direct Peanis.Derives proof expression. DirectEmitter/SharedEmitter
are untrusted proof generators: official stock kernel addDecl checks the
closed theorem. The caller cannot supply Lean proofs, only parsed data-only
PA target/certificate. Expected target is independently authorized and
ascribed exactly in a distinct stock audit. Soundness relies on actual
stock kernel checks and zero axioms, not on generator/compiled boolean
claims. Ordinary target-source authorization remains a separate gate.

Naive direct emitter (DirectWitness.lean) was stopped >137 CPU seconds and
12.4 GB: no acceptance. SharedEmitter hash-conses exact Lean.Expr nodes,
persists context/tail expressions and reuses membership targets, fixing
explosive duplication. It may decline candidates, never admits them by
itself. Resource caps 4096 MiB/timeout 10000000 used for stock trials.

## Fresh task, never stock compiled before target-only and direct witness
scope_choose_quotient_carry_upper task SHA
f3092fd8da7e2fd72f22c50e50510bf027d5e7c1add85612f1c9882ac3e37027.
Source target independently normalized from exact task-only JSON via pinned
Peanis Protocol, authorized explicit Form and exact data rows (decoder
worker TaskModel theorem zero axioms). Untrusted certificate and emitted
old Replay source SHA b34f8ed8e4940b32a552eeacc51223387b4e03eb109dfd7934aea75267a112ba.
M13 native target-only accepted fresh candidate before any stock candidate
compile; SharedFreshWitness actual stock direct proof then succeeded:
data147ms emit349ms 22,970 interned nodes, kernel addDecl684ms, total1180ms,
whole process3511ms under concurrency. PAFresh.directProof zero axioms.
DirectKernelAudit independently stock rechecks actual proof VALUE, 575ms,
exact type equality and closure zero axioms.
SharedFreshAudit independently ascribes exact authorized formula and
stock derives paProof/scoped+firstOrder+Derives, paSound, both semantic
exports; all zero axioms.
CompareExact independently uses stock Kernel.check + isDefEq + checked
declaration addition on exact original Replay.paProof, paSound,
exportedNegative, exported theorem types; all zero axioms.

## Apples-to-apples substantive theorem outputs
Fresh same candidate, same official stock executable, capped process,
old conventional standalone 6332ms; fair old precompiled stable baseline
4452/4863ms; new shared direct witness+semantic outputs 3020/2886ms.
~1.58x vs median fair imported baseline, ~2.14x vs standalone. New path
does not separately produce exact old verified Boolean theorem: it produces
exact substantive PA proof and semantic export theorem types directly.
No speed guarantee for arbitrary proof sizes. Cloud stock/pinned slean
same source benchmark separate (portable packet with exact fixed input).

## Larger independent follow-up
Original large target with fresh 7-node p→p/MP wrapper certificate,
21,366 source data rows, stock shared direct emitted 57,176 Expr nodes,
decode178ms emit1551ms kernel1532ms total3261ms, whole4831ms, ZERO axioms.
SharedLargeAudit stock exact original target and both semantic old export
types also zero axioms. Original conventional large whole replay 14.08s
but distinct cert (wrapper adds a valid PA proof step); not equal scope
timing. Kernel now ~47% internal runtime, plausible room for a faster
kernel but slean trust remains unresolved and not part of production gate.

Future development should integrate portable stable Peanis API and keep
official stock final witness/type/axiom check, with existing replay fallback
and exact Mathlib/source bridge unchanged. No pinned v0.0.1 changes.