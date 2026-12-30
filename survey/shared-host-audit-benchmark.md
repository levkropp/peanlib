# Shared host-artifact reads in the scope audit

The scope audit now reuses actual file bytes/digests for shared comparison and bridge artifacts during a single synchronous audit. This is not a persistent cache or a certificate-verification shortcut. Every source record still checks its own expected comparison and dependency digest; each fresh original-type check and report is read and audited independently. The exported direct `auditExactMode` still hashes its actual inputs. Repeated comparison text has a bounded 16 MiB byte budget; dependency-only artifacts retain the computed digest, not their contents. The regression tests check later-row incorrect comparison, dependency and report digests as well as tampered shared file bytes.

Cold runs of the original `tests/scope-coverage.mjs` on public commit `2660c7aead4e78505373b772b8963f279eaa090a` before and after the memo change (official stock Lean 4.33.1 tooling and same pinned inventory): 346.24 s → 304.45 s wall time, 614.55 s → 519.73 s total CPU, 4,724,152 → 4,717,368 KiB maximum RSS. This is a measured 12.1% wall-time reduction in one paired scope-audit sample, not a general checker speed claim. Both original test outputs were byte-identical. A same-parent canonical library rebuild also reproduced the entire existing generated README, documentation and source inventory bytes unchanged.

Separate exploratory instrumented runs confirmed the reduction is actual physical repeated work:

| Operation | Before | After |
|---|---:|---:|
| All filesystem reads | 112,013 | 77,513 |
| Comparison file reads | 16,045 | 7,844 |
| Bridge dependency file reads | 39,385 | 9,692 |
| Fresh check file reads | 13,602 | 13,602 |
| Fresh report file reads | 8,671 | 8,671 |
| Hash calls from scope-audit sites | 93,008 | 58,508 |

The independent PA certificate checker, source-type proof requirements, and release gates are unchanged. The timings were measured in separate fresh processes; the instrumented timings are not used as an uninstrumented speedup estimate.
