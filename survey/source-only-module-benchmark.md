# Source-certificate-only module export benchmark

This narrow change removes an unrelated whole-corpus coverage inventory from modules that have a selected exact source certificate, but no additional named lemmas or Mathlib view. The source loader still audits the named original and its pinned receipt and freshly verifies the PA certificate. The assembled Lean module is still compiled and independently re-imported; the proof checker and source-evidence policy are unchanged.

Measured in isolated fresh processes on the same checkout of `a5a4cedbb580ef1c4e0fc88f99fc3c765777ac82`, official stock Lean 4.33.1, same historical checker pins, same Mathlib cache, before and after only the two condition changes. One cold run per case; wall times are measurements, not promises about other machines or workloads.

| Request | Baseline | Changed | Full inventory calls |
|---|---:|---:|---:|
| Supplementary `Nat.div2_val`, MCP module | 395.09 s | 65.05 s | 1 → 0 |
| Supplementary `Nat.div2_val`, direct CLI module | 380.73 s | 62.18 s | 1 → 0 |
| Canonical `Nat.dist_comm`, MCP module | 768.18 s | 467.46 s | 2 → 1 |
| Supplementary plus named `Nat.dist_comm` | 413.18 s | 449.82 s | 1 → 1 |
| Named `Nat.prime_two`, checked Mathlib view | 393.51 s | 378.21 s | 1 → 1 |
| Invalid source name (expected rejection) | 16.14 s | 15.53 s | 0 → 0 |

Every MCP response was byte-identical before and after, including the negative result. The supplementary MCP response SHA-256 was `7d96fbd736f84ce32f5413066b6c7fa49b6e1eb8c19d2b3a8ea29a391ebd92c3`. The direct CLI outputs had identical module reports, Lean source, independent import-check source, task, proof, receipt, replay, toolchain, and compiled `.olean` bytes; only the CLI's requested output-directory field differs. Source module components retained the exact recorded task/proof/replay digests, stock kernel checks, independent imports and empty saved axioms. Named and Mathlib-view paths retain their full inventory; the canonical path retains its initial original-source audit. There is no general Lean checker speedup claim.

The supplementary source-only fixture additionally trips on an attempted whole-corpus inventory, while its explicit named control must retain that audit and reject the tripwire.
