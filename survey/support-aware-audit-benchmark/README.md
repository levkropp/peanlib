# Support-aware PA-audit benchmark

This isolated audit benchmark uses the same installed stock Lean 4.33.1,
pinned Peanis checkers, unchanged scope ledger and two source names,
`Dioph.div_dioph` and `Int.cast_npow`. The signed division receipt is both a
support of the first source and the primary receipt of the second.

| Workflow | Fresh ordinary PA root checks | Wall time |
| --- | ---: | ---: |
| Two ordinary audit passes, same two roots per pass | 4 | 83.685 s |
| One support-aware audit, same two roots once | 2 | 35.254 s |

The observed ratio was **2.374×** for this pair. All checked roots passed
fresh kernel and standalone verification; exact task/proof/replay/emit
hashes and checker revisions match across the three reports. The source
ledger is unchanged, and the support-aware pass also audits exact
supporting receipt references. This measures avoiding duplicate audit
passes, not a faster Lean kernel, a guarantee for other workloads, or a
reduction in the number of distinct required proofs.

Run from the repository root with the pinned checker/toolchain already
configured:

```sh
python3 survey/support-aware-audit-benchmark/benchmark.py
```

The script runs three actual audits, compares the identical receipt keys and
unaltered scope hash, and writes the resulting reports and summary under
`.work/`. The archived reports in this directory correspond byte-for-byte
to the hashes listed in `benchmark.json`.
