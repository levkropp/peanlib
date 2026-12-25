# M14 exact-stock vs official-slean direct shared proof comparison

Date: 2026-12-25. Cloud Linux x86_64, 9 logical CPUs visible, both runs identical CPU affinity 0–4, no competing benchmark processes in this lane. Other cloud work may introduce machine noise. No production switch. Both toolchains independently rebuilt the same stable source support (distinct LEAN_PATH / distinct .olean output roots). Fresh process per data point, alternating balanced ABBA BAAB order (4 each stock and slean per workload). SLEAN_CDN=0, LEAN_SRC_PATH empty, 4096 MiB cap, 10,000,000 heartbeat timeout and 180s process cap. The benchmark measures same already generated exact candidate input and exact authorized target (source proof and task authorization in M13). It does not benchmark candidate generation, external projector subprocess, or claim verification of shipped slean itself.

## Exact source / binary provenance

Source-only benchmark archive SHA256 3bb8c84608d8922f0549ce27b7d7cc59889d5f6361b314793148fc028402d171 (14 files, no compiled objects). Raw candidate.stream SHA256 ec88482b27e9de2b981d477109c965565d8c83dec986c5a0ff38cda2cb86e516. Stable-only Replay.lean SHA256 515a1eaf23d830c3068c330903da576d8e0df7ec1a00f46a533b558d19373e19. This common code was independently extracted from pinned reusable Peanlib receipt prelude, not the candidate proof body. OldCarryReceipt.lean imports this same prelude and contains the same authorized fresh carry proof legacy generated payload; SharedFreshStandalone.lean imports exact shared emitter and exact authorized Form, fixed raw combined constructor stream, checks target identity, installs directProof with actual active kernel addDecl, then independently checks sourceExact and exports PA/soundness statements. The proof expression emitter is a source proof producer, not a trusted kernel.

Official stock Lean 4.33.1 release binary, prior installed pinned toolchain, reports commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, stock lean executable SHA e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550. Stock --slean-version rejects. Official unmodified vjeux/slean GitHub v4.33.1-slean.1.16.0 release target source commit a4a914958b8daf0f66f02625f6a7455b61d6ac00, Linux archive SHA 0c53fc080f3e5a673c5fd3571ae6afae815e2de093d7a31ac741e9ec579fb943 agrees with GitHub release API digest, published SHA256SUMS and earlier Peanlib benchmark pin. Slean actual lean executable SHA dfb05cdb07435ad14c90c1a7d12299f236deadb6c0e59abd1097ce45e9d8298c; --slean-version exact slean 1.16.0. Both --version specify Lean 4.33.1 ABI commit, and distinct --print-prefix. No patched build or substitution.

Official release URL https://github.com/vjeux/slean/releases/tag/v4.33.1-slean.1.16.0 . Linux artifact URL https://github.com/vjeux/slean/releases/download/v4.33.1-slean.1.16.0/slean-4.33.1-slean.1.16.0-linux.tar.zst .

## Results (seconds, median of 4 successful runs)

| Workload | Stock | Slean | Stock/slean |
|---|---:|---:|---:|
| Legacy receipt after reusable prelude compiled | 6.920 | 3.905 | 1.77x |
| Direct shared proof after reusable prelude/support compiled | 3.495 | 2.884 | 1.21x |
| Direct internal instrumented body | 1.749 | 0.859 | 2.04x |
| Direct active kernel addDecl stage | 1.111 | 0.455 | 2.44x |
| Direct shared expression emission stage | 0.603 | 0.326 | 1.85x |
| Decode exact fixed combined stream stage | 0.0505 | 0.0565 | 0.89x |

Thus measured additional slean whole-wall speed on this direct shared proof is ~1.21x (17.5% less whole wall). Direct proof with stock by itself improves legacy stock from 6.920 to 3.495s (~1.98x), combined direct+slean to 2.884s (~2.40x). The printed 'stock kernel addDecl' stage text belongs to identical source under both toolchains; in slean runs it is the active unmodified slean executable's kernel stage, not a second stock verification. Internal stage medians computed independently (total median is not the sum of stage medians).
Wall includes fresh process startup, imports, candidate source elaboration/output and axiom audit, excluding one-time support build and candidate generation. Active kernel timing includes the addDecl call, not complete process. One-time full support setup sum 31.80s stock and 28.36s slean. Median peak RSS estimated using Linux wait4 child resource accounting: legacy ~1,023,188/1,560,282 KiB stock/slean and direct ~1,664,644/1,957,698 KiB, so slean's speed comes with higher measured memory. Four runs only; not a statistically general claim about all PA proofs.

All 16 fresh workload runs exit 0. Direct emits exactly 22,970 interned Expr nodes each. Legacy five zero-axiom declarations (exportedNegative, exported, verified, paProof, paSound) and direct six zero-axiom declarations (directProof, exported, sourceExact, paProof, paSound, exportedNegative) reported identically byte-for-byte in corresponding axiom audit lists across both toolchains. It is exact task/target semantics checked independently earlier, but only a measured set of actual successes, not a proof that shipped slean kernel universally sound. User's production stock-only verification remains.

## Reproduce

Unpack portable-m14.zip into isolated source directory; place exact stock and exact official slean under paths indicated in run_alternating.py or edit only toolchain path variables as appropriate. Run python run_alternating.py. It hashes all source inputs, checks stock commit and distinct slean marker, compiles stable support separately with no shared objects, then balanced legacy/direct fresh-process runs. Raw stdout/stderr/time and results.json preserved. GNU time absent on this environment; script uses timeout + taskset + Linux wait4 resource accounting + monotonic perf_counter. Every measured workload has distinct output .olean path per run. Compiled modules and binaries not included in result packet.

