# Slean development-only preflight

This is an opt-in speed experiment, not a proof verifier or a change to Peanlib's trust boundary.

Use the official Slean 1.16.0 / Lean 4.33.1 release in a separate toolchain prefix. Set `PEANLIB_SLEAN_DEV_LEAN` to its absolute Lean executable path. The script pins the independently measured executable SHA-256 on Windows x86-64 and Linux x86-64, verifies both versions, and clears the Lean module search path. The Windows default points to an isolated development prefix below `.work`, never a global toolchain.

To check the candidate before running stock verification, set `PEANIS_FAST_ROOT_V3` to the built pinned stock Peanis 0.0.3 checkout, then run:

```sh
node tools/slean-preflight.mjs --candidate task.json proof.json
```

Or preflight an already generated standalone PA replay:

```sh
node tools/slean-preflight.mjs --replay path/to/Replay.lean
```

A preflight pass is only a development signal. It does not create an evidence.json, a ledger entry, a compiled module for reuse, or any exact coverage credit. If it succeeds, use the normal stock Lean certificate and fresh source-type verification workflow to publish the finished theorem. If it fails or the Slean toolchain is unavailable, continue with stock Lean. Do not feed Slean-built modules into the stock checker.


## Initial same-source benchmark

On the Windows development machine, pinned Lean 4.33.1 and Slean 1.16.0 each checked the same standalone [Pell generation induction step](../survey/checked-pell-fundamental-generation-cohort/components/gstep/Replay.lean) twice in alternating stock/Slean/Slean/stock order, all with the same six zero-axiom audit markers. Source SHA-256: `7be294ff0acc8c6fb8ddc259891d30e2e40a24d2c61ff0a8b5d31a5b2bb874c4`. Stock 10.64 and 12.62 s; Slean 5.73 and 7.04 s. Median ratio approximately 1.82× for this one candidate, not an end-to-end Peanlib speed guarantee. Other concurrent proof work may affect timings.

## Timing and when to use preflight

The JSON output reports `leanSeconds` (also kept as `seconds` for compatibility), `setupSeconds` (including candidate emission and toolchain checks), and `preflightTotalSeconds` from script entry. An external shell wall timer also includes Node startup and output. None of these include the separate stock release check.

On two existing PA collision candidates, an external Windows wall timer measured 6.63 s total / 5.06 s Slean subprocess for the routine record candidate, and 11.02 s total / 9.33 s subprocess for the larger same-residue candidate. These are isolated development timings, not a stock-versus-Slean benchmark for the entire workflow.

Use this selectively when it can replace repeated exploratory stock runs. A stock-ready candidate needing only one final verification is generally faster without an extra preflight. Every finished theorem still needs the stock gate. Preflight scratch folders retain source-only candidate replays for debugging; they are never release evidence.
