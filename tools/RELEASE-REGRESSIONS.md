# Frozen-release regression schedule

After the new release candidate's evidence ledger has been independently audited and `node tools/progress.mjs --write` has regenerated its coverage data, run this opt-in command from the repository root with the pinned official Lean/Peanis configuration:

```sh
node tools/release-regressions.mjs --report .work/release-unique-name.json
```

Choose a new report filename for each attempt. This runs the established ten release checks without skips: `tests/mcp.mjs` in one lane and the following commands sequentially in the other lane: `scope-ui`, `scope-home`, `scope-details`, `observatory-ui`, `semantic-evidence`, `landmarks-source`, `unindexed-landmark-evidence`, `composed-certificate`, `scope-coverage` (all under `tests/`). Each test retains its ordinary stock verification and isolated scratch behavior. The runner inherits the current pinned toolchain environment, records the exact command, exit status and elapsed time, waits for both lanes, and fails if any test fails or any snapshotted candidate input changes.

This is the measured two-lane release schedule, not a replacement for `node tools/test.mjs --quick`, which covers a different broader suite. It also does not replace independent source-type audits, source-certificate validation, exact staged-byte checking, or publication verification. Run only when adequate memory is available; defer rather than increasing concurrency or running it alongside an unbounded large proof replay.

The scheduler does not select or install an alternative kernel, change the Lean/Peanis version, skip checks, cache success, or change the production trust boundary.
