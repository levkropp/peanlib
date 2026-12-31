# Exact semantic-source promotion: Nat.periodic_coprime

An ordinary gcd graph consists of divisibility of both inputs and greatest-divisor witness. Constructive explicit natural witness transport across b+a (including zero modulus) yields two encodings for a,b. The verified first-order PA gcd_unique theorem gives their equality. Native Coprime is gcd=1, so congruence gives equality of propositions (not a host equivalence or propext). All inputs retained; no original proof used.

Semantic evidence remains immutable at survey/cloud-coprime-periodic-semantic/semantic-evidence.json. Raw original type, saved proof, and fresh raw declaration are zero-axiom. Actual PA root and opaque-inclusive original theorem exclusion checked in Final-Gate-00.lean.

Stock Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Rebuild in an isolated LEAN_PATH lane, rename canonical replay output module Replay.olean, then compile dependency files in this order:

- replays/gcd_unique.lean
- survey/checked-euler-totient-cohort/evidence/GraphHost.lean
- PeriodicCoprimeExact.lean
- Final-Gate-00.lean (no output module; compare normalized LF output with Final-Gate-00.stock.log)

Run node survey/desktop-semantic-periodic-coprime-exact/generator/package.mjs --write then repeat without --write; no ledger mutation.
