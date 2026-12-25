# Extended naturals: a full-domain PA sentinel encoding

The fixed type `ENat = WithTop Nat` is represented bijectively by ordinary
natural numbers: code 0 denotes infinity, and code (n+1) denotes the finite
natural n. Unlike a finite-value-only specialization, every possible ENat
object has a code, and every code has exactly one ENat object.
`SentinelBridge.lean` proves both inverse laws independently and axiom-free.
It uses the inductive WithTop/WithBot order constructors and the actual
arithmetic definitions, not the target Mathlib theorem bodies.

The first cohort covers finite coercion and order, infinity detection,
addition's finite/top status, toNat reconstruction and comparisons, and
the finite arithmetic casts. `SentinelExtendedBridge.lean` adds the full
subtraction graph's top-status clauses: infinity minus a finite number is
infinite, a finite minuend is always finite, and subtraction by infinity
is always finite. PA derives the two-way exact top-status result from these
graph realization clauses. For finite addition cancellation the exact host
proof splits the other operands across their complete finite/infinite domains;
the finite-finite arithmetic is supplied by an independently verified PA proof.
No generic `WithTop α` specialization receives source credit.

`generate.mjs` constructs ordinary immutable PA tasks and checks linked
certificates with released Peanis and stock Lean. `ScanTypes.lean` uses the
canonical raw dependency collector over the 393 authoritative ENat theorem
names in pinned Mathlib. Its output `types.ndjson` records dependencies from
source theorem types only. New source records require those dependencies
explicitly. Clean direct comparisons use a new named theorem at the original
source type. Normalized source spellings replace axiom-bearing ENat numeral
instance fields with definitionally identical natural casts, retaining all raw
type dependencies in metadata. The explicit chosen type is kernel checked
against the original spelling, the saved theorem is axiom-free, and a fresh
typed-let assignment is checked by the kernel at the original source type.
Neither route invokes the original source theorem proof.

All receipts use Lean 4.33.1, pinned Peanis
`eeb77c79c5cb80abfa709301af9cc02f0c346081`, and pinned Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`. No SLean runtime, external oracle, or
alternative proof checker is used.

## Reproduction

Use a pinned clean built Peanis checkout and stock Lean. Set
`PEANIS_ROOT`, `MATHLIB_WORKSPACE`, and `MATHLIB_ROOT` as needed.
The PA task generator never overwrites an existing pinned task or receipt.

```sh
node survey/enat/generate.mjs
python -B survey/enat/exact.py --bridge
python -B survey/enat/exact.py
```

To independently reproduce an archived exact source proof, compile
`SentinelBridge.lean` with pinned Mathlib dependencies, compile
`SentinelExtendedBridge.lean` (for subtraction), and place the resulting
objects in a separate private directory. Clear Lean search paths for each
receipt's standalone `Replay.lean` and compile it to Replay.olean; then add
that directory to LEAN_PATH and compile Arithmetic.lean. Append the pinned
Mathlib paths and bridge directory, compile the receipt's exact module and
run its fresh import file. A normalized check prints the original type's
separate raw dependencies and the saved theorem's zero-axiom audit. Follow
the exact per-source paths and hashes in the published ledger.

Only source names with a successful independent PA replay and both exact
source-type checks appear in the ledger fragment. Unproved experimental
tasks or generic source specializations are not counted.

