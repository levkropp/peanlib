# Signed nonzero factor cancellation: four exact source theorem types

Lean 4.33.1; Peanis eeb77c79c5cb80abfa709301af9cc02f0c346081;
Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Depends on prior
int-tranche-one, int-tranche-two and int-modeq-auto-cohort (and its
pnat-gcd GraphHost dependency). All source rows are distinct from the
previous modular cohort.

Four distinct exact source theorem types: Int.ModEq.mul_left_cancel',
Int.ModEq.mul_left_cancel_iff', Int.ModEq.mul_right_cancel',
Int.ModEq.mul_right_cancel_iff'. Each has a distinct checked PA pin.
The ordinary export's explicit EM premise is recorded by stock
reportReplay and never supplied to the host theorem. Each exact port
uses unconditional exportedNegative and the stable signed congruence
bridge. Its separate raw-type audit and fresh declaration at the actual
Mathlib source type both have empty axiom dependencies, and no added
premises.

The generalized PA cancellation lemma handles arbitrary raw coordinates
p,n for a nonzero signed factor (p≠n), proving cancellation of natural
cross products without postulating integer algebra. Its proof splits on
natural order, obtains a strictly positive gap, and uses existing
multiply-cancel-positive and additive-cancellation PA lemmas after
polynomial balancing. It is checked independently as a candidate
support proof, and embedded as an explicitly checked local library row
in each of the four standalone verified source proof certificates. It
is support, not another source-ready port.

The previous automated polynomial witness solver re-runs the four
previously unsupported cancellation source types with factor-aware ideal
search; it discovers the witness and coefficient combination for each.
Synthesis wall time 0.58s; 4 reference checks 2.01s; verification, emit,
standalone audit and strict receipt generation 46.73s with two workers.
Four exact host compile/fresh checks 48.97s, after shared extended-prelude
compile. Direct fresh raw source declarations were run in parallel once
each exact host import completed.

Rebuild IntTrancheReplays, IntMoreReplays, IntCongrBridge and their
existing dependency modules per the prior cohort READMEs. Use the pinned
checker to verify each tasks/proofs pair and run each standalone
replay with LEAN_PATH empty. Add the previous compiled dependency paths
plus this cohort's .build to LEAN_PATH. Compile each host/CancelReplay_*
module to its own .olean (using the prior IntMoreReplays prelude), then
each host/CancelPort_* module, then independently run each
host/CancelFresh_* and host/CancelRawFresh_* module. These latter source
files verify exact kernel equality, raw source-type dependencies, and
the absence of source theorem or ordinary export references. Append
the four root scope-evidence-fragment records after deduplication.
No canonical ledger changes or push are included.
