# Finite PA Horner congruence and division graphs

These certificates extend the prior finite Horner trace family. For two
ordinary natural bases having the same remainder modulo a natural modulus,
a simultaneous PA induction over finite beta-coded traces preserves
balanced-multiple modular equality. The source theorem follows by applying
the PA remainder-graph equivalence at both end states. Both modulus zero
and positive moduli are included in the graph; there is no omitted
positivity assumption. The specialized reduction of a base to its own
remainder uses the PA congruence law for division remainders.

The direct one-step graph certificates use Horner's digit recurrence and
division uniqueness. Each successful comparison uses a fresh exact source
type import and records raw source dependency closure and the saved
proof's zero-axiom audit. The Horner and finite sequence interpretation
helpers are shared with the preceding cohorts.

Reproduce in the pinned environment:

    node survey/scope-horner-mod-traces.mjs .work/recheck-horner-mod
    node survey/scope-horner-mod-compare.mjs .work/recheck-horner-mod
    node survey/scope-horner-mod-ledger.mjs

The ledger command supports --partial for a verified subset; it never
edits the primary ledger and rejects conflicting records.
