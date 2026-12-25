# Choice-free normalized natural digits

Pinned Mathlib's raw `Nat.digits` declaration transitively mentions
`propext`, `Classical.choice` and `Quot.sound`. They enter through proof
arguments to its base-bound and well-founded recursive step, not the actual
natural-number division/remainder computation. The new clean definition
uses the same `WellFounded.Nat.fix` computational structure with explicit
acyclic decrease proof from quotient/remainder splitting. Its specialized
fuel congruence proof applies only list constructors and avoids the general
function extensionality lemma. The actual kernel, not a propositional
equivalence or an assumed reduction, verifies definitional equality of both
the whole auxiliary and public digit function at arbitrary inputs.
Every saved theorem is independently axiom-free; every original source
type dependency is recorded and checked with a fresh typed-let assignment.

The small-base constructor certificates use exact PA quotient/remainder
graph uniqueness. The full reconstruction certificate instead bundles
the PA beta-append law and a finite induction on the reversed quotient
trace, deriving each arithmetic state from its independently specified
quotient and remainder graphs. It also includes a unary finite trace and
the radix-zero arithmetic case. A natural list interpreter independently
establishes finite live indices, end states, and digit reading from the clean
recursive function without choice or function extensionality.

Reproduce with pinned Peanis and Mathlib:

    node survey/scope-digits-traces.mjs .work/recheck-digits
    node survey/scope-digits-compare.mjs .work/recheck-digits
    node survey/scope-digits-ledger.mjs

The ledger supports --partial and never edits the primary ledger.
