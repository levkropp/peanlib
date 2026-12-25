# Finite PA Horner traces for little-endian natural digit lists

This family concerns `Nat.ofDigits`, not the dependency-bearing recursive
`Nat.digits` function. The original Nat semiring instance imports
`propext`. The comparison layer constructs an explicit axiom-free Nat
semiring with the same computational fields (and independent recursive
multiplication/distributivity proofs). Its `Nat.ofDigits` specialization is
kernel-definitionally equal to Mathlib's original source type. Every source
comparison records the full raw type axiom closure and verifies both the
saved theorem's zero-axiom audit and a fresh typed-let assignment at the
original unmodified type.

The immutable PA tasks use the already proved `beta_append` law bundled with
finite Horner trace inductions. The generic trace-law generator proves its
invariant for every live index. For concatenation, three traces starting at
`t`, `0`, and `1`, and advancing by a shared digit and power update, maintain
`x = y + z*t`. For monotonicity, base-one, scaling and the finite digit bound,
paired traces preserve their appropriate equality or inequality. The host
comparison builds negative-existential table representations, never an
unproved actual witness function; exact conclusions eliminate the
continuations to ordinary stable equalities or inequalities. The host
right-fold correspondence, reversal, map indexing and finite table
interpretations are independent recursive proofs with zero axioms.

Reproduce from a clean checkout with the pinned Peanis and Mathlib settings
(see `AGENTS.md`), using a fresh stage:

```sh
node survey/scope-horner-traces.mjs .work/recheck-horner
node survey/scope-horner-compare.mjs .work/recheck-horner
node survey/scope-horner-ledger.mjs
```

Each generator accepts a list of target IDs or comparison keys after its
stage-directory argument. `scope-horner-ledger.mjs --partial` validates and
packages a completed subset; the default requires all twelve verified
source records. Existing identical integrated evidence is accepted without
creating duplicate coverage; conflicts are rejected. The ledger generator
never edits the primary ledger.
