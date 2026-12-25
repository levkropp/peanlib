# Natural antidiagonal sequence

The pinned Mathlib list `List.Nat.antidiagonal n` is interpreted as a finite
sequence with live indices `i<n+1` and pair-valued data `(i,y)` where `y=n-i`
is given by the PA subtraction graph. Every pair can be coded by the existing
injective Peanis pair term; the no-duplicate proof uses the pair-code
injectivity theorem in PA. Membership is the arithmetic relation `x+y=n`.
The finite extent theorem shows that any proposed length with exactly the live
indices `i<=n` is equal to `n+1`.

The new arithmetic certificates prove membership iff, zero, pair-code
injectivity, left/right/two-sided successor transformations, reverse-complement
identity, and length extent. The Lean comparison layer uses independent
constructor recursions for map/index interpretation, list extensionality,
append, reverseAux, and reverse-index correspondence; common Mathlib reverse
lemmas are intentionally not used because they depend on `propext`.

Reproduce with the pinned checker and Mathlib checkout configured as in
`AGENTS.md`:

```sh
node survey/scope-antidiagonal.mjs .work/recheck-antidiagonal
node survey/scope-antidiagonal-compare.mjs .work/recheck-antidiagonal
node survey/scope-antidiagonal-ledger.mjs
```

The last command validates the supplementary exact evidence without editing
the root ledger, and treats identical already-integrated entries idempotently.
