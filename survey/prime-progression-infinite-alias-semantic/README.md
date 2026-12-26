# Prime progression semantic equivalence: `Nat.infinite_setOf_prime_modEq_one`

**Semantic-equivalence-only, no exact coverage credit.** The complete original Mathlib theorem type is:

```lean
∀ {k : ℕ}, k ≠ 0 → Set.Infinite {p : ℕ | Nat.Prime p ∧ p ≡ 1 [MOD k]}
```

The deprecated alias is audited as its own actual pinned theorem declaration, not inferred from its name. Its full raw type is definitionally identical to the independently checked infinite-set proposition.

The complete natural-number coded proposition is:

```lean
∀ {k : Nat}, k ≠ 0 → ∀ n : Nat,
  ∃ p : Nat, PrimeCF p ∧ n < p ∧ p % k = 1 % k
```

`PrimeCF` is the independently zero-axiom clean native natural-primality definition, kernel-definitionally equal to Mathlib's `Nat.Prime`, and `%` equality is natural congruence. The universally quantified modulus remains arbitrary positive k and the bound n arbitrary. No residue or modulus is specialized. This is a first-order arithmetic witness proposition, not a filter, set or infinite-sequence quantification.

The proof of the coded target is the actual full stock PA proof in [v137](../fin-functions-v137/README.md): an unconditionally verified 27-component first-order PA derivation with finite bounds and constructively realized power/factorial/witness graphs in the native bridge. The closed coded theorem has zero axioms. This record's four local PA receipt files are immutable copies of the terminal conditional receipt, bound to the entire unchanged v137 composed derivation by the formal index/hash and exact fully discharged formula in its manifest. The conditional receipt alone is not the theorem proof.

## Both directions

`Filter.frequently_atTop` characterizes a predicate occurring arbitrarily far up the naturals by a witness at or above each natural bound. From the full original frequent assertion, use the bound n+1 to obtain a strictly larger prime p, then use the native definitional equalities for primality and congruence. Conversely, from the complete coded statement take the witness strictly above n, hence at least n, and apply the reverse frequently-at-top characterization. `Nat.frequently_atTop_iff_infinite` gives both directions between that raw frequent assertion and exactly the infinite set of primes with the given congruence. Both directions retain every original parameter, and neither direction uses the original source theorem as a proof.

## Stock audit and trust boundary

The raw source type dependencies are propext. Both equivalence directions and the complete Iff require exactly `propext`, `Classical.choice`, `Quot.sound` in the native host filter/set interpretation; the PA-backed coded proof has **zero axioms**. Fresh stock `Kernel.isDefEq` reconstructs the actual original declaration type and the actual Iff, and `Kernel.check` independently verifies the typed assignment. The transitive source exclusion walks both theorem types and all stored theorem/opaque bodies with `ConstantInfo.value? true`, rejects every original prime progression source theorem (including the exact existence theorem), and independently checks that the coded proof reaches `PrimitiveFormal.fullDerivation` and `PrimitiveFormal.exportedNegative` and the verified native witness bridge. No sorry or additional source assumptions.

## Reproduction

Use stock Lean 4.33.1 and pinned Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`; no slean. Independently build the full formal derivation and native support from the v137 packet, then copy these three Lean source files into a private fresh build directory. With `LEAN_PATH` including that build, all v137 compiled modules and the pinned Mathlib package library paths, compile `PrimeProgressSemantic.lean` with `lean --root=. -o PrimeProgressSemantic.olean PrimeProgressSemantic.lean`; run `lean RawTypeAudit.lean` and `lean FreshSemantic.lean` in independent processes. `validation.log` is the actual combined stock output from those checks. This verified semantic interpretation does not add an exact source slot.
