# Independent cloud signed integer exact tranche 2

Pins: Lean 4.33.1, Peanis eeb77c79c5cb80abfa709301af9cc02f0c346081,
Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. This is a follow-up to
survey/int-tranche-one, which must already be present in Peanlib.
No global ledger modifications or push were made on cloud.

Eleven new distinct exact imported Mathlib source types passed both direct
kernel type comparison and independent fresh import with zero axioms and
no global excluded-middle premise.

- Four NatAbs injectivity cases of nonnegative/nonpositive integers. These
  use the first cohort's independently certified Int.ofNat_injective; one
  additionally uses its certified Int.neg_eq_neg. The type bridge identifies
  absolute values structurally, without stock propext-dependent order lemmas.
- Three NatAbs square comparison iff results. Seven new PA support tasks
  include strict square comparison, backwards weak comparison, the three
  iff statements, arithmetic gap equality and bounded signed magnitude.
  Each passed independently checked six-declaration Peanlib standalone
  replay audits. The first three exact iff proofs produce ordinary Nat
  square comparisons explicitly from the negative translations, using
  decidable Nat comparisons to recover the conjunction of the two arrows.
  The stock Mathlib pow-instance source spelling can involve propext:
  a definitionally equal explicit core Nat.pow and Int.pow formulation was
  separately checked against the actual source type, with zero axioms.
- Two NatAbs cast-subtraction-of-order gap identities, sharing a PA gap
  certificate; two NatAbs bounded difference comparisons, sharing the
  PA within_max proof.

The supplementary ledger fragment explicitly names the shared proof paths
and exact host comparison/fresh import paths for each source name; it
does not count any PA helper as an exact source theorem. The seven new PA
support certificate files are included, including the two square helpers.

## Integrate

Merge only survey/int-tranche-two and the eleven entries in the root
scope-evidence-fragment.json into the existing source ledger. Source names
and explicit certificate paths bind to actual source-indexed theorem slots.
Keep first-cohort paths unchanged. Recheck the fresh imports and run the
repository progress ledger validation.

## Reproduce

Use the prior cohort's build as documented in survey/int-tranche-one/README.md.
From this folder (survey/int-tranche-two), with the pinned Lean toolchain,
PEANIS_ROOT and MATHLIB_ROOT set:

```sh
for f in tasks/*.json; do
 id=$(basename "$f" .json)
 "$PEANIS_ROOT/.lake/build/bin/peanis" verify "proofs/$id.json" "$f"
 LEAN_PATH='' LEAN_SRC_PATH='' lean "replays/$id.lean"
done
mkdir -p .build
export LEAN_PATH="$PEANIS_ROOT/.lake/build/lib/lean:$PWD/../int-tranche-one/.build:$PWD/.build"
lean --root=host -o .build/IntMoreReplays.olean host/IntMoreReplays.lean
ML_PATH=$(cd "$MATHLIB_ROOT" && lake env printenv LEAN_PATH)
export LEAN_PATH="$ML_PATH:$LEAN_PATH"
lean --root=host -o .build/IntAbsPorts.olean host/IntAbsPorts.lean
lean host/IntAbsPortsFreshImport.lean
lean --root=host -o .build/IntMagnitudePorts.olean host/IntMagnitudePorts.lean
lean host/IntMagnitudeFreshImport.lean
```

Adapt to PowerShell on Windows. IntMoreReplays imports the already built
first-cohort replay prelude and adds the checker's emitted block replay
module once, then the seven standalone certificate namespace bodies.
No proof bypass; every individual pin and original six-declaration replay
also independently passed.
