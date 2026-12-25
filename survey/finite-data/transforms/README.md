# Ordered sequence transformations

This tranche extends the existing natural interval interpretation from
membership and filter boundaries to ordered equality. In addition to the
interval length graph and live value `a+i`, it treats generic arithmetic
progressions `List.range' a d k` as the finite sequence of length `d` with
index value `a+k*i`.

The PA tasks explicitly establish the arithmetic conditions on lengths and
indices used by each transformation. For example, adjacent intervals use
three independent subtraction graphs and prove both the sum of lengths and
correct shifted indices on the right component; map-add and map-sub prove
length preservation and pointwise value correspondence. This does not rely on
Mathlib's equivalent list-level theorem to establish the arithmetic formula.

The independent Lean interpretation in `ScopeIcoTransforms.lean.inc` proves
list extensionality from length and index equality by constructor recursion,
as well as generic map lengths and entries, replicate lengths and entries,
range concatenation, arbitrary-stride indexing, and chain interpretation.
All eight supporting theorems pass the zero-axiom audit. The exact theorem
bridge calls the PA-generated arithmetic sidecar then checks the kernel type
against the original pinned Mathlib declaration in a fresh import.

Reproduce with a fresh stage directory from a checkout configured as described
in `AGENTS.md` and `survey/finite-data/README.md`:

```sh
node survey/scope-ico-transforms.mjs .work/recheck-ico-transforms
node survey/scope-ico-transform-compare.mjs .work/recheck-ico-transforms
node survey/scope-ico-transform-ledger.mjs
```

The final command assembles and validates the independently auditable source
fragment. Identical entries already in the root source ledger are accepted as
already integrated; conflicting duplicates are rejected. No root ledger is
modified by the generator.
