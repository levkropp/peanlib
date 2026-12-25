# ENat multiplication, powers and successor-order ports

This cohort extends the earlier fixed ENat sentinel bijection in
`survey/enat/SentinelBridge.lean`. The released Peanis checker and stock Lean
4.33.1 establish every counted PA certificate and source comparison. No SLean
implementation or alternate checker is used.

The original ENat semiring, natural power, and extended-power type spellings
include axiom-bearing instance fields. `PowerBridge.lean` defines exactly
the same computational operations using the pinned WithTop operation
matchers with plain Nat multiplication/power, pure Option-style equality
decisions and finite casts. Each normalized theorem is independently checked
by Lean's kernel for definitional conversion to the complete, unmodified
source type and axiom-free saved theorem. Fresh typed-let checks repeat the
original-type assignment and record raw-type dependencies separately.

The full-domain multiplication case graph includes finite zero (code 1)
and infinity (code 0), with 0×∞=0 and ∞×0=0. The PA natural-exponent
graph distinguishes exponent zero (result finite one, code 2) from
positive exponents. PA proves the top-status equivalences for arbitrary
sentinel-coded bases and natural exponents. The exact extended-exponent
top and finite-cast cases respect the actual ENat power definitions.
The successor-order laws explicitly treat all finite/infinite operand cases,
using PA successor comparisons in finite-finite branches.
The payload projections to ordinary Nat use the checked arithmetic or
truncated subtraction graph certificates.

`NatPowerCertificates.lean` is generated, not authored arithmetic:
`generate-graph.mjs` invokes the canonical comparison generator on the
four pinned norm-power PA receipts and their independent `power_total`
support. It checks that generated comparison provenance is identical to the
published canonical records. The module is freshly compiled by stock Lean
with empty search paths. The extended-exponent zero/one source aliases
directly invoke the relevant checked graph theorem, and their fresh proof
audits require that theorem reference. The ledger points to the original
unchanged canonical task/proof/replay/evidence and explicitly lists
power_total as supporting PA evidence; the module is shared across the
aliases. No generic WithTop type specialization receives credit.

## Reproduction

Use clean built Peanis at the pinned revision and the exact Mathlib
workspace already used by the previous ENat cohort. Set PEANIS_ROOT,
MATHLIB_WORKSPACE and MATHLIB_ROOT as needed. From repository root:

```sh
node survey/enat-power/generate.mjs
python -B survey/enat-power/exact.py --bridge
python -B survey/enat-power/exact.py
node survey/enat-power/generate-graph.mjs
```

Then with stock Lean and empty LEAN_PATH/LEAN_SRC_PATH, compile
`survey/enat-power/NatPowerCertificates.lean` into
`.work/enat-power/common/NatPowerCertificates.olean` using
`lean --root=survey/enat-power -o .work/enat-power/common/NatPowerCertificates.olean survey/enat-power/NatPowerCertificates.lean`.

```sh
python -B survey/enat-power/graph-exact.py
```

The earlier `survey/enat/types.ndjson` is the authoritative 393-name pinned
raw source type dependency scan; the release gate independently checks the
selected exact source names again. Every source record has exact proof and
fresh-import paths and hashes. Only the verified source records in the
fragment count toward coverage.

