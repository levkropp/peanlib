# Natural power monotonicity and strict self-power monotonicity

Two exact source ports from the pinned Mathlib `Mathlib.Order.Monotone.Basic`:
`Nat.pow_monotoneOn` and `Nat.pow_self_strictMonoOn`.

The closed PA target bundles a beta-table append law, monotonicity of
the graph of exponentiation in both positive-base coordinates, and strict
monotonicity of the graph of self-power on nonzero naturals. The strict
base step uses nonzero-exponent predecessor decomposition, actual finite
power traces, and positivity of the larger base's preceding power. Both
host theorems retain the full original source domains. Their fresh raw
declarations are definitionally equal to the original pinned Mathlib
types, their saved proofs have zero Lean axioms, and the audits reject
transitive use of either original Mathlib proof.

The compressed receipt is the lossless PNC4 representation of the exact
original proof (187,490 bytes to 8,118 bytes). Its task, proof and replay
identities are unchanged. `node peanlib.mjs unpack-artifact
survey/cloud-nat-power-monotone-exact/receipt/proof.json NEW_FILE`
reconstructs the raw proof. The separate original raw-type and PA
replay audits are reproduced using the pinned stock toolchain:

    node tools/audit-source-certificates.mjs --mode source-host-records --name Nat.pow_monotoneOn --name Nat.pow_self_strictMonoOn
    node tools/audit-source-certificates.mjs --mode pa-replay --name Nat.pow_monotoneOn --name Nat.pow_self_strictMonoOn

The graph-only receipt uses its checked negative export and the actual
beta-table witness bridge; it does not claim a separate generic ordinary
arithmetic sidecar.
