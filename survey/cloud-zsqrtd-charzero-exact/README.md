# Quadratic integer CharZero

A genuine exact port of the entire pinned `Zsqrtd.instCharZero` declaration. Nine explicit signed-coordinate PA addition/subtraction laws reconstruct the clean quadratic-integer `AddMonoidWithOne`; the prior independently checked scalar-class PA certificate supplies natural cast injectivity. Both actual checked PA proof roots and their exported arithmetic laws occur transitively in the saved theorem.

Official stock Lean fresh gate checks whole raw original type by kernel definitional equality and typed assignment, excludes the original theorem through opaque declarations, and verifies saved proof zero axioms. Raw original type has `[propext]`. The two certificates are isolated by explicit namespace renamings recorded in `prior-scalar-receipt.json` and `materialized-support.json`. The prior certificate is already canonical in the public repository.

Reproduction: compile the canonical Replay and Arithmetic, the five isolated support modules (`GraphHost`, `SignedEncoding`, `ZsqrtdMulSupport`, `ScalarClassReplay`, `ClassSupport`), then `QuadAddPA`, `QuadCharZeroBase`, `FreshCharZero` under pinned official Mathlib/Lean. All actual audit logs are included.
