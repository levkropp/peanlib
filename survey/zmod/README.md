# ZMod natural-residue graph scope

This batch uses the exact pinned Mathlib definition: ZMod 0 is Int, while ZMod (n+1) is Fin (n+1). All aliases are tested against the full original constant type; positive-modulus assumptions are used only when present in the source theorem or obtained from a stated strict inequality.

ZModBridge.lean gives choice-free, definitionally equal natural cast, zero, one, addition and multiplication operations; unlike the full Mathlib CommRing instance, these operations do not carry classical law fields into the proof dependency graph. The Nat zero projection in NeZero is normalized to the same computational field. The modulus-zero branch for natural casts is ordinary integer injection, not arbitrary integer absolute-value comparison. Multiplication at modulus zero uses constructive case analysis on both Int constructors. Positive branches use the actual bounded Fin representation.

Each receipt proves an explicit ordinary PA graph formula through the pinned checker, then replays it using stock Lean, connects its arithmetic theorem to the source interpretation, and compares exact source type and empty axiom set in both its compilation and an independent fresh import.

Reproduce from the repository root with the pinned Peanis checker and Mathlib workspace:

    node survey/zmod/generate.mjs
    python survey/zmod/exact.py