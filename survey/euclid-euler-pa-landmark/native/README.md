# Native Euclid–Euler bridge (non-indexed landmark)

Stock Lean 4.33.1 checked the zero-axiom native theorem and both actual PA Replay
modules. `EulerHostLogic.lean` converts the exact first-order PA interpretation
to clean finite-list divisor sum, natural primality, and Mersenne power, using
stock checked KummerVal computational representation lemmas. All five saved
native theorem declarations are zero axioms. The original Archive source owners
are not indexed, so this is **0 global source-slot credit**.

Place this directory next to the landmark's official receipt paths. In a fresh
private build directory put the exact final PA receipt Replay.lean (unaltered)
on the Lean path, and the supplied deterministic EulerSigmaReplay.lean (same
official Replay prelude, exact sigma receipt namespace replaced from Replay to
EulerSigmaReplay and imported final Replay). Compile in this order with the
pinned stock Lean executable (and pinned Mathlib build paths when compiling
the final fresh Archive audit): Replay, EulerSigmaReplay, KummerValReplay,
KummerValBridge, KummerValExact, EulerHostLogic, EulerNativeExact. Compile each
using `lean -o NAME.olean NAME.lean`. The KummerVal three files are unchanged
prior public native gateway bytes, included here to reproduce the build.

`lean EulerArchiveFresh.lean` is the still separate original declaration gate;
it requires the actual pinned Archive.Wiedijk100Theorems.PerfectNumbers module
on the Mathlib path. No claim of original-source confirmation until this gate
has completed. It checks original types, exact fresh typed assignments, raw
source type axiom metadata, native proof axiom-free and transitive opaque
exclusion of the original Archive theorem family. The simple k≠0 Mersenne
support declaration is not claimed to depend on the main PA certificate.
