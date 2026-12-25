# M10: proof-producing iota and recursive checker operations
Official Lean 4.33.1, Lean4Lean 61ff34dd (Theory.Typing.Basic/Lemmas only);
M7 Dependent + M8 CompactNat and M9 Conversion.10 derivative. This packet
contains source and logs; no executable considered trusted.

RulesStock.lean (20) and PeanisRules.lean (24) are exact *closed* equality
statements proved by rfl. Independently compiled against stable-only Replay
prelude, source SHA 515a1eaf23d830c3068c330903da576d8e0df7ec1a00f46a533b558d19373e19,
with no candidate receipt definitions. All 44 zero axioms. No arbitrary Eq
theorem may become definitional equality. Runtime rule authority must bind
exact types/values to immutable stock-validated baseline, with actual source/
model projection and closure proof. M11 decoder agent is addressing this.

Iota.lean uses exact typed rule instantiation, application and beta, semantic
Nat constructor compaction (erase equality), exact candidate match, dependent
Pi/application equality, compositional reduction, and bounded normalization.
All audited metatheorems standard [propext, Quot.sound], no sorry. Rules in
withRules are explicit baseline assumptions, not an authority proved by type
checker itself. Matcher is deliberately untrusted, only complete checked
witness can enter equality. Fuel exhaustion/unsupported constructs decline.

ActualRules.log: Bool.rec and Decidable.rec specialization to true; direct
Decidable.decide True (isTrue True.intro) automatically matched and reduced,
wrong candidate declined.
ActualReplayReduce.log: actual goalOk/result0 equality computations admitted
new target/certificate/part0 definitions first; no completed Replay theorem.
ActualReplayTake.log: first real recursive take step, compact numeral #24,
takeIntro at #23 and Block.passed projection through stable equation.
Fresh Replay.part0, certificate and target admitted before reduction.
12 typed steps ~18.3s, NOT production speed and NOT completed bool proof.
The bottleneck is repeated tree inference plus recursive substitutions, and
actual checker equations beyond this basis. M11 memoization began separately.
No assertion of verified original Rust executable or proof acceptance.