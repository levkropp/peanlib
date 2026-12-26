# M74: dependent quotient major transport (candidate source-model refinement)

Extends M73's concrete restricted constructor-major cold lambda normalizer.
The exact source quotient head and reduction index are chosen by elimHead
and the M71 reducePlan (lift major 5, ind major 4; both minor 3), over the fixed
independently checked M71 quotient environment. normalizeAt takes the prefix
of the actual spine, independently checks every prefix argument at the
current dependent domain, invokes ctorWhnf at the actual major domain, and
checks the original suffix against the resulting original-argument
substitution. Declarative dependent application congruence yields equality
at the *original* result type. OnlyMajor and its exact position theorem give
a separate syntactic guarantee: exactly the designated position is replaced
by the saturated constructor, all other argument positions unchanged.

Universal theorems: normalize_at_walk, normalize_elim_sound,
only_major_exact, normalize_at_position, normalize_elim_position.
normalized_then_primitive composes this equality with a separately justified
primitive reduction on the normalized arguments, and independently
established type conversion from the normalized result type to the original
result type. It preserves exact selected source result as part of the
conclusion. The selected primitive equality and result-type equality are
explicit hypotheses, not untrusted native returns; this theorem is not a
general algorithm discharging those hypotheses.

Genuine independent quotient-model fixtures: actual_cold_lift_eq is the
complete primitive reduction after two cold lambda rounds; actual_cold_ind_eq
is full dependent quotient elimination with one beta-major normalization.
For ind the result type changes syntactically: motive applied to old major
vs motive applied to Quot.mk. actual_ind_result_type_transport proves exact
typed proposition equality using independently checked motive type and M73
major normalization; defeqDF transports the authenticated M71 primitive
reduction to the original result type. This is not an assumed type equality.
Fuel insufficiency and wrong primitive kind reject. Fifteen fresh theorem
axiom audits use only propext and Quot.sound (or propext alone).

The source pin check verifies exact pinned Rust whnf.rs file and cold
dispatch, raw beta and quotient-selection spans. Independent model, no native
executable or general WHNF claim. Full arena/closure/name/level readback,
memo/alias identity, actual source evaluator correspondence, arbitrary
normalization branches, arbitrary primitive reduction proof synthesis and
generic result-type conversion proof synthesis remain separate obligations.
No Peanlib source-slot or production changes.

Reproduce stock Lean 4.33.1 against existing cumulative M71 modules and M73
QuotMajorWhnf.olean: use LEAN_PATH accordingly and
  lean -o QuotMajorTransport.olean QuotMajorTransport.lean
  python check_source.py <pinned slean checkout>
run.sh records the precise cloud build path used.
