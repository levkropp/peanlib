# M76: physical segmented arena / quotient-selection correspondence

M75 established typed soundness of a restricted independent quotient
reduction. M76 takes a concrete source-facing step: using actual pinned
Vk::head, arg, args, long_args and const_head layout/branches, prove exact
ID selection and pure readback under an explicit physical representation.

Rep is an inductive relation for actual value-row app fields (head, start,
total count), the spine array slice, and for long rows the pointer in
spine[start-1] to the preceding segment. Invariants include exact count,
slice lengths, positive offsets, bounds, same global head, and prior
count n-own_args(n). Head and argument values are numeric arena IDs.
ownArgs models actual SPINE_PART=32 and (n-1)%32+1 on positive counts.

Theorems:
- head_exact, args_exact: physical row count/head and backwards segment
  traversal reconstruct exactly the represented spine.
- own_args_le, own_args_segment, arg_exact: bounds/modulo segment arithmetic
  and actual arg index read agree with forward argument list.
- copy_into_unfilled, copy_exact: actual long_args reverse copy into the
  preallocated output buffer preserves precisely the represented prefix and
  already populated suffix, with every slot filled at termination.
- const_head_exact: actual constant head fields plus global count.
- select_ids_exact: actual Quot reducer major/minor positions, authenticated
  name ID and Ctor metadata guard, exact arity-three, index 2 representative,
  and all surplus argument IDs.
- select_readback_exact and arena_to_pure_selection: physical selected IDs
  correspond exactly to pure M71 sourceQuotReduce after replacement at the
  true major position, with no changed minor/trailing arguments.
- Four concrete 32-to-33 argument boundary fixtures check the represented
  arena, copy loop, indices before/after the segment boundary.

All sixteen theorems freshly compiled with official stock Lean 4.33.1.
The three arg/selection-derived theorems disclose standard Classical.choice
in addition to propext, Quot.sound; the other thirteen have only propext and/or
Quot.sound. No custom axioms, sorry or native_decide. SourcePins.json verifies
the exact actual release tag commit and full source files/spans.

Important limitations: Rep is a representation precondition, not an
invariant already proved inductively over all native Rust mutations. Physical
value IDs and arrays are modeled by mathematical Nat/List and must denote
immutable allocated native rows; bounds plus platform representability
are required for conversion to u32/usize without wrapping. Name-ID/level
readback, primitive declaration Ctor metadata, actual WHNF observation
and constructor readback must be authenticated independently. The model
does not prove native allocator/interner/unsafe memory operations construct
Rep, compiler or binary correctness, full evaluator/WHNF, or returned
mk_apps value identity. The final selector returns raw function/args
IDs, which must be faithfully allocated/reused by mk_apps; source spans
for that boundary are pinned for the next obligation, not claimed proved.
Only the checked source-level operations under their exact invariants are
established. M75 typed model checks remain separate. No production or
Peanlib source-slot change.

Reproduction: stock Lean 4.33.1 with cumulative M71 and M73–M75 compiled
modules in LEAN_PATH:
  lean -o QuotArena.olean QuotArena.lean
  python check_source.py <pinned slean checkout>
run.sh captures the exact cloud invocation.
