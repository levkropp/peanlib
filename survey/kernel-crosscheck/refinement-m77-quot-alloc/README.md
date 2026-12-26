# M77: segmented mk_apps representation preservation

M76 proved readback and exact quotient selection under explicit arena
representation Rep. M77 proves that the actual source-level append-only
fresh branch and collision-resolving successful hit branch construct Rep.

Representation uses the same physical value rows and spine arena, with the
global head, segment start, cumulative count, and a previous-part ID at
start-1. Under exact append-only list semantics of pushing new rows and
spine IDs, rep_extend and fresh_preserves_old prove old readback invariants
survive fresh allocations. source_fresh_extension proves the concrete
fresh branch only extends this projected arena. fresh_short_rep and
fresh_part_rep prove exact new row shape and predecessor linkage. For
mk_part the nonfull old segment is copied from the exact source slice;
when full, the previous application ID is inserted and the new segment
starts empty prior to appending. own_after_chunk proves modulo-32 count
and room math. fresh_chunk_rep covers all three real physical cases
(bare head, short app, full versus partial long segment), with a nonempty
chunk at most source room, and establishes exact args ++ more.

sourceFreshApps models mk_long_spine's repeated min(remaining,room) split,
the short path as one iteration, and empty input as identity.
fresh_apps_rep verifies termination/success with fuel at least input
argument count and exact output representation even for arbitrary surplus
arguments. short_hit_rep and part_hit_rep show exact native split-slice
comparisons imply the identical full spine regardless of hash collisions;
part hit additionally requires the exact previous-segment ID and its Rep.
chunk_outcome_rep and apps_outcome_rep prove representation for every
actual branch relation: fresh append or exact-comparison hit, over arbitrary
number of source chunks. No reliance on hash equality for semantic identity.

Five fixtures check 32-to-33, partial extension, 35 surplus arguments
crossing the next 64 boundary, empty input, and exact newly allocated row
fields, previous pointer and returned ID. Twenty-one fresh stock Lean
theorem audits: only standard propext/Quot.sound, or propext alone; one
list-concatenation lemma is axiom-free. No Classical.choice in M77 new
theorems, no sorry/custom axiom/native_decide.

Scope: exact pinned code bytes and reviewed projected source operational
relations. The actual Rust heap allocator, unsafe Vec copy and node storage
implementation are not formalized. We assume successful in-bounds operations,
nonwrapping representable u32/usize counts, immutable allocated child values,
and exact old row/spine reads. Source hash-table search must return only an
ID whose actual predicate passed, or the fresh vacant slot; we prove the
consequence of that predicate, not the map's implementation/refinement or
its completeness. Node metadata open/binds/hash/memo/index updates are
outside this projected shape relation; source values/hashes/levels and
readback authority still separately checked. No binary correctness claim,
no general WHNF guarantee, no production switch or source-slot credit.

Reproduce stock Lean 4.33.1 against cumulative M71, M73 through M76 compiled
source modules:
  lean -o QuotAlloc.olean QuotAlloc.lean
  python check_source.py <pinned slean checkout>
run.sh records exact cloud command. SourcePins.json verifies full mod.rs and
exact implementation spans at the pinned a4a914958 slean commit.
