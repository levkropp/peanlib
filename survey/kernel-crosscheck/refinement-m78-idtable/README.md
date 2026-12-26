# M78: actual IdTable lookup/intern/growth projected correspondence

M77 proved application arena representation preservation for the exact
fresh branch and comparison-positive hash hit. This module supplies the
next source-facing link for the actual in-tree IdTable (not MemoMap and
not hashbrown). The native storage has u32 words [id+1,hash], with zero
id1 denoting empty; hash zero remains valid. Lean UInt32 models actual
wrap arithmetic, home/nextSlot and probe-cycle proofs are reused from M63
and apply to this identical native multiplicative hash/mask computation.

Universal checked properties:
* find_loop_sound/source_find_sound: every finite native-layout probe
  result is an actual occupied exact-hash, exact-callback hit or an actual
  empty slot. source_find_terminates proves sufficient cap-length fuel
  for any table with an empty physical slot.
* vacant_trace, hit_before_reachable, lookup_reachable: exact probe-path
  witness for vacancy, existing reachable matching entries find a hit
  (possibly earlier duplicate satisfying the exact same callback).
  encode_id_nonzero independently discharges u32 id+1 sentinel boundary
  for ids strictly below UINT32_MAX.
* insert_at_nogrow: identical prior occupied slot values, exact new
  occupied slot and preservation of old/new probe reachability.
* shortPredicate/partPredicate precisely check the actual collision
  predicates' row hash, head, cumulative count, split local slices,
  and, for long app part, physical predecessor ID. Bounds checks are
  explicit model guards, corresponding to required native valid indexing.
  short_table_hit_rep/part_table_hit_rep compose actual table lookup
  with M77 Rep, without trusting hash equality as semantic identity.
* rehash_one_sound, rehash_sound, grow_sound: actual successful growth
  preserves every nonempty old exact id/hash pair, gives probe reachability
  and introduces no other pair. Occupancy counting proves grow_total:
  doubled capacity always suffices, without assumed empty slots during
  the fold. rehash_count/grow_count give exact occupied count.
* insert_at_total and insert_at_preserves represent the actual 3/4
  load threshold, fresh insertion or grow+reprobe paths, preserve
  len=occupancy and all old reachable occupied pairs, and establish
  new exact reachable pair. Reprobe never trusts a prior vacant slot
  after mutation or growth.

Four actual-model checks: zero hash with collisions, rejecting nonmatching
colliding encoded ID, 12/16 occupancy crossing source threshold to 13/32
and old+new retrieval, and max-u32 sentinel wrap. Universal proofs do not
depend on those tests.

Fresh stock Lean 4.33.1 audit includes all theorem names; several theorems
use standard Classical.choice, propext, Quot.sound (others only propext
or propext/Quot.sound, one fixture axiom-free). No custom axioms, sorry,
native_decide or theorem claiming axiom-free native kernel.

SourcePins.json pins full actual idtable.rs and nbe/mod.rs and specific
implementation spans at exact a4a914958 slean commit. This is a projected
source-level operational refinement: actual Vec/index memory reads and
writes must correspond to immutable finite slot words in model. Power-of-two
capacity, nonempty source table, representable usize length/mask/capacity
doubling and threshold arithmetic without overflow, allocated row IDs and
exact bounds, as well as successful allocation are required. The native
written-list optimization/reset/shrink and full session/memo metadata
preservation, hash computation from the actual node metadata, Rust source
semantics and binary correspondence are distinct open obligations. No
production switch, Peanlib coverage change, or complete slean soundness.

Reproduce official stock Lean 4.33.1 using M63 ProbeCycle and M77 QuotAlloc
plus their cumulative modules:
  lean -o IdTable.olean IdTable.lean
  python check_source.py <pinned slean checkout>
run.sh records exact cloud command.
