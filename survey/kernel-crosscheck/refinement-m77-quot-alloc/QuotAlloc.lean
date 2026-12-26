import QuotArena
namespace RustQuotArena
open Lean4Lean RustApp RustEval RustQuot
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def extend (ar : Arena) (rows : List Row) (items : List VID) : Arena :=
  ⟨ar.vals++rows,ar.spine++items⟩

theorem slice_extend (ar : Arena) (rows : List Row) (items : List VID) (start n : Nat)
    (h : start+n≤ar.spine.length) :
    slice (extend ar rows items) start n=slice ar start n := by
  unfold slice extend
  rw [List.drop_append_of_le_length (by omega)]
  rw [List.take_append_of_le_length (by simp; omega)]

theorem rep_extend (ar : Arena) (rows : List Row) (items : List VID)
    (id hd : VID) (args : List VID) (r : Rep ar id hd args) :
    Rep (extend ar rows items) id hd args := by
  induction r with
  | @bare id row hr hn =>
    exact .bare (by rw [show (extend ar rows items).vals=ar.vals++rows from rfl,
      List.getElem?_append_left ((List.getElem?_eq_some_iff.mp hr).1)]; exact hr) hn
  | @short id hd start n own hr hpos hmax hb hs hlen =>
    apply Rep.short
    · change (ar.vals++rows)[id]?=_
      rw [List.getElem?_append_left ((List.getElem?_eq_some_iff.mp hr).1)]
      exact hr
    · exact hpos
    · exact hmax
    · change start+n≤(ar.spine++items).length
      simp; omega
    · rw [slice_extend _ _ _ _ _ hb]
      exact hs
    · exact hlen
  | @long id hd start n prev pre own hr hgt hstart hb hp rp hplen hs hlen ih =>
    apply Rep.long (prev:=prev) (pre:=pre) (own:=own)
    · change (ar.vals++rows)[id]?=_
      rw [List.getElem?_append_left ((List.getElem?_eq_some_iff.mp hr).1)]
      exact hr
    · exact hgt
    · exact hstart
    · change start+ownArgs n≤(ar.spine++items).length
      simp; omega
    · change (ar.spine++items)[start-1]?=some prev
      rw [List.getElem?_append_left ((List.getElem?_eq_some_iff.mp hp).1)]
      exact hp
    · exact ih
    · exact hplen
    · rw [slice_extend _ _ _ _ _ hb]
      exact hs
    · exact hlen

/-- Actual append-only fresh value row + contiguous spine copy. The returned
value ID is the prior value-arena length, matching intern_new's new slot. -/
def freshShort (ar : Arena) (head : VID) (args : List VID) : Arena × VID :=
  (extend ar [.app head ar.spine.length args.length] args,ar.vals.length)

theorem fresh_short_rep (ar : Arena) (hd : VID) (args : List VID)
    (hpos : 0<args.length) (hmax : args.length≤32) :
    Rep (freshShort ar hd args).1 (freshShort ar hd args).2 hd args := by
  apply Rep.short (start:=ar.spine.length) (n:=args.length)
  · change (ar.vals++[.app hd ar.spine.length args.length])[ar.vals.length]?=_
    simp
  · exact hpos
  · exact hmax
  · change ar.spine.length+args.length≤(ar.spine++args).length
    simp
  · change args=slice (extend ar [.app hd ar.spine.length args.length] args) ar.spine.length args.length
    simp [slice,extend]
  · rfl

/-- Actual mk_part fresh path pushes the predecessor ID immediately before
the newly allocated slice, copies exactly the saved partial segment,
then appends the new args. -/
def freshPart (ar : Arena) (hd before : VID) (count : Nat) (part more : List VID) : Arena × VID :=
  (extend ar [.app hd (ar.spine.length+1) count] (before::(part++more)),ar.vals.length)

theorem fresh_part_rep (ar : Arena) (hd before : VID) (pre part more : List VID)
    (r : Rep ar before hd pre)
    (hgt : 32<pre.length+part.length+more.length)
    (hown : (part++more).length=ownArgs (pre.length+part.length+more.length)) :
    Rep (freshPart ar hd before (pre.length+part.length+more.length) part more).1
      (freshPart ar hd before (pre.length+part.length+more.length) part more).2
      hd (pre++(part++more)) := by
  let count := pre.length+part.length+more.length
  apply Rep.long (start:=ar.spine.length+1) (n:=count) (prev:=before) (pre:=pre) (own:=part++more)
  · change (ar.vals++[.app hd (ar.spine.length+1) count])[ar.vals.length]?=_
    simp
  · exact hgt
  · omega
  · change ar.spine.length+1+ownArgs count≤(ar.spine++(before::(part++more))).length
    simp [count,List.length_append] at hown ⊢
    omega
  · change (ar.spine++(before::(part++more)))[ar.spine.length+1-1]?=some before
    simp
  · exact rep_extend _ _ _ _ _ _ r
  · simp [count,List.length_append] at hown ⊢
    omega
  · change part++more=slice (extend ar [.app hd (ar.spine.length+1) count] (before::(part++more))) (ar.spine.length+1) (ownArgs count)
    have h := hown
    change (part++more).length=ownArgs count at h
    rw [←h]
    simp [slice,extend,List.drop_append,List.drop_eq_nil_of_le]
    simpa only [List.length_append] using (List.take_length (l:=part++more)).symm
  · exact hown

def room (n : Nat) : Nat := 32-n%32

theorem own_after_chunk (n k : Nat) (hk : 0<k) (h : k≤room n) :
    ownArgs (n+k)=n%32+k := by
  unfold ownArgs room at *
  omega

theorem own_nonfull (n : Nat) (h : 0<n%32) : ownArgs n=n%32 := by
  unfold ownArgs
  omega

/-- Exact fresh-branch arithmetic and source fields. The native caller
supplies a nonempty chunk of at most room. This function deliberately
does not model hash lookup or flags; its append is the fresh-row branch. -/
def sourceFreshChunk (ar : Arena) (id : VID) (more : List VID) : Option (Arena × VID) := do
  match ← ar.vals[id]? with
  | .app hd start n =>
    if n<32 then some (freshShort ar hd (slice ar start n++more))
    else
      let m := n%32
      let part := slice ar start m
      let before ← if m=0 then some id else ar.spine[start-1]?
      some (freshPart ar hd before (n+more.length) part more)
  | _ => some (freshShort ar id more)

theorem fresh_chunk_rep (ar : Arena) (id hd : VID) (args more : List VID)
    (r : Rep ar id hd args) (hp : 0<more.length) (hm : more.length≤room args.length) :
    ∃ next newId, sourceFreshChunk ar id more=some (next,newId) ∧
      Rep next newId hd (args++more) := by
  cases r with
  | @bare id row hr hn =>
    have hmax : more.length≤32 := by simpa [room] using hm
    refine ⟨(freshShort ar id more).1,(freshShort ar id more).2,?_,fresh_short_rep _ _ _ hp hmax⟩
    cases row <;> simp [sourceFreshChunk,hr] at * <;> contradiction
  | @short id hd start n args hr hpos hmax hb hs hlen =>
    have hk : more.length≤room n := by simpa [hlen] using hm
    by_cases hlt : n<32
    · have hbound : (args++more).length≤32 := by simp [List.length_append,hlen,room,Nat.mod_eq_of_lt hlt] at hk ⊢; omega
      refine ⟨(freshShort ar hd (args++more)).1,(freshShort ar hd (args++more)).2,?_,fresh_short_rep _ _ _ (by simp; omega) hbound⟩
      simp [sourceFreshChunk,hr,hlt,←hs]
    · have hn : n=32 := by omega
      have rc : Rep ar id hd args := .short hr hpos hmax hb hs hlen
      let cnt := args.length+([]:List VID).length+more.length
      have hc : 32<cnt := by simp [cnt,hlen,hn]; omega
      have hv : (([]:List VID)++more).length=ownArgs cnt := by
        have := own_after_chunk n more.length hp hk
        simp [cnt,hlen,hn] at this ⊢
        omega
      refine ⟨(freshPart ar hd id cnt [] more).1,(freshPart ar hd id cnt [] more).2,?_,fresh_part_rep _ _ _ _ _ _ rc hc hv⟩
      simp [sourceFreshChunk,hr,hn,cnt,hlen,slice]
  | @long id hd start n prev pre own hr hgt hstart hb hprev rp hplen hs hlen =>
    have hown := own_args_le n (by omega)
    have hlenAll : (pre++own).length=n := by simp [List.length_append,hplen,hlen]; omega
    have hk : more.length≤room n := by simpa [hlenAll] using hm
    have hafter := own_after_chunk n more.length hp hk
    by_cases hfull : n%32=0
    · let cnt := (pre++own).length+([]:List VID).length+more.length
      have hc : 32<cnt := by simp [cnt,hlenAll]; omega
      have hv : (([]:List VID)++more).length=ownArgs cnt := by simp [cnt,hlenAll,hfull] at hafter ⊢; omega
      have rc : Rep ar id hd (pre++own) := .long hr hgt hstart hb hprev rp hplen hs hlen
      refine ⟨(freshPart ar hd id cnt [] more).1,(freshPart ar hd id cnt [] more).2,?_,?_⟩
      · simp [sourceFreshChunk,hr,show ¬n<32 by omega,hfull,cnt,hlenAll,slice]
      · exact fresh_part_rep _ _ _ _ _ _ rc hc hv
    · have hnon : ownArgs n=n%32 := own_nonfull n (Nat.pos_of_ne_zero hfull)
      let cnt := pre.length+own.length+more.length
      have hcnt : cnt=n+more.length := by simp [cnt,hplen,hlen]; omega
      have hc : 32<cnt := by omega
      have hv : (own++more).length=ownArgs cnt := by simp [hcnt,List.length_append,hlen,hnon,hafter]
      refine ⟨(freshPart ar hd prev cnt own more).1,(freshPart ar hd prev cnt own more).2,?_,?_⟩
      · have hne : ownArgs n≠0 := by rw [hnon]; exact hfull
        simp [sourceFreshChunk,hr,show ¬n<32 by omega,hprev,←hnon,←hs,hcnt,hne]
      · simpa only [List.append_assoc] using fresh_part_rep _ _ _ _ _ _ rp hc hv

theorem room_positive (n : Nat) : 0<room n := by
  unfold room
  have := Nat.mod_lt n (by decide : 0<32)
  omega

/-- Fresh-only mk_apps: each iteration is exactly native split_at(min
remaining length, 32 - cumulative_count % 32). On short total lengths
this finishes in the first step; empty input returns the same value. -/
def sourceFreshApps : Nat → Arena → VID → List VID → Option (Arena × VID)
  | 0,ar,id,more=>if more=[] then some (ar,id) else none
  | fuel+1,ar,id,more=>if more=[] then some (ar,id) else do
    let (_,n) ← sourceHead ar id
    let width := min more.length (room n)
    let (next,newId) ← sourceFreshChunk ar id (more.take width)
    sourceFreshApps fuel next newId (more.drop width)

theorem fresh_apps_rep (fuel : Nat) (ar : Arena) (id hd : VID)
    (args more : List VID) (r : Rep ar id hd args)
    (hf : more.length≤fuel) :
    ∃ next newId, sourceFreshApps fuel ar id more=some (next,newId) ∧
      Rep next newId hd (args++more) := by
  induction fuel generalizing ar id args more with
  | zero =>
    have hnil : more=[] := List.length_eq_zero_iff.mp (by omega)
    subst more
    exact ⟨ar,id,rfl,by simpa using r⟩
  | succ fuel ih =>
    by_cases hnil : more=[]
    · subst more
      exact ⟨ar,id,rfl,by simpa using r⟩
    · let width := min more.length (room args.length)
      have hmore : 0<more.length := by cases more <;> simp_all
      have hpos : 0<width := Nat.lt_min.mpr ⟨hmore,room_positive _⟩
      have hle : width≤more.length := Nat.min_le_left _ _
      have hroom : width≤room args.length := Nat.min_le_right _ _
      have ht : (more.take width).length=width := by simp [Nat.min_eq_left hle]
      have hdrop : (more.drop width).length≤fuel := by simp [List.length_drop]; omega
      obtain ⟨next,newId,hs,hr⟩:=fresh_chunk_rep ar id hd args (more.take width) r (by omega) (by omega)
      obtain ⟨final,result,he,hre⟩:=ih next newId (args++more.take width) (more.drop width) hr hdrop
      refine ⟨final,result,?_,?_⟩
      · simp [sourceFreshApps,hnil,head_exact _ _ _ _ r]
        exact ⟨next,newId,hs,he⟩
      · simpa only [List.append_assoc,List.take_append_drop] using hre

/-- Exact collision-resolving comparisons used by mk_short_spine and
mk_part imply full segment equality, irrespective of the 32-bit hash. -/
theorem joined_segment_exact (seg old more : List VID)
    (hleft : seg.take old.length=old)
    (hright : seg.drop old.length=more) : seg=old++more := by
  rw [←hleft,←hright,List.take_append_drop]

theorem short_hit_rep (ar : Arena) (id hd start : VID) (old more : List VID)
    (hrow : ar.vals[id]?=some (.app hd start (old.length+more.length)))
    (hpos : 0<old.length+more.length) (hmax : old.length+more.length≤32)
    (hbound : start+old.length+more.length≤ar.spine.length)
    (hleft : (slice ar start (old.length+more.length)).take old.length=old)
    (hright : (slice ar start (old.length+more.length)).drop old.length=more) :
    Rep ar id hd (old++more) := by
  have hs := joined_segment_exact _ _ _ hleft hright
  exact .short hrow hpos hmax (by simpa only [Nat.add_assoc] using hbound) hs.symm (List.length_append ..)

theorem part_hit_rep (ar : Arena) (id hd start before : VID) (pre old more : List VID)
    (hrow : ar.vals[id]?=some (.app hd start (pre.length+old.length+more.length)))
    (hgt : 32<pre.length+old.length+more.length)
    (hstart : 0<start)
    (hown : old.length+more.length=ownArgs (pre.length+old.length+more.length))
    (hbound : start+ownArgs (pre.length+old.length+more.length)≤ar.spine.length)
    (hprev : ar.spine[start-1]?=some before)
    (r : Rep ar before hd pre)
    (hleft : (slice ar start (ownArgs (pre.length+old.length+more.length))).take old.length=old)
    (hright : (slice ar start (ownArgs (pre.length+old.length+more.length))).drop old.length=more) :
    Rep ar id hd (pre++(old++more)) := by
  have hs := joined_segment_exact _ _ _ hleft hright
  exact .long hrow hgt hstart hbound hprev r (by omega) hs.symm (by simp [hown])

/-- An authenticated hit or a fresh append, with exact source comparisons
and chunk layout. Do not use the hash itself as semantic identity. -/
inductive ChunkOutcome (ar : Arena) (id hd : VID) (args more : List VID) :
    Arena → VID → Prop where
  | fresh {next newId} : sourceFreshChunk ar id more=some (next,newId) →
      ChunkOutcome ar id hd args more next newId
  | shortHit {newId start} :
      ar.vals[newId]?=some (.app hd start (args.length+more.length)) →
      0<args.length+more.length → args.length+more.length≤32 →
      start+args.length+more.length≤ar.spine.length →
      (slice ar start (args.length+more.length)).take args.length=args →
      (slice ar start (args.length+more.length)).drop args.length=more →
      ChunkOutcome ar id hd args more ar newId
  | partHit {newId start before pre old} :
      args=pre++old →
      ar.vals[newId]?=some (.app hd start (pre.length+old.length+more.length)) →
      32<pre.length+old.length+more.length → 0<start →
      old.length+more.length=ownArgs (pre.length+old.length+more.length) →
      start+ownArgs (pre.length+old.length+more.length)≤ar.spine.length →
      ar.spine[start-1]?=some before → Rep ar before hd pre →
      (slice ar start (ownArgs (pre.length+old.length+more.length))).take old.length=old →
      (slice ar start (ownArgs (pre.length+old.length+more.length))).drop old.length=more →
      ChunkOutcome ar id hd args more ar newId

theorem chunk_outcome_rep (ar next : Arena) (id hd newId : VID) (args more : List VID)
    (r : Rep ar id hd args) (hp : 0<more.length) (hm : more.length≤room args.length)
    (h : ChunkOutcome ar id hd args more next newId) : Rep next newId hd (args++more) := by
  cases h with
  | fresh he =>
    obtain ⟨new,v,hv,hr⟩:=fresh_chunk_rep ar id hd args more r hp hm
    rw [he] at hv
    cases hv
    exact hr
  | shortHit hr hpos hmax hb hl ht => exact short_hit_rep _ _ _ _ _ _ hr hpos hmax hb hl ht
  | partHit ha hr hgt hstart hown hb hprev rp hl ht =>
    rw [ha,List.append_assoc]
    exact part_hit_rep _ _ _ _ _ _ _ _ hr hgt hstart hown hb hprev rp hl ht

theorem source_fresh_extension (ar next : Arena) (id newId : VID) (more : List VID)
    (h : sourceFreshChunk ar id more=some (next,newId)) :
    ∃ rows items, next=extend ar rows items := by
  unfold sourceFreshChunk at h
  cases hr : ar.vals[id]? with
  | none => simp [hr] at h
  | some row =>
    cases row <;> simp [hr] at h
    case app hd start n =>
      split at h
      · simp [freshShort] at h
        obtain ⟨he,_⟩:=h
        exact ⟨_,_,he.symm⟩
      · split at h
        · simp [freshPart] at h
          obtain ⟨he,_⟩:=h
          exact ⟨_,_,he.symm⟩
        · cases hp : ar.spine[start-1]? <;> simp [hp,freshPart] at h
          case some prev =>
            obtain ⟨he,_⟩:=h
            exact ⟨_,_,he.symm⟩
    all_goals
      simp [freshShort] at h
      obtain ⟨he,_⟩:=h
      exact ⟨_,_,he.symm⟩

theorem fresh_preserves_old (ar next : Arena) (id newId oldId oldHd : VID)
    (more oldArgs : List VID) (h : sourceFreshChunk ar id more=some (next,newId))
    (old : Rep ar oldId oldHd oldArgs) : Rep next oldId oldHd oldArgs := by
  obtain ⟨rows,items,he⟩:=source_fresh_extension _ _ _ _ _ h
  rw [he]
  exact rep_extend _ _ _ _ _ _ old

/-- Nondeterministic source loop relation: the actual hash table may return
any candidate satisfying exact comparison or allocate the fresh row.
The representation conclusion holds for every such path. -/
inductive AppsOutcome (hd : VID) : Arena → VID → List VID → List VID → Arena → VID → Prop where
  | done (ar : Arena) (id : VID) (args : List VID) : AppsOutcome hd ar id args [] ar id
  | step {ar mid final id next result args more}
      (hmore : more≠[])
      (chunk : ChunkOutcome ar id hd args (more.take (min more.length (room args.length))) mid next)
      (tail : AppsOutcome hd mid next (args++more.take (min more.length (room args.length)))
        (more.drop (min more.length (room args.length))) final result) :
      AppsOutcome hd ar id args more final result

theorem apps_outcome_rep (ar final : Arena) (id hd result : VID) (args more : List VID)
    (r : Rep ar id hd args) (h : AppsOutcome hd ar id args more final result) :
    Rep final result hd (args++more) := by
  induction h with
  | done => simpa using r
  | @step ar mid final id next result args more hmore chunk tail ih =>
    have hpos : 0<more.length := by cases more <;> simp_all
    have hw : 0<min more.length (room args.length) := Nat.lt_min.mpr ⟨hpos,room_positive _⟩
    have ht : (more.take (min more.length (room args.length))).length=min more.length (room args.length) := by simp
    have hr := chunk_outcome_rep _ _ _ _ _ _ _ r (by omega) (by omega) chunk
    have hf := ih hr
    simpa only [List.append_assoc,List.take_append_drop] using hf

def fixtureRead (fuel : Nat) (ar : Arena) (id : VID) (more : List VID) : Option (List VID) := do
  let (out,v) ← sourceFreshApps fuel ar id more
  sourceArgs out fuel v

theorem fresh_32_33 : fixtureRead 3 fixtureArena 41 [32]=some (List.range 33) := by decide
theorem fresh_partial_extend : fixtureRead 3 fixtureArena 42 [33,34]=some (List.range 35) := by decide
theorem fresh_surplus : fixtureRead 5 fixtureArena 41 (List.replicate 35 32)=some (List.range 32++List.replicate 35 32) := by decide
theorem fresh_empty : sourceFreshApps 0 fixtureArena 42 []=some (fixtureArena,42) := rfl
theorem fresh_32_33_actual_row :
    (sourceFreshChunk fixtureArena 41 [32]).map (fun (ar,id) => (ar.vals[id]?,ar.spine[ar.spine.length-2]?,id))=
      some (some (.app 40 35 33),some 41,43) := by decide

#print axioms fresh_32_33
#print axioms fresh_partial_extend
#print axioms fresh_surplus
#print axioms fresh_empty
#print axioms fresh_32_33_actual_row

#print axioms source_fresh_extension
#print axioms fresh_preserves_old
#print axioms apps_outcome_rep

#print axioms joined_segment_exact
#print axioms short_hit_rep
#print axioms part_hit_rep
#print axioms chunk_outcome_rep

#print axioms room_positive
#print axioms fresh_apps_rep

#print axioms own_after_chunk
#print axioms own_nonfull
#print axioms fresh_chunk_rep
#print axioms slice_extend
#print axioms rep_extend
#print axioms fresh_short_rep
#print axioms fresh_part_rep
end RustQuotArena
