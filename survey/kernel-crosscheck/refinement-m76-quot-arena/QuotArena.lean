import QuotPrimitive
namespace RustQuotArena
open Lean4Lean RustApp RustEval RustQuot
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

abbrev VID := Nat
inductive Row where
  | app (head start count : Nat)
  | constant (name levels : Nat)
  | other
deriving DecidableEq, Repr

structure Arena where
  vals : List Row
  spine : List VID

def ownArgs (n : Nat) : Nat := (n-1)%32+1
def slice (ar : Arena) (off n : Nat) : List VID := (ar.spine.drop off).take n

/-- Source App rows store the global head, start of the local segment, and
total count (not local length). For long rows the previous row ID lives
off start-1. Bounds make the Rust reads and arithmetic nonwrapping. -/
inductive Rep (ar : Arena) : VID → VID → List VID → Prop where
  | bare {id row} : ar.vals[id]?=some row → (∀ h s n, row≠.app h s n) →
      Rep ar id id []
  | short {id head start n own} :
      ar.vals[id]?=some (.app head start n) →
      (0<n) → n≤32 → start+n≤ar.spine.length →
      own=slice ar start n → own.length=n →
      Rep ar id head own
  | long {id head start n prev pre own} :
      ar.vals[id]?=some (.app head start n) →
      32<n → 0<start → start+ownArgs n≤ar.spine.length →
      ar.spine[start-1]?=some prev →
      Rep ar prev head pre →
      pre.length=n-ownArgs n →
      own=slice ar start (ownArgs n) → own.length=ownArgs n →
      Rep ar id head (pre++own)

def sourceHead (ar : Arena) (id : VID) : Option (VID × Nat) := do
  match ← ar.vals[id]? with
  | .app h _ n=>some (h,n)
  | _=>some (id,0)

theorem head_exact (ar : Arena) (id hd : VID) (args : List VID)
    (r : Rep ar id hd args) : sourceHead ar id=some (hd,args.length) := by
  cases r with
  | @bare id row hr hn => cases row <;> simp [sourceHead,hr] at * <;> contradiction
  | short hr hpos hmax hb hs hlen => simp [sourceHead,hr,hlen]
  | @long id head start n prev pre own hr hgt hstart hb hp hrep hplen hs hlen =>
    simp [sourceHead,hr,List.length_append,hplen,hlen]
    have h : ownArgs n≤n := by unfold ownArgs; have := Nat.mod_lt (n-1) (by decide : 0<32); omega
    omega

/-- A pure, checked version of the source args/long_args backwards walk.
On each row the slice is precisely the source range; recursively collecting
the previous part first reconstructs the forward argument order. -/
def sourceArgs (ar : Arena) : Nat → VID → Option (List VID)
  | 0,_=>none
  | fuel+1,id=>do
    match ← ar.vals[id]? with
    | .app _ start n =>
      if n≤32 then some (slice ar start n)
      else do
        let prev ← ar.spine[start-1]?
        let pre ← sourceArgs ar fuel prev
        some (pre++slice ar start (ownArgs n))
    | _=>some []

theorem args_exact (ar : Arena) (id hd : VID) (args : List VID)
    (r : Rep ar id hd args) : ∃ fuel, sourceArgs ar fuel id=some args := by
  induction r with
  | @bare id row hr hn =>
    refine ⟨1,?_⟩
    cases row <;> simp [sourceArgs,hr] at * <;> contradiction
  | short hr hpos hmax hb hs hlen =>
    exact ⟨1,by simp [sourceArgs,hr,hmax,hs]⟩
  | long hr hgt hstart hb hp hrep hplen hs hlen ih =>
    obtain ⟨fuel,hf⟩:=ih
    exact ⟨fuel+1,by simp [sourceArgs,hr,Nat.not_le.mpr hgt,hp,hf,hs]⟩


def sourceArg (ar : Arena) : Nat → VID → Nat → Option VID
  | 0,_,_=>none
  | fuel+1,id,i=>do
    let .app _ start n ← ar.vals[id]? | none
    if i<n then
      if n>32 then
        if i<n-ownArgs n then
          let prev ← ar.spine[start-1]?
          sourceArg ar fuel prev i
        else ar.spine[start+i%32]?
      else ar.spine[start+i%32]?
    else none

theorem own_args_le (n : Nat) (h : 0<n) : ownArgs n≤n := by
  unfold ownArgs
  have := Nat.mod_le (n-1) 32
  omega

theorem own_args_segment (n i : Nat) (hn : 0<n) (hi : i<n)
    (hp : n-ownArgs n≤i) : i%32=i-(n-ownArgs n) := by
  unfold ownArgs at *
  omega

theorem arg_exact (ar : Arena) (id hd : VID) (args : List VID)
    (r : Rep ar id hd args) (i : Nat) (hi : i<args.length) :
    ∃ fuel, sourceArg ar fuel id i=args[i]? := by
  induction r with
  | bare _ _ => simp at hi
  | @short id head start n own hr hpos hmax hb hs hlen =>
    have hin : i<n := hlen ▸ hi
    refine ⟨1,?_⟩
    simp [sourceArg,hr,hin,Nat.not_lt.mpr hmax,Nat.mod_eq_of_lt (by omega : i<32)]
    rw [hs,slice,List.getElem?_take,List.getElem?_drop]
    simp [hin]
  | @long id head start n prev pre own hr hgt hstart hb hp hrep hplen hs hlen ih =>
    have hown := own_args_le n (by omega)
    have hin : i<n := by simp [List.length_append,hplen,hlen] at hi; omega
    rcases Nat.lt_or_ge i (n-ownArgs n) with hfirst|hge
    · obtain ⟨fuel,hf⟩:=ih (by omega)
      refine ⟨fuel+1,?_⟩
      rw [List.getElem?_append_left (by omega)]
      simp [sourceArg,hr,hin,hgt,hfirst,hp,hf]
    · have hfirst := Nat.not_lt_of_ge hge
      refine ⟨1,?_⟩
      rw [List.getElem?_append_right (by omega),hs,slice,List.getElem?_take,List.getElem?_drop]
      have hlocal : i-pre.length<ownArgs n := by omega
      have hm := own_args_segment n i (by omega) hin (by omega)
      have hlocal2 : i-(n-ownArgs n)<ownArgs n := by omega
      simp [sourceArg,hr,hin,hgt,hfirst,hm,hplen,hlocal2]

/-- Rust long_args copies a backwards segment into a preallocated output
vector. This is the exact functional slice-copy operation (no mutation alias). -/
def writeSlice (buf : List (Option VID)) (start : Nat) (vals : List VID) : List (Option VID) :=
  buf.take start ++ vals.map some ++ buf.drop (start+vals.length)

theorem copy_into_unfilled (pre n : Nat) (vals : List VID) (tail : List (Option VID))
    (h : vals.length=n) :
    writeSlice (List.replicate (pre+n) none ++ tail) pre vals =
      List.replicate pre none ++ vals.map some ++ tail := by
  unfold writeSlice
  rw [List.take_append_of_le_length (by simp)]
  rw [List.take_replicate,Nat.min_eq_left (by omega)]
  rw [h,List.drop_append_of_le_length (by simp)]
  simp

/-- This models the actual long_args loop: end/own from node count,
copy from spine[n.b..n.b+own], then follow spine[n.b-1]. The initial
vector has count uninitialized slots. The tail parameter represents
already copied higher-index slots. -/
def sourceCopy (ar : Arena) : Nat → VID → List (Option VID) → Option (List (Option VID))
  | 0,_,_=>none
  | fuel+1,id,buf=>do
    let .app _ start n ← ar.vals[id]? | none
    let own := ownArgs n
    let next := writeSlice buf (n-own) (slice ar start own)
    if n=own then some next else do
      let prev ← ar.spine[start-1]?
      sourceCopy ar fuel prev next

theorem copy_exact (ar : Arena) (id hd : VID) (args : List VID)
    (r : Rep ar id hd args) (hne : args≠[]) (tail : List (Option VID)) :
    ∃ fuel, sourceCopy ar fuel id (List.replicate args.length none ++ tail)=
      some (args.map some ++ tail) := by
  induction r generalizing tail with
  | bare _ _ => contradiction
  | @short id head start n own hr hpos hmax hb hs hlen =>
    have hown : ownArgs n=n := by unfold ownArgs; omega
    refine ⟨1,?_⟩
    simp [sourceCopy,hr,hown,hlen,←hs,writeSlice]
  | @long id head start n prev pre own hr hgt hstart hb hp hrep hplen hs hlen ih =>
    have hown := own_args_le n (by omega)
    have hlt : ownArgs n<n := by unfold ownArgs; have := Nat.mod_lt (n-1) (by decide : 0<32); omega
    have hpre : pre≠[] := by intro he; simp [he] at hplen; omega
    obtain ⟨fuel,hf⟩:=ih hpre (own.map some ++ tail)
    refine ⟨fuel+1,?_⟩
    have hsum : (pre++own).length=n := by simp [List.length_append,hplen,hlen]; omega
    rw [hsum]
    simp [sourceCopy,hr,show n≠ownArgs n by omega,hp]
    have hn : n=(n-ownArgs n)+ownArgs n := by omega
    have hc := copy_into_unfilled (n-ownArgs n) (ownArgs n) own tail hlen
    rw [←hn] at hc
    rw [←hs,hc,←hplen,List.append_assoc,hf]

def sourceConstHead (ar : Arena) (id : VID) : Option (Nat × Nat × Nat) := do
  let (hd,k) ← sourceHead ar id
  let .constant name levels ← ar.vals[hd]? | none
  some (name,levels,k)

theorem const_head_exact (ar : Arena) (id hd : VID) (args : List VID)
    (r : Rep ar id hd args) (name levels : Nat)
    (hc : ar.vals[hd]?=some (.constant name levels)) :
    sourceConstHead ar id=some (name,levels,args.length) := by
  simp [sourceConstHead,head_exact _ _ _ _ r,hc]

/-- Source quotient selection at integer arena IDs, including exact native
name ID, declaration Ctor tag guard, exact arity, and actual arg index 2.
WHNF and declaration lookup are external executable callbacks, whose
specific observed result must be independently justified. -/
def selectIds (ar : Arena) (outerFuel majorFuel : Nat)
    (name : Nat) (isCtor : Nat→Bool) (whnf : VID→Option VID)
    (k : QKind) (id : VID) : Option (VID × List VID) := do
  let (m,i) ← reducePlan k
  let args ← sourceArgs ar outerFuel id
  let old ← args[m]?
  let mk ← whnf old
  let (c,_,count) ← sourceConstHead ar mk
  if c=name && count=3 && isCtor c then do
    let f ← args[i]?
    let a ← sourceArg ar majorFuel mk 2
    some (f,a::args.drop (m+1))
  else none

/-- Explicit relational native-selection success given the actual immutable
arena representation, normalizer observation and authenticated Ctor tag. -/
theorem select_ids_exact (ar : Arena) (id hd mk ctor : VID) (args : List VID)
    (alpha rel a old f : VID) (name levels : Nat) (isCtor : Nat→Bool)
    (whnf : VID→Option VID) (k : QKind) (m i : Nat)
    (outer : Rep ar id hd args) (major : Rep ar mk ctor [alpha,rel,a])
    (hc : ar.vals[ctor]?=some (.constant name levels))
    (tag : isCtor name=true) (norm : whnf old=some mk)
    (plan : reducePlan k=some (m,i)) (hold : args[m]?=some old) (hf : args[i]?=some f) :
    ∃ outerFuel majorFuel, selectIds ar outerFuel majorFuel name isCtor whnf k id=
      some (f,a::args.drop (m+1)) := by
  obtain ⟨fo,ho⟩:=args_exact _ _ _ _ outer
  obtain ⟨fm,hm⟩:=arg_exact _ _ _ _ major 2 (by simp)
  have hch := const_head_exact _ _ _ _ major _ _ hc
  exact ⟨fo,fm,by simp [selectIds,plan,ho,hold,norm,hch,tag,hf,hm]⟩

theorem plan_distinct (k : QKind) (m i : Nat) (h : reducePlan k=some (m,i)) : m≠i := by
  cases k <;> simp [reducePlan] at h <;> omega

/-- Refines selected physical IDs to M71's pure source selection. read is
an exact semantic readback table, given as a boundary assumption, not
trusted merely because this function receives it. -/
theorem select_readback_exact (read : VID→VExpr) (args : List VID)
    (mk alpha rel a old f : VID) (ls : List VLevel) (k : QKind) (m i : Nat)
    (plan : reducePlan k=some (m,i)) (hold : args[m]?=some old) (hf : args[i]?=some f)
    (hread : read mk=apps (.const `Quot.mk ls) [read alpha,read rel,read a]) :
    sourceQuotReduce k ((args.set m mk).map read)=some
      (apps (read f) (read a::(args.drop (m+1)).map read)) := by
  have hm : m<args.length := (List.getElem?_eq_some_iff.mp hold).1
  have hmaj : ((args.set m mk).map read)[m]?=some (read mk) := by
    simp [hm]
  have hfun : ((args.set m mk).map read)[i]?=some (read f) := by
    simp [List.getElem?_map,plan_distinct _ _ _ plan,hf]
  have htail : ((args.set m mk).map read).drop (m+1)=(args.drop (m+1)).map read := by
    simp [List.drop_set,List.map_drop]
  simp only [sourceQuotReduce,source_quot_reduce,↓reduceIte,plan]
  change (((args.set m mk).map read)[m]?.bind fun major => ((args.set m mk).map read)[i]?.bind fun f => match (rawSpine major).1,(rawSpine major).2.reverse with | .const `Quot.mk _,[_,_,a] => some (apps f (a::((args.set m mk).map read).drop (m+1))) | _,_ => none) = _
  rw [hmaj]
  simp only [Option.bind]
  rw [hfun]
  rw [htail]
  simp [hread,rawSpine,apps]

theorem arena_to_pure_selection (ar : Arena) (read : VID→VExpr)
    (id hd mk ctor : VID) (args : List VID) (alpha rel a old f : VID)
    (name levels : Nat) (ls : List VLevel) (isCtor : Nat→Bool)
    (whnf : VID→Option VID) (k : QKind) (m i : Nat)
    (outer : Rep ar id hd args) (major : Rep ar mk ctor [alpha,rel,a])
    (hc : ar.vals[ctor]?=some (.constant name levels))
    (tag : isCtor name=true) (norm : whnf old=some mk)
    (plan : reducePlan k=some (m,i)) (hold : args[m]?=some old) (hf : args[i]?=some f)
    (hread : read mk=apps (.const `Quot.mk ls) [read alpha,read rel,read a]) :
    ∃ outerFuel majorFuel,
      selectIds ar outerFuel majorFuel name isCtor whnf k id=
        some (f,a::args.drop (m+1)) ∧
      sourceQuotReduce k ((args.set m mk).map read)=some
        (apps (read f) ((a::args.drop (m+1)).map read)) := by
  obtain ⟨fo,fm,he⟩:=select_ids_exact ar id hd mk ctor args alpha rel a old f name levels isCtor whnf k m i outer major hc tag norm plan hold hf
  exact ⟨fo,fm,he,select_readback_exact read args mk alpha rel a old f ls k m i plan hold hf hread⟩

def fixtureArena : Arena :=
  ⟨List.replicate 40 .other ++ [.constant 1 2,.app 40 0 32,.app 40 33 33],
    List.range 32 ++ [41,32]⟩

theorem fixture_short_rep : Rep fixtureArena 41 40 (List.range 32) :=
  .short (start:=0) (n:=32) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem fixture_long_rep : Rep fixtureArena 42 40 (List.range 32++[32]) :=
  .long (start:=33) (n:=33) (prev:=41) (by decide) (by decide) (by decide)
    (by decide) (by decide) fixture_short_rep (by decide) (by decide) (by decide)

theorem fixture_copy : sourceCopy fixtureArena 2 42 (List.replicate 33 none)=
    some ((List.range 32++[32]).map some) := by decide

theorem fixture_arg_boundary :
    sourceArg fixtureArena 2 42 31=some 31 ∧ sourceArg fixtureArena 1 42 32=some 32 := by decide

#print axioms fixture_short_rep
#print axioms fixture_long_rep
#print axioms fixture_copy
#print axioms fixture_arg_boundary
#print axioms arena_to_pure_selection
#print axioms plan_distinct
#print axioms select_readback_exact
#print axioms const_head_exact
#print axioms select_ids_exact
#print axioms copy_into_unfilled
#print axioms copy_exact
#print axioms head_exact
#print axioms args_exact
#print axioms own_args_le
#print axioms own_args_segment
#print axioms arg_exact
end RustQuotArena
