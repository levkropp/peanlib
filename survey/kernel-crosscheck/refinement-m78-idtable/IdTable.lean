import QuotAlloc
import ProbeCycle
namespace RustIdTable
open Lean4Lean RustMemo
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

/-- Actual IdTable storage: [id+1,hash], unlike MemoMap hash zero is
permitted and only id1=0 denotes empty. UInt32 preserves exact words. -/
abbrev Slot := UInt32 × UInt32
abbrev Slots := Nat → Slot
inductive Found where
  | hit (id : UInt32)
  | vacant (slot : Nat)
deriving DecidableEq, Repr

def findLoop (bits : Nat) (slots : Slots) (hash : UInt32) (eq : UInt32→Bool) :
    Nat → Nat → Option Found
  | 0,_=>none
  | fuel+1,i=>
    let (id1,h) := slots i
    if id1=0 then some (.vacant i)
    else if h=hash && eq (id1-1) then some (.hit (id1-1))
    else findLoop bits slots hash eq fuel (nextSlot bits i)

def sourceFind (bits : Nat) (slots : Slots) (hash : UInt32) (eq : UInt32→Bool) : Option Found :=
  findLoop bits slots hash eq (cap bits) (home bits hash)

def OutcomeValid (bits : Nat) (slots : Slots) (hash : UInt32) (eq : UInt32→Bool) : Found→Prop
  | .vacant j => j<cap bits ∧ (slots j).1=0
  | .hit id => ∃ j id1, j<cap bits ∧ slots j=(id1,hash) ∧ id1≠0 ∧ id=id1-1 ∧ eq id=true

/-- Actual loop may only return either a physical empty slot or an exact
predicate hit under the requested 32-bit hash. -/
theorem find_loop_sound (bits : Nat) (slots : Slots) (hash : UInt32) (eq : UInt32→Bool)
    (fuel i : Nat) (out : Found) (hi : i<cap bits)
    (h : findLoop bits slots hash eq fuel i=some out) :
    OutcomeValid bits slots hash eq out := by
  induction fuel generalizing i with
  | zero => cases h
  | succ fuel ih =>
    unfold findLoop at h
    cases hs : slots i with
    | mk id1 stored =>
      rw [hs] at h
      by_cases hz : id1=0
      · simp [hz] at h
        subst out
        exact ⟨hi,by simp [hs,hz]⟩
      · simp only [hz,↓reduceIte] at h
        by_cases he : (stored=hash && eq (id1-1))=true
        · simp [he] at h
          subst out
          have hh : stored=hash ∧ eq (id1-1)=true := by simpa using he
          exact ⟨i,id1,hi,hh.1 ▸ hs,hz,rfl,hh.2⟩
        · simp only [he] at h
          exact ih _ (next_bound _ _) h

theorem source_find_sound (bits : Nat) (slots : Slots) (hash : UInt32) (eq : UInt32→Bool)
    (out : Found) (h : sourceFind bits slots hash eq=some out) :
    OutcomeValid bits slots hash eq out :=
  find_loop_sound _ _ _ _ _ _ _ (home_bound _ _) h

theorem find_before_empty (bits : Nat) (slots : Slots) (hash : UInt32) (eq : UInt32→Bool)
    (fuel i n : Nat) (hn : n<fuel) (he : (slots (advance bits i n)).1=0) :
    ∃ out, findLoop bits slots hash eq fuel i=some out := by
  induction n generalizing fuel i with
  | zero =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases hs : slots i with
      | mk id1 stored =>
        simp [advance,hs] at he
        exact ⟨.vacant i,by simp [findLoop,hs,he]⟩
  | succ n ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases hs : slots i with
      | mk id1 stored =>
        by_cases hz : id1=0
        · exact ⟨.vacant i,by simp [findLoop,hs,hz]⟩
        · by_cases hh : (stored=hash && eq (id1-1))=true
          · exact ⟨.hit (id1-1),by simp [findLoop,hs,hz,hh]⟩
          · obtain ⟨out,hr⟩:=ih fuel (nextSlot bits i) (by omega) he
            exact ⟨out,by simp [findLoop,hs,hz,hh,hr]⟩

theorem source_find_terminates (bits : Nat) (slots : Slots) (hash : UInt32) (eq : UInt32→Bool)
    (empty : ∃ j,j<cap bits ∧ (slots j).1=0) : ∃ out,sourceFind bits slots hash eq=some out := by
  obtain ⟨j,hj,he⟩:=empty
  obtain ⟨n,hn,hreach⟩:=cycle_reaches bits (home bits hash) j (home_bound _ _) hj
  exact find_before_empty _ _ _ _ _ _ _ hn (by simpa [hreach] using he)

/-- Every earlier slot along the actual masked linear probe is occupied. -/
def PrefixOccupied (bits : Nat) (slots : Slots) (i n : Nat) : Prop :=
  ∀ k,k<n → (slots (advance bits i k)).1≠0

def Reachable (bits : Nat) (slots : Slots) (hash : UInt32) (j : Nat) : Prop :=
  ∃ n,n<cap bits ∧ advance bits (home bits hash) n=j ∧ PrefixOccupied bits slots (home bits hash) n

theorem vacant_trace (bits : Nat) (slots : Slots) (hash : UInt32) (eq : UInt32→Bool)
    (fuel i j : Nat) (h : findLoop bits slots hash eq fuel i=some (.vacant j)) :
    ∃ n,n<fuel ∧ advance bits i n=j ∧ PrefixOccupied bits slots i n := by
  induction fuel generalizing i with
  | zero => cases h
  | succ fuel ih =>
    unfold findLoop at h
    cases hs : slots i with
    | mk id1 stored =>
      rw [hs] at h
      by_cases hz : id1=0
      · simp [hz] at h
        exact ⟨0,by omega,h,by intro k hk; omega⟩
      · simp only [hz,↓reduceIte] at h
        by_cases he : (stored=hash && eq (id1-1))=true
        · simp [he] at h
        · simp only [he] at h
          obtain ⟨n,hn,ha,hp⟩:=ih _ h
          refine ⟨n+1,by omega,ha,?_⟩
          intro k hk
          cases k with
          | zero => simpa [advance,hs] using hz
          | succ k => exact hp k (by omega)

theorem hit_before_reachable (bits : Nat) (slots : Slots) (hash : UInt32) (eq : UInt32→Bool)
    (fuel i n : Nat) (target : UInt32) (hn : n<fuel)
    (hp : PrefixOccupied bits slots i n)
    (ht : slots (advance bits i n)=(target+1,hash))
    (henc : target+1≠0) (heq : eq target=true) :
    ∃ found,findLoop bits slots hash eq fuel i=some (.hit found) := by
  induction n generalizing fuel i with
  | zero =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hslot : slots i=(target+1,hash) := ht
      exact ⟨target,by simp [findLoop,hslot,henc,UInt32.add_sub_cancel,heq]⟩
  | succ n ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases hs : slots i with
      | mk id1 stored =>
        have hz : id1≠0 := by simpa [advance,hs] using hp 0 (by omega)
        by_cases he : (stored=hash && eq (id1-1))=true
        · exact ⟨id1-1,by simp [findLoop,hs,hz,he]⟩
        · have hp' : PrefixOccupied bits slots (nextSlot bits i) n := by
            intro k hk
            exact hp (k+1) (by omega)
          obtain ⟨found,hf⟩:=ih fuel (nextSlot bits i) (by omega) hp' ht
          exact ⟨found,by simp [findLoop,hs,hz,he,hf]⟩

theorem lookup_reachable (bits : Nat) (slots : Slots) (hash : UInt32) (eq : UInt32→Bool)
    (j : Nat) (target : UInt32) (reach : Reachable bits slots hash j)
    (ht : slots j=(target+1,hash)) (henc : target+1≠0) (heq : eq target=true) :
    ∃ found,sourceFind bits slots hash eq=some (.hit found) := by
  obtain ⟨n,hn,hj,hp⟩:=reach
  exact hit_before_reachable _ _ _ _ _ _ _ _ hn hp (by rw [hj,ht]) henc heq

theorem encode_id_nonzero (id : UInt32) (h : id.toNat<2^32-1) : id+1≠0 := by
  intro he
  have hh := congrArg UInt32.toNat he
  rw [UInt32.toNat_add,UInt32.toNat_one,UInt32.toNat_zero,Nat.mod_eq_of_lt (by omega)] at hh
  omega

def writeSlot (slots : Slots) (j : Nat) (value : Slot) : Slots :=
  fun i=>if i=j then value else slots i

/-- The no-growth insert_at branch writes precisely id+1 and hash at
the authentic previously empty probe slot, changing no former live entry. -/
theorem insert_at_nogrow (bits : Nat) (slots : Slots) (hash : UInt32) (eq : UInt32→Bool)
    (j : Nat) (id : UInt32) (henc : id.toNat<2^32-1)
    (found : sourceFind bits slots hash eq=some (.vacant j)) :
    let next := writeSlot slots j (id+1,hash)
    next j=(id+1,hash) ∧ (next j).1≠0 ∧ Reachable bits next hash j ∧
    (∀ i,(slots i).1≠0 → next i=slots i) ∧
    (∀ h k,Reachable bits slots h k → Reachable bits next h k) := by
  have hv := source_find_sound _ _ _ _ _ found
  have hb : (slots j).1=0 := hv.2
  obtain ⟨n,hn,ha,hp⟩:=vacant_trace bits slots hash eq _ _ _ found
  let next := writeSlot slots j (id+1,hash)
  have unchanged : ∀ i,(slots i).1≠0 → next i=slots i := by
    intro i hi
    have hne : i≠j := by intro h; subst i; exact hi hb
    simp [next,writeSlot,hne]
  have preserved : ∀ h k, Reachable bits slots h k → Reachable bits next h k := by
    intro h k hr
    obtain ⟨d,hd,he,hp⟩:=hr
    refine ⟨d,hd,he,?_⟩
    intro t ht
    rw [unchanged _ (hp t ht)]
    exact hp t ht
  have newReach : Reachable bits next hash j := preserved _ _ ⟨n,hn,ha,hp⟩
  exact ⟨by simp [writeSlot],by simp [writeSlot,encode_id_nonzero _ henc],newReach,unchanged,preserved⟩

open RustQuotArena

/-- Concrete candidate predicate of mk_short_spine (also mk_spine with
empty old). The per-row hash is separate from the IdTable stored hash.
Bounds are checked in this model; actual source indexing requires them. -/
def shortPredicate (ar : Arena) (rowHash : VID→UInt32) (hash : UInt32)
    (hd : VID) (old more : List VID) (id : UInt32) : Bool :=
  match ar.vals[id.toNat]? with
  | some (.app head start n) =>
    decide (rowHash id.toNat=hash ∧ head=hd ∧ n=old.length+more.length ∧
      start+n≤ar.spine.length ∧ (slice ar start n).take old.length=old ∧
      (slice ar start n).drop old.length=more)
  | _=>false

theorem short_predicate_rep (ar : Arena) (rowHash : VID→UInt32) (hash : UInt32)
    (hd : VID) (old more : List VID) (id : UInt32)
    (hpos : 0<old.length+more.length) (hmax : old.length+more.length≤32)
    (h : shortPredicate ar rowHash hash hd old more id=true) :
    Rep ar id.toNat hd (old++more) := by
  unfold shortPredicate at h
  cases hr : ar.vals[id.toNat]? with
  | none => simp [hr] at h
  | some row =>
    cases row <;> simp [hr] at h
    case app head start n =>
      obtain ⟨_,hh,hn,hb,hl,ht⟩:=h
      subst head
      subst n
      exact short_hit_rep _ _ _ _ _ _ hr hpos hmax (by simpa only [Nat.add_assoc] using hb) hl ht

/-- Concrete candidate predicate of mk_part; checks actual prior-part ID,
cumulative count, and split-slice equality. The native predicate has a
hash comparison independent from table lookup's hash comparison. -/
def partPredicate (ar : Arena) (rowHash : VID→UInt32) (hash : UInt32)
    (hd before : VID) (count : Nat) (old more : List VID) (id : UInt32) : Bool :=
  match ar.vals[id.toNat]? with
  | some (.app head start n) =>
    decide (rowHash id.toNat=hash ∧ head=hd ∧ n=count ∧ 0<start ∧
      start+ownArgs n≤ar.spine.length ∧ ar.spine[start-1]?=some before ∧
      (slice ar start (ownArgs n)).take old.length=old ∧
      (slice ar start (ownArgs n)).drop old.length=more)
  | _=>false

theorem part_predicate_rep (ar : Arena) (rowHash : VID→UInt32) (hash : UInt32)
    (hd before : VID) (pre old more : List VID) (id : UInt32)
    (hprev : Rep ar before hd pre) (hgt : 32<pre.length+old.length+more.length)
    (hown : old.length+more.length=ownArgs (pre.length+old.length+more.length))
    (h : partPredicate ar rowHash hash hd before (pre.length+old.length+more.length) old more id=true) :
    Rep ar id.toNat hd (pre++(old++more)) := by
  unfold partPredicate at h
  cases hr : ar.vals[id.toNat]? with
  | none => simp [hr] at h
  | some row =>
    cases row <;> simp [hr] at h
    case app head start n =>
      obtain ⟨_,hh,hn,hs,hb,hp,hl,ht⟩:=h
      subst head
      subst n
      exact part_hit_rep _ _ _ _ _ _ _ _ hr hgt hs hown hb hp hprev hl ht

theorem short_table_hit_rep (bits : Nat) (slots : Slots) (ar : Arena)
    (rowHash : VID→UInt32) (hash : UInt32) (hd : VID) (old more : List VID) (id : UInt32)
    (hpos : 0<old.length+more.length) (hmax : old.length+more.length≤32)
    (h : sourceFind bits slots hash (shortPredicate ar rowHash hash hd old more)=some (.hit id)) :
    Rep ar id.toNat hd (old++more) := by
  obtain ⟨_,_,_,_,_,_,he⟩:=source_find_sound _ _ _ _ _ h
  exact short_predicate_rep _ _ _ _ _ _ _ hpos hmax he

theorem part_table_hit_rep (bits : Nat) (slots : Slots) (ar : Arena)
    (rowHash : VID→UInt32) (hash : UInt32) (hd before : VID) (pre old more : List VID) (id : UInt32)
    (hprev : Rep ar before hd pre) (hgt : 32<pre.length+old.length+more.length)
    (hown : old.length+more.length=ownArgs (pre.length+old.length+more.length))
    (h : sourceFind bits slots hash (partPredicate ar rowHash hash hd before (pre.length+old.length+more.length) old more)=some (.hit id)) :
    Rep ar id.toNat hd (pre++(old++more)) := by
  obtain ⟨_,_,_,_,_,_,he⟩:=source_find_sound _ _ _ _ _ h
  exact part_predicate_rep _ _ _ _ _ _ _ _ _ hprev hgt hown he

/-- During native grow the old pair is copied unchanged and occupied slots
are reinserted by linear probing without attempting any equality match. -/
def rehashOne (bits : Nat) (slots : Slots) (entry : Slot) : Option Slots :=
  if entry.1=0 then some slots else do
    let .vacant j ← sourceFind bits slots entry.2 (fun _=>false) | none
    some (writeSlot slots j entry)

def Present (bits : Nat) (slots : Slots) (entry : Slot) : Prop :=
  ∃ j,j<cap bits ∧ slots j=entry ∧ Reachable bits slots entry.2 j

theorem rehash_one_sound (bits : Nat) (slots next : Slots) (entry : Slot)
    (h : rehashOne bits slots entry=some next) :
    (∀ e,e.1≠0 → Present bits slots e → Present bits next e) ∧
    (entry.1≠0 → Present bits next entry) ∧
    (∀ j,j<cap bits → (next j).1≠0 → (next j)=entry ∨ ∃ i,i<cap bits ∧ slots i=next j) := by
  unfold rehashOne at h
  by_cases hz : entry.1=0
  · simp [hz] at h
    subst next
    exact ⟨fun _ _ he=>he,fun hn=>(hn hz).elim,fun j hj _=>.inr ⟨j,hj,rfl⟩⟩
  · simp [hz,Option.bind_eq_some_iff] at h
    obtain ⟨found,hf,hr⟩:=h
    cases found with
    | hit id => simp at hr
    | vacant j =>
      simp at hr
      subst next
      have hv := source_find_sound _ _ _ _ _ hf
      have hj : j<cap bits := hv.1
      have hvac : (slots j).1=0 := hv.2
      obtain ⟨n,hn,ha,hp⟩:=vacant_trace bits slots entry.2 _ _ _ _ hf
      have unchanged : ∀ i,(slots i).1≠0 → writeSlot slots j entry i=slots i := by
        intro i hi
        have hne : i≠j := by intro he; subst i; exact hi hvac
        simp [writeSlot,hne]
      have preserved : ∀ h k, Reachable bits slots h k → Reachable bits (writeSlot slots j entry) h k := by
        intro h k hr
        obtain ⟨d,hd,he,hp⟩:=hr
        refine ⟨d,hd,he,?_⟩
        intro t ht
        rw [unchanged _ (hp t ht)]
        exact hp t ht
      refine ⟨?_,?_,?_⟩
      · intro e hne hpre
        obtain ⟨i,hi,he,hr⟩:=hpre
        exact ⟨i,hi,(unchanged _ (he ▸ hne)).trans he,preserved _ _ hr⟩
      · intro _
        exact ⟨j,hj,by simp [writeSlot],preserved _ _ ⟨n,hn,ha,hp⟩⟩
      · intro i hi _
        by_cases he : i=j
        · subst i
          exact .inl (by simp [writeSlot])
        · exact .inr ⟨i,hi,by simp [writeSlot,he]⟩

def rehash (bits : Nat) : Slots → List Slot → Option Slots
  | slots,[]=>some slots
  | slots,e::es=>do
    let next ← rehashOne bits slots e
    rehash bits next es

theorem rehash_sound (bits : Nat) (slots next : Slots) (entries : List Slot)
    (h : rehash bits slots entries=some next) :
    (∀ e,e.1≠0 → Present bits slots e → Present bits next e) ∧
    (∀ e,e∈entries → e.1≠0 → Present bits next e) ∧
    (∀ j,j<cap bits → (next j).1≠0 →
      next j∈entries ∨ ∃ i,i<cap bits ∧ slots i=next j) := by
  induction entries generalizing slots with
  | nil =>
    simp [rehash] at h
    subst next
    exact ⟨fun _ _ he=>he,by simp,fun j hj _=>.inr ⟨j,hj,rfl⟩⟩
  | cons e es ih =>
    simp [rehash,Option.bind_eq_some_iff] at h
    obtain ⟨mid,hmid,ht⟩:=h
    obtain ⟨hp,hn,ha⟩:=rehash_one_sound _ _ _ _ hmid
    obtain ⟨hpres,hnew,hall⟩:=ih _ ht
    refine ⟨fun x hx hpre=>hpres _ hx (hp _ hx hpre),?_,?_⟩
    · intro x hx hne
      simp at hx
      rcases hx with hx|hx
      · subst x
        exact hpres _ hne (hn hne)
      · exact hnew _ hx hne
    · intro j hj hne
      rcases hall _ hj hne with hmem|⟨i,hi,he⟩
      · exact .inl (by simp [hmem])
      · have hi' : (mid i).1≠0 := he.symm ▸ hne
        rcases ha i hi hi' with he'|⟨k,hk,hk'⟩
        · exact .inl (by simp [←he,he'])
        · exact .inr ⟨k,hk,hk'.trans he⟩

/-- Exact growth visits every old physical slot in order, ignores empties,
and uses doubled capacity. This theorem concerns a successful bounded run,
not yet the half-load cardinality proof that it cannot fail. -/
def grow (bits : Nat) (old : Slots) : Option Slots :=
  rehash (bits+1) (fun _=>(0,0)) ((List.range (cap bits)).map old)

theorem grow_sound (bits : Nat) (old next : Slots) (h : grow bits old=some next) :
    (∀ i,i<cap bits → (old i).1≠0 → Present (bits+1) next (old i)) ∧
    (∀ j,j<cap (bits+1) → (next j).1≠0 → ∃ i,i<cap bits ∧ old i=next j) := by
  obtain ⟨_,hn,ha⟩:=rehash_sound _ _ _ _ h
  refine ⟨?_,?_⟩
  · intro i hi he
    exact hn _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩) he
  · intro j hj he
    rcases ha j hj he with hm|⟨i,hi,hzero⟩
    · obtain ⟨i,hi,he'⟩:=List.mem_map.mp hm
      exact ⟨i,List.mem_range.mp hi,he'⟩
    · exfalso
      have hz : (next j).1=0 := by rw [←hzero]
      exact he hz

def live (slots : Slots) (i : Nat) : Bool := decide ((slots i).1≠0)
def occupancy (bits : Nat) (slots : Slots) : Nat := (List.range (cap bits)).countP (live slots)

theorem occupancy_has_empty (bits : Nat) (slots : Slots) (h : occupancy bits slots<cap bits) :
    ∃ j,j<cap bits ∧ (slots j).1=0 := by
  apply Classical.byContradiction
  intro hn
  have hh : ∀ j,j∈List.range (cap bits) → live slots j=true := by
    intro j hj
    have hne : (slots j).1≠0 := by
      intro he
      exact hn ⟨j,List.mem_range.mp hj,he⟩
    simp [live,hne]
  have he := List.countP_eq_length.mpr hh
  simp [occupancy] at h
  rw [he,List.length_range] at h
  omega

theorem count_write_absent (slots : Slots) (j : Nat) (entry : Slot) (is : List Nat)
    (h : j∉is) :
    is.countP (live (writeSlot slots j entry))=is.countP (live slots) := by
  apply List.countP_congr
  intro i hi
  have hne : i≠j := by intro e; subst i; contradiction
  simp [live,writeSlot,hne]

theorem count_write_present (slots : Slots) (j : Nat) (entry : Slot) (is : List Nat)
    (nd : is.Nodup) (hj : j∈is) (hz : (slots j).1=0) (hl : entry.1≠0) :
    is.countP (live (writeSlot slots j entry))=is.countP (live slots)+1 := by
  induction is with
  | nil => simp at hj
  | cons i is ih =>
    obtain ⟨hin,hnd⟩:=List.nodup_cons.mp nd
    by_cases he : i=j
    · subst i
      rw [List.countP_cons,List.countP_cons,count_write_absent _ _ _ _ hin]
      simp [live,writeSlot,hz,hl]
    · have hmem : j∈is := (List.mem_cons.mp hj).resolve_left (Ne.symm he)
      rw [List.countP_cons,List.countP_cons,ih hnd hmem]
      simp [live,writeSlot,he]
      omega

theorem occupancy_write (bits : Nat) (slots : Slots) (j : Nat) (entry : Slot)
    (hj : j<cap bits) (hz : (slots j).1=0) (hl : entry.1≠0) :
    occupancy bits (writeSlot slots j entry)=occupancy bits slots+1 :=
  count_write_present _ _ _ _ List.nodup_range (List.mem_range.mpr hj) hz hl

theorem rehash_one_total (bits : Nat) (slots : Slots) (entry : Slot)
    (h : occupancy bits slots<cap bits) :
    ∃ next,rehashOne bits slots entry=some next ∧ occupancy bits next≤occupancy bits slots+1 := by
  by_cases hz : entry.1=0
  · exact ⟨slots,by simp [rehashOne,hz],by omega⟩
  · obtain ⟨found,hf⟩:=source_find_terminates bits slots entry.2 (fun _=>false) (occupancy_has_empty _ _ h)
    cases found with
    | hit id =>
      have hv := source_find_sound _ _ _ _ _ hf
      obtain ⟨_,_,_,_,_,_,he⟩:=hv
      cases he
    | vacant j =>
      have hv := source_find_sound _ _ _ _ _ hf
      exact ⟨writeSlot slots j entry,by simp [rehashOne,hz,hf],by rw [occupancy_write _ _ _ _ hv.1 hv.2 hz]; exact Nat.le_refl _⟩

theorem rehash_total (bits : Nat) (slots : Slots) (entries : List Slot)
    (h : occupancy bits slots+entries.length≤cap bits) :
    ∃ next,rehash bits slots entries=some next ∧
      occupancy bits next≤occupancy bits slots+entries.length := by
  induction entries generalizing slots with
  | nil => exact ⟨slots,rfl,by simp⟩
  | cons e es ih =>
    have hroom : occupancy bits slots<cap bits := by simp at h; omega
    obtain ⟨mid,hm,hocc⟩:=rehash_one_total _ _ e hroom
    obtain ⟨next,hn,hocc'⟩:=ih mid (by simp at h; omega)
    exact ⟨next,by simp [rehash,hm,hn],by simp; omega⟩

theorem grow_total (bits : Nat) (old : Slots) : ∃ next,grow bits old=some next := by
  have hzero : occupancy (bits+1) (fun _=>(0,0))=0 := by simp [occupancy,live]
  have hcap : cap bits≤cap (bits+1) := by unfold cap; rw [Nat.pow_succ]; omega
  obtain ⟨next,hn,_⟩:=rehash_total (bits+1) (fun _=>(0,0)) ((List.range (cap bits)).map old)
    (by simp [hzero,hcap])
  exact ⟨next,hn⟩

theorem rehash_one_count (bits : Nat) (slots next : Slots) (entry : Slot)
    (h : rehashOne bits slots entry=some next) :
    occupancy bits next=occupancy bits slots+(if entry.1=0 then 0 else 1) := by
  unfold rehashOne at h
  by_cases hz : entry.1=0
  · simp [hz] at h
    subst next
    simp [hz]
  · simp [hz,Option.bind_eq_some_iff] at h
    obtain ⟨found,hf,hr⟩:=h
    cases found with
    | hit id => simp at hr
    | vacant j =>
      simp at hr
      subst next
      have hv := source_find_sound _ _ _ _ _ hf
      simpa [hz] using occupancy_write _ _ _ _ hv.1 hv.2 hz

theorem rehash_count (bits : Nat) (slots next : Slots) (entries : List Slot)
    (h : rehash bits slots entries=some next) :
    occupancy bits next=occupancy bits slots+entries.countP (fun e=>decide (e.1≠0)) := by
  induction entries generalizing slots with
  | nil => simp [rehash] at h; subst next; simp
  | cons e es ih =>
    simp [rehash,Option.bind_eq_some_iff] at h
    obtain ⟨mid,hm,hr⟩:=h
    rw [ih _ hr,rehash_one_count _ _ _ _ hm,List.countP_cons]
    by_cases hz : e.1=0 <;> simp [hz] <;> omega

theorem grow_count (bits : Nat) (old next : Slots) (h : grow bits old=some next) :
    occupancy (bits+1) next=occupancy bits old := by
  rw [rehash_count _ _ _ _ h,List.countP_map]
  have hz : occupancy (bits+1) (fun _=>(0,0))=0 := by simp [occupancy,live]
  rw [hz,Nat.zero_add]
  rfl

structure TableState where
  bits : Nat
  slots : Slots
  len : Nat

/-- Source insert_at's exact 3/4 threshold. On growth the old vacant
slot is discarded and reinsertion probes again without equality matching. -/
def sourceInsertAt (s : TableState) (slot : Nat) (hash id : UInt32) : Option TableState :=
  if (s.len+1)*4>cap s.bits*3 then do
    let grown ← grow s.bits s.slots
    let next ← rehashOne (s.bits+1) grown (id+1,hash)
    some ⟨s.bits+1,next,s.len+1⟩
  else some ⟨s.bits,writeSlot s.slots slot (id+1,hash),s.len+1⟩

theorem insert_at_total (s : TableState) (slot : Nat) (hash id : UInt32)
    (hlen : s.len=occupancy s.bits s.slots) (hslot : slot<cap s.bits)
    (hzero : (s.slots slot).1=0)
    (henc : id.toNat<2^32-1) :
    ∃ next,sourceInsertAt s slot hash id=some next ∧ next.len=occupancy next.bits next.slots ∧ next.len=s.len+1 := by
  have hpos := encode_id_nonzero id henc
  by_cases hg : (s.len+1)*4>cap s.bits*3
  · obtain ⟨grown,hg'⟩:=grow_total s.bits s.slots
    have hc := grow_count _ _ _ hg'
    have hbound : occupancy s.bits s.slots≤cap s.bits := by unfold occupancy; simpa using (List.countP_le_length (p:=live s.slots) (l:=List.range (cap s.bits)))
    have hcap : cap (s.bits+1)=2*cap s.bits := by unfold cap; rw [Nat.pow_succ]; omega
    have hroom : occupancy (s.bits+1) grown<cap (s.bits+1) := by rw [hc,hcap]; have := cap_pos s.bits; omega
    obtain ⟨new,hn,_⟩:=rehash_one_total _ _ (id+1,hash) hroom
    have he := rehash_one_count _ _ _ _ hn
    refine ⟨⟨s.bits+1,new,s.len+1⟩,by simp [sourceInsertAt,hg,hg',hn],?_,rfl⟩
    simp [he,hc,hlen,hpos]
  · refine ⟨⟨s.bits,writeSlot s.slots slot (id+1,hash),s.len+1⟩,by simp [sourceInsertAt,hg],?_,rfl⟩
    simp [hlen,occupancy_write _ _ _ (id+1,hash) hslot hzero hpos]

theorem insert_at_preserves (s next : TableState) (slot : Nat) (hash id : UInt32)
    (eq : UInt32→Bool) (henc : id.toNat<2^32-1)
    (hf : sourceFind s.bits s.slots hash eq=some (.vacant slot))
    (h : sourceInsertAt s slot hash id=some next) :
    Present next.bits next.slots (id+1,hash) ∧
      (∀ e,e.1≠0 → Present s.bits s.slots e → Present next.bits next.slots e) := by
  have hz := encode_id_nonzero id henc
  unfold sourceInsertAt at h
  by_cases hg : (s.len+1)*4>cap s.bits*3
  · simp [hg,Option.bind_eq_some_iff] at h
    obtain ⟨grown,hg',new,hn,he⟩:=h
    subst next
    obtain ⟨hpres,hnew,_⟩:=rehash_one_sound _ _ _ _ hn
    obtain ⟨hgr,_⟩:=grow_sound _ _ _ hg'
    refine ⟨hnew hz,?_⟩
    intro e hne hp
    obtain ⟨j,hj,hval,_⟩:=hp
    exact hpres _ hne (hval ▸ hgr j hj (hval ▸ hne))
  · simp [hg] at h
    subst next
    obtain ⟨hval,hne,hreach,hold,hreachOld⟩:=insert_at_nogrow _ _ _ _ _ _ henc hf
    have hv := source_find_sound _ _ _ _ _ hf
    refine ⟨⟨slot,hv.1,hval,hreach⟩,?_⟩
    intro e he hp
    obtain ⟨j,hj,hv,hr⟩:=hp
    exact ⟨j,hj,(hold j (hv ▸ he)).trans hv,hreachOld _ _ hr⟩

def collisionFixture : Slots :=
  fun i=>if i<12 then (UInt32.ofNat (i+1),0) else (0,0)

theorem zero_hash_found : sourceFind 4 collisionFixture 0 (fun id=>id==11)=some (.hit 11) := by decide
theorem reject_colliding_id : sourceFind 4 collisionFixture 0 (fun id=>id==12)=some (.vacant 12) := by decide

def growthFixture : Option (Nat × Nat × Option Found × Option Found) := do
  let next ← sourceInsertAt ⟨4,collisionFixture,12⟩ 12 0 12
  some (next.bits,next.len,sourceFind next.bits next.slots 0 (fun id=>id==11),
    sourceFind next.bits next.slots 0 (fun id=>id==12))

theorem growth_collision_fixture : growthFixture=some (5,13,some (.hit 11),some (.hit 12)) := by decide
theorem impossible_wrapped_id : (4294967295:UInt32)+1=0 := by decide

#print axioms zero_hash_found
#print axioms reject_colliding_id
#print axioms growth_collision_fixture
#print axioms impossible_wrapped_id

#print axioms insert_at_preserves

#print axioms rehash_one_count
#print axioms rehash_count
#print axioms grow_count
#print axioms insert_at_total

#print axioms occupancy_has_empty
#print axioms occupancy_write
#print axioms rehash_one_total
#print axioms rehash_total
#print axioms grow_total

#print axioms rehash_one_sound
#print axioms rehash_sound
#print axioms grow_sound

#print axioms short_predicate_rep
#print axioms part_predicate_rep
#print axioms short_table_hit_rep
#print axioms part_table_hit_rep

#print axioms vacant_trace
#print axioms hit_before_reachable
#print axioms lookup_reachable
#print axioms encode_id_nonzero
#print axioms insert_at_nogrow
#print axioms find_loop_sound
#print axioms source_find_sound
#print axioms find_before_empty
#print axioms source_find_terminates
end RustIdTable
