import Lean
/-!
  Pure paired-word storage refinement. No native Rust execution or compiler
  correspondence is asserted. This module connects a bounded slot-function
  specification to a contiguous array of 32-bit words under exact size bounds.
-/
namespace PairedWordStorage
abbrev Word := UInt32
abbrev Slot := Word × Word
abbrev Slots := Nat → Slot

def readSlot (a : Array Word) (i : Nat) : Slot :=
  ((a[2*i]?).getD 0, (a[2*i+1]?).getD 0)

def encode (n : Nat) (f : Slots) : Array Word :=
  Array.ofFn fun j : Fin (2*n) => if j.val % 2 = 0 then (f (j.val / 2)).1 else (f (j.val / 2)).2

def writeSlot (a : Array Word) (i : Nat) (entry : Slot) : Array Word :=
  (a.setIfInBounds (2*i) entry.1).setIfInBounds (2*i+1) entry.2

def modelWrite (f : Slots) (i : Nat) (entry : Slot) : Slots :=
  fun j => if j=i then entry else f j

def Rep (n : Nat) (a : Array Word) (f : Slots) : Prop :=
  a.size=2*n ∧ ∀ i, i<n → readSlot a i=f i

theorem encode_size (n : Nat) (f : Slots) : (encode n f).size=2*n := by simp [encode]

theorem encode_slot (n : Nat) (f : Slots) (i : Nat) (hi : i<n) : readSlot (encode n f) i=f i := by
  have h0 : 2*i < 2*n := by omega
  have h1 : 2*i+1 < 2*n := by omega
  have d0 : (2*i)/2=i := by omega
  have d1 : (2*i+1)/2=i := by omega
  have m0 : (2*i)%2=0 := by omega
  have m1 : (2*i+1)%2=1 := by omega
  simp [readSlot, encode, h0,h1,d0,d1,m0,m1]

theorem encode_rep (n : Nat) (f : Slots) : Rep n (encode n f) f :=
  ⟨encode_size n f, encode_slot n f⟩

theorem write_size (a : Array Word) (i : Nat) (e : Slot) : (writeSlot a i e).size=a.size := by
  simp [writeSlot]

theorem write_read_same (a : Array Word) (i : Nat) (e : Slot) (h : 2*i+1<a.size) :
    readSlot (writeSlot a i e) i=e := by
  have h0 : 2*i<a.size := by omega
  have hne : 2*i ≠ 2*i+1 := by omega
  have hne' : 2*i+1 ≠ 2*i := by omega
  simp [readSlot,writeSlot,h0,h]

theorem write_read_other (a : Array Word) (i j : Nat) (e : Slot) (h : j≠i) :
    readSlot (writeSlot a i e) j=readSlot a j := by
  have e00 : 2*i ≠ 2*j := by omega
  have e01 : 2*i ≠ 2*j+1 := by omega
  have e10 : 2*i+1 ≠ 2*j := by omega
  have e11 : 2*i+1 ≠ 2*j+1 := by omega
  simp [readSlot,writeSlot,e00,e01,e10]

theorem write_rep (n : Nat) (a : Array Word) (f : Slots) (i : Nat) (e : Slot)
    (ha : Rep n a f) (hi : i<n) : Rep n (writeSlot a i e) (modelWrite f i e) := by
  refine ⟨(write_size a i e).trans ha.1, ?_⟩
  intro j hj
  by_cases he : j=i
  · subst j
    have h : 2*i+1<a.size := by rw [ha.1]; omega
    simpa [modelWrite] using write_read_same a i e h
  · rw [write_read_other a i j e he,ha.2 j hj]
    simp [modelWrite,he]

/-- Result of a bounded walk over abstract slots. -/
inductive Found where
  | hit (id : Word)
  | vacant (index : Nat)
  deriving DecidableEq

def probeSlots (f : Slots) (next : Nat → Nat) (hash : Word) (matchesId : Word → Bool) :
    Nat → Nat → Option Found
  | 0, _ => none
  | fuel+1, i =>
    let (id1,h) := f i
    if id1=0 then some (.vacant i)
    else if h=hash && matchesId (id1-1) then some (.hit (id1-1))
    else probeSlots f next hash matchesId fuel (next i)

/-- The independent contiguous-array version reads the two physical words. -/
def probeWords (a : Array Word) (next : Nat → Nat) (hash : Word) (matchesId : Word → Bool) :
    Nat → Nat → Option Found
  | 0, _ => none
  | fuel+1, i =>
    let id1 := (a[2*i]?).getD 0
    let h := (a[2*i+1]?).getD 0
    if id1=0 then some (.vacant i)
    else if h=hash && matchesId (id1-1) then some (.hit (id1-1))
    else probeWords a next hash matchesId fuel (next i)

/-- Every bounded, in-range walk has the exact same result in the word and
slot semantics. No property is assumed of the hash or the equality callback.
The caller supplies only closure of the index advance over the capacity. -/
theorem probe_rep (n : Nat) (a : Array Word) (f : Slots) (next : Nat → Nat)
    (hash : Word) (matchesId : Word → Bool) (ha : Rep n a f)
    (hn : ∀ j, j<n → next j<n) (fuel i : Nat) (hi : i<n) :
    probeWords a next hash matchesId fuel i=probeSlots f next hash matchesId fuel i := by
  induction fuel generalizing i with
  | zero => rfl
  | succ fuel ih =>
    have hrep := ha.2 i hi
    unfold readSlot at hrep
    unfold probeWords probeSlots
    rw [← hrep]
    rw [ih (next i) (hn i hi)]

theorem probe_encoded (n : Nat) (f : Slots) (next : Nat → Nat) (hash : Word)
    (matchesId : Word → Bool) (hn : ∀ j, j<n → next j<n) (fuel i : Nat) (hi : i<n) :
    probeWords (encode n f) next hash matchesId fuel i=probeSlots f next hash matchesId fuel i :=
  probe_rep n _ f next hash matchesId (encode_rep n f) hn fuel i hi

theorem probe_after_write (n : Nat) (a : Array Word) (f : Slots) (next : Nat → Nat)
    (hash : Word) (matchesId : Word → Bool) (ha : Rep n a f)
    (hn : ∀ j, j<n → next j<n) (j : Nat) (entry : Slot) (hj : j<n) (fuel i : Nat) (hi : i<n) :
    probeWords (writeSlot a j entry) next hash matchesId fuel i=
    probeSlots (modelWrite f j entry) next hash matchesId fuel i :=
  probe_rep n _ _ next hash matchesId (write_rep n a f j entry ha hj) hn fuel i hi

/-- No information is lost by the pair view of an even-sized word array. -/
theorem paired_words_ext (n : Nat) (a b : Array Word) (ha : a.size=2*n)
    (hb : b.size=2*n) (h : ∀ i, i<n → readSlot a i=readSlot b i) : a=b := by
  apply Array.ext (ha.trans hb.symm)
  intro j hja hjb
  let i := j/2
  have hi : i<n := by dsimp [i]; omega
  have h0a : 2*i<a.size := by omega
  have h0b : 2*i<b.size := by omega
  have h1a : 2*i+1<a.size := by omega
  have h1b : 2*i+1<b.size := by omega
  have hpair := h i hi
  have left := congrArg Prod.fst hpair
  have right := congrArg Prod.snd hpair
  simp only [readSlot,Array.getD_getElem?,h0a,h0b,h1a,h1b,dif_pos] at left right
  cases Nat.mod_two_eq_zero_or_one j with
  | inl he =>
    have hj : j=2*i := by dsimp [i]; omega
    simpa [hj] using left
  | inr ho =>
    have hj : j=2*i+1 := by dsimp [i]; omega
    simpa [hj] using right

theorem rep_unique (n : Nat) (a b : Array Word) (f : Slots)
    (ha : Rep n a f) (hb : Rep n b f) : a=b :=
  paired_words_ext n a b ha.1 hb.1 (fun i hi => (ha.2 i hi).trans (hb.2 i hi).symm)

theorem encode_roundtrip (n : Nat) (a : Array Word) (ha : a.size=2*n) :
    encode n (readSlot a)=a :=
  rep_unique n _ _ (readSlot a) (encode_rep n (readSlot a)) ⟨ha,fun _ _ => rfl⟩

theorem write_equals_encoded_model (n : Nat) (a : Array Word) (f : Slots)
    (i : Nat) (e : Slot) (ha : Rep n a f) (hi : i<n) :
    writeSlot a i e=encode n (modelWrite f i e) :=
  rep_unique n _ _ _ (write_rep n a f i e ha hi) (encode_rep n (modelWrite f i e))

end PairedWordStorage
#print axioms PairedWordStorage.encode_size
#print axioms PairedWordStorage.encode_slot
#print axioms PairedWordStorage.encode_rep
#print axioms PairedWordStorage.write_size
#print axioms PairedWordStorage.write_read_same
#print axioms PairedWordStorage.write_read_other
#print axioms PairedWordStorage.write_rep

#print axioms PairedWordStorage.probe_rep
#print axioms PairedWordStorage.probe_encoded
#print axioms PairedWordStorage.probe_after_write

#print axioms PairedWordStorage.paired_words_ext
#print axioms PairedWordStorage.rep_unique
#print axioms PairedWordStorage.encode_roundtrip
#print axioms PairedWordStorage.write_equals_encoded_model
