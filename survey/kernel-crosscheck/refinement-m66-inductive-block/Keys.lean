import SameModel
namespace RustSame
open Lean4Lean RustApp
set_option maxHeartbeats 8000000

abbrev Readback := Nat→Option VExpr
structure KeyState where
  keys : Nat→Option Nat
  candidates : List (UInt64 × Nat)
def KeyState.empty : KeyState := ⟨fun _=>none,[]⟩
def KeyValid (db : Readback) (s : KeyState) : Prop :=
  ∀ v k,s.keys v=some k→∃ e,db v=some e ∧ db k=some e

theorem key_empty_valid (db : Readback) : KeyValid db KeyState.empty := by
  intro v k h;cases h

/-- Source closure hash is only a candidate enumeration. Full source-shaped
term comparison is required except for exact original ID equality. -/
def findCandidate (db : Readback) (v : Nat) (e : VExpr) (hash : UInt64) :
    List (UInt64 × Nat)→Option Nat
  | []=>none
  | (h,c)::rest=>
    if h=hash then
      if c=v then some c else
      match db c with
      | some f=>if readSame e f then some c else findCandidate db v e hash rest
      | none=>findCandidate db v e hash rest
    else findCandidate db v e hash rest

theorem candidate_sound (db : Readback) (v c : Nat) (e : VExpr) (hash : UInt64) (cs : List (UInt64 × Nat))
    (hv : db v=some e) (h : findCandidate db v e hash cs=some c) :
    db c=some e := by
  induction cs with
  | nil=>cases h
  | cons hd rest ih =>
    obtain ⟨g,k⟩ := hd
    simp only [findCandidate] at h
    by_cases hg : g=hash
    · simp only [hg,↓reduceIte] at h
      by_cases hk : k=v
      · simp [hk] at h
        subst c
        simpa [hk] using hv
      · simp only [hk,↓reduceIte] at h
        cases he : db k with
        | none => rw [he] at h;exact ih h
        | some f =>
          rw [he] at h
          by_cases hs : readSame e f=true
          · simp only [hs,↓reduceIte] at h
            cases h
            rw [←(read_same_exact _ _).mp hs] at he
            exact he
          · simp only [hs,↓reduceIte] at h
            exact ih h
    · simp only [hg,↓reduceIte] at h
      exact ih h

def keyWrite (s : KeyState) (v k : Nat) : KeyState :=
  {s with keys:=fun i=>if i=v || i=k then some k else s.keys i}

theorem key_write_valid (db : Readback) (s : KeyState) (v k : Nat) (e : VExpr)
    (valid : KeyValid db s) (hv : db v=some e) (hk : db k=some e) :
    KeyValid db (keyWrite s v k) := by
  intro i j h
  unfold keyWrite at h
  simp only at h
  split at h
  · rename_i he
    cases h
    have hi : i=v ∨ i=k := by simpa using he
    rcases hi with rfl|rfl
    · exact ⟨e,hv,hk⟩
    · exact ⟨e,hk,hk⟩
  · exact valid _ _ h

def closureMiss (db : Readback) (s : KeyState) (v : Nat) (e : VExpr) (hash : UInt64) :
    Nat × KeyState :=
  match findCandidate db v e hash s.candidates with
  | some c=>(c,keyWrite s v c)
  | none=>(v,keyWrite { s with candidates:=s.candidates++[(hash,v)] } v v)

theorem closure_miss_sound (db : Readback) (s : KeyState) (v k : Nat) (e : VExpr) (hash : UInt64)
    (next : KeyState) (valid : KeyValid db s) (hv : db v=some e)
    (h : closureMiss db s v e hash=(k,next)) :
    db k=some e ∧ KeyValid db next := by
  unfold closureMiss at h
  split at h
  · rename_i c hc
    cases h
    have hk := candidate_sound _ _ _ _ _ _ hv hc
    exact ⟨hk,key_write_valid _ _ _ _ _ valid hv hk⟩
  · cases h
    exact ⟨hv,key_write_valid _ _ _ _ _ valid hv hv⟩

/-- Native no-binders key is exact ID. Supported closure miss is Lam/Pi
only, using fully decoded semantic syntax. Unknown states reject; no claim
about native key_miss App/Proj/MData/Let or weak seen/place key shortcuts. -/
def isClosure : VExpr→Bool
  | .lam .. | .forallE ..=>true
  | _=>false

def keyStep (db : Readback) (s : KeyState) (v : Nat) (binds : Bool) (hash : UInt64) :
    Option (Nat × KeyState) := do
  if parseApp ExactSame.keyRust SameGrammar.keyRust && parseApp ExactSame.closureRust SameGrammar.closureRust then
    let e ← db v
    if !binds then some (v,s) else
    match s.keys v with
    | some k=>some (k,s)
    | none=>if isClosure e then some (closureMiss db s v e hash) else none
  else none

theorem key_step_sound (db : Readback) (s next : KeyState) (v k : Nat) (binds : Bool) (hash : UInt64)
    (valid : KeyValid db s) (h : keyStep db s v binds hash=some (k,next)) :
    (∃ e,db v=some e ∧ db k=some e) ∧ KeyValid db next := by
  unfold keyStep at h
  rw [source_key,source_closure_key] at h
  change ((db v).bind fun e=>
    if !binds then some (v,s) else
    match s.keys v with
    | some k=>some (k,s)
    | none=>if isClosure e then some (closureMiss db s v e hash) else none)=some (k,next) at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨e,he,hh⟩ := h
  cases binds with
  | false => cases hh;exact ⟨⟨e,he,he⟩,valid⟩
  | true =>
    change (match s.keys v with
      | some k=>some (k,s)
      | none=>if isClosure e then some (closureMiss db s v e hash) else none)=some (k,next) at hh
    cases hk : s.keys v with
    | some c =>
      rw [hk] at hh
      cases hh
      exact ⟨valid _ _ hk,valid⟩
    | none =>
      rw [hk] at hh
      by_cases hc : isClosure e=true
      · simp only [hc,↓reduceIte] at hh
        have hp := Option.some.inj hh
        obtain ⟨hr,hv⟩ := closure_miss_sound _ _ _ _ _ _ _ valid he hp
        exact ⟨⟨e,he,hr⟩,hv⟩
      · simp [hc] at hh

inductive KeyReach (db : Readback) : KeyState→Prop where
  | empty : KeyReach db KeyState.empty
  | next {s next v k binds h} : KeyReach db s→keyStep db s v binds h=some (k,next)→KeyReach db next

theorem key_reach_valid (db : Readback) (s : KeyState) (r : KeyReach db s) : KeyValid db s := by
  induction r with
  | empty=>exact key_empty_valid _
  | next _ h ih=>exact (key_step_sound _ _ _ _ _ _ _ ih h).2

theorem shared_key_same (db : Readback) (s s1 s2 : KeyState)
    (v w k : Nat) (bv bw : Bool) (hv hw : UInt64) (r : KeyReach db s)
    (a : keyStep db s v bv hv=some (k,s1))
    (b : keyStep db s1 w bw hw=some (k,s2)) :
    ∃ e,db v=some e ∧ db w=some e := by
  obtain ⟨⟨e,he,hk⟩,va⟩ := key_step_sound _ _ _ _ _ _ _ (key_reach_valid _ _ r) a
  obtain ⟨⟨f,hf,hk'⟩,_⟩ := key_step_sound _ _ _ _ _ _ _ va b
  rw [hk] at hk'
  cases hk'
  exact ⟨e,he,hf⟩

#print axioms key_empty_valid
#print axioms candidate_sound
#print axioms key_write_valid
#print axioms closure_miss_sound
#print axioms key_step_sound
#print axioms key_reach_valid
#print axioms shared_key_same
end RustSame
