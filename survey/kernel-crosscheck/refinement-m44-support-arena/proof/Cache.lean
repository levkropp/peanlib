import Sparse
namespace SleanMetadata
set_option maxHeartbeats 8000000

/-- Direct support_node fast branches: exact node support or the full range
0/1 mask. Unknown cases are explicitly rejected from this fragment. -/
def fastSupport (e : E) : Option Nat :=
  match nativeSupportMask (build e) with
  | some s => some s
  | none =>
    if nativeRange (build e)=0 then some 0
    else if nativeRange (build e)=1 then some 1 else none

theorem fast_support_exact (e : E) (s : Nat) (h : fastSupport e=some s) : ExactMask e s := by
  unfold fastSupport at h
  split at h
  case h_1 t ht =>
    have hs := Option.some.inj h
    subst s
    exact support_mask_exact e t ht
  case h_2 =>
    by_cases h0 : nativeRange (build e)=0
    · simp [h0] at h; subst s
      have hc := build_range_covers e; rw [h0] at hc
      intro i
      simp [no_reads_when_zero e (covers_zero hc) i]
    · by_cases h1 : nativeRange (build e)=1
      · simp [h1] at h; subst s
        have hx := build_range_exact e
        rw [h1] at hx
        rcases hx with hx|hx
        · dsimp [wordMax] at hx; omega
        · intro i
          by_cases hi : i=0
          · subst i
            have hp := largest_read e (by omega)
            have hz : mathematicalRange e-1=0 := by omega
            rw [hz] at hp
            rw [hp]; decide
          · have hn : reads e i=false := by
              cases he : reads e i
              · rfl
              · have := reads_lt_range e i he; omega
            have hb : (1 : Nat).testBit i=false := by
              change (2^0).testBit i=false
              rw [Nat.testBit_two_pow]
              simp [Ne.symm hi]
            rw [hn,hb]
      · simp [h0,h1] at h

/-- A mathematical observation of a frame, with None representing an unread
or absent slot. This is not a verified pointer read from the native arena. -/
def ReadAgreement {α : Type} (e : E) (env env' : Nat→Option α) : Prop :=
  ∀ i, reads e i=true → env i=env' i

def trimMask {α : Type} (env : Nat→Option α) (k s : Nat) : Nat→Option α :=
  fun i => if i<k && s.testBit i then env i else none

theorem trim_mask_preserves_reads {α : Type} (e : E) (env : Nat→Option α) (s : Nat)
    (hs : ExactMask e s) (hk : ∀ i, reads e i=true → i<nativeRange (build e)) :
    ReadAgreement e env (trimMask env (nativeRange (build e)) s) := by
  intro i hi
  have hb := hk i hi
  have ht := (hs i).trans hi
  simp [trimMask,hb,ht]

theorem fast_trim_preserves_reads {α : Type} (e : E) (env : Nat→Option α) (s : Nat)
    (hs : fastSupport e=some s) :
    ReadAgreement e env (trimMask env (nativeRange (build e)) s) := by
  apply trim_mask_preserves_reads e env s (fast_support_exact _ _ hs)
  intro i hi
  have hn := reads_lt_range e i hi
  rcases build_range_exact e with h|h
  · rw [h]
    unfold fastSupport at hs
    split at hs
    · rename_i v hv
      have hp := low_of_mask_some e v hv
      have hg := support_mask_exact e v hv
      have ht : v.testBit i=true := (hg i).trans hi
      have hib : i<31 := by
        by_cases hz : i<31
        · exact hz
        · have hpow : 2^31≤2^i := Nat.pow_le_pow_right (by decide) (by omega)
          have hn : v<2^i := by dsimp [halfWord] at hp;omega
          have hf := Nat.testBit_lt_two_pow hn
          rw [hf] at ht;cases ht
      dsimp [wordMax];omega
    · simp [h,wordMax] at hs
  · rw [h]; exact hn
/-- Closed branch resets the environment, and no syntactic read can be lost. -/
theorem closed_reset_preserves_reads {α : Type} (e : E) (env : Nat→Option α)
    (h : nativeRange (build e)=0) : ReadAgreement e env (fun _ => none) := by
  have hc := build_range_covers e; rw [h] at hc
  intro i hi
  have hf := no_reads_when_zero e (covers_zero hc) i
  rw [hf] at hi; cases hi

/-- Exact cache key equality rules out collisions at the semantic key level;
the cached result must originate in a valid evaluation (not proved here). -/
theorem exact_key_cache_hit {K V : Type} (sem : K→V) (stored requested : K) (v : V)
    (valid : v=sem stored) (eqKey : stored=requested) : v=sem requested := by
  subst requested; exact valid

#print axioms fast_support_exact
#print axioms fast_trim_preserves_reads
#print axioms closed_reset_preserves_reads
#print axioms exact_key_cache_hit
end SleanMetadata
