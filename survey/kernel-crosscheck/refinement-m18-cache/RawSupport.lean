import Lean
namespace RawSupport
inductive Raw where
 | bvar (i : Nat)
 | atom -- Sort, Const, Nat, Str (no loose term variable)
 | app (f a : Raw)
 | lam (t b : Raw)
 | pi (t b : Raw)
 | letE (t v b : Raw)
 | proj (x : Raw)
 | mdata (x : Raw)
deriving DecidableEq
/-- Source structural loose-bvar range, abstracting raw node flags. -/
def range : Raw → Nat
 | .bvar i => i+1
 | .atom => 0
 | .app f a => max (range f) (range a)
 | .lam t b | .pi t b => max (range t) (range b - 1)
 | .letE t v b => max (max (range t) (range v)) (range b - 1)
 | .proj x | .mdata x => range x
/-- Exact raw free variable support independent of bitset optimization. -/
def reads : Raw → Nat → Bool
 | .bvar j, i => decide (j=i)
 | .atom,_ => false
 | .app f a,i => reads f i || reads a i
 | .lam t b,i | .pi t b,i => reads t i || reads b (i+1)
 | .letE t v b,i => reads t i || reads v i || reads b (i+1)
 | .proj x,i | .mdata x,i => reads x i
/-- Actual source support_by_parts formulas, with arbitrary precision masks. -/
def support : Raw → Nat
 | .bvar i => 1 <<< i
 | .atom => 0
 | .app f a => support f ||| support a
 | .lam t b | .pi t b => support t ||| (support b >>> 1)
 | .letE t v b => support t ||| support v ||| (support b >>> 1)
 | .proj x | .mdata x => support x
theorem support_exact (e : Raw) (i : Nat) :
    (support e).testBit i = reads e i := by
  induction e generalizing i <;> simp [support,reads,Nat.one_shiftLeft,Nat.testBit_two_pow,Nat.add_comm 1, *]
theorem reads_outside (e : Raw) (i : Nat) (h : range e ≤ i) :
    reads e i = false := by
  induction e generalizing i with
  | bvar j => simp [range] at h; simp [reads]; omega
  | atom => rfl
  | app f a hf ha =>
    simp [range] at h; simp [reads,hf i (by omega),ha i (by omega)]
  | lam t b ht hb | pi t b ht hb =>
    simp [range] at h; simp [reads,ht i (by omega),hb (i+1) (by omega)]
  | letE t v b ht hv hb =>
    simp [range] at h
    simp [reads,ht i (by omega),hv i (by omega),hb (i+1) (by omega)]
  | proj x ih | mdata x ih => exact ih i h
theorem support_bounded (e : Raw) : support e < 2 ^ (range e) :=
  Nat.lt_pow_two_of_testBit _ (fun i h => by rw [support_exact]; exact reads_outside e i h)
theorem support_fits_source_mask (e : Raw) (h : range e ≤ 63) :
    support e < 2 ^ 63 :=
  Nat.lt_of_lt_of_le (support_bounded e) (Nat.pow_le_pow_right (by decide) h)
theorem support_closed (e : Raw) (h : range e = 0) : support e = 0 := by
  have hb := support_bounded e
  simp [h] at hb
  omega
/-- Source trim loop's semantic slot value, parameterized by the exact
    source expression support; out-of-range slots can be discarded. -/
def trim {α : Type} (e : Raw) (env : Nat→Option α) (i : Nat) : Option α :=
  if i < range e ∧ (support e).testBit i then env i else none
theorem trim_reads {α : Type} (e : Raw) (env : Nat→Option α) (i : Nat)
    (h : reads e i = true) : trim e env i = env i := by
  have hi : i < range e := by
    by_cases h' : i < range e
    · exact h'
    · exfalso
      have hr := reads_outside e i (by omega)
      simp [h] at hr
  simp [trim,hi,support_exact,h]
end RawSupport
#print axioms RawSupport.support_exact
#print axioms RawSupport.reads_outside
#print axioms RawSupport.support_bounded
#print axioms RawSupport.support_fits_source_mask
#print axioms RawSupport.support_closed
#print axioms RawSupport.trim_reads


