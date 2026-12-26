import Lean
/-!
M43: all-source-shape expression metadata, at slean a4a914958b8daf0f66f02625f6a7455b61d6ac00.
The natural masks here are the mathematical values of native unsigned words; a
sentinel is an unbounded conservative range. No native proof oracle is used.
-/
namespace SleanMetadata
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def halfWord : Nat := 2147483648
def wordMax : Nat := 4294967295
def lbrLarge : Nat := 65535
def lowMask : Nat := 2147483647
def supportMax : Nat := 31
def supportNone : Nat := wordMax

structure Packed where
  bits : Nat
  lbr : Nat
  sup : Nat
deriving DecidableEq, Repr

/-- Exactly the unsigned range/metadata fields produced by ExprNode::make. -/
def nativeMake (isLet extra : Bool) (flags lbr sup : Nat) : Packed :=
  let s := if lbrLarge ≤ lbr then
      if lbr < halfWord then halfWord ||| lbr else supportNone
    else if isLet then supportNone
    else if lbr = 0 then 0
    else if lbr ≤ supportMax then sup
    else supportNone
  ⟨flags ||| (if extra then 16 else 0), min lbr lbrLarge, s⟩

def nativeRange (r : Packed) : Nat :=
  if r.lbr ≠ lbrLarge then r.lbr
  else if r.sup ≠ supportNone then r.sup &&& lowMask
  else wordMax

def nativeFlags (r : Packed) : Nat := r.bits &&& 47
def nativeClosed (r : Packed) : Bool := decide (r.lbr = 0)
def nativeHasFVar (r : Packed) : Bool := decide (nativeFlags r &&& 1 ≠ 0)
def nativeHasExprMVar (r : Packed) : Bool := decide (nativeFlags r &&& 2 ≠ 0)
def nativeHasLevelMVar (r : Packed) : Bool := decide (nativeFlags r &&& 4 ≠ 0)
def nativeHasMVar (r : Packed) : Bool := decide (nativeFlags r &&& 6 ≠ 0)
def nativeHasLevelParam (r : Packed) : Bool := decide (nativeFlags r &&& 8 ≠ 0)
def nativeHasOwnFVar (r : Packed) : Bool := decide (nativeFlags r &&& 32 ≠ 0)

def nativeUnder (r : Nat) : Nat := if r = wordMax then r else r-1
def nativeSupportUnder (r : Nat) : Nat := if r = supportNone then r else r >>> 1
def nativeSupportForParent (r : Packed) : Nat := if r.lbr=0 then 0 else r.sup
def nativeWider (a b : Packed) : Nat :=
  let k := max a.lbr b.lbr
  if k = lbrLarge then max (nativeRange a) (nativeRange b) else k
def nativeSupportMask (r : Packed) : Option Nat :=
  if r.sup &&& halfWord = 0 then some r.sup else none

/-- The single distinguished max word represents any range at or past the
first collided packed value; it must not be interpreted as a genuine exact
maximum. -/
def capRange (r : Nat) : Nat := if r < lowMask then r else wordMax

theorem halfWord_or (r : Nat) (h : r < halfWord) : halfWord ||| r = halfWord+r := by
  have h' : r < 2^31 := h
  exact (Nat.or_comm _ _).trans ((Nat.or_two_pow_eq_add_of_lt h').trans (Nat.add_comm _ _))

theorem unpackLow (r : Nat) (h : r < halfWord) : (halfWord+r) &&& lowMask=r := by
  have hm : lowMask = 2^31-1 := rfl
  have h' : r < 2^31 := h
  rw [hm,Nat.and_two_pow_sub_one_eq_mod]
  change ((2^31)+r) % (2^31) = r
  rw [Nat.add_comm, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt h'

theorem nativeRange_make (isLet extra : Bool) (bits r sup : Nat) :
    nativeRange (nativeMake isLet extra bits r sup) = capRange r := by
  by_cases h : lbrLarge ≤ r
  · have m : min r lbrLarge=lbrLarge := Nat.min_eq_right h
    by_cases hi : r < halfWord
    · by_cases e : r = lowMask
      · subst r
        rfl
      · have nr : halfWord+r ≠ supportNone := by
          dsimp [halfWord,supportNone,wordMax,lowMask] at *; omega
        have lo : r < lowMask := by dsimp [halfWord,lowMask] at *; omega
        simp only [nativeRange,nativeMake,h,if_true,m,hi,halfWord_or r hi,ne_eq,not_true_eq_false,eq_self,not_false_eq_true,if_false,nr,unpackLow r hi,capRange,lo]
    · have no : ¬r < lowMask := by dsimp [lowMask,halfWord] at *; omega
      simp [nativeRange,nativeMake,h,m,hi,capRange,no,supportNone]
  · have lt : r<lbrLarge := by omega
    have m : min r lbrLarge=r := Nat.min_eq_left (Nat.le_of_lt lt)
    have ne : r≠lbrLarge := Nat.ne_of_lt lt
    have lo : r < lowMask := by dsimp [lbrLarge,lowMask] at *; omega
    simp [nativeRange,nativeMake,h,m,ne,capRange,lo]

theorem make_lbr_bound (isLet extra : Bool) (bits r sup : Nat) :
    (nativeMake isLet extra bits r sup).lbr ≤ lbrLarge := Nat.min_le_right _ _

theorem nativeWider_correct (a b : Packed) (ha : a.lbr≤lbrLarge) (hb : b.lbr≤lbrLarge) :
    nativeWider a b = max (nativeRange a) (nativeRange b) := by
  unfold nativeWider
  by_cases h : max a.lbr b.lbr = lbrLarge
  · simp [h]
  · have na : a.lbr≠lbrLarge := by omega
    have nb : b.lbr≠lbrLarge := by omega
    simp [h,nativeRange,na,nb]

/-- Native packed range conservatively covers a mathematical loose-index range;
wordMax is an unbounded marker, not an ordinary finite maximum. -/
def Covers (native actual : Nat) : Prop := native=wordMax ∨ actual≤native

theorem cap_covers {r n : Nat} (h : Covers r n) : Covers (capRange r) n := by
  unfold capRange
  split
  · rename_i small
    rcases h with e|le
    · subst r; dsimp [wordMax,lowMask] at small; omega
    · exact Or.inr le
  · exact Or.inl rfl

theorem covers_max {r s a b : Nat} (h : Covers r a) (k : Covers s b)
    (hr : r≤wordMax) (hs : s≤wordMax) : Covers (max r s) (max a b) := by
  rcases h with h|h
  · left; rw [h,Nat.max_eq_left hs]
  rcases k with k|k
  · left; rw [k,Nat.max_eq_right hr]
  exact Or.inr (by omega)

theorem covers_under {r n : Nat} (h : Covers r n) : Covers (nativeUnder r) (n-1) := by
  unfold nativeUnder
  split
  · exact Or.inl ‹r=wordMax›
  · rename_i no
    rcases h with h|h
    · exact False.elim (no h)
    · exact Or.inr (Nat.sub_le_sub_right h 1)

theorem cap_bound (r : Nat) : capRange r≤wordMax := by
  unfold capRange
  split
  · rename_i h
    dsimp [lowMask,wordMax] at *;omega
  · exact Nat.le_refl _

theorem covers_zero {n : Nat} (h : Covers 0 n) : n=0 := by
  rcases h with h|h
  · dsimp [wordMax] at h; omega
  · omega



inductive E where
  | bvar (i : Nat)
  | fvar (owned : Bool)
  | mvar
  | sort (flags : Nat)
  | const (flags : Nat)
  | app (f a : E)
  | lam (type body : E)
  | pi (type body : E)
  | letE (type val body : E)
  | natLit
  | strLit
  | mdata (e : E)
  | proj (e : E)

def mathematicalRange : E → Nat
  | .bvar i => i+1
  | .app a b => max (mathematicalRange a) (mathematicalRange b)
  | .lam a b | .pi a b => max (mathematicalRange a) (mathematicalRange b-1)
  | .letE a b c => max (max (mathematicalRange a) (mathematicalRange b)) (mathematicalRange c-1)
  | .mdata a | .proj a => mathematicalRange a
  | _ => 0

def ScopedAt : E → Nat → Prop
  | .bvar i, d => i<d
  | .app a b, d => ScopedAt a d ∧ ScopedAt b d
  | .lam a b, d | .pi a b, d => ScopedAt a d ∧ ScopedAt b (d+1)
  | .letE a b c, d => (ScopedAt a d ∧ ScopedAt b d) ∧ ScopedAt c (d+1)
  | .mdata a, d | .proj a, d => ScopedAt a d
  | _, _ => True

theorem range_scoped (e : E) (d : Nat) : mathematicalRange e ≤ d ↔ ScopedAt e d := by
  induction e generalizing d <;> simp only [mathematicalRange, ScopedAt]
  all_goals try omega
  case app a b ha hb => rw [← ha, ← hb]; omega
  case lam a b ha hb => rw [← ha, ← hb]; omega
  case pi a b ha hb => rw [← ha, ← hb]; omega
  case letE a b c ha hb hc => rw [← ha, ← hb, ← hc]; omega
  case mdata a ha => exact ha d
  case proj a ha => exact ha d
  all_goals simp

def levelExprFlags (f : Nat) : Nat :=
  (if f.testBit 0 then 8 else 0) ||| (if f.testBit 1 then 4 else 0)

def build : E → Packed
  | .bvar i => nativeMake false false 0 (min (i+1) wordMax) (if i<31 then 1 <<< i else wordMax)
  | .fvar own => nativeMake false false (1 ||| if own then 32 else 0) 0 0
  | .mvar => nativeMake false false 2 0 0
  | .sort f | .const f => nativeMake false false (levelExprFlags f) 0 0
  | .natLit | .strLit => nativeMake false false 0 0 0
  | .app x y =>
    let a := build x; let b := build y
    nativeMake false false (nativeFlags a ||| nativeFlags b) (nativeWider a b)
      (nativeSupportForParent a ||| nativeSupportForParent b)
  | .lam x y | .pi x y =>
    let a := build x; let b := build y
    nativeMake false false (nativeFlags a ||| nativeFlags b) (max (nativeRange a) (nativeUnder (nativeRange b)))
      (nativeSupportForParent a ||| nativeSupportUnder (nativeSupportForParent b))
  | .letE x y z =>
    let a := build x; let b := build y; let c := build z
    nativeMake true false (nativeFlags a ||| nativeFlags b ||| nativeFlags c)
      (max (nativeWider a b) (nativeUnder (nativeRange c))) 0
  | .mdata x | .proj x =>
    let a := build x
    nativeMake false false (nativeFlags a) (nativeRange a) (nativeSupportForParent a)

theorem build_lbr_bound (e : E) : (build e).lbr ≤ lbrLarge := by
  cases e <;> simp only [build] <;> apply make_lbr_bound

theorem build_range_bound (e : E) : nativeRange (build e) ≤ wordMax := by
  cases e <;> simp only [build,nativeRange_make] <;> apply cap_bound

theorem build_range_covers (e : E) : Covers (nativeRange (build e)) (mathematicalRange e) := by
  induction e <;> simp only [build,nativeRange_make,mathematicalRange]
  case bvar i =>
    apply cap_covers
    by_cases h : i+1≤wordMax
    · exact Or.inr (by simp [Nat.min_eq_left h])
    · exact Or.inl (Nat.min_eq_right (by omega))
  all_goals try exact cap_covers (Or.inr (Nat.zero_le _))
  case app x y ihx ihy =>
    rw [nativeWider_correct _ _ (build_lbr_bound x) (build_lbr_bound y)]
    exact cap_covers (covers_max ihx ihy (build_range_bound x) (build_range_bound y))
  case lam x y ihx ihy =>
    apply cap_covers
    apply covers_max ihx (covers_under ihy) (build_range_bound x)
    unfold nativeUnder; split <;> have := build_range_bound y <;> omega
  case pi x y ihx ihy =>
    apply cap_covers
    apply covers_max ihx (covers_under ihy) (build_range_bound x)
    unfold nativeUnder; split <;> have := build_range_bound y <;> omega
  case letE x y z ihx ihy ihz =>
    rw [nativeWider_correct _ _ (build_lbr_bound x) (build_lbr_bound y)]
    apply cap_covers
    apply covers_max (covers_max ihx ihy (build_range_bound x) (build_range_bound y)) (covers_under ihz)
    · have hx := build_range_bound x; have hy := build_range_bound y; omega
    · unfold nativeUnder; split <;> have := build_range_bound z <;> omega
  case mdata x ih => exact cap_covers ih
  case proj x ih => exact cap_covers ih

theorem range_zero_implies_scoped (e : E) (h : nativeRange (build e)=0) : ScopedAt e 0 := by
  have hc := build_range_covers e
  rw [h] at hc
  exact (range_scoped e 0).mp (by simp [covers_zero hc])

#print axioms nativeRange_make
#print axioms build_range_covers
#print axioms range_zero_implies_scoped


inductive Feature where | fvar | exprMVar | levelMVar | levelParam | ownFvar
deriving DecidableEq

def featureIndex : Feature → Nat
  | .fvar => 0 | .exprMVar => 1 | .levelMVar => 2 | .levelParam => 3 | .ownFvar => 5

def contains : E → Feature → Bool
  | .fvar own, k => k == .fvar || (own && k == .ownFvar)
  | .mvar, k => k == .exprMVar
  | .sort f, k | .const f, k => (k == .levelParam && f.testBit 0) || (k == .levelMVar && f.testBit 1)
  | .app a b, k | .lam a b, k | .pi a b, k => contains a k || contains b k
  | .letE a b c, k => contains a k || contains b k || contains c k
  | .mdata a, k | .proj a, k => contains a k
  | _, _ => false

theorem feature_mask (k : Feature) : (47 : Nat).testBit (featureIndex k) = true := by cases k <;> decide
theorem feature_extra (k : Feature) : (16 : Nat).testBit (featureIndex k) = false := by cases k <;> decide

theorem make_feature (isLet extra : Bool) (f r s : Nat) (k : Feature) :
    (nativeFlags (nativeMake isLet extra f r s)).testBit (featureIndex k) = f.testBit (featureIndex k) := by
  simp [nativeFlags,nativeMake,Nat.testBit_and,Nat.testBit_or,feature_mask]
  cases extra <;> simp [feature_extra]

theorem level_feature (f : Nat) (k : Feature) :
    (levelExprFlags f).testBit (featureIndex k) = ((k == .levelParam && f.testBit 0) || (k == .levelMVar && f.testBit 1)) := by
  unfold levelExprFlags
  generalize h0 : f.testBit 0 = a
  generalize h1 : f.testBit 1 = b
  cases k <;> cases a <;> cases b <;> decide

theorem build_features (e : E) (k : Feature) :
    (nativeFlags (build e)).testBit (featureIndex k) = contains e k := by
  induction e <;> simp only [build,make_feature,contains,Nat.testBit_or, *]
  case bvar i => cases k <;> decide
  case fvar owned => cases owned <;> cases k <;> decide
  case mvar => cases k <;> decide
  case sort f => exact level_feature f k
  case const f => exact level_feature f k
  case natLit => cases k <;> decide
  case strLit => cases k <;> decide

inductive U where | zero | succ (u : U) | max (u v : U) | imax (u v : U) | param | mvar

def levelContains : U → Bool → Bool
  | .zero, _ => false
  | .succ u, b => levelContains u b
  | .max u v, b | .imax u v, b => levelContains u b || levelContains v b
  | .param, b => !b
  | .mvar, b => b

def levelBits : U → Nat
  | .zero => 0
  | .succ u => levelBits u
  | .max u v | .imax u v => levelBits u ||| levelBits v
  | .param => 1
  | .mvar => 2

def levelListBits : List U → Nat
  | [] => 0
  | u::us => levelBits u ||| levelListBits us

theorem level_bits_sound (u : U) (b : Bool) :
    (levelBits u).testBit (if b then 1 else 0) = levelContains u b := by
  induction u <;> simp only [levelBits,levelContains,Nat.testBit_or, *]
  all_goals cases b <;> decide

theorem level_list_bits_sound (us : List U) (b : Bool) :
    (levelListBits us).testBit (if b then 1 else 0) = us.any (fun u => levelContains u b) := by
  induction us with
  | nil => cases b <;> decide
  | cons u us ih => simp [levelListBits,Nat.testBit_or,level_bits_sound,ih]

theorem zero_and_bit (x i : Nat) (h : x &&& (2^i) = 0) : x.testBit i = false := by
  have q := congrArg (fun y : Nat => y.testBit i) h
  simpa [Nat.testBit_and,Nat.testBit_two_pow] using q

theorem zero_and_six (x : Nat) (h : x &&& 6 = 0) :
    x.testBit 1 = false ∧ x.testBit 2 = false := by
  have q1 := congrArg (fun y : Nat => y.testBit 1) h
  have q2 := congrArg (fun y : Nat => y.testBit 2) h
  have b1 : (6 : Nat).testBit 1 = true := by decide
  have b2 : (6 : Nat).testBit 2 = true := by decide
  simp [Nat.testBit_and,b1,b2] at q1 q2
  exact ⟨q1,q2⟩

def checkerClosed (r : Packed) : Prop :=
  ¬nativeHasMVar r = true ∧ ¬nativeHasFVar r = true ∧ nativeRange r = 0

theorem check_closed_sound (e : E) (h : checkerClosed (build e)) :
    ScopedAt e 0 ∧ contains e .fvar = false ∧ contains e .exprMVar = false ∧ contains e .levelMVar = false := by
  rcases h with ⟨hm,hf,hr⟩
  have hm' : nativeFlags (build e) &&& 6 = 0 := by simpa [nativeHasMVar] using hm
  have hf' : nativeFlags (build e) &&& 1 = 0 := by simpa [nativeHasFVar] using hf
  have q := zero_and_six _ hm'
  have f := zero_and_bit _ 0 hf'
  refine ⟨range_zero_implies_scoped e hr,?_,?_,?_⟩
  · rw [← build_features]; exact f
  · rw [← build_features]; exact q.1
  · rw [← build_features]; exact q.2

#print axioms build_features
#print axioms level_bits_sound
#print axioms level_list_bits_sound
#print axioms check_closed_sound


structure WordPacked where
  bits : BitVec 8
  lbr : BitVec 16
  sup : BitVec 32

def WordPacked.observe (w : WordPacked) : Packed := ⟨w.bits.toNat,w.lbr.toNat,w.sup.toNat⟩

def wordMake (isLet extra : Bool) (flags : BitVec 8) (r sup : BitVec 32) : WordPacked :=
  let s : BitVec 32 := if lbrLarge ≤ r.toNat then
      if r.toNat < halfWord then (BitVec.ofNat 32 halfWord) ||| r else BitVec.ofNat 32 supportNone
    else if isLet then BitVec.ofNat 32 supportNone
    else if r.toNat = 0 then 0
    else if r.toNat ≤ supportMax then sup
    else BitVec.ofNat 32 supportNone
  ⟨flags ||| (if extra then 16 else 0), BitVec.ofNat 16 (min r.toNat lbrLarge), s⟩

theorem word_make_refines (isLet extra : Bool) (flags : BitVec 8) (r sup : BitVec 32) :
    (wordMake isLet extra flags r sup).observe = nativeMake isLet extra flags.toNat r.toNat sup.toNat := by
  have hmin : min r.toNat lbrLarge < 2^16 := by
    have h := Nat.min_le_right r.toNat lbrLarge
    dsimp [lbrLarge] at *; omega
  unfold WordPacked.observe wordMake nativeMake
  congr 1
  · cases extra <;> simp
  · simp [Nat.mod_eq_of_lt hmin]
  · by_cases h : lbrLarge ≤ r.toNat
    · by_cases h' : r.toNat < halfWord
      · simp only [h,h',if_true]
        simp [halfWord]
      · simp only [h,h',if_true,if_false]
        decide
    · cases isLet
      · by_cases h' : r.toNat=0
        · simp [h',lbrLarge]
        · by_cases h'' : r.toNat≤supportMax <;> simp [h,h',h'',supportNone,wordMax]
      · simp [h,supportNone,wordMax]

def wordRange (w : WordPacked) : BitVec 32 :=
  if w.lbr.toNat ≠ lbrLarge then BitVec.ofNat 32 w.lbr.toNat
  else if w.sup.toNat ≠ supportNone then w.sup &&& BitVec.ofNat 32 lowMask
  else BitVec.ofNat 32 wordMax

theorem word_range_refines (w : WordPacked) : (wordRange w).toNat = nativeRange w.observe := by
  have h : w.lbr.toNat < 2^32 := by have := w.lbr.isLt; omega
  unfold wordRange nativeRange WordPacked.observe
  split
  · simp [Nat.mod_eq_of_lt h]
  · split <;> simp [lowMask,wordMax]

theorem native_word_range_exact (isLet extra : Bool) (flags : BitVec 8) (r sup : BitVec 32) :
    (wordRange (wordMake isLet extra flags r sup)).toNat = capRange r.toNat := by
  rw [word_range_refines,word_make_refines,nativeRange_make]

#print axioms word_make_refines
#print axioms word_range_refines
#print axioms native_word_range_exact


def wordFlags (w : WordPacked) : BitVec 8 := w.bits &&& 47
def wordCheckClosed (present : Bool) (w : WordPacked) : Prop :=
  present = true ∧ (wordFlags w &&& 6).toNat=0 ∧ (wordFlags w &&& 1).toNat=0 ∧ (wordRange w).toNat=0

theorem word_flags_refine (w : WordPacked) : (wordFlags w).toNat = nativeFlags w.observe := by
  simp [wordFlags,nativeFlags,WordPacked.observe]

theorem word_closed_refine (present : Bool) (w : WordPacked) (h : wordCheckClosed present w) :
    present = true ∧ checkerClosed w.observe := by
  rcases h with ⟨p,m,f,r⟩
  refine ⟨p,?_,?_,?_⟩
  · have m' : nativeFlags w.observe &&& 6=0 := by
      simpa only [BitVec.toNat_and,word_flags_refine,show (6 : BitVec 8).toNat=6 by decide] using m
    simp [nativeHasMVar,m']
  · have f' : nativeFlags w.observe &&& 1=0 := by
      simpa only [BitVec.toNat_and,word_flags_refine,show (1 : BitVec 8).toNat=1 by decide] using f
    simp [nativeHasFVar,f']
  · exact (word_range_refines w).symm.trans r

/-- Readback obligation at the Rust memory boundary. The private extra tag
(let nonDep / big literal) does not enter either field here. -/
def ReadbackAgreement (w : WordPacked) (e : E) : Prop :=
  nativeFlags w.observe = nativeFlags (build e) ∧ nativeRange w.observe = nativeRange (build e)

/-- Closed checker acceptance for any finite expression and actual word-row
observation satisfying the stated metadata/readback agreement. -/
theorem closed_word_sound (present : Bool) (w : WordPacked) (e : E)
    (readback : ReadbackAgreement w e) (accepted : wordCheckClosed present w) :
    present = true ∧ ScopedAt e 0 ∧ contains e .fvar=false ∧
      contains e .exprMVar=false ∧ contains e .levelMVar=false := by
  obtain ⟨hp,hm,hf,hr⟩ := word_closed_refine present w accepted
  refine ⟨hp, check_closed_sound e ?_⟩
  unfold nativeHasMVar at hm
  unfold nativeHasFVar at hf
  rw [readback.1] at hm hf
  rw [readback.2] at hr
  exact ⟨hm,hf,hr⟩

#print axioms word_closed_refine
#print axioms closed_word_sound
end SleanMetadata
