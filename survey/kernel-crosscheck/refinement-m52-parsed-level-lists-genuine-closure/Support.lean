import Metadata
namespace SleanMetadata
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
def reads : E → Nat → Bool
  | .bvar n,i => n==i
  | .app a b,i => reads a i || reads b i
  | .lam a b,i | .pi a b,i => reads a i || reads b (i+1)
  | .letE a b c,i => reads a i || reads b i || reads c (i+1)
  | .mdata a,i | .proj a,i => reads a i
  | _,_ => false

theorem reads_lt_range (e : E) (i : Nat) (h : reads e i=true) : i<mathematicalRange e := by
  induction e generalizing i <;> simp [reads,mathematicalRange] at h ⊢
  case bvar n => omega
  case app a b ha hb =>
    rcases h with h|h
    · have := ha _ h; omega
    · have := hb _ h; omega
  case lam a b ha hb =>
    rcases h with h|h
    · have := ha _ h; omega
    · have := hb _ h; omega
  case pi a b ha hb =>
    rcases h with h|h
    · have := ha _ h; omega
    · have := hb _ h; omega
  case letE a b c ha hb hc =>
    rcases h with (h|h)|h
    · have := ha _ h; omega
    · have := hb _ h; omega
    · have := hc _ h; omega
  case mdata a ha => exact ha i h
  case proj a ha => exact ha i h

theorem no_reads_when_zero (e : E) (h : mathematicalRange e=0) (i : Nat) : reads e i=false := by
  cases he : reads e i
  · rfl
  · have := reads_lt_range e i he; omega

def ExactMask (e : E) (s : Nat) : Prop := ∀ i, s.testBit i = reads e i

def GoodSupport (e : E) (p : Packed) : Prop :=
  let s := nativeSupportForParent p
  s≤wordMax ∧ (nativeRange p≤32 → s=wordMax ∨ s<halfWord) ∧ (s<halfWord → ExactMask e s)

theorem cap_small {r : Nat} (h : capRange r≤32) : r≤32 := by
  unfold capRange at h
  split at h
  · exact h
  · dsimp [wordMax] at h; omega

theorem max_or_word {a : Nat} (h : a≤wordMax) : a ||| wordMax = wordMax := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<32
  · have hw : wordMax.testBit i=true := by
      change (2^32-1).testBit i=true
      rw [Nat.testBit_two_pow_sub_one]; simp [hi]
    simp [Nat.testBit_or,hw]
  · have hn : 32≤i := by omega
    have ha : a<2^i := by
      have hv : 2^32≤2^i := Nat.pow_le_pow_right (by decide) hn
      dsimp [wordMax] at h
      omega
    have hw : wordMax<2^i := by
      have hv : 2^32≤2^i := Nat.pow_le_pow_right (by decide) hn
      dsimp [wordMax];omega
    simp [Nat.testBit_or,Nat.testBit_lt_two_pow ha,Nat.testBit_lt_two_pow hw]

theorem word_bound_or {a b : Nat} (ha : a≤wordMax) (hb : b≤wordMax) :
    a ||| b ≤ wordMax := by
  have h : a|||b<2^32 := Nat.or_lt_two_pow (by dsimp [wordMax] at ha; omega) (by dsimp [wordMax] at hb; omega)
  dsimp [wordMax]; omega

theorem unknown_or_exact {e f : E} {a b : Nat}
    (ha : a=wordMax ∨ (a<halfWord ∧ ExactMask e a))
    (hb : b=wordMax ∨ (b<halfWord ∧ ExactMask f b)) :
    a|||b=wordMax ∨ (a|||b<halfWord ∧ ExactMask (.app e f) (a|||b)) := by
  rcases ha with ha|⟨ha,hma⟩
  · subst a
    left
    rw [Nat.or_comm]
    apply max_or_word
    rcases hb with hb|⟨hb,_⟩
    · omega
    · dsimp [halfWord,wordMax] at *; omega
  rcases hb with hb|⟨hb,hmb⟩
  · subst b
    exact Or.inl (max_or_word (by dsimp [halfWord,wordMax] at *; omega))
  · right
    have hh : a|||b < 2^31 := Nat.or_lt_two_pow ha hb
    refine ⟨hh,?_⟩
    intro i; simp [Nat.testBit_or,hma i,hmb i,reads]

theorem parent_zero {isLet extra f r s} (h : r=0) :
    nativeSupportForParent (nativeMake isLet extra f r s)=0 := by
  subst r; rfl

theorem parent_positive {isLet extra f r s} (h : 0<r) :
    nativeSupportForParent (nativeMake isLet extra f r s) = (nativeMake isLet extra f r s).sup := by
  have hm : min r lbrLarge≠0 := by dsimp [lbrLarge]; omega
  simp [nativeSupportForParent,nativeMake,hm]

theorem make_good (e : E) (isLet extra : Bool) (f r s : Nat)
    (hc : Covers r (mathematicalRange e))
    (hs : isLet=false → r≤31 → s=wordMax ∨ (s<halfWord ∧ ExactMask e s)) :
    GoodSupport e (nativeMake isLet extra f r s) := by
  unfold GoodSupport
  by_cases hz : r=0
  · rw [parent_zero hz]
    refine ⟨by decide,fun _ => Or.inr (by decide),fun _ i => ?_⟩
    subst r
    simp [no_reads_when_zero _ (covers_zero hc)]
  rw [parent_positive (by omega : 0<r)]
  rw [nativeRange_make]
  by_cases hl : lbrLarge≤r
  · have hnot : ¬capRange r≤32 := by
      intro h; have := cap_small h; dsimp [lbrLarge] at hl; omega
    by_cases hh : r<halfWord
    · have hsup := halfWord_or r hh
      simp only [nativeMake,hl,if_true,hh,hsup]
      refine ⟨?_,fun h => False.elim (hnot h),fun h => False.elim (by omega)⟩
      dsimp [halfWord,wordMax] at *; omega
    · simp only [nativeMake,hl,if_true,hh,if_false,supportNone]
      exact ⟨Nat.le_refl _,fun h => False.elim (hnot h),fun h => False.elim (by dsimp [halfWord,wordMax] at h;omega)⟩
  cases isLet
  case true =>
    simp only [nativeMake,hl,if_false,if_true,supportNone]
    exact ⟨Nat.le_refl _,fun _ => Or.inl (by trivial),fun h => False.elim (by dsimp [halfWord,wordMax] at h;omega)⟩
  case false =>
    by_cases h : r≤supportMax
    · have h' : r≤31 := h
      simp only [nativeMake,hl,if_false,hz,h,if_true]
      rcases hs rfl h' with hx|⟨hx,ex⟩
      · subst s
        exact ⟨Nat.le_refl _,fun _ => Or.inl (by trivial),fun h => False.elim (by dsimp [halfWord,wordMax] at h;omega)⟩
      · exact ⟨by dsimp [halfWord,wordMax] at *;omega,fun _ => Or.inr hx,fun _ => ex⟩
    · simp only [nativeMake,hl,if_false,hz,h,supportNone]
      exact ⟨Nat.le_refl _,fun _ => Or.inl (by trivial),fun h => False.elim (by dsimp [halfWord,wordMax] at h;omega)⟩



def ChoiceMask (f : Nat→Bool) (s : Nat) : Prop :=
  s=wordMax ∨ (s<halfWord ∧ ∀ i, s.testBit i=f i)

theorem small_choice {e p} (h : GoodSupport e p) (hr : nativeRange p≤32) :
    ChoiceMask (reads e) (nativeSupportForParent p) := by
  rcases h.2.1 hr with hx|hx
  · exact Or.inl hx
  · exact Or.inr ⟨hx,h.2.2 hx⟩

theorem choice_or {f g : Nat→Bool} {a b : Nat} (ha : ChoiceMask f a) (hb : ChoiceMask g b) :
    ChoiceMask (fun i => f i || g i) (a|||b) := by
  rcases ha with hx|⟨hx,ha⟩
  · subst a
    left; rw [Nat.or_comm]; apply max_or_word
    rcases hb with hb|⟨hb,_⟩
    · omega
    · dsimp [halfWord,wordMax] at *; omega
  rcases hb with hb|⟨hb,hb'⟩
  · subst b
    exact Or.inl (max_or_word (by dsimp [halfWord,wordMax] at *;omega))
  · right
    have hr : a|||b<2^31 := Nat.or_lt_two_pow hx hb
    refine ⟨hr,fun i => ?_⟩
    simp [Nat.testBit_or,ha i,hb' i]

theorem choice_under {f : Nat→Bool} {s : Nat} (h : ChoiceMask f s) :
    ChoiceMask (fun i => f (i+1)) (nativeSupportUnder s) := by
  rcases h with hx|⟨hx,ex⟩
  · subst s; exact Or.inl rfl
  · have hne : s≠supportNone := by dsimp [supportNone,wordMax,halfWord] at *;omega
    right
    unfold nativeSupportUnder
    rw [if_neg hne]
    refine ⟨?_,fun i => ?_⟩
    · rw [Nat.shiftRight_eq_div_pow]; have h := Nat.div_le_self s 2
      omega
    · rw [Nat.testBit_shiftRight,Nat.add_comm 1 i]; exact ex _

theorem under_bound {r : Nat} (h : r≤wordMax) : nativeUnder r≤wordMax := by
  unfold nativeUnder;split <;> omega

theorem under_small {r : Nat} (h : nativeUnder r≤31) : r≤32 := by
  unfold nativeUnder at h
  split at h
  · rename_i eq; dsimp [wordMax] at eq; omega
  · omega

theorem leaf_choice (e : E) (h : ∀ i, reads e i=false) : ChoiceMask (reads e) 0 :=
  Or.inr ⟨by decide,fun i => by simp [h i]⟩

theorem build_good_support (e : E) : GoodSupport e (build e) := by
  induction e <;> simp only [build]
  case bvar j =>
    apply make_good
    · by_cases h : j+1≤wordMax
      · exact Or.inr (by simp [mathematicalRange,Nat.min_eq_left h])
      · exact Or.inl (Nat.min_eq_right (by omega))
    · intro _ h
      have hj : j<31 := by
        have hbig : wordMax>31 := by decide
        omega
      rw [if_pos hj]
      right
      refine ⟨?_,?_⟩
      · rw [Nat.shiftLeft_eq]; simp
        change 2^j<2^31
        exact Nat.pow_lt_pow_of_lt (by decide) hj
      · intro i
        rw [Nat.shiftLeft_eq]
        simp [Nat.testBit_two_pow,reads]; by_cases h : j=i <;> simp [h]
  case fvar own =>
    apply make_good
    · exact Or.inr (by simp [mathematicalRange])
    · intro _ _; exact leaf_choice _ (fun _ => rfl)
  case mvar =>
    apply make_good
    · exact Or.inr (by simp [mathematicalRange])
    · intro _ _; exact leaf_choice _ (fun _ => rfl)
  case sort f =>
    apply make_good
    · exact Or.inr (by simp [mathematicalRange])
    · intro _ _; exact leaf_choice _ (fun _ => rfl)
  case const f =>
    apply make_good
    · exact Or.inr (by simp [mathematicalRange])
    · intro _ _; exact leaf_choice _ (fun _ => rfl)
  case natLit =>
    apply make_good
    · exact Or.inr (by simp [mathematicalRange])
    · intro _ _; exact leaf_choice _ (fun _ => rfl)
  case strLit =>
    apply make_good
    · exact Or.inr (by simp [mathematicalRange])
    · intro _ _; exact leaf_choice _ (fun _ => rfl)
  case app a b ha hb =>
    rw [nativeWider_correct _ _ (build_lbr_bound a) (build_lbr_bound b)]
    apply make_good
    · exact covers_max (build_range_covers a) (build_range_covers b) (build_range_bound a) (build_range_bound b)
    · intro _ hr
      exact choice_or (small_choice ha (by omega)) (small_choice hb (by omega))
  case lam a b ha hb =>
    apply make_good
    · exact covers_max (build_range_covers a) (covers_under (build_range_covers b)) (build_range_bound a) (under_bound (build_range_bound b))
    · intro _ hr
      exact choice_or (small_choice ha (by omega)) (choice_under (small_choice hb (under_small (by omega))))
  case pi a b ha hb =>
    apply make_good
    · exact covers_max (build_range_covers a) (covers_under (build_range_covers b)) (build_range_bound a) (under_bound (build_range_bound b))
    · intro _ hr
      exact choice_or (small_choice ha (by omega)) (choice_under (small_choice hb (under_small (by omega))))
  case letE a b c ha hb hc =>
    rw [nativeWider_correct _ _ (build_lbr_bound a) (build_lbr_bound b)]
    apply make_good
    · apply covers_max (covers_max (build_range_covers a) (build_range_covers b) (build_range_bound a) (build_range_bound b)) (covers_under (build_range_covers c))
      · have := build_range_bound a; have := build_range_bound b; omega
      · exact under_bound (build_range_bound c)
    · intro h; cases h
  case mdata a ha =>
    exact make_good _ _ _ _ _ _ (build_range_covers a) (fun _ h => small_choice ha (by omega))
  case proj a ha =>
    exact make_good _ _ _ _ _ _ (build_range_covers a) (fun _ h => small_choice ha (by omega))

#print axioms make_good
#print axioms build_good_support


theorem make_mask_parent (isLet extra : Bool) (f r sup s : Nat)
    (h : nativeSupportMask (nativeMake isLet extra f r sup)=some s) :
    nativeSupportForParent (nativeMake isLet extra f r sup)=s := by
  by_cases hz : r=0
  · subst r
    rw [parent_zero rfl]
    cases isLet <;> simp [nativeSupportMask,nativeMake,lbrLarge,halfWord,supportNone,wordMax] at h
    exact h
  · rw [parent_positive (by omega : 0<r)]
    unfold nativeSupportMask at h
    split at h
    · exact Option.some.inj h
    · cases h

theorem build_mask_parent (e : E) (s : Nat) (h : nativeSupportMask (build e)=some s) :
    nativeSupportForParent (build e)=s := by
  cases e <;> simp only [build] at h ⊢ <;> exact make_mask_parent _ _ _ _ _ _ h

theorem low_of_mask_some (e : E) (s : Nat) (h : nativeSupportMask (build e)=some s) :
    s<halfWord := by
  unfold nativeSupportMask at h
  split at h
  case isTrue hbit =>
    have he := Option.some.inj h
    subst s
    have hparent := build_mask_parent e (build e).sup (by simp [nativeSupportMask,hbit])
    have hs := (build_good_support e).1
    rw [hparent] at hs
    have hx := zero_and_bit _ 31 hbit
    by_cases hh : (build e).sup<halfWord
    · exact hh
    · have hb : (build e).sup<2^(31+1) := by dsimp [wordMax] at hs;omega
      have hb' : 2^31≤(build e).sup := by dsimp [halfWord] at hh;omega
      have ht := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hb' hb
      rw [ht] at hx; cases hx
  case isFalse => cases h

theorem support_mask_exact (e : E) (s : Nat) (h : nativeSupportMask (build e)=some s) :
    ExactMask e s := by
  have he := build_mask_parent e s h
  have hl := low_of_mask_some e s h
  have hg := (build_good_support e).2.2
  rw [he] at hg
  exact hg hl

def ExactRange (r n : Nat) : Prop := r=wordMax ∨ r=n

theorem cap_exact {r n} (h : ExactRange r n) : ExactRange (capRange r) n := by
  unfold capRange
  split
  · rename_i hr
    rcases h with h|h
    · subst r; dsimp [wordMax,lowMask] at hr;omega
    · exact Or.inr h
  · exact Or.inl rfl

theorem max_exact {r s a b} (h : ExactRange r a) (k : ExactRange s b) (hr : r≤wordMax) (hs : s≤wordMax) :
    ExactRange (max r s) (max a b) := by
  rcases h with h|h
  · left; rw [h,Nat.max_eq_left hs]
  rcases k with k|k
  · left; rw [k,Nat.max_eq_right hr]
  · right; rw [h,k]

theorem under_exact {r n} (h : ExactRange r n) : ExactRange (nativeUnder r) (n-1) := by
  unfold nativeUnder; split
  · exact Or.inl ‹r=wordMax›
  · rename_i hn
    rcases h with h|h
    · exact False.elim (hn h)
    · right; rw [h]

theorem build_range_exact (e : E) : ExactRange (nativeRange (build e)) (mathematicalRange e) := by
  induction e <;> simp only [build,nativeRange_make,mathematicalRange]
  case bvar i =>
    apply cap_exact
    by_cases h : i+1≤wordMax
    · exact Or.inr (Nat.min_eq_left h)
    · exact Or.inl (Nat.min_eq_right (by omega))
  all_goals try exact cap_exact (Or.inr rfl)
  case app a b ha hb =>
    rw [nativeWider_correct _ _ (build_lbr_bound a) (build_lbr_bound b)]
    exact cap_exact (max_exact ha hb (build_range_bound a) (build_range_bound b))
  case lam a b ha hb =>
    exact cap_exact (max_exact ha (under_exact hb) (build_range_bound a) (under_bound (build_range_bound b)))
  case pi a b ha hb =>
    exact cap_exact (max_exact ha (under_exact hb) (build_range_bound a) (under_bound (build_range_bound b)))
  case letE a b c ha hb hc =>
    rw [nativeWider_correct _ _ (build_lbr_bound a) (build_lbr_bound b)]
    exact cap_exact (max_exact (max_exact ha hb (build_range_bound a) (build_range_bound b))
      (under_exact hc) (by have := build_range_bound a; have := build_range_bound b; omega) (under_bound (build_range_bound c)))
  case mdata a ha => exact cap_exact ha
  case proj a ha => exact cap_exact ha

theorem largest_read (e : E) (h : mathematicalRange e>0) :
    reads e (mathematicalRange e-1)=true := by
  induction e <;> simp only [mathematicalRange, reads] at h ⊢
  case bvar j => simp
  all_goals try omega
  case app a b ha hb =>
    by_cases hh : mathematicalRange b≤mathematicalRange a
    · rw [Nat.max_eq_left hh] at h ⊢
      simp [ha h]
    · have hh' : mathematicalRange a≤mathematicalRange b := by omega
      rw [Nat.max_eq_right hh'] at h ⊢
      simp [hb h]
  case lam a b ha hb =>
    by_cases hh : mathematicalRange b-1≤mathematicalRange a
    · rw [Nat.max_eq_left hh] at h ⊢; simp [ha h]
    · have hh' : mathematicalRange a≤mathematicalRange b-1 := by omega
      rw [Nat.max_eq_right hh'] at h ⊢
      have he : mathematicalRange b-1-1+1=mathematicalRange b-1 := by omega
      rw [he]; simp [hb (by omega)]
  case pi a b ha hb =>
    by_cases hh : mathematicalRange b-1≤mathematicalRange a
    · rw [Nat.max_eq_left hh] at h ⊢; simp [ha h]
    · have hh' : mathematicalRange a≤mathematicalRange b-1 := by omega
      rw [Nat.max_eq_right hh'] at h ⊢
      have he : mathematicalRange b-1-1+1=mathematicalRange b-1 := by omega
      rw [he]; simp [hb (by omega)]
  case letE a b c ha hb hc =>
    by_cases hh : mathematicalRange c-1≤max (mathematicalRange a) (mathematicalRange b)
    · rw [Nat.max_eq_left hh] at h ⊢
      by_cases hb' : mathematicalRange b≤mathematicalRange a
      · rw [Nat.max_eq_left hb'] at h ⊢; simp [ha h]
      · have ha' : mathematicalRange a≤mathematicalRange b := by omega
        rw [Nat.max_eq_right ha'] at h ⊢; simp [hb h]
    · have hh' : max (mathematicalRange a) (mathematicalRange b)≤mathematicalRange c-1 := by omega
      rw [Nat.max_eq_right hh'] at h ⊢
      have he : mathematicalRange c-1-1+1=mathematicalRange c-1 := by omega
      rw [he]; simp [hc (by omega)]
  case mdata a ha => exact ha h
  case proj a ha => exact ha h

/-- The actual quick path uses an exact node mask if present, otherwise the
range 0 or 1. Other paths are explicitly left unknown, never guessed. -/
def quickBinder (e : E) : Option Bool :=
  match nativeSupportMask (build e) with
  | some s => some (s.testBit 0)
  | none =>
    if nativeRange (build e)=0 then some false
    else if nativeRange (build e)=1 then some true else none

theorem quick_binder_exact (e : E) (b : Bool) (h : quickBinder e=some b) : reads e 0=b := by
  unfold quickBinder at h
  split at h
  case h_1 s hs =>
    exact (support_mask_exact e s hs 0).symm.trans (Option.some.inj h)
  case h_2 =>
    split at h
    · rename_i h0
      have hc := build_range_covers e; rw [h0] at hc
      exact (no_reads_when_zero e (covers_zero hc) 0).trans (Option.some.inj h)
    · split at h
      · rename_i h1
        have hr := build_range_exact e
        rw [h1] at hr
        rcases hr with he|he
        · dsimp [wordMax] at he; omega
        · have hp := largest_read e (by omega)
          have hz : mathematicalRange e-1=0 := by omega
          rw [hz] at hp
          exact hp.trans (Option.some.inj h)
      · cases h

#print axioms support_mask_exact
#print axioms build_range_exact
#print axioms quick_binder_exact
end SleanMetadata
