-- Independently stock-checked residual finite-order proof.
import MonotoneGap
namespace Peanlib.MonotoneResidual
universe u
open Peanlib.MonotoneGap Peanlib.IntOrderElim Peanlib.CheckedQuad.Difference
set_option maxHeartbeats 4000000

-- Discrete dichotomies use the actual previous verified PA gap witness.
theorem natDiscrete (a n:Nat) : a≤n ∨ n+1≤a := by
  cases Nat.le_total a n with
  | inl h=>exact .inl h
  | inr h=>
    obtain ⟨k,e⟩:=natGapLE h
    cases k with
    | zero => exact .inl (Nat.le_of_eq e.symm)
    | succ k =>
      rw [← e]
      exact .inr (Nat.succ_le_succ (Nat.le_add_right n k))

theorem intPairLE (a b:Int) :
    Int.le a b ↔ (reprPair a).1+(reprPair b).2 ≤ (reprPair a).2+(reprPair b).1 := by
  have h := Peanlib.CheckedQuad.Difference.le (reprPair a).1 (reprPair a).2 (reprPair b).1 (reprPair b).2
  rw [reprEq,reprEq] at h
  exact h

theorem intLeTotalCF (a b:Int) : Int.le a b ∨ Int.le b a := by
  cases Nat.le_total ((reprPair a).1+(reprPair b).2) ((reprPair a).2+(reprPair b).1) with
  | inl h => exact .inl ((intPairLE a b).mpr h)
  | inr h =>
    apply Or.inr
    apply (intPairLE b a).mpr
    rw [Nat.add_comm (reprPair b).1 (reprPair a).2,Nat.add_comm (reprPair b).2 (reprPair a).1]
    exact h

theorem intDiscrete (a n:Int) : Int.le a n ∨ Int.le (n+1) a := by
  cases intLeTotalCF a n with
  | inl h => exact .inl h
  | inr h =>
    apply Peanlib.IntOrderElim.exactLE h
    intro k e
    cases k with
    | zero =>
      change n+0=a at e
      have er:n=a:=(addZeroCF n).symm.trans e
      apply Or.inl
      rw [← er]
      exact Peanlib.IntArchimedean.preorderCF.le_refl n
    | succ k =>
      apply Or.inr
      have en : n+Int.ofNat k.succ=a := e
      rw [← en,addNatCF]
      change Int.le (n+Int.ofNat 1) (value ((reprPair n).1+k.succ) (reprPair n).2)
      rw [addNatCF]
      apply (Peanlib.CheckedQuad.Difference.le _ _ _ _).mpr
      rw [Nat.add_comm (reprPair n).2 ((reprPair n).1+k.succ)]
      exact Nat.add_le_add_right (Nat.succ_le_succ (Nat.le_add_right (reprPair n).1 k)) _

-- Explicit fully generic Preorder and all original use-site hypotheses retained.
theorem monotone_ne_nat {α:Type u} [Preorder α] {f:Nat→α} (hf:Monotone f)
    (n:Nat) {x:α} (h1:f n<x) (h2:x<f (n+1)) (a:Nat) : f a≠x := by
  intro e
  cases natDiscrete a n with
  | inl h => exact ((lt_iff_le_not_ge.mp h1).2) (e ▸ hf h)
  | inr h => exact ((lt_iff_le_not_ge.mp h2).2) (e ▸ hf h)

theorem antitone_ne_nat {α:Type u} [Preorder α] {f:Nat→α} (hf:Antitone f)
    (n:Nat) {x:α} (h1:f (n+1)<x) (h2:x<f n) (a:Nat) : f a≠x := by
  intro e
  cases natDiscrete a n with
  | inl h => exact ((lt_iff_le_not_ge.mp h2).2) (e ▸ hf h)
  | inr h => exact ((lt_iff_le_not_ge.mp h1).2) (e ▸ hf h)

theorem monotone_ne_int {α:Type u} [Preorder α] {f:Int→α}
    (hf:@Monotone Int α Peanlib.IntArchimedean.preorderCF ‹Preorder α› f)
    (n:Int) {x:α} (h1:f n<x) (h2:x<f (n+1)) (a:Int) : f a≠x := by
  intro e
  cases intDiscrete a n with
  | inl h => exact ((lt_iff_le_not_ge.mp h1).2) (e ▸ hf h)
  | inr h => exact ((lt_iff_le_not_ge.mp h2).2) (e ▸ hf h)

theorem antitone_ne_int {α:Type u} [Preorder α] {f:Int→α}
    (hf:@Antitone Int α Peanlib.IntArchimedean.preorderCF ‹Preorder α› f)
    (n:Int) {x:α} (h1:f (n+1)<x) (h2:x<f n) (a:Int) : f a≠x := by
  intro e
  cases intDiscrete a n with
  | inl h => exact ((lt_iff_le_not_ge.mp h2).2) (e ▸ hf h)
  | inr h => exact ((lt_iff_le_not_ge.mp h1).2) (e ▸ hf h)

-- A positive step bound is obtained by the checked PA gap extractor.
theorem stepGrow {a b:Nat}(h:a≤b)(ne:a≠b) : a+1≤b := by
  obtain ⟨k,e⟩:=natGapLE h
  cases k with
  | zero => exact False.elim (ne e)
  | succ k =>
    rw [← e]
    exact Nat.succ_le_succ (Nat.le_add_right a k)

theorem strictMono_add_le_nat {f:Nat→Nat} (hf:StrictMono f) (m n:Nat) :
    m+f n≤f (m+n) := by
  induction m with
  | zero => simpa only [Nat.zero_add] using Nat.le_refl (f n)
  | succ m ih =>
    have hstrict := hf (Nat.lt_succ_self (m+n))
    have hstep:=stepGrow (Nat.le_of_lt hstrict) (Nat.ne_of_lt hstrict)
    have hl : (m+f n)+1≤f (m+n)+1:=Nat.succ_le_succ ih
    calc
      m.succ+f n = (m+f n)+1 := Nat.succ_add _ _
      _ ≤ f (m+n)+1 := hl
      _ ≤ f (m+n+1) := hstep
      _ = f (m.succ+n) := congrArg f (Nat.succ_add _ _).symm

-- The finite candidate range is searched constructively; arbitrary infinite choice is absent.
theorem plateauOr {f:Nat→Nat} (b:Nat) :
    (∃ m≤b,f m=f (m+1)) ∨ (∀ m≤b,f m≠f (m+1)) := by
  induction b with
  | zero =>
    by_cases h:f 0=f 1
    · exact .inl ⟨0,Nat.le_refl _,h⟩
    · apply Or.inr
      intro m hm
      have em:m=0:=Nat.eq_zero_of_le_zero hm
      cases em
      exact h
  | succ b ih =>
    cases ih with
    | inl h=>obtain ⟨m,hm,e⟩:=h; exact .inl ⟨m,Nat.le_trans hm (Nat.le_succ b),e⟩
    | inr h =>
      by_cases e:f (b+1)=f (b+2)
      · exact .inl ⟨b+1,Nat.le_refl _,e⟩
      · apply Or.inr
        intro m hm
        by_cases eq:m=b+1
        · cases eq; exact e
        · exact h m (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hm eq))

theorem tailStable {f:Nat→Nat}
    (hs:∀ m,f m=f (m+1)→f (m+1)=f (m+2)) {p:Nat}
    (hp:f p=f (p+1)) {m:Nat} (hm:p≤m) : f m=f p := by
  obtain ⟨k,e⟩:=natGapLE hm
  have H : ∀ j:Nat, f (p+j)=f (p+j+1) ∧ f (p+j)=f p := by
    intro j; induction j with
    | zero => exact ⟨hp,rfl⟩
    | succ j ih => exact ⟨hs _ ih.1,ih.1.symm.trans ih.2⟩
  exact e ▸ (H k).2

theorem firstPlateauMono {f:Nat→Nat} {b:Nat} (hf:Monotone f) (hb:∀ m,f m≤b) :
    ∃ m≤b,f m=f (m+1) := by
  cases plateauOr (f:=f) b with
  | inl h => exact h
  | inr hn =>
    have grow:∀ i≤b+1,i≤f i := by
      intro i; induction i with
      | zero=>intro _;exact Nat.zero_le _
      | succ i ih =>
        intro hi
        have hri:i≤b:=Nat.le_of_succ_le_succ hi
        have hstep:=stepGrow (hf (Nat.le_succ i)) (hn i hri)
        exact Nat.le_trans (Nat.succ_le_succ (ih (Nat.le_trans (Nat.le_succ i) hi))) hstep
    exact False.elim (Nat.not_succ_le_self b (Nat.le_trans (grow (b+1) (Nat.le_refl _)) (hb _)))

theorem firstPlateauAnti {f:Nat→Nat} (hf:Antitone f) :
    ∃ m≤f 0,f m=f (m+1) := by
  cases plateauOr (f:=f) (f 0) with
  | inl h=>exact h
  | inr hn =>
    have grow:∀ i≤f 0+1,i+f i≤f 0 := by
      intro i; induction i with
      | zero => intro _; exact (Nat.zero_add _).symm ▸ Nat.le_refl _
      | succ i ih =>
        intro hi
        have hb:i≤f 0:=Nat.le_of_succ_le_succ hi
        have hstep:=stepGrow (hf (Nat.le_succ i)) (fun e=>hn i hb e.symm)
        calc
          i.succ+f i.succ = i+(f i.succ+1) := Nat.succ_add _ _
          _ ≤ i+f i := Nat.add_le_add_left hstep _
          _ ≤ f 0 := ih (Nat.le_trans (Nat.le_succ i) hi)
    have bad := Nat.le_trans (Nat.le_add_right (f 0+1) _) (grow (f 0+1) (Nat.le_refl _))
    exact False.elim (Nat.not_succ_le_self _ bad)

theorem nat_stabilises_of_monotone {f:Nat→Nat} {b n:Nat}
    (hfmono:Monotone f) (hfb:∀ m,f m≤b)
    (hfstab:∀ m,f m=f (m+1)→f (m+1)=f (m+2)) (hbn:b≤n) : f n=f b := by
  obtain ⟨p,hp,e⟩:=firstPlateauMono hfmono hfb
  exact (tailStable hfstab e (Nat.le_trans hp hbn)).trans ((tailStable hfstab e hp).symm)

theorem nat_stabilises_of_antitone {f:Nat→Nat}
    (hfmono:Antitone f) (hfstab:∀ m,f m=f (m+1)→f (m+1)=f (m+2)) :
    ∃ n≤f 0,∀ m,n≤m→f m=f n := by
  obtain ⟨p,hp,e⟩:=firstPlateauAnti hfmono
  exact ⟨p,hp,fun m hm=>tailStable hfstab e hm⟩
end Peanlib.MonotoneResidual
