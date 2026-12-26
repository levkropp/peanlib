import Lean.Elab.Command
import LTEPrimeView
import Mathlib.NumberTheory.Padics.PadicVal.Basic
namespace Peanlib.ValRange
open Peanlib.Compare Peanlib.ValuationView

def dvdModClean (m n : Nat) : m∣n ↔ n%m=0 := Peanlib.Compare.dvdMod m n
def cleanDvdDec (m n : Nat) : Decidable (m∣n) := decidable_of_decidable_of_iff (dvdModClean m n).symm

def divList (n : Nat) : List Nat := (List.range' 1 (n+1-1)).filter (fun d=>@decide (d∣n) (cleanDvdDec d n))
def powList (p n : Nat) : List Nat := (List.map (Nat.pow p) (List.range (Peanlib.ValuationView.padicValNat p n+1))).dedup
def powListPos (p n : Nat) : List Nat := (List.map (fun k=>Nat.pow p (k+1)) (List.range (Peanlib.ValuationView.padicValNat p n))).dedup

theorem rangeMem (start len i : Nat) : (i ∈ List.range' start len) ↔ (start ≤ i ∧ i < start+len) := by
  induction len generalizing start with
  | zero =>
    constructor
    · intro h; cases h
    · intro h; exact False.elim (Nat.not_lt_of_ge h.1 h.2)
  | succ len ih =>
    change (i ∈ start :: List.range' (start+1) len) ↔ (start ≤ i ∧ i < start+len.succ)
    have es : (start+1)+len=start+len.succ := (Nat.succ_add start len).trans (Nat.add_succ start len).symm
    constructor
    · intro h; cases h with
      | head =>
        exact ⟨Nat.le_refl _,Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le len)) i)⟩
      | tail _ h =>
        have hh := (ih (start+1)).mp h
        exact ⟨Nat.le_trans (Nat.le_succ start) hh.1,es ▸ hh.2⟩
    · intro h
      by_cases e : i=start
      · subst i; exact .head _
      · exact .tail _ ((ih (start+1)).mpr ⟨Nat.lt_of_le_of_ne h.1 (fun he=>e he.symm),es.symm ▸ h.2⟩)

def divNatFilter (n : Nat) (l : List Nat) : List Nat :=
  l.filter (fun d=>@decide (d∣n) (cleanDvdDec d n))

theorem divNatFilterStep (n a : Nat) (l : List Nat) :
    divNatFilter n (a::l)=(match @decide (a∣n) (cleanDvdDec a n) with
      | false => divNatFilter n l
      | true => a::divNatFilter n l) := by
  let : Decidable (a∣n) := cleanDvdDec a n
  by_cases h:a∣n
  · have e : @decide (a∣n) (cleanDvdDec a n)=true := decide_eq_true h
    calc
      divNatFilter n (a::l)=a::divNatFilter n l := List.filter_cons_of_pos e
      _ = _ := by rw [e]
  · have e : @decide (a∣n) (cleanDvdDec a n)=false := decide_eq_false h
    calc
      divNatFilter n (a::l)=divNatFilter n l := List.filter_cons_of_neg (fun ht=>Bool.noConfusion (e.symm.trans ht))
      _ = _ := by rw [e]

theorem divNatFilterMem (n : Nat) (l : List Nat) (d : Nat) :
    d∈divNatFilter n l ↔ d∈l ∧ d∣n := by
  induction l with
  | nil =>
    constructor
    · intro h; cases h
    · intro h; cases h.1
  | cons a l ih =>
    rw [divNatFilterStep]
    let : Decidable (a∣n) := cleanDvdDec a n
    by_cases ha : a∣n
    · rw [show @decide (a∣n) (cleanDvdDec a n)=true from decide_eq_true ha]
      constructor
      · intro h
        cases h with
        | head => exact ⟨List.Mem.head _,ha⟩
        | tail _ h =>
          have m := ih.mp h
          exact ⟨List.Mem.tail a m.1,m.2⟩
      · intro h
        have hd := h.2
        cases h.1 with
        | head => exact List.Mem.head _
        | tail _ h => exact List.Mem.tail a (ih.mpr ⟨h,hd⟩)
    · rw [show @decide (a∣n) (cleanDvdDec a n)=false from decide_eq_false ha]
      constructor
      · intro h
        have m := ih.mp h
        exact ⟨List.Mem.tail a m.1,m.2⟩
      · intro h
        have hd := h.2
        cases h.1 with
        | head => exact False.elim (ha hd)
        | tail _ h => exact ih.mpr ⟨h,hd⟩


theorem dedupForward (p : Nat) (l : List Nat) : p∈l.dedup → p∈l := by
  induction l with
  | nil => exact id
  | cons a l ih =>
    change p∈(if ∀ y∈l.dedup,a≠y then a::l.dedup else l.dedup) → p∈a::l
    split
    · intro hm; cases hm with
      | head => exact .head _
      | tail _ ht => exact .tail a (ih ht)
    · intro hm; exact .tail a (ih hm)

theorem mapForward (f : Nat → Nat) (l : List Nat) (z : Nat) (h : z∈l.map f) :
    ∃ k, k∈l ∧ f k=z := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    cases h with
    | head => exact ⟨a,.head _,rfl⟩
    | tail _ ht =>
      obtain ⟨k,hk,e⟩ := ih ht
      exact ⟨k,.tail a hk,e⟩

theorem rangeLoopForward (n : Nat) (acc : List Nat) (k : Nat)
    (h : k∈List.range.loop n acc) : k<n ∨ k∈acc := by
  induction n generalizing acc with
  | zero => exact .inr h
  | succ n ih =>
    cases ih (n::acc) h with
    | inl ht => exact .inl (Nat.lt_trans ht (Nat.lt_succ_self _))
    | inr hm =>
      cases hm with
      | head => exact .inl (Nat.lt_succ_self _)
      | tail _ ht => exact .inr ht

theorem rangeForward (n k : Nat) (h : k∈List.range n) : k<n := by
  cases rangeLoopForward n [] k h with
  | inl h => exact h
  | inr h => cases h

def memDec (k : Nat) : (l : List Nat) → Decidable (k∈l)
  | [] => isFalse (fun h => nomatch h)
  | a::l => match Nat.decEq k a, memDec k l with
    | isTrue e,_ => isTrue (e.symm ▸ List.Mem.head l)
    | _,isTrue h => isTrue (.tail a h)
    | isFalse n,isFalse h => isFalse (fun m => match m with | .head _ => n rfl | .tail _ t => h t)

theorem divMember {d n : Nat} (hz : n≠0) (h : d∣n) : d∈divList n := by
  have e : n+1-1=n := Nat.succ_sub_one _
  unfold divList
  rw [e]
  apply (divNatFilterMem n (List.range' 1 n) d).mpr
  refine ⟨(rangeMem 1 n d).mpr ⟨?_,?_⟩,h⟩
  · cases d with
    | zero => obtain ⟨q,eq⟩:=h; exact False.elim (hz (eq.trans (Nat.zero_mul q)))
    | succ d => exact Nat.succ_le_succ (Nat.zero_le _)
  · rw [Nat.one_add]; exact Nat.lt_succ_of_le (dvdSmaller h hz)

theorem eraseBackward {t : Nat} (l : List Nat) (ne : t≠1) (h : t∈l) : t∈l.erase 1 := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    by_cases ha : a=1
    · subst a
      change t∈(if 1 == 1 then l else 1::l.erase 1)
      change t∈l
      cases h with
      | head => exact False.elim (ne rfl)
      | tail _ ht => exact ht
    · change t∈(match a == 1 with | true => l | false => a::l.erase 1)
      have he : (a == 1)=false := by
        cases a with
        | zero => rfl
        | succ a => cases a with
          | zero => exact False.elim (ha rfl)
          | succ a => rfl
      rw [he]
      cases h with
      | head => exact .head _
      | tail _ ht => exact .tail a (ih ht)

abbrev PowTotal := ∀ a n, nEx (nTrace (fun _ x => x*a) n)
abbrev DvdLaw := ∀ p n e, nVal p n e→nle 1 e→nDvd p n
abbrev RangeLaw := ∀ p n e k z, nVal p n e→nle k e→nTrace (fun _ x=>x*p) k z→nDvd z n
abbrev PosLaw := ∀ p n e k z : Nat, nPair (nle 2 p) (∀ d,nDvd d p→(d=1→False)→d=p)→nVal p n e→nle k.succ e→nTrace (fun _ x=>x*p) k.succ z→nPair (nDvd z n) (nPair (n≠0) (z≠1))
abbrev Bundle := nPair PowTotal (nPair DvdLaw (nPair RangeLaw PosLaw))

theorem dvdOneOf (laws : Bundle) {p n : Nat} (h : 1≤Peanlib.ValuationView.padicValNat p n) : p∣n := by
  letI := cleanDvdDec p n
  apply Decidable.byContradiction; intro deny
  apply laws; intro total rest; apply rest; intro l _
  exact deny ((nDvdIff _ _).mp (l p n _ ((nValIff total p n _).mpr rfl) ((nleIff _ _).mpr h)))

theorem powRangeOf (laws : Bundle) {p n : Nat} (hn : n≠0) :
    ∀ ⦃t⦄, t∈powList p n → t∈divList n := by
  intro t ht
  letI := memDec t (divList n)
  obtain ⟨k,hk,e⟩ := mapForward (Nat.pow p) _ t (dedupForward _ _ ht)
  have bound := Nat.le_of_lt_succ (rangeForward _ _ hk)
  apply Decidable.byContradiction; intro deny
  apply laws; intro total rest; apply rest; intro _ rest; apply rest; intro l _
  exact deny (divMember hn ((nDvdIff _ _).mp (l p n _ k t ((nValIff total p n _).mpr rfl) ((nleIff _ _).mpr bound) ((nPowerIff total p k t).mpr e.symm))))

theorem powRangePosOf (laws : Bundle) {p n : Nat} [hp : Fact (Peanlib.MathlibView.prime p)] :
    ∀ ⦃t⦄, t∈powListPos p n → t∈(divList n).erase 1 := by
  intro t ht
  letI := memDec t ((divList n).erase 1)
  obtain ⟨k,hk,e⟩ := mapForward (fun k=>Nat.pow p (k+1)) _ t (dedupForward _ _ ht)
  have bound := rangeForward _ _ hk
  apply Decidable.byContradiction; intro deny
  apply laws; intro total rest; apply rest; intro _ rest; apply rest; intro _ l
  have prime := (nPrimeIff p).mpr ((Peanlib.MathlibView.primeIff p).mpr hp.out)
  apply l p n _ k t prime ((nValIff total p n _).mpr rfl) ((nleIff _ _).mpr bound) ((nPowerIff total p k.succ t).mpr e.symm)
  intro hd rest; apply rest; intro hn ht
  exact deny (eraseBackward _ ht (divMember hn ((nDvdIff _ _).mp hd)))

end Peanlib.ValRange
#print axioms Peanlib.ValRange.dvdOneOf
#print axioms Peanlib.ValRange.powRangeOf
#print axioms Peanlib.ValRange.powRangePosOf

#print axioms Peanlib.ValRange.eraseBackward
#print axioms Peanlib.ValRange.powListPos
#print axioms Peanlib.ValRange.memDec
#print axioms eq_of_beq
#print axioms Nat.eq_of_beq_eq_true
