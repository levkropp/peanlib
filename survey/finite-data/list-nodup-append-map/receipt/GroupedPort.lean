import Lean.Util.CollectAxioms
import Mathlib.Data.List.Nodup
import Replay
namespace Peanlib.ScopeListSum
universe u
abbrev NEx (P : Nat  →  Prop) := (∀ x, P x  →  False)  →  False

abbrev NLe (x y : Nat) := NEx (fun k => x+k=y)

abbrev NLt (x y : Nat) := NLe x.succ y

theorem nLeIff (x y : Nat) : NLe x y ↔ x≤y := by
  constructor
  · intro h
    exact Decidable.byContradiction (fun no => h (fun _ e => no (Nat.le.intro e)))
  · intro h no
    let ⟨k,e⟩ := Nat.le.dest h
    exact no k e

theorem nLtIff (x y : Nat) : NLt x y ↔ x<y := nLeIff _ _

abbrev VecShift := ∀ n i,NLt i n → NLt (i+1) (n+1)

abbrev VecUnshift := ∀ n i,NLt (i+1) (n+1) → NLt i n

abbrev VecZero := ∀ n,NLt 0 (n+1)

abbrev SortStrict := ∀ i j:Nat,NLe i j → (i=j → False) → NLt i j

abbrev SortTrans := ∀ i j k:Nat,NLt i j → NLt j k → NLt i k

theorem rotGetMem {α:Type u} (l:List α) (i:Nat) (hi:i<l.length) : l.get ⟨i,hi⟩∈l := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>
    cases i with
    | zero=>exact .head _
    | succ i=>exact .tail _ (ih i (Nat.lt_of_succ_lt_succ hi))

theorem rotMemGet {α:Type u} {a:α} {l:List α} (h:a∈l) : ∃ i,∃ hi:i<l.length,l.get ⟨i,hi⟩=a := by
  induction h with
  | head l=>exact ⟨0,Nat.succ_pos _,rfl⟩
  | tail b h ih=>
    obtain ⟨i,hi,e⟩:=ih
    exact ⟨i+1,Nat.succ_lt_succ hi,e⟩

def _root_.List.rotGetOpt {α:Type u} : List α → Nat → Option α
  | [], _=>none
  | a::_,0=>some a
  | _::l,i+1=>List.rotGetOpt l i

theorem rotGetSome {α:Type u} (l:List α) (i:Nat) (hi:i<l.length) : l.rotGetOpt i=some (l.get ⟨i,hi⟩) := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>
    cases i with
    | zero=>rfl
    | succ i=>exact ih i (Nat.lt_of_succ_lt_succ hi)


theorem sortPairIndexPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:α → α → Prop) (l:List α) :
    List.Pairwise r l↔∀ (i j:Fin l.length),i.val<j.val → r (l.get i) (l.get j) := by
  constructor
  · intro h
    induction h with
    | nil=>intro i j h;exact False.elim (Nat.not_lt_zero _ i.isLt)
    | @cons a l hhead htail ih=>
      intro i j hij
      obtain ⟨i,hi⟩:=i
      obtain ⟨j,hj⟩:=j
      cases i with
      | zero=>cases j with
        | zero=>exact False.elim (Nat.lt_irrefl _ hij)
        | succ j=>
          have hj':j<l.length:=(nLtIff _ _).mp (unshift l.length j ((nLtIff _ _).mpr hj))
          exact hhead _ (rotGetMem l j hj')
      | succ i=>cases j with
        | zero=>exact False.elim (Nat.not_lt_zero _ hij)
        | succ j=>
          have hi':i<l.length:=(nLtIff _ _).mp (unshift l.length i ((nLtIff _ _).mpr hi))
          have hj':j<l.length:=(nLtIff _ _).mp (unshift l.length j ((nLtIff _ _).mpr hj))
          have hij':i<j:=(nLtIff _ _).mp (unshift j i ((nLtIff _ _).mpr hij))
          exact ih ⟨i,hi'⟩ ⟨j,hj'⟩ hij'
  · intro h
    induction l with
    | nil=>exact List.Pairwise.nil
    | cons a l ih=>
      apply List.Pairwise.cons
      · intro b hb
        obtain ⟨j,hj,e⟩:=rotMemGet hb
        have hj':j+1<l.length+1:=(nLtIff _ _).mp (shift l.length j ((nLtIff _ _).mpr hj))
        have h0:0<l.length+1:=(nLtIff _ _).mp (zero l.length)
        have h' := h ⟨0,h0⟩ ⟨j+1,hj'⟩ ((nLtIff _ _).mp (zero j))
        change r a (l.get ⟨j,hj⟩) at h'
        exact e ▸ h'
      · apply ih
        intro i j hij
        have hi':i.val+1<l.length+1:=(nLtIff _ _).mp (shift l.length i.val ((nLtIff _ _).mpr i.isLt))
        have hj':j.val+1<l.length+1:=(nLtIff _ _).mp (shift l.length j.val ((nLtIff _ _).mpr j.isLt))
        have h':i.val+1<j.val+1:=(nLtIff _ _).mp (shift j.val i.val ((nLtIff _ _).mpr hij))
        exact h ⟨i.val+1,hi'⟩ ⟨j.val+1,hj'⟩ h'

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u v
theorem nodupInjectivePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (l:List α) : l.Nodup ↔ Function.Injective l.get := by
  have H:=sortPairIndexPA shift unshift zero (fun a b:α=>a≠b) l
  constructor
  · intro hn i j e
    by_cases he:i.val=j.val
    · exact Fin.eq_of_val_eq he
    · cases Nat.le_total i.val j.val with
      | inl h=>exact False.elim (H.mp hn i j ((nLtIff _ _).mp (strict _ _ ((nLeIff _ _).mpr h) he)) e)
      | inr h=>exact False.elim (H.mp hn j i ((nLtIff _ _).mp (strict _ _ ((nLeIff _ _).mpr h) (fun h=>he h.symm))) e.symm)
  · intro h
    apply H.mpr
    intro i j hij e
    exact Nat.ne_of_lt hij (congrArg Fin.val (h e))
theorem nodupGetSomePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (tr:SortTrans) (l:List α) :
    l.Nodup ↔ ∀ i j:Nat,i<j  →  j<l.length  →  l.rotGetOpt i≠l.rotGetOpt j := by
  have H:=sortPairIndexPA shift unshift zero (fun a b:α=>a≠b) l
  constructor
  · intro h i j hi hj e
    have hb:i<l.length:=(nLtIff _ _).mp (tr i j l.length ((nLtIff _ _).mpr hi) ((nLtIff _ _).mpr hj))
    rw [rotGetSome l i hb,rotGetSome l j hj] at e
    exact H.mp h ⟨i,hb⟩ ⟨j,hj⟩ hi (Option.some.inj e)
  · intro h
    apply H.mpr
    intro i j hi e
    apply h i.val j.val hi j.isLt
    rw [rotGetSome l i.val i.isLt,rotGetSome l j.val j.isLt]
    exact congrArg some e
theorem nodupConsPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (a:α) (l:List α) :
    (a::l).Nodup ↔ a∉l ∧ l.Nodup := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro ha
      obtain ⟨j,hj,e⟩:=rotMemGet ha
      have h0:= (nLtIff _ _).mp (zero l.length)
      have hj' := (nLtIff _ _).mp (shift l.length j ((nLtIff _ _).mpr hj))
      exact (sortPairIndexPA shift unshift zero (fun a b:α=>a≠b) (a::l)).mp h ⟨0,h0⟩ ⟨j+1,hj'⟩ ((nLtIff _ _).mp (zero j)) e.symm
    · apply (sortPairIndexPA shift unshift zero (fun a b:α=>a≠b) l).mpr
      intro i j hij
      have hi := (nLtIff _ _).mp (shift l.length i.val ((nLtIff _ _).mpr i.isLt))
      have hj := (nLtIff _ _).mp (shift l.length j.val ((nLtIff _ _).mpr j.isLt))
      have hij':= (nLtIff _ _).mp (shift j.val i.val ((nLtIff _ _).mpr hij))
      exact (sortPairIndexPA shift unshift zero (fun a b:α=>a≠b) (a::l)).mp h ⟨i.val+1,hi⟩ ⟨j.val+1,hj⟩ hij' 
  · intro h
    have H:=sortPairIndexPA shift unshift zero (fun a b:α=>a≠b) (a::l)
    apply H.mpr
    intro i j hij
    obtain ⟨i,hi⟩ := i
    obtain ⟨j,hj⟩ := j
    cases i with
    | zero=>cases j with
      | zero=>exact False.elim (Nat.lt_irrefl _ hij)
      | succ j=>
        have hj' : j<l.length := (nLtIff _ _).mp (unshift l.length j ((nLtIff _ _).mpr hj))
        intro e
        change a=l.get ⟨j,hj'⟩ at e
        exact h.1 (e.symm ▸ rotGetMem l j hj')
    | succ i=>cases j with
      | zero=>exact False.elim (Nat.not_lt_zero _ hij)
      | succ j=>
        have hi' : i<l.length := (nLtIff _ _).mp (unshift l.length i ((nLtIff _ _).mpr hi))
        have hj' : j<l.length := (nLtIff _ _).mp (unshift l.length j ((nLtIff _ _).mpr hj))
        exact (sortPairIndexPA shift unshift zero (fun a b:α=>a≠b) l).mp h.2 ⟨i,hi'⟩ ⟨j,hj'⟩ ((nLtIff _ _).mp (unshift j i ((nLtIff _ _).mpr hij)))
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u v
theorem nodupAppendMemCF {α:Type u} (a:α) (l t:List α) : a∈l++t ↔ a∈l ∨ a∈t := by
  induction l with
  | nil=>exact ⟨Or.inr,fun h=>h.elim (fun hn=>False.elim (nomatch hn)) id⟩
  | cons b l ih=>
    constructor
    · intro h
      cases h with
      | head=>exact Or.inl (List.Mem.head _)
      | tail _ h=>cases ih.mp h with
        | inl h=>exact Or.inl (List.Mem.tail b h)
        | inr h=>exact Or.inr h
    · intro h
      cases h with
      | inl h=>cases h with
        | head=>exact List.Mem.head _
        | tail _ h=>exact List.Mem.tail b (ih.mpr (Or.inl h))
      | inr h=>exact List.Mem.tail b (ih.mpr (Or.inr h))
theorem nodupAppendPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l t:List α) :
    (l++t).Nodup ↔ l.Nodup ∧ t.Nodup ∧ List.Disjoint l t := by
  induction l with
  | nil=>exact ⟨fun h=>⟨List.Pairwise.nil,h,fun _ h _=>nomatch h⟩,fun h=>h.2.1⟩
  | cons a l ih=>
    constructor
    · intro h
      obtain ⟨na,hn⟩ := (nodupConsPA shift unshift zero a (l++t)).mp h
      obtain ⟨hl,ht,hd⟩:=ih.mp hn
      refine ⟨(nodupConsPA shift unshift zero a l).mpr ⟨fun h=>na ((nodupAppendMemCF a l t).mpr (Or.inl h)),hl⟩,ht,?_⟩
      intro x hx ht'
      cases hx with
      | head=>exact na ((nodupAppendMemCF a l t).mpr (Or.inr ht'))
      | tail _ hl'=>exact hd hl' ht'
    · intro h
      obtain ⟨na,hl⟩ := (nodupConsPA shift unshift zero a l).mp h.1
      have d:List.Disjoint l t:=fun _ ha hb=>h.2.2 (List.Mem.tail a ha) hb
      have hh:=ih.mpr ⟨hl,h.2.1,d⟩
      apply (nodupConsPA shift unshift zero a (l++t)).mpr
      refine ⟨?_,hh⟩
      intro hx
      cases (nodupAppendMemCF a l t).mp hx with
      | inl hx=>exact na hx
      | inr hx=>exact h.2.2 (List.Mem.head _) hx
theorem nodupAppendCommPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l t:List α) :
    (l++t).Nodup ↔ (t++l).Nodup := by
  constructor
  · intro h
    obtain ⟨hl,ht,hd⟩:=(nodupAppendPA shift unshift zero l t).mp h
    exact (nodupAppendPA shift unshift zero t l).mpr ⟨ht,hl,fun _ ht hl=>hd hl ht⟩
  · intro h
    obtain ⟨ht,hl,hd⟩:=(nodupAppendPA shift unshift zero t l).mp h
    exact (nodupAppendPA shift unshift zero l t).mpr ⟨hl,ht,fun _ hl ht=>hd ht hl⟩
theorem nodupMiddlePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (a:α) (l t:List α) :
    (l++a::t).Nodup ↔ (a::(l++t)).Nodup := by
  constructor
  · intro h
    obtain ⟨hl,hat,hd⟩ := (nodupAppendPA shift unshift zero l (a::t)).mp h
    obtain ⟨na,ht⟩ := (nodupConsPA shift unshift zero a t).mp hat
    apply (nodupConsPA shift unshift zero a (l++t)).mpr
    refine ⟨?_,(nodupAppendPA shift unshift zero l t).mpr ⟨hl,ht,fun x hl ht=>hd hl (List.Mem.tail a ht)⟩⟩
    intro h
    cases (nodupAppendMemCF a l t).mp h with
    | inl h=>exact hd h (List.Mem.head _)
    | inr h=>exact na h
  · intro h
    obtain ⟨na,hn⟩ := (nodupConsPA shift unshift zero a (l++t)).mp h
    obtain ⟨hl,ht,hd⟩ := (nodupAppendPA shift unshift zero l t).mp hn
    apply (nodupAppendPA shift unshift zero l (a::t)).mpr
    refine ⟨hl,(nodupConsPA shift unshift zero a t).mpr ⟨fun h=>na ((nodupAppendMemCF a l t).mpr (Or.inr h)),ht⟩,?_⟩
    intro x hl hx
    cases hx with
    | head=>exact na ((nodupAppendMemCF a l t).mpr (Or.inl hl))
    | tail _ ht=>exact hd hl ht
theorem nodupMapMemToCF {α:Type u} {β:Type v} (f:α → β) {a:α} {l:List α} (h:a∈l) : f a∈l.map f := by
  induction h with
  | head=>exact List.Mem.head _
  | tail b h ih=>exact List.Mem.tail _ ih
theorem nodupMapMemFromCF {α:Type u} {β:Type v} (f:α → β) (l:List α) (b:β) (h:b∈l.map f) : ∃ a, a∈l ∧ f a=b := by
  induction l with
  | nil=>exact nomatch h
  | cons a l ih=>cases h with
    | head=>exact ⟨a,List.Mem.head _,rfl⟩
    | tail _ h=>obtain ⟨x,hx,e⟩:=ih h;exact ⟨x,List.Mem.tail _ hx,e⟩
theorem nodupMapOfPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α → β) (l:List α) (h:(l.map f).Nodup) : l.Nodup := by
  induction l with
  | nil=>exact List.Pairwise.nil
  | cons a l ih=>
    obtain ⟨na,hn⟩ := (nodupConsPA shift unshift zero (f a) (l.map f)).mp h
    exact (nodupConsPA shift unshift zero a l).mpr ⟨fun ha=>na (nodupMapMemToCF f ha),ih hn⟩
theorem nodupMapOnPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α → β) (l:List α)
    (inj:∀ x∈l,∀ y∈l,f x=f y → x=y) (h:l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil=>exact List.Pairwise.nil
  | cons a l ih=>
    obtain ⟨na,hn⟩ := (nodupConsPA shift unshift zero a l).mp h
    apply (nodupConsPA shift unshift zero (f a) (l.map f)).mpr
    refine ⟨?_,ih (fun x hx y hy e=>inj x (List.Mem.tail _ hx) y (List.Mem.tail _ hy) e) hn⟩
    intro h
    obtain ⟨x,hx,e⟩:=nodupMapMemFromCF f l _ h
    have ex:=inj x (List.Mem.tail _ hx) a (List.Mem.head _) e
    exact na (ex ▸ hx)
theorem nodupMapInjPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α → β) (l:List α)
    (h:(l.map f).Nodup) : ∀ x∈l,∀ y∈l,f x=f y → x=y := by
  induction l with
  | nil=>intro x hx;exact nomatch hx
  | cons a l ih=>
    obtain ⟨na,hn⟩ := (nodupConsPA shift unshift zero (f a) (l.map f)).mp h
    intro x hx y hy e
    cases hx with
    | head=>cases hy with
      | head=>rfl
      | tail _ hy=>exact False.elim (na (e.symm ▸ nodupMapMemToCF f hy))
    | tail _ hx=>cases hy with
      | head=>exact False.elim (na (e ▸ nodupMapMemToCF f hx))
      | tail _ hy=>exact ih hn _ hx _ hy e
theorem nodupFilterMemCF {α:Type u} (p:α → Bool) (l:List α) (x:α) (h:x∈l.filter p) : x∈l := by
  induction l with
  | nil=>exact nomatch h
  | cons b l ih=>
    change x∈(bif p b then b::l.filter p else l.filter p) at h
    cases hb:p b with
    | false=>
      rw [hb] at h
      exact List.Mem.tail _ (ih h)
    | true=>
      rw [hb] at h
      change x∈b::l.filter p at h
      cases h with
      | head=>exact List.Mem.head _
      | tail _ h=>exact List.Mem.tail _ (ih h)
theorem nodupFilterPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (p:α → Bool) (l:List α) (h:l.Nodup) : (l.filter p).Nodup := by
  induction l with
  | nil=>exact List.Pairwise.nil
  | cons a l ih=>
    obtain ⟨na,hn⟩ := (nodupConsPA shift unshift zero a l).mp h
    change (bif p a then a::l.filter p else l.filter p).Nodup
    cases ha:p a with
    | false=>exact ih hn
    | true=>exact (nodupConsPA shift unshift zero a (l.filter p)).mpr ⟨fun h=>na (nodupFilterMemCF p l a h),ih hn⟩
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
theorem scopeExact_nodup_append_map_0 : ∀ {α:Type u} {l t:List α},(l++t).Nodup→l.Nodup := by
  intro α l t h
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n i h bad
  have zero : VecZero := by
    intro n bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n bad
  exact ((nodupAppendPA shift unshift zero l t).mp h).1

theorem scopeExact_nodup_append_map_1 : ∀ {α:Type u} {l t:List α},(l++t).Nodup→t.Nodup := by
  intro α l t h
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n i h bad
  have zero : VecZero := by
    intro n bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n bad
  exact ((nodupAppendPA shift unshift zero l t).mp h).2.1

theorem scopeExact_nodup_append_map_2 : ∀ {α:Type u} {l t:List α},(l++t).Nodup↔l.Nodup ∧ t.Nodup ∧ List.Disjoint l t := by
  intro α l t
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n i h bad
  have zero : VecZero := by
    intro n bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n bad
  exact nodupAppendPA shift unshift zero l t

theorem scopeExact_nodup_append_map_3 : ∀ {α:Type u} {l t:List α},(l++t).Nodup→List.Disjoint l t := by
  intro α l t h
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n i h bad
  have zero : VecZero := by
    intro n bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n bad
  exact ((nodupAppendPA shift unshift zero l t).mp h).2.2

theorem scopeExact_nodup_append_map_4 : ∀ {α:Type u} {l t:List α},(l++t).Nodup→List.Disjoint l t := by
  intro α l t h
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n i h bad
  have zero : VecZero := by
    intro n bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n bad
  exact ((nodupAppendPA shift unshift zero l t).mp h).2.2

theorem scopeExact_nodup_append_map_5 : ∀ {α:Type u} {l t:List α},l.Nodup→t.Nodup→List.Disjoint l t→(l++t).Nodup := by
  intro α l t hl ht hd
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n i h bad
  have zero : VecZero := by
    intro n bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n bad
  exact (nodupAppendPA shift unshift zero l t).mpr ⟨hl,ht,hd⟩

theorem scopeExact_nodup_append_map_6 : ∀ {α:Type u} {l t:List α},(l++t).Nodup↔(t++l).Nodup := by
  intro α l t
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n i h bad
  have zero : VecZero := by
    intro n bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n bad
  exact nodupAppendCommPA shift unshift zero l t

theorem scopeExact_nodup_append_map_7 : ∀ {α:Type u} {a:α} {l t:List α},(l++a::t).Nodup↔(a::(l++t)).Nodup := by
  intro α a l t
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n i h bad
  have zero : VecZero := by
    intro n bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n bad
  exact nodupMiddlePA shift unshift zero a l t

theorem scopeExact_nodup_append_map_8 : ∀ {α:Type u} {β:Type v} (f:α→β) {l:List α},(l.map f).Nodup→l.Nodup := by
  intro α β f l h
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n i h bad
  have zero : VecZero := by
    intro n bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n bad
  exact nodupMapOfPA shift unshift zero f l h

theorem scopeExact_nodup_append_map_9 : ∀ {α:Type u} {β:Type v} {l:List α} {f:α→β},(∀ x∈l,∀ y∈l,f x=f y→x=y)→l.Nodup→(l.map f).Nodup := by
  intro α β l f inj h
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n i h bad
  have zero : VecZero := by
    intro n bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n bad
  exact nodupMapOnPA shift unshift zero f l inj h

theorem scopeExact_nodup_append_map_10 : ∀ {α:Type u} {β:Type v} {f:α→β} {l:List α},(l.map f).Nodup→∀ ⦃x:α⦄,x∈l→∀ ⦃y:α⦄,y∈l→f x=f y→x=y := by
  intro α β f l h x hx y hy e
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n i h bad
  have zero : VecZero := by
    intro n bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n bad
  exact nodupMapInjPA shift unshift zero f l h x hx y hy e

theorem scopeExact_nodup_append_map_11 : ∀ {α:Type u} {β:Type v} {f:α→β} {l:List α},l.Nodup→((l.map f).Nodup↔∀ x∈l,∀ y∈l,f x=f y→x=y) := by
  intro α β f l h
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n i h bad
  have zero : VecZero := by
    intro n bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n bad
  exact ⟨nodupMapInjPA shift unshift zero f l,fun inj=>nodupMapOnPA shift unshift zero f l inj h⟩

theorem scopeExact_nodup_append_map_12 : ∀ {α:Type u} {β:Type v} {l:List α} {f:α→β},Function.Injective f→l.Nodup→(l.map f).Nodup := by
  intro α β l f hf h
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n i h bad
  have zero : VecZero := by
    intro n bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n bad
  exact nodupMapOnPA shift unshift zero f l (fun x hx y hy e=>hf e) h

theorem scopeExact_nodup_append_map_13 : ∀ {α:Type u} {β:Type v} {f:α→β} {l:List α},Function.Injective f→((l.map f).Nodup↔l.Nodup) := by
  intro α β f l hf
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n i h bad
  have zero : VecZero := by
    intro n bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n bad
  exact ⟨nodupMapOfPA shift unshift zero f l,fun h=>nodupMapOnPA shift unshift zero f l (fun x hx y hy e=>hf e) h⟩

theorem scopeExact_nodup_append_map_14 : ∀ {α:Type u} (p:α→Bool) {l:List α},l.Nodup→(l.filter p).Nodup := by
  intro α p l h
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n i h bad
  have zero : VecZero := by
    intro n bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n bad
  exact nodupFilterPA shift unshift zero p l h

theorem scopeExact_nodup_append_map_15 : ∀ {α:Type u} (a:α),([a]:List α).Nodup := by
  intro α a
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n i h bad
  have zero : VecZero := by
    intro n bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n bad
  exact (nodupConsPA shift unshift zero a []).mpr ⟨fun h=>(nomatch h),List.Pairwise.nil⟩

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_append_map_0
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_append_map_1
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_append_map_2
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_append_map_3
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_append_map_4
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_append_map_5
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_append_map_6
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_append_map_7
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_append_map_8
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_append_map_9
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_append_map_10
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_append_map_11
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_append_map_12
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_append_map_13
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_append_map_14
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_append_map_15

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Nodup.of_append_left
  let proof := `Peanlib.ScopeListSum.scopeExact_nodup_append_map_0
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_append_map_0

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Nodup.of_append_right
  let proof := `Peanlib.ScopeListSum.scopeExact_nodup_append_map_1
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_append_map_1

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.nodup_append'
  let proof := `Peanlib.ScopeListSum.scopeExact_nodup_append_map_2
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_append_map_2

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.disjoint_of_nodup_append
  let proof := `Peanlib.ScopeListSum.scopeExact_nodup_append_map_3
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_append_map_3

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Nodup.disjoint
  let proof := `Peanlib.ScopeListSum.scopeExact_nodup_append_map_4
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_append_map_4

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Nodup.append
  let proof := `Peanlib.ScopeListSum.scopeExact_nodup_append_map_5
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_append_map_5

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.nodup_append_comm
  let proof := `Peanlib.ScopeListSum.scopeExact_nodup_append_map_6
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_append_map_6

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.nodup_middle
  let proof := `Peanlib.ScopeListSum.scopeExact_nodup_append_map_7
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_append_map_7

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Nodup.of_map
  let proof := `Peanlib.ScopeListSum.scopeExact_nodup_append_map_8
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_append_map_8

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Nodup.map_on
  let proof := `Peanlib.ScopeListSum.scopeExact_nodup_append_map_9
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_append_map_9

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.inj_on_of_nodup_map
  let proof := `Peanlib.ScopeListSum.scopeExact_nodup_append_map_10
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_append_map_10

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.nodup_map_iff_inj_on
  let proof := `Peanlib.ScopeListSum.scopeExact_nodup_append_map_11
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_append_map_11

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Nodup.map
  let proof := `Peanlib.ScopeListSum.scopeExact_nodup_append_map_12
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_append_map_12

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.nodup_map_iff
  let proof := `Peanlib.ScopeListSum.scopeExact_nodup_append_map_13
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_append_map_13

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Nodup.filter
  let proof := `Peanlib.ScopeListSum.scopeExact_nodup_append_map_14
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_append_map_14

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.nodup_singleton
  let proof := `Peanlib.ScopeListSum.scopeExact_nodup_append_map_15
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_append_map_15
