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
universe u v
theorem nodupPairwiseIrreflPA {α:Type u} {r:α → α → Prop} [Std.Irrefl r] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (h:l.Pairwise r) : l.Nodup := by
  apply (sortPairIndexPA shift unshift zero (fun a b:α=>a≠b) l).mpr
  intro i j hij e
  have hr: r (l.get i) (l.get j):=(sortPairIndexPA shift unshift zero r l).mp h i j hij
  exact irrefl_of r (l.get j) (e ▸ hr)
theorem nodupPairwiseFromPA {α:Type u} {r:α → α → Prop} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (h:l.Nodup)
    (hr:∀ a∈l,∀ b∈l,a≠b → r a b) : l.Pairwise r := by
  apply (sortPairIndexPA shift unshift zero r l).mpr
  intro i j hij
  exact hr _ (rotGetMem l i.val i.isLt) _ (rotGetMem l j.val j.isLt) ((sortPairIndexPA shift unshift zero (fun a b:α=>a≠b) l).mp h i j hij)
theorem nodupTailPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (h:l.Nodup) : l.tail.Nodup := by
  cases l with
  | nil=>exact List.Pairwise.nil
  | cons a l=>exact ((nodupConsPA shift unshift zero a l).mp h).2
theorem nodupConcatEqCF {α:Type u} (l:List α) (a:α) : l.concat a=l++[a] := by
  induction l with
  | nil=>rfl
  | cons b l ih=>exact congrArg (List.cons b) ih
theorem nodupConcatPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (a:α) :
    (l.concat a).Nodup ↔ a∉l ∧ l.Nodup := by
  rw [nodupConcatEqCF]
  constructor
  · intro h
    obtain ⟨hl,_,hd⟩:=(nodupAppendPA shift unshift zero l [a]).mp h
    exact ⟨fun ha=>hd ha (List.Mem.head _),hl⟩
  · intro h
    apply (nodupAppendPA shift unshift zero l [a]).mpr
    refine ⟨h.2,(nodupConsPA shift unshift zero a []).mpr ⟨fun ha=>(nomatch ha),List.Pairwise.nil⟩,?_⟩
    intro x hx hy
    cases hy with
    | head=>exact h.1 hx
    | tail _ ht=>exact nomatch ht
theorem nodupReverseAuxPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l t:List α) :
    (l.reverseAux t).Nodup ↔ (l++t).Nodup := by
  induction l generalizing t with
  | nil=>exact Iff.rfl
  | cons a l ih=>
    change (l.reverseAux (a::t)).Nodup ↔ (a::(l++t)).Nodup
    exact (ih (a::t)).trans (nodupMiddlePA shift unshift zero a l t)
theorem nodupAppendNilCF {α:Type u} (l:List α) : l++[]=l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg (List.cons a) ih
theorem nodupReversePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) : l.reverse.Nodup ↔ l.Nodup := by
  exact (nodupReverseAuxPA shift unshift zero l []).trans (Iff.intro (fun h=>nodupAppendNilCF l ▸ h) (fun h=>(nodupAppendNilCF l).symm ▸ h))
theorem nodupEraseConsCF {α:Type u} [BEq α] (a b:α) (l:List α) :
    (b::l).erase a = bif b==a then l else b::l.erase a := by
  change (match b==a with | true=>l | false=>b::l.erase a)=_
  cases h:b==a <;> rfl
theorem nodupEraseMemCF {α:Type u} [BEq α] (a b:α) (l:List α) (h:b∈l.erase a) : b∈l := by
  induction l with
  | nil=>exact nomatch h
  | cons x l ih=>
    rw [nodupEraseConsCF] at h
    cases e:x==a with
    | true=>rw [e] at h;exact List.Mem.tail _ h
    | false=>
      rw [e] at h
      change b∈x::l.erase a at h
      cases h with
      | head=>exact List.Mem.head _
      | tail _ h=>exact List.Mem.tail _ (ih h)
theorem nodupErasePA {α:Type u} [BEq α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (a:α) (l:List α) (h:l.Nodup) : (l.erase a).Nodup := by
  induction l with
  | nil=>exact List.Pairwise.nil
  | cons b l ih=>
    obtain ⟨na,hn⟩:=(nodupConsPA shift unshift zero b l).mp h
    rw [nodupEraseConsCF]
    cases e:b==a with
    | true=>exact hn
    | false=>exact (nodupConsPA shift unshift zero b (l.erase a)).mpr ⟨fun ha=>na (nodupEraseMemCF a b l ha),ih hn⟩
theorem nodupEraseGetPA {α:Type u} [BEq α] [LawfulBEq α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α)
    (h:l.Nodup) (i:Nat) (hi:i<l.length) : l.erase (l.get ⟨i,hi⟩)=l.eraseIdx i := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>
    obtain ⟨na,hn⟩:=(nodupConsPA shift unshift zero a l).mp h
    cases i with
    | zero=>
      change (a::l).erase a=l
      rw [nodupEraseConsCF,beq_self_eq_true]
      rfl
    | succ i=>
      have hj:i<l.length:=(nLtIff _ _).mp (unshift l.length i ((nLtIff _ _).mpr hi))
      change (a::l).erase (l.get ⟨i,hj⟩)=a::l.eraseIdx i
      rw [nodupEraseConsCF]
      cases e:a==l.get ⟨i,hj⟩ with
      | true=>exact False.elim (na ((eq_of_beq e).symm ▸ rotGetMem l i hj))
      | false=>exact congrArg (List.cons a) (ih hn i hj)
theorem nodupDiffPA {α:Type u} [BEq α] [LawfulBEq α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l t:List α) (h:l.Nodup) : (l.diff t).Nodup := by
  induction t generalizing l with
  | nil=>exact h
  | cons a t ih=>
    change (if l.elem a then (l.erase a).diff t else l.diff t).Nodup
    by_cases e:l.elem a
    · rw [if_pos e];exact ih _ (nodupErasePA shift unshift zero a l h)
    · rw [if_neg e];exact ih _ h

theorem nodupSetMemCF {α:Type u} (l:List α) (n:Nat) (a b:α) (h:b∈l.set n a) : b∈l ∨ b=a := by
  induction l generalizing n with
  | nil=>exact nomatch h
  | cons x l ih=>cases n with
    | zero=>
      change b∈a::l at h
      cases h with
      | head=>exact Or.inr rfl
      | tail _ h=>exact Or.inl (List.Mem.tail _ h)
    | succ n=>
      change b∈x::l.set n a at h
      cases h with
      | head=>exact Or.inl (List.Mem.head _)
      | tail _ h=>cases ih n h with
        | inl h=>exact Or.inl (List.Mem.tail _ h)
        | inr h=>exact Or.inr h
theorem nodupSetPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (n:Nat) (a:α) (h:l.Nodup) (na:a∉l) : (l.set n a).Nodup := by
  induction l generalizing n with
  | nil=>exact List.Pairwise.nil
  | cons b l ih=>
    obtain ⟨nb,hn⟩:=(nodupConsPA shift unshift zero b l).mp h
    have na' : a∉l:=fun e=>na (List.Mem.tail _ e)
    cases n with
    | zero=>exact (nodupConsPA shift unshift zero a l).mpr ⟨na',hn⟩
    | succ n=>
      change (b::l.set n a).Nodup
      apply (nodupConsPA shift unshift zero b (l.set n a)).mpr
      refine ⟨?_,ih n hn na'⟩
      intro hm
      cases nodupSetMemCF l n a b hm with
      | inl h=>exact nb h
      | inr h=>exact na (h ▸ List.Mem.head l)
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u v
theorem nodupFlattenMemCF {α:Type u} (L:List (List α)) (a:α) : a∈L.flatten ↔ ∃ l, l∈L ∧ a∈l := by
  induction L with
  | nil=>exact ⟨fun h=>(nomatch h),fun ⟨l,h,_⟩=>(nomatch h)⟩
  | cons l L ih=>
    change a∈l++L.flatten ↔ _
    constructor
    · intro h
      cases (nodupAppendMemCF a l L.flatten).mp h with
      | inl h=>exact ⟨l,List.Mem.head _,h⟩
      | inr h=>obtain ⟨t,ht,h⟩:=ih.mp h;exact ⟨t,List.Mem.tail _ ht,h⟩
    · intro h
      obtain ⟨t,ht,ha⟩:=h
      cases ht with
      | head=>exact (nodupAppendMemCF a l L.flatten).mpr (Or.inl ha)
      | tail _ ht=>exact (nodupAppendMemCF a l L.flatten).mpr (Or.inr (ih.mpr ⟨t,ht,ha⟩))
theorem nodupFlattenPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (L:List (List α)) :
    L.flatten.Nodup ↔ (∀ l∈L,l.Nodup) ∧ List.Pairwise List.Disjoint L := by
  induction L with
  | nil=>exact ⟨fun _=>⟨fun _ h=>(nomatch h),List.Pairwise.nil⟩,fun _=>List.Pairwise.nil⟩
  | cons l L ih=>
    change (l++L.flatten).Nodup ↔ _
    constructor
    · intro h
      obtain ⟨hl,hL,hd⟩:=(nodupAppendPA shift unshift zero l L.flatten).mp h
      obtain ⟨hLn,hLp⟩:=ih.mp hL
      constructor
      · intro t ht
        cases ht with
        | head=>exact hl
        | tail _ ht=>exact hLn _ ht
      · exact List.Pairwise.cons (fun t ht a ha hb=>hd ha ((nodupFlattenMemCF L a).mpr ⟨t,ht,hb⟩)) hLp
    · intro h
      cases h.2 with
      | cons hhead htail=>
        refine (nodupAppendPA shift unshift zero l L.flatten).mpr ⟨h.1 l (List.Mem.head _),ih.mpr ⟨fun t ht=>h.1 t (List.Mem.tail _ ht),htail⟩,?_⟩
        intro a ha hb
        obtain ⟨t,ht,hb⟩:=(nodupFlattenMemCF L a).mp hb
        exact hhead t ht ha hb
theorem nodupMapPairwiseCF {α:Type u} {β:Type v} (r:β → β → Prop) (f:α → β) (l:List α) :
    (l.map f).Pairwise r ↔ l.Pairwise (fun a b=>r (f a) (f b)) := by
  induction l with
  | nil=>exact ⟨fun _=>List.Pairwise.nil,fun _=>List.Pairwise.nil⟩
  | cons a l ih=>
    constructor
    · intro h
      cases h with
      | cons hh ht=>exact List.Pairwise.cons (fun b hb=>hh _ (nodupMapMemToCF f hb)) (ih.mp ht)
    · intro h
      cases h with
      | cons hh ht=>
        apply List.Pairwise.cons _ (ih.mpr ht)
        intro x hx
        obtain ⟨b,hb,e⟩:=nodupMapMemFromCF f l x hx
        exact e ▸ hh b hb
theorem nodupFlatMapPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α → List β) (l:List α) :
    (l.flatMap f).Nodup ↔ (∀ x∈l,(f x).Nodup) ∧ List.Pairwise (fun a b=>List.Disjoint (f a) (f b)) l := by
  change (l.map f).flatten.Nodup ↔ _
  have h:=nodupFlattenPA shift unshift zero (l.map f)
  constructor
  · intro g
    obtain ⟨gn,gp⟩:=h.mp g
    exact ⟨fun x hx=>gn _ (nodupMapMemToCF f hx),(nodupMapPairwiseCF List.Disjoint f l).mp gp⟩
  · intro g
    apply h.mpr
    refine ⟨?_,(nodupMapPairwiseCF List.Disjoint f l).mpr g.2⟩
    intro t ht
    obtain ⟨x,hx,e⟩:=nodupMapMemFromCF f l t ht
    exact e ▸ g.1 x hx
theorem nodupProductPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (t:List β) (hl:l.Nodup) (ht:t.Nodup) :
    (l.product t).Nodup := by
  change (l.flatMap (fun a=>t.map (fun b=>(a,b)))).Nodup
  apply (nodupFlatMapPA shift unshift zero (fun a=>t.map (fun b=>(a,b))) l).mpr
  constructor
  · intro a ha
    exact nodupMapOnPA shift unshift zero (fun b=>(a,b)) t (fun x hx y hy e=>congrArg Prod.snd e) ht
  · apply nodupPairwiseFromPA shift unshift zero l hl
    intro a ha b hb ne x xa xb
    obtain ⟨i,hi,e⟩:=nodupMapMemFromCF (fun y=>(a,y)) t x xa
    obtain ⟨j,hj,f⟩:=nodupMapMemFromCF (fun y=>(b,y)) t x xb
    exact ne (congrArg Prod.fst (e.trans f.symm))
theorem nodupFilterMapMemCF {α:Type u} {β:Type v} (f:α → Option β) (l:List α) (b:β) (h:b∈l.filterMap f) : ∃ a,a∈l ∧ b∈f a := by
  induction l with
  | nil=>exact nomatch h
  | cons a l ih=>
    change b∈(match f a with | none=>l.filterMap f | some x=>x::l.filterMap f) at h
    cases e:f a with
    | none=>
      rw [e] at h
      obtain ⟨x,hx,hm⟩:=ih h
      exact ⟨x,List.Mem.tail _ hx,hm⟩
    | some x=>
      rw [e] at h
      change b∈x::l.filterMap f at h
      cases h with
      | head=>exact ⟨a,List.Mem.head _,e ▸ rfl⟩
      | tail _ h=>obtain ⟨y,hy,hm⟩:=ih h;exact ⟨y,List.Mem.tail _ hy,hm⟩
theorem nodupFilterMapPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α → Option β) (l:List α)
    (inj:∀ a a' b,b∈f a → b∈f a' → a=a') (h:l.Nodup) : (l.filterMap f).Nodup := by
  induction l with
  | nil=>exact List.Pairwise.nil
  | cons a l ih=>
    obtain ⟨hn,hl⟩:=(nodupConsPA shift unshift zero a l).mp h
    change (match f a with | none=>l.filterMap f | some x=>x::l.filterMap f).Nodup
    cases e:f a with
    | none=>exact ih hl
    | some x=>
      apply (nodupConsPA shift unshift zero x (l.filterMap f)).mpr
      refine ⟨?_,ih hl⟩
      intro hx
      obtain ⟨b,hb,hm⟩:=nodupFilterMapMemCF f l x hx
      have hx' : x∈f a:=by rw [e];rfl
      exact hn ((inj b a x hm hx') ▸ hb)
theorem nodupSigmaPA {α:Type u} {σ:α → Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (t:∀ a,List (σ a)) (hl:l.Nodup) (ht:∀ a,(t a).Nodup) :
    (l.sigma t).Nodup := by
  change (l.flatMap (fun a=>(t a).map (Sigma.mk a))).Nodup
  apply (nodupFlatMapPA shift unshift zero (fun a=>(t a).map (Sigma.mk a)) l).mpr
  constructor
  · intro a ha
    exact nodupMapOnPA shift unshift zero (Sigma.mk a) (t a) (fun x hx y hy e=>eq_of_heq (Sigma.mk.inj e).2) (ht a)
  · apply nodupPairwiseFromPA shift unshift zero l hl
    intro a ha b hb ne x xa xb
    obtain ⟨i,hi,e⟩:=nodupMapMemFromCF (Sigma.mk a) (t a) x xa
    obtain ⟨j,hj,f⟩:=nodupMapMemFromCF (Sigma.mk b) (t b) x xb
    exact ne (congrArg Sigma.fst (e.trans f.symm))
theorem nodupPmapMemCF {α:Type u} {β:Type v} {P:α → Prop} (f:∀ a,P a → β) (l:List α) (H:∀ a,a∈l → P a) (b:β) (h:b∈l.pmap f H) : ∃ a,∃ ha:a∈l,f a (H a ha)=b := by
  induction l with
  | nil=>exact nomatch h
  | cons a l ih=>
    change b∈f a (H a (List.Mem.head _))::l.pmap f (fun a h=>H a (List.Mem.tail _ h)) at h
    cases h with
    | head=>exact ⟨a,List.Mem.head _,rfl⟩
    | tail _ h=>
      obtain ⟨x,hx,e⟩:=ih _ h
      exact ⟨x,List.Mem.tail _ hx,e⟩
theorem nodupPmapPA {α:Type u} {β:Type v} {P:α → Prop} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:∀ a,P a → β) (l:List α) (H:∀ a,a∈l → P a)
    (inj:∀ a ha b hb,f a ha=f b hb → a=b) (h:l.Nodup) : (l.pmap f H).Nodup := by
  induction l with
  | nil=>exact List.Pairwise.nil
  | cons a l ih=>
    obtain ⟨na,hl⟩:=(nodupConsPA shift unshift zero a l).mp h
    change (f a (H a (List.Mem.head _))::l.pmap f (fun a h=>H a (List.Mem.tail _ h))).Nodup
    apply (nodupConsPA shift unshift zero _ _).mpr
    refine ⟨?_,ih _ hl⟩
    intro hm
    obtain ⟨b,hb,e⟩:=nodupPmapMemCF f l (fun a h=>H a (List.Mem.tail _ h)) _ hm
    exact na ((inj b _ a _ e) ▸ hb)
theorem nodupAttachMapCF {α:Type u} {P:α → Prop} (l:List α) (H:∀ a,a∈l → P a) :
    ((l.pmap (fun a h=>(⟨a,h⟩:Subtype P)) H).map Subtype.val)=l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg (List.cons a) (ih _)
theorem nodupAttachPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) : l.attach.Nodup ↔ l.Nodup := by
  change (l.pmap (fun a h=>(⟨a,h⟩:{x // x∈l})) (fun a h=>h)).Nodup ↔ l.Nodup
  constructor
  · intro h
    have hm:=nodupMapOnPA shift unshift zero (fun x:{x // x∈l}=>x.val) _ (fun x hx y hy e=>Subtype.ext e) h
    exact nodupAttachMapCF l (fun a h=>h) ▸ hm
  · intro h
    exact nodupPmapPA shift unshift zero (fun a ha=>(⟨a,ha⟩:{x // x∈l})) l (fun a h=>h) (fun a ha b hb e=>congrArg Subtype.val e) h
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
theorem scopeExact_nodup_nested_0 : ∀ {α:Type u} {L:List (List α)},L.flatten.Nodup↔(∀ l∈L,l.Nodup) ∧ List.Pairwise List.Disjoint L := by
  intro α L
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
  exact nodupFlattenPA shift unshift zero L

theorem scopeExact_nodup_nested_1 : ∀ {α:Type u} {β:Type v} {l:List α} {f:α→List β},(l.flatMap f).Nodup↔(∀ x∈l,(f x).Nodup) ∧ List.Pairwise (fun a b=>List.Disjoint (f a) (f b)) l := by
  intro α β l f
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
  exact nodupFlatMapPA shift unshift zero f l

theorem scopeExact_nodup_nested_2 : ∀ {α:Type u} {β:Type v} {l:List α} {t:List β},l.Nodup→t.Nodup→(l.product t).Nodup := by
  intro α β l t hl ht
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
  exact nodupProductPA shift unshift zero l t hl ht

theorem scopeExact_nodup_nested_3 : ∀ {α:Type u} {l:List α} {σ:α→Type v} {t:∀ a,List (σ a)},l.Nodup→(∀ a,(t a).Nodup)→(l.sigma t).Nodup := by
  intro α l σ t hl ht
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
  exact nodupSigmaPA shift unshift zero l t hl ht

theorem scopeExact_nodup_nested_4 : ∀ {α:Type u} {β:Type v} {l:List α} {f:α→Option β},(∀ a a' b,b∈f a→b∈f a'→a=a')→l.Nodup→(l.filterMap f).Nodup := by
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
  exact nodupFilterMapPA shift unshift zero f l inj h

theorem scopeExact_nodup_nested_5 : ∀ {α:Type u} {β:Type v} {P:α→Prop} {f:∀ a,P a→β} {l:List α} {H:∀ a,a∈l→P a},(∀ a ha b hb,f a ha=f b hb→a=b)→l.Nodup→(l.pmap f H).Nodup := by
  intro α β P f l H inj h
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
  exact nodupPmapPA shift unshift zero f l H inj h

theorem scopeExact_nodup_nested_6 : ∀ {α:Type u} {l:List α},l.attach.Nodup↔l.Nodup := by
  intro α l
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
  exact nodupAttachPA shift unshift zero l

theorem scopeExact_nodup_nested_7 : ∀ {α:Type u} {l:List α},l.Nodup→l.attach.Nodup := by
  intro α l h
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
  exact (nodupAttachPA shift unshift zero l).mpr h

theorem scopeExact_nodup_nested_8 : ∀ {α:Type u} {l:List α},l.attach.Nodup→l.Nodup := by
  intro α l h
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
  exact (nodupAttachPA shift unshift zero l).mp h

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_nested_0
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_nested_1
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_nested_2
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_nested_3
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_nested_4
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_nested_5
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_nested_6
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_nested_7
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_nested_8

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.nodup_flatten
  let proof := `Peanlib.ScopeListSum.scopeExact_nodup_nested_0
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
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_nested_0

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.nodup_flatMap
  let proof := `Peanlib.ScopeListSum.scopeExact_nodup_nested_1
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
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_nested_1

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Nodup.product
  let proof := `Peanlib.ScopeListSum.scopeExact_nodup_nested_2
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
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_nested_2

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Nodup.sigma
  let proof := `Peanlib.ScopeListSum.scopeExact_nodup_nested_3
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
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_nested_3

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Nodup.filterMap
  let proof := `Peanlib.ScopeListSum.scopeExact_nodup_nested_4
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
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_nested_4

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Nodup.pmap
  let proof := `Peanlib.ScopeListSum.scopeExact_nodup_nested_5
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
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_nested_5

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.nodup_attach
  let proof := `Peanlib.ScopeListSum.scopeExact_nodup_nested_6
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
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_nested_6

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Nodup.attach
  let proof := `Peanlib.ScopeListSum.scopeExact_nodup_nested_7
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
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_nested_7

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Nodup.of_attach
  let proof := `Peanlib.ScopeListSum.scopeExact_nodup_nested_8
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
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_nested_8
