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
universe u
theorem nodupElemConsCF {α:Type u} [BEq α] (a b:α) (l:List α) : List.elem a (b::l)=((a==b)||List.elem a l) := by
  change (match a==b with | true=>true | false=>List.elem a l)=_
  cases h:a==b <;> rfl
theorem nodupElemIffCF {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l:List α) : List.elem a l=true ↔ a∈l := by
  induction l with
  | nil=>exact ⟨fun h=>Bool.noConfusion h,fun h=>nomatch h⟩
  | cons b l ih=>
    rw [nodupElemConsCF]
    cases e:a==b with
    | true=>exact ⟨fun _=>(eq_of_beq e).symm ▸ List.Mem.head l,fun _=>rfl⟩
    | false=>
      constructor
      · intro h;exact List.Mem.tail _ (ih.mp h)
      · intro h
        cases h with
        | head=>exact False.elim (Bool.noConfusion (e.symm.trans (beq_self_eq_true a)))
        | tail _ h=>exact ih.mpr h
theorem nodupInsertPA {α:Type u} [BEq α] [LawfulBEq α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (a:α) (l:List α) (h:l.Nodup) : (l.insert a).Nodup := by
  change (if List.elem a l then l else a::l).Nodup
  by_cases e:List.elem a l
  · rw [if_pos e];exact h
  · rw [if_neg e];exact (nodupConsPA shift unshift zero a l).mpr ⟨fun hm=>e ((nodupElemIffCF a l).mpr hm),h⟩
theorem nodupUnionPA {α:Type u} [BEq α] [LawfulBEq α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l t:List α) (h:t.Nodup) : (l.union t).Nodup := by
  induction l with
  | nil=>exact h
  | cons a l ih=>exact nodupInsertPA shift unshift zero a (l.union t) ih
theorem nodupFindIndexPA {α:Type u} [BEq α] [LawfulBEq α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (h:l.Nodup)
    (i:Nat) (hi:i<l.length) (k:Nat) : List.findIdx.go (fun x=>x==l.get ⟨i,hi⟩) l k=k+i := by
  induction l generalizing i k with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>
    obtain ⟨na,hn⟩:=(nodupConsPA shift unshift zero a l).mp h
    cases i with
    | zero=>
      change (bif a==a then k else List.findIdx.go (fun x=>x==a) l (k+1))=k+0
      rw [beq_self_eq_true];rfl
    | succ i=>
      have hj:i<l.length:=(nLtIff _ _).mp (unshift l.length i ((nLtIff _ _).mpr hi))
      change (bif a==l.get ⟨i,hj⟩ then k else List.findIdx.go (fun x=>x==l.get ⟨i,hj⟩) l (k+1))=k+(i+1)
      cases e:a==l.get ⟨i,hj⟩ with
      | true=>exact False.elim (na ((eq_of_beq e).symm ▸ rotGetMem l i hj))
      | false=>exact (ih hn i hj (k+1)).trans ((Nat.add_assoc k 1 i).trans (congrArg (Nat.add k) (Nat.add_comm 1 i)))
theorem nodupIdxOfPA {α:Type u} [BEq α] [LawfulBEq α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (h:l.Nodup) (i:Fin l.length) :
    List.idxOf (l.get i) l=i.val := (nodupFindIndexPA shift unshift zero l h i.val i.isLt 0).trans (Nat.zero_add _)
theorem nodupFilterConsCF {α:Type u} (p:α → Bool) (a:α) (l:List α) : (a::l).filter p = bif p a then a::l.filter p else l.filter p := rfl
theorem nodupFilterConformCF {α:Type u} (p q:α → Bool) (l:List α) (h:∀ a∈l,p a=q a) : l.filter p=l.filter q := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    rw [nodupFilterConsCF,nodupFilterConsCF,h a (List.Mem.head _),ih (fun b hb=>h b (List.Mem.tail _ hb))]
theorem nodupFilterAllCF {α:Type u} (p:α → Bool) (l:List α) (h:∀ a∈l,p a=true) :l.filter p=l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    rw [nodupFilterConsCF,h a (List.Mem.head _)]
    exact congrArg (List.cons a) (ih (fun b hb=>h b (List.Mem.tail _ hb)))
theorem nodupFilterComposeCF {α:Type u} (p q:α → Bool) (l:List α) : (l.filter q).filter p=l.filter (fun a=>q a && p a) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    rw [nodupFilterConsCF,nodupFilterConsCF]
    cases e:q a with
    | false=>exact ih
    | true=>
      change (a::l.filter q).filter p=(bif p a then a::l.filter (fun a=>q a && p a) else l.filter (fun a=>q a && p a))
      rw [nodupFilterConsCF,ih]
theorem nodupEraseAbsentCF {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l:List α) (h:a∉l) : l.erase a=l := by
  induction l with
  | nil=>rfl
  | cons b l ih=>
    rw [nodupEraseConsCF]
    cases e:b==a with
    | true=>exact False.elim (h ((eq_of_beq e) ▸ List.Mem.head l))
    | false=>exact congrArg (List.cons b) (ih (fun ha=>h (List.Mem.tail _ ha)))
theorem nodupEraseFilterPA {α:Type u} [BEq α] [LawfulBEq α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (a:α) (l:List α) (h:l.Nodup) :
    l.erase a=l.filter (fun x=> !(x==a)) := by
  induction l with
  | nil=>rfl
  | cons b l ih=>
    obtain ⟨na,hn⟩:=(nodupConsPA shift unshift zero b l).mp h
    rw [nodupEraseConsCF,nodupFilterConsCF]
    cases e:b==a with
    | false=>exact congrArg (List.cons b) (ih hn)
    | true=>
      symm
      apply nodupFilterAllCF
      intro x hx
      cases ee:x==a with
      | true=>exact False.elim (na ((eq_of_beq e).symm ▸ (eq_of_beq ee ▸ hx)))
      | false=>rfl
theorem nodupDiffConsCF {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l t:List α) : l.diff (a::t)=(l.erase a).diff t := by
  change (if List.elem a l then (l.erase a).diff t else l.diff t)=_
  by_cases e:List.elem a l
  · rw [if_pos e]
  · rw [if_neg e,nodupEraseAbsentCF a l (fun h=>e ((nodupElemIffCF a l).mpr h))]
theorem nodupDiffFilterPA {α:Type u} [BEq α] [LawfulBEq α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l t:List α) (h:l.Nodup) :
    l.diff t=l.filter (fun x=> !(List.elem x t)) := by
  induction t generalizing l with
  | nil=>symm;exact nodupFilterAllCF _ _ (fun a h=>rfl)
  | cons a t ih=>
    rw [nodupDiffConsCF,ih _ (nodupErasePA shift unshift zero a l h),nodupEraseFilterPA shift unshift zero a l h,nodupFilterComposeCF]
    apply nodupFilterConformCF
    intro x hx
    rw [nodupElemConsCF]
    cases e:x==a <;> cases f:List.elem x t <;> rfl
theorem nodupFilterMemFullCF {α:Type u} (p:α → Bool) (l:List α) (a:α) : a∈l.filter p↔a∈l ∧ p a=true := by
  induction l with
  | nil=>exact ⟨fun h=>(nomatch h),fun h=>nomatch h.1⟩
  | cons b l ih=>
    rw [nodupFilterConsCF]
    cases e:p b with
    | false=>
      constructor
      · intro h;exact ⟨List.Mem.tail _ (ih.mp h).1,(ih.mp h).2⟩
      · intro h
        cases h.1 with
        | head=>exact False.elim (Bool.noConfusion (e.symm.trans h.2))
        | tail _ h'=>exact ih.mpr ⟨h',h.2⟩
    | true=>
      constructor
      · intro h
        change a∈b::l.filter p at h
        cases h with
        | head=>exact ⟨List.Mem.head _,e⟩
        | tail _ h=>exact ⟨List.Mem.tail _ (ih.mp h).1,(ih.mp h).2⟩
      · intro h
        change a∈b::l.filter p
        cases h.1 with
        | head=>exact List.Mem.head _
        | tail _ h'=>exact List.Mem.tail _ (ih.mpr ⟨h',h.2⟩)
theorem nodupDiffMemPA {α:Type u} [BEq α] [LawfulBEq α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l t:List α) (a:α) (h:l.Nodup) :
    a∈l.diff t↔a∈l ∧ a∉t := by
  rw [nodupDiffFilterPA shift unshift zero l t h]
  constructor
  · intro h
    obtain ⟨ha,he⟩:=(nodupFilterMemFullCF _ _ _).mp h
    exact ⟨ha,fun ht=>by rw [(nodupElemIffCF a t).mpr ht] at he;exact Bool.noConfusion he⟩
  · intro h
    apply (nodupFilterMemFullCF _ _ _).mpr
    refine ⟨h.1,?_⟩
    cases e:List.elem a t with
    | false=>rfl
    | true=>exact False.elim (h.2 ((nodupElemIffCF a t).mp e))
theorem nodupTakeMemCF {α:Type u} (l:List α) (n:Nat) (a:α) (h:a∈l.take n) : a∈l := by
  induction l generalizing n with
  | nil=>cases n <;> exact nomatch h
  | cons b l ih=>cases n with
    | zero=>exact nomatch h
    | succ n=>
      change a∈b::l.take n at h
      cases h with
      | head=>exact List.Mem.head _
      | tail _ h=>exact List.Mem.tail _ (ih n h)
theorem nodupFilterNoneCF {α:Type u} (l:List α) : l.filter (fun _=>false)=[] := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact ih
theorem nodupTakeFilterPA {α:Type u} [BEq α] [LawfulBEq α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (n:Nat) (h:l.Nodup) :
    l.take n=l.filter (fun a=>List.elem a (l.take n)) := by
  induction l generalizing n with
  | nil=>cases n <;> rfl
  | cons b l ih=>
    cases n with
    | zero=>exact (nodupFilterNoneCF (b::l)).symm
    | succ n=>
      obtain ⟨na,hn⟩:=(nodupConsPA shift unshift zero b l).mp h
      change b::l.take n=(b::l).filter (fun a=>List.elem a (b::l.take n))
      rw [nodupFilterConsCF]
      rw [nodupElemConsCF,beq_self_eq_true]
      change b::l.take n=b::l.filter (fun a=>List.elem a (b::l.take n))
      apply congrArg (List.cons b)
      exact (ih n hn).trans (nodupFilterConformCF _ _ l (fun a ha=>by
        rw [nodupElemConsCF]
        cases e:a==b with
        | true=>exact False.elim (na ((eq_of_beq e) ▸ ha))
        | false=>rfl))
def nodupMemDecCF {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l:List α) : Decidable (a∈l) :=
  @decidable_of_decidable_of_iff (List.elem a l=true) (a∈l) (instDecidableEqBool _ _) (nodupElemIffCF a l)
def nodupNotMemBoolCF {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l:List α) : Bool :=
  @decide (a∉l) (@instDecidableNot (a∈l) (nodupMemDecCF a l))
theorem nodupNotMemBoolValueCF {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l:List α) : nodupNotMemBoolCF a l = !(List.elem a l) := by
  unfold nodupNotMemBoolCF
  cases h:nodupMemDecCF a l with
  | isTrue ha=>
    rw [(nodupElemIffCF a l).mpr ha]
    rfl
  | isFalse ha=>
    cases e:List.elem a l with
    | false=>rfl
    | true=>exact False.elim (ha ((nodupElemIffCF a l).mp e))
theorem nodupDiffFilterExactPA {α:Type u} [BEq α] [LawfulBEq α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l t:List α) (h:l.Nodup) :
    l.diff t=l.filter (fun x=>nodupNotMemBoolCF x t) :=
  (nodupDiffFilterPA shift unshift zero l t h).trans (nodupFilterConformCF _ _ l (fun a _ha=>(nodupNotMemBoolValueCF a t).symm))
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
theorem scopeExact_nodup_setops_0 : ∀ {α:Type u} {l:List α} {a:α} [BEq α] [LawfulBEq α],l.Nodup→(l.insert a).Nodup := by
  intro α l a beq lawful h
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
  exact nodupInsertPA shift unshift zero a l h

theorem scopeExact_nodup_setops_1 : ∀ {α:Type u} {t:List α} [BEq α] [LawfulBEq α] (l:List α),t.Nodup→(l.union t).Nodup := by
  intro α t beq lawful l h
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
  exact nodupUnionPA shift unshift zero l t h

theorem scopeExact_nodup_setops_2 : ∀ {α:Type u} {l:List α} [BEq α] (t:List α),l.Nodup→(l.inter t).Nodup := by
  intro α l beq t h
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
  exact nodupFilterPA shift unshift zero (fun x=>List.elem x t) l h

theorem scopeExact_nodup_setops_3 : ∀ {α:Type u} [BEq α] [LawfulBEq α] {l:List α},l.Nodup→∀ i:Fin l.length,List.idxOf (l.get i) l=i.val := by
  intro α beq lawful l h i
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
  exact nodupIdxOfPA shift unshift zero l h i

theorem scopeExact_nodup_setops_4 : ∀ {α:Type u} [BEq α] [LawfulBEq α] {l t:List α},l.Nodup→l.diff t=l.filter (fun x=>nodupNotMemBoolCF x t) := by
  intro α beq lawful l t h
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
  exact nodupDiffFilterExactPA shift unshift zero l t h

theorem scopeExact_nodup_setops_5 : ∀ {α:Type u} [BEq α] [LawfulBEq α] {l t:List α},l.Nodup→l.diff t=l.filter (fun x=>nodupNotMemBoolCF x t) := by
  intro α beq lawful l t h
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
  exact nodupDiffFilterExactPA shift unshift zero l t h

theorem scopeExact_nodup_setops_6 : ∀ {α:Type u} {l t:List α} {a:α} [BEq α] [LawfulBEq α],l.Nodup→(a∈l.diff t↔a∈l ∧ a∉t) := by
  intro α l t a beq lawful h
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
  exact nodupDiffMemPA shift unshift zero l t a h

theorem scopeExact_nodup_setops_7 : ∀ {α:Type u} {l t:List α} {a:α} [BEq α] [LawfulBEq α],l.Nodup→(a∈l.diff t↔a∈l ∧ a∉t) := by
  intro α l t a beq lawful h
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
  exact nodupDiffMemPA shift unshift zero l t a h

theorem scopeExact_nodup_setops_8 : ∀ {α:Type u} [BEq α] [LawfulBEq α] {l:List α} {n:Nat},l.Nodup→l.take n=l.filter (fun a=>List.elem a (l.take n)) := by
  intro α beq lawful l n h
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
  exact nodupTakeFilterPA shift unshift zero l n h

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_setops_0
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_setops_1
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_setops_2
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_setops_3
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_setops_4
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_setops_5
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_setops_6
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_setops_7
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_setops_8

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Nodup.insert
  let proof := `Peanlib.ScopeListSum.scopeExact_nodup_setops_0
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
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_setops_0

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Nodup.union
  let proof := `Peanlib.ScopeListSum.scopeExact_nodup_setops_1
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
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_setops_1

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Nodup.inter
  let proof := `Peanlib.ScopeListSum.scopeExact_nodup_setops_2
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
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_setops_2

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.get_idxOf
  let proof := `Peanlib.ScopeListSum.scopeExact_nodup_setops_3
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
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_setops_3

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Nodup.sdiff_eq_filter
  let proof := `Peanlib.ScopeListSum.scopeExact_nodup_setops_4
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
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_setops_4

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Nodup.diff_eq_filter
  let proof := `Peanlib.ScopeListSum.scopeExact_nodup_setops_5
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
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_setops_5

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Nodup.mem_sdiff_iff
  let proof := `Peanlib.ScopeListSum.scopeExact_nodup_setops_6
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
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_setops_6

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Nodup.mem_diff_iff
  let proof := `Peanlib.ScopeListSum.scopeExact_nodup_setops_7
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
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_setops_7

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Nodup.take_eq_filter_mem
  let proof := `Peanlib.ScopeListSum.scopeExact_nodup_setops_8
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
#print axioms Peanlib.ScopeListSum.scopeExact_nodup_setops_8
