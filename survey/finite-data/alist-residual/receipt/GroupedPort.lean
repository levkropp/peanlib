import Lean.Util.CollectAxioms
import Mathlib.Data.List.Sigma
import Mathlib.Data.List.AList
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Lookmap
import Replay
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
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
abbrev BasicLEShift := ∀ n m:Nat,NLe n m → NLe (n+1) (m+1)
abbrev BasicLEUnshift := ∀ n m:Nat,NLe (n+1) (m+1) → NLe n m
theorem basicLengthPosPA {α:Type u} (zero:VecZero) (l:List α) (h:l≠[]) : 0<l.length := by
  cases l with
  | nil=>exact False.elim (h rfl)
  | cons a l=>exact (nLtIff _ _).mp (zero l.length)
theorem basicMemGetPA {α:Type u} (shift:VecShift) (zero:VecZero) {a:α} {l:List α} (h:a∈l) : ∃ i:Fin l.length,l.get i=a := by
  induction h with
  | head l=>exact ⟨⟨0,(nLtIff _ _).mp (zero l.length)⟩,rfl⟩
  | tail b h ih=>
    obtain ⟨i,e⟩:=ih
    exact ⟨⟨i.val+1,(nLtIff _ _).mp (shift _ _ ((nLtIff _ _).mpr i.isLt))⟩,e⟩
theorem basicGetMemPA {α:Type u} (unshift:VecUnshift) (l:List α) (i:Fin l.length) : l.get i∈l := by
  induction l with
  | nil=>exact False.elim (Nat.not_lt_zero _ i.isLt)
  | cons a l ih=>
    obtain ⟨i,h⟩:=i
    cases i with
    | zero=>exact List.Mem.head _
    | succ i=>exact List.Mem.tail _ (ih ⟨i,(nLtIff _ _).mp (unshift l.length i ((nLtIff _ _).mpr h))⟩)
theorem basicExistsGetPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (p:α → Prop) :
    (∃ a,a∈l ∧ p a)↔∃ i:Fin l.length,p (l.get i) := by
  constructor
  · intro h;obtain ⟨a,ha,hp⟩:=h
    obtain ⟨i,e⟩:=basicMemGetPA shift zero ha
    exact ⟨i,e.symm ▸ hp⟩
  · intro h;obtain ⟨i,hp⟩:=h
    exact ⟨l.get i,basicGetMemPA unshift l i,hp⟩
theorem basicForallGetPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (p:α → Prop) :
    (∀ a∈l,p a)↔∀ i:Fin l.length,p (l.get i) := by
  constructor
  · intro h i;exact h _ (basicGetMemPA unshift l i)
  · intro h a ha;obtain ⟨i,e⟩:=basicMemGetPA shift zero ha;exact e ▸ h i
theorem basicGetSurjPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) :
    Function.Surjective l.get↔∀ a:α,a∈l := by
  constructor
  · intro h a;obtain ⟨i,e⟩:=h a;exact e ▸ basicGetMemPA unshift l i
  · intro h a;exact basicMemGetPA shift zero (h a)
theorem basicOptSomePA {α:Type u} (shift:VecShift) (zero:VecZero) (l:List α) (n:Nat) (a:α) (h:l.rotGetOpt n=some a) :
    ∃ hn:n<l.length,l.get ⟨n,hn⟩=a := by
  induction l generalizing n with
  | nil=>exact nomatch h
  | cons b l ih=>cases n with
    | zero=>exact ⟨(nLtIff _ _).mp (zero l.length),Option.some.inj h⟩
    | succ n=>
      obtain ⟨hn,e⟩:=ih n h
      exact ⟨(nLtIff _ _).mp (shift l.length n ((nLtIff _ _).mpr hn)),e⟩
theorem basicOptEndPA {α:Type u} (shift:VecShift) (zero:VecZero) (l:List α) : l.rotGetOpt l.length=none := by
  cases e:l.rotGetOpt l.length with
  | none=>rfl
  | some a=>
    obtain ⟨hn,_⟩:= basicOptSomePA shift zero l l.length a e
    exact False.elim (Nat.lt_irrefl _ hn)
theorem basicOptSurjPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) :
    Function.Surjective l.rotGetOpt↔∀ a:α,a∈l := by
  constructor
  · intro h a
    obtain ⟨n,e⟩:=h (some a)
    obtain ⟨hn,v⟩:=basicOptSomePA shift zero l n a e
    exact v ▸ basicGetMemPA unshift l ⟨n,hn⟩
  · intro h o
    cases o with
    | none=>exact ⟨l.length,basicOptEndPA shift zero l⟩
    | some a=>
      obtain ⟨i,e⟩:=basicMemGetPA shift zero (h a)
      exact ⟨i.val,(rotGetSome l i.val i.isLt).trans (congrArg some e)⟩
theorem basicGetTailPA {α:Type u} (shift:VecShift) (l:List α) (i:Nat) (hi:i<l.tail.length) (hj:i+1<l.length) : l.tail.get ⟨i,hi⟩=l.get ⟨i+1,hj⟩ := by
  cases l with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l=>
    have hj':i+1<(a::l).length := (nLtIff _ _).mp (shift l.length i ((nLtIff _ _).mpr hi))
    exact (rfl : l.get ⟨i,hi⟩=(a::l).get ⟨i+1,hj'⟩)
theorem basicGetMemTailPA {α:Type u} (unshift:VecUnshift) (l:List α) (i:Nat) (ne:i≠0) (hi:i<l.length) : l.get ⟨i,hi⟩∈l.tail := by
  cases l with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l=>cases i with
    | zero=>exact False.elim (ne rfl)
    | succ i=>exact basicGetMemPA unshift l ⟨i,(nLtIff _ _).mp (unshift l.length i ((nLtIff _ _).mpr hi))⟩
theorem basicMapLengthCF {α:Type u} {β:Type v} (f:α → β) (l:List α) : (l.map f).length=l.length := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg Nat.succ ih
theorem basicMapReadPA {α:Type u} {β:Type v} (unshift:VecUnshift) (f:α → β) (l:List α) (i:Nat) (h:i<l.length) (hm:i<(l.map f).length) : f (l.get ⟨i,h⟩)=(l.map f).get ⟨i,hm⟩ := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>cases i with
    | zero=>rfl
    | succ i=>
      have h':i<l.length:=(nLtIff _ _).mp (unshift l.length i ((nLtIff _ _).mpr h))
      have hm':i<(l.map f).length:=(nLtIff _ _).mp (unshift (l.map f).length i ((nLtIff _ _).mpr hm))
      exact ih i h' hm'
theorem basicExtGetPA {α:Type u} (shift:VecShift) (zero:VecZero) (l t:List α) (e:l.length=t.length)
    (h:∀ i (hi:i<l.length) (hj:i<t.length),l.get ⟨i,hi⟩=t.get ⟨i,hj⟩) : l=t := by
  induction l generalizing t with
  | nil=>cases t with | nil=>rfl | cons b t=>exact nomatch e
  | cons a l ih=>cases t with
    | nil=>exact nomatch e
    | cons b t=>
      have hh:=h 0 ((nLtIff _ _).mp (zero l.length)) ((nLtIff _ _).mp (zero t.length))
      change a=b at hh
      cases hh
      apply congrArg (List.cons a)
      exact ih t (Nat.succ.inj e) (fun i hi hj=>h (i+1) ((nLtIff _ _).mp (shift l.length i ((nLtIff _ _).mpr hi))) ((nLtIff _ _).mp (shift t.length i ((nLtIff _ _).mpr hj))))
theorem basicMaxSuccPA (s:BasicLEShift) (u:BasicLEUnshift) (n m:Nat) : max (n+1) (m+1)=max n m+1 := by
  rw [Nat.max_def (n:=n+1) (m:=m+1),Nat.max_def (n:=n) (m:=m)]
  by_cases h:n≤m
  · rw [if_pos h,if_pos ((nLeIff _ _).mp (s n m ((nLeIff _ _).mpr h)))]
  · rw [if_neg h,if_neg (fun h'=>h ((nLeIff _ _).mp (u n m ((nLeIff _ _).mpr h'))))]
theorem basicMaxLELeftCF (n m:Nat) : n≤max n m := by
  rw [Nat.max_def]
  by_cases h:n≤m
  · rw [if_pos h];exact h
  · rw [if_neg h]
theorem basicMaxLERightCF (n m:Nat) : m≤max n m := by
  rw [Nat.max_def]
  by_cases h:n≤m
  · rw [if_pos h]
  · rw [if_neg h]
    exact (Nat.le_total n m).elim (fun e=>False.elim (h e)) id
theorem basicExtOptPA {α:Type u} (shift:VecShift) (zero:VecZero) (s:BasicLEShift) (u:BasicLEUnshift) (l t:List α)
    (h:∀ i, i<max l.length t.length → l.rotGetOpt i=t.rotGetOpt i) : l=t := by
  induction l generalizing t with
  | nil=>cases t with
    | nil=>rfl
    | cons b t=>
      have e:=h 0 (Nat.lt_of_lt_of_le ((nLtIff _ _).mp (zero t.length)) (basicMaxLERightCF 0 (t.length+1)))
      exact nomatch e
  | cons a l ih=>cases t with
    | nil=>
      have e:=h 0 (Nat.lt_of_lt_of_le ((nLtIff _ _).mp (zero l.length)) (basicMaxLELeftCF (l.length+1) 0))
      exact nomatch e
    | cons b t=>
      have e:=h 0 (Nat.lt_of_lt_of_le ((nLtIff _ _).mp (zero l.length)) (basicMaxLELeftCF (l.length+1) (t.length+1)))
      have e':a=b:=Option.some.inj e
      cases e'
      apply congrArg (List.cons a)
      apply ih t
      intro i hi
      have h':i+1<max (l.length+1) (t.length+1):=by
        rw [basicMaxSuccPA s u]
        exact (nLtIff _ _).mp (shift _ _ ((nLtIff _ _).mpr hi))
      exact h (i+1) h'
theorem basicOptGetProofCF {α:Type u} (l:List α) (i:Fin l.length) : (l.rotGetOpt i.val).isSome=true := by rw [rotGetSome l i.val i.isLt];rfl
theorem basicOptionSomeGetCF {α:Type u} (o:Option α) (h:o.isSome=true) : o=some (o.get h) := by
  cases o with
  | none=>exact Bool.noConfusion h
  | some a=>rfl
theorem basicOptGetPA {α:Type u} (shift:VecShift) (zero:VecZero) (l:List α) (i:Fin l.length) :
    l.get i=(l.rotGetOpt i.val).get (basicOptGetProofCF l i) := by
  have e:=basicOptionSomeGetCF (l.rotGetOpt i.val) (basicOptGetProofCF l i)
  obtain ⟨hi,he⟩:=basicOptSomePA shift zero l i.val _ e
  exact he
theorem basicLengthOnePA {α:Type u} (zero:VecZero) (shift:VecShift) (l:List α) (h:l.length=1) :
    l=[l.get ⟨0,show 0<l.length from h.symm ▸ (nLtIff _ _).mp (zero 0)⟩] := by
  cases l with
  | nil=>exact nomatch h
  | cons a l=>cases l with
    | nil=>rfl
    | cons b t=>
      have h':1<(a::b::t).length := (nLtIff _ _).mp (shift (t.length+1) 0 (zero t.length))
      exact False.elim (Nat.lt_irrefl 1 (h ▸ h'))
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u v
theorem basicNonemptyLenCF {α:Type u} (l:List α) (h:l≠[]) : 0<l.length := by
  cases l with | nil=>exact False.elim (h rfl) | cons a l=>exact Nat.succ_pos _
theorem basicLastBoundCF {α:Type u} (l:List α) (h:l≠[]) : l.length-1<l.length := by
  cases l with | nil=>exact False.elim (h rfl) | cons a l=>exact Nat.lt_succ_self _
theorem basicLastNeCF {α:Type u} (l:List α) (h:l.length-1<l.length) : l≠[] := fun e=>Nat.not_lt_zero _ (e ▸ h)
theorem basicLastReadPA {α:Type u} (unshift:VecUnshift) (l:List α) (h:l.length-1<l.length) : l.get ⟨l.length-1,h⟩=l.getLast (basicLastNeCF l h) := by
  induction l with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>cases l with
    | nil=>rfl
    | cons b l=>
      have h':(b::l).length-1<(b::l).length:=(nLtIff _ _).mp (unshift (l.length+1) l.length ((nLtIff _ _).mpr h))
      exact ih h'
theorem basicLastOptCF {α:Type u} (l:List α) (h:l≠[]) : l.getLast?=some (l.getLast h) := by
  cases l with | nil=>exact False.elim (h rfl) | cons a l=>rfl
theorem basicLastOptReadPA {α:Type u} (unshift:VecUnshift) (l:List α) (h:l≠[]) : l.getLast?=l.rotGetOpt (l.length-1) := by
  have hi:=basicLastBoundCF l h
  exact (basicLastOptCF l h).trans ((congrArg some (basicLastReadPA unshift l hi).symm).trans (rotGetSome l _ hi).symm)
theorem basicHeadReadPA {α:Type u} (zero:VecZero) (l:List α) (h:l≠[]) : l.head h=l.get ⟨0,basicNonemptyLenCF l h⟩ := by
  have hi:=basicLengthPosPA zero l h
  cases l with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l=>rfl
theorem basicSetLengthCF {α:Type u} (l:List α) (i:Nat) (a:α) : (l.set i a).length=l.length := by
  induction l generalizing i with
  | nil=>cases i <;> rfl
  | cons b l ih=>cases i with
    | zero=>rfl
    | succ i=>exact congrArg Nat.succ (ih i)
theorem basicSetReadPA {α:Type u} (unshift:VecUnshift) (l:List α) (i j:Nat) (h:i≠j) (a:α) (hj:j<(l.set i a).length) :
    (l.set i a).get ⟨j,hj⟩=l.get ⟨j,basicSetLengthCF l i a ▸ hj⟩ := by
  induction l generalizing i j with
  | nil=>exact False.elim (Nat.not_lt_zero _ (basicSetLengthCF [] i a ▸ hj))
  | cons b l ih=>cases i with
    | zero=>cases j with
      | zero=>exact False.elim (h rfl)
      | succ j=>rfl
    | succ i=>cases j with
      | zero=>rfl
      | succ j=>
        have hj':j<(l.set i a).length:=(nLtIff _ _).mp (unshift (l.set i a).length j ((nLtIff _ _).mpr hj))
        exact ih i j (fun e=>h (congrArg Nat.succ e)) hj'
theorem basicPmapLengthCF {α:Type u} {β:Type v} {P:α → Prop} (f:∀ a,P a → β) (l:List α) (H:∀ a,a∈l → P a) : (l.pmap f H).length=l.length := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg Nat.succ (ih _)
theorem basicAttachLenCF {α:Type u} (l:List α) : l.attach.length=l.length := basicPmapLengthCF (fun a h=>(⟨a,h⟩:{x // x∈l})) l (fun _ h=>h)
theorem basicPmapValReadPA {α:Type u} {P:α → Prop} (unshift:VecUnshift) (l:List α) (H:∀ a,a∈l → P a) (i:Nat)
    (hi:i<(l.pmap (fun a h=>(⟨a,h⟩:Subtype P)) H).length) (hj:i<l.length) : ((l.pmap (fun a h=>(⟨a,h⟩:Subtype P)) H).get ⟨i,hi⟩).val=l.get ⟨i,hj⟩ := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hj)
  | cons a l ih=>cases i with
    | zero=>rfl
    | succ i=>
      have hi':i<(l.pmap (fun a h=>(⟨a,h⟩:Subtype P)) (fun a h=>H a (List.Mem.tail _ h))).length := (nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hi))
      have hj':i<l.length:=(nLtIff _ _).mp (unshift l.length i ((nLtIff _ _).mpr hj))
      exact ih _ i hi' hj'
theorem basicAttachReadPA {α:Type u} (unshift:VecUnshift) (l:List α) (i:Fin l.attach.length) : (l.attach.get i).val=l.get ⟨i.val,basicAttachLenCF l ▸ i.isLt⟩ :=
  basicPmapValReadPA unshift l (fun _ h=>h) i.val i.isLt (basicAttachLenCF l ▸ i.isLt)
theorem basicLastOptExactPA {α:Type u} (unshift:VecUnshift) (l:List α) (h:l≠[]) : l.getLast?=some (l.getLast h) :=
  (basicLastOptReadPA unshift l h).trans ((rotGetSome l _ (basicLastBoundCF l h)).trans (congrArg some (basicLastReadPA unshift l (basicLastBoundCF l h))))
theorem basicLastOptMemPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (a:α) (h:a∈l.getLast?) : ∃ hn:l≠[],a=l.getLast hn := by
  cases l with
  | nil=>exact nomatch h
  | cons b l=>
    have hn:b::l≠[]:=fun h=>nomatch h
    have he : (b::l).getLast?=some a:=h
    have e: (b::l).rotGetOpt ((b::l).length-1)=some a:=(basicLastOptReadPA unshift (b::l) hn).symm.trans he
    obtain ⟨hi,hr⟩:=basicOptSomePA shift zero (b::l) _ a e
    exact ⟨hn,hr.symm.trans (basicLastReadPA unshift (b::l) hi)⟩
theorem basicLastOptConsPA {α:Type u} (unshift:VecUnshift) (l:List α) (x y:α) (h:x∈l.getLast?) : x∈(y::l).getLast? := by
  cases l with
  | nil=>exact nomatch h
  | cons a l=>
    have hn:a::l≠[]:=fun h=>nomatch h
    have hn':y::a::l≠[]:=fun h=>nomatch h
    have e: (y::a::l).getLast?=(a::l).getLast?:=
      (basicLastOptReadPA unshift (y::a::l) hn').trans (basicLastOptReadPA unshift (a::l) hn).symm
    exact e.symm ▸ h
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u
theorem rotAppendNil {α:Type u} (l:List α) : l++[]=l := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih

theorem rotAppendAssoc {α:Type u} (l r t:List α) : (l++r)++t=l++(r++t) := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih

theorem rotReverseAux {α:Type u} (l r t:List α) : l.reverseAux (r++t)=l.reverseAux r++t := by
  induction l generalizing r with | nil=>rfl | cons a l ih=>exact ih (a::r)

theorem rotReverseCons {α:Type u} (a:α) (l:List α) : (a::l).reverse=l.reverse++[a] := rotReverseAux l [] [a]

theorem rotAppendLen {α:Type u} (l r:List α) : (l++r).length=l.length+r.length := by
  induction l with
  | nil=>exact (Nat.zero_add _).symm
  | cons a l ih=>exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

theorem rotGetAppendLeft {α:Type u} (l r:List α) (i:Nat) (h:i<l.length) : (l++r).rotGetOpt i=l.rotGetOpt i := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>
    cases i with
    | zero=>rfl
    | succ i=>exact ih i (Nat.lt_of_succ_lt_succ h)

theorem rotGetAppendAt {α:Type u} (l r:List α) (j:Nat) : (l++r).rotGetOpt (l.length+j)=r.rotGetOpt j := by
  induction l with
  | nil=>change r.rotGetOpt (0+j)=r.rotGetOpt j; rw [Nat.zero_add]
  | cons a l ih=>
    change (a::(l++r)).rotGetOpt (l.length.succ+j)=r.rotGetOpt j
    rw [Nat.succ_add]
    exact ih

theorem undo (x z : Nat) : x+z-x=z := by
  induction x with
  | zero => exact Nat.zero_add z
  | succ x ih => exact (congrArg (fun a => a-x.succ) (Nat.succ_add x z)).trans ((Nat.succ_sub_succ (x+z) x).trans ih)

theorem readSub {a b z : Nat} (h : a+z=b) : z=b-a := (undo a z).symm.trans (congrArg (fun w => w-a) h)

theorem addSub {x y : Nat} (h : x≤y) : x+(y-x)=y := by
  obtain ⟨z,e⟩ := Nat.le.dest h
  exact (congrArg (fun v => x+v) (readSub e)).symm.trans e

theorem rotRevAuxLen {α:Type u} (l r:List α) : (l.reverseAux r).length=l.length+r.length := by
  induction l generalizing r with
  | nil=>exact (Nat.zero_add _).symm
  | cons a l ih=>exact (ih (a::r)).trans (Nat.succ_add _ _).symm

theorem rotRevLen {α:Type u} (l:List α) : l.reverse.length=l.length := rotRevAuxLen l []

theorem rotCompWitness (i m:Nat) (hi:i<m) : i+(m-(i+1))+1=m := by
  exact (Nat.add_right_comm i (m-(i+1)) 1).trans (addSub hi)

theorem rotRevGet {α:Type u} (l:List α) (i j:Nat) (e:i+j+1=l.length) : l.reverse.rotGetOpt i=l.rotGetOpt j := by
  induction l generalizing i j with
  | nil=>exact False.elim (Nat.noConfusion e)
  | cons a l ih=>
    cases j with
    | zero=>
      have h:i=l.length:=Nat.succ.inj e
      rw [rotReverseCons,h,←rotRevLen l]
      exact rotGetAppendAt l.reverse [a] 0
    | succ j=>
      have h:i+j+1=l.length:=Nat.succ.inj e
      have hi:i<l.length:=Eq.mpr (congrArg (fun z=>i<z) h.symm) (Nat.succ_le_succ (Nat.le_add_right i j))
      have hr:i<l.reverse.length:=(rotRevLen l).symm ▸ hi
      rw [rotReverseCons,rotGetAppendLeft _ _ _ hr]
      exact ih i j h

abbrev VecComplement := ∀ n i j,i+j+1=n → NLt j n

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u v
theorem basicReverseReadCF {α:Type u} (l:List α) (i j:Nat) (hi:i<l.reverse.length) (hj:j<l.length) (e:i+j+1=l.length) : l.reverse.get ⟨i,hi⟩=l.get ⟨j,hj⟩ :=
  Option.some.inj ((rotGetSome l.reverse i hi).symm.trans ((rotRevGet l i j e).trans (rotGetSome l j hj)))
theorem basicRevReadPA {α:Type u} (comp:VecComplement) (l:List α) (i:Fin l.reverse.length) (h:l.length-1-i.val<l.length) :
    l.reverse.get i=l.get ⟨l.length-1-i.val,h⟩ := by
  have hi:i.val<l.length:=rotRevLen l ▸ i.isLt
  have e:i.val+(l.length-1-i.val)+1=l.length := by
    cases hlen:l.length with
    | zero=>exact False.elim (Nat.not_lt_zero _ (hlen ▸ hi))
    | succ n=>
      have hh:i.val<n+1:=hlen ▸ hi
      exact congrArg Nat.succ (addSub (Nat.le_of_succ_le_succ hh))
  have hr: l.length-1-i.val<l.length:=(nLtIff _ _).mp (comp l.length i.val _ e)
  exact basicReverseReadCF l i.val _ i.isLt hr e
theorem basicReverseInvPA {α:Type u} (shift:VecShift) (zero:VecZero) (comp:VecComplement) (l:List α) : l.reverse.reverse=l := by
  apply basicExtGetPA shift zero l.reverse.reverse l ((rotRevLen l.reverse).trans (rotRevLen l))
  intro i hi hj
  let j:=l.length-(i+1)
  have e:i+j+1=l.length:=rotCompWitness i l.length hj
  have h' : i+j+1=l.reverse.length:=e.trans (rotRevLen l).symm
  have hcomp:j<l.reverse.length:=(rotRevLen l).symm ▸ ((nLtIff _ _).mp (comp l.length i j e))
  exact (basicReverseReadCF l.reverse i j hi hcomp h').trans (basicReverseReadCF l j i hcomp hj ((congrArg Nat.succ (Nat.add_comm j i)).trans e))
theorem basicReverseConsPA {α:Type u} (shift:VecShift) (zero:VecZero) (strict:SortStrict) (a:α) (l:List α) : (a::l).reverse=l.reverse++[a] := by
  have eLen : (a::l).reverse.length=(l.reverse++[a]).length := (rotRevLen _).trans ((rotAppendLen _ _).trans (congrArg (fun n=>n+1) (rotRevLen l)) |>.symm)
  apply basicExtGetPA shift zero _ _ eLen
  intro i hi hj
  apply Option.some.inj
  rw [←rotGetSome (a::l).reverse i hi,←rotGetSome (l.reverse++[a]) i hj]
  have hi' : i<(a::l).length := rotRevLen (a::l) ▸ hi
  change i<l.length+1 at hi'
  have hle : i≤l.length := Nat.le_of_succ_le_succ hi'
  by_cases he:i=l.length
  · have e:i+0+1=(a::l).length:=congrArg (fun n=>n+1) he
    rw [rotRevGet (a::l) i 0 e,he,←rotRevLen l]
    exact (rotGetAppendAt l.reverse [a] 0).symm
  · have hb:i<l.length:=(nLtIff _ _).mp (strict i l.length ((nLeIff _ _).mpr hle) he)
    let j:=l.length-(i+1)
    have e:i+j+1=l.length:=rotCompWitness i l.length hb
    have e':i+(j+1)+1=(a::l).length:=congrArg Nat.succ e
    rw [rotRevGet (a::l) i (j+1) e',rotGetAppendLeft _ _ i ((rotRevLen l).symm ▸ hb),rotRevGet l i j e]
    rfl
theorem basicConcatCF {α:Type u} (l:List α) (a:α) : l.concat a=l++[a] := by
  induction l with | nil=>rfl | cons b l ih=>exact congrArg (List.cons b) ih
theorem basicConcatRevConsPA {α:Type u} (shift:VecShift) (zero:VecZero) (strict:SortStrict) (comp:VecComplement) (a:α) (l:List α) : l.concat a=(a::l.reverse).reverse := by
  rw [basicConcatCF,basicReverseConsPA shift zero strict,basicReverseInvPA shift zero comp]
theorem basicReverseConcatPA {α:Type u} (shift:VecShift) (zero:VecZero) (strict:SortStrict) (comp:VecComplement) (l:List α) (a:α) : (l++[a]).reverse=a::l.reverse := by
  rw [←basicConcatCF,basicConcatRevConsPA shift zero strict comp,basicReverseInvPA shift zero comp]
theorem basicMapAppendCF {α:Type u} {β:Type v} (f:α → β) (l t:List α) : (l++t).map f=l.map f++t.map f := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons (f a)) ih
theorem basicMapReversePA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (comp:VecComplement) (f:α → β) (l:List α) : l.reverse.map f=(l.map f).reverse := by
  have el:(l.reverse.map f).length=(l.map f).reverse.length := (basicMapLengthCF f l.reverse).trans ((rotRevLen l).trans ((basicMapLengthCF f l).symm.trans (rotRevLen (l.map f)).symm))
  apply basicExtGetPA shift zero _ _ el
  intro i hi hj
  have hir:i<l.reverse.length:=basicMapLengthCF f l.reverse ▸ hi
  have hil:i<l.length:=rotRevLen l ▸ hir
  let j:=l.length-(i+1)
  have e:i+j+1=l.length:=rotCompWitness i l.length hil
  have hcomp:j<l.length:=(nLtIff _ _).mp (comp l.length i j e)
  have hm:j<(l.map f).length:=(basicMapLengthCF f l).symm ▸ hcomp
  have e':i+j+1=(l.map f).length:=e.trans (basicMapLengthCF f l).symm
  exact (basicMapReadPA unshift f l.reverse i hir hi).symm.trans ((congrArg f (basicReverseReadCF l i j hir hcomp e)).trans ((basicMapReadPA unshift f l j hcomp hm).trans (basicReverseReadCF (l.map f) i j hj hm e').symm))
theorem basicMapReverseAuxPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (comp:VecComplement) (f:α → β) (l t:List α) : (l.reverseAux t).map f=(l.map f).reverseAux (t.map f) := by
  have e : l.reverseAux t=l.reverse++t:=rotReverseAux l [] t
  have g : (l.map f).reverseAux (t.map f)=(l.map f).reverse++t.map f:=rotReverseAux (l.map f) [] (t.map f)
  rw [e,g,basicMapAppendCF,basicMapReversePA shift unshift zero comp]
theorem basicAppendSingletonPermCF {α:Type u} (a:α) (l:List α) : (l++[a]).Perm (a::l) := by
  induction l with
  | nil=>exact List.Perm.refl _
  | cons b l ih=>exact (List.Perm.cons b ih).trans (List.Perm.swap a b l)
theorem basicReversePermPA {α:Type u} (shift:VecShift) (zero:VecZero) (strict:SortStrict) (l:List α) : l.reverse.Perm l := by
  induction l with
  | nil=>exact List.Perm.nil
  | cons a l ih=>
    rw [basicReverseConsPA shift zero strict]
    exact (basicAppendSingletonPermCF a l.reverse).trans (List.Perm.cons a ih)
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u v
abbrev BasicOutside := ∀ n i:Nat,(NLt i n → False) → NLe n i
theorem basicAppendMemPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (l t:List α) (a:α) :
    a∈l++t↔a∈l ∨ a∈t := by
  constructor
  · intro h
    obtain ⟨i,e⟩:=basicMemGetPA shift zero h
    have ro : (l++t).rotGetOpt i.val=some a:=(rotGetSome (l++t) i.val i.isLt).trans (congrArg some e)
    by_cases hi:i.val<l.length
    · have re:l.rotGetOpt i.val=some a:=(rotGetAppendLeft l t i.val hi).symm.trans ro
      obtain ⟨hn,hget⟩:=basicOptSomePA shift zero l i.val a re
      exact Or.inl (hget ▸ basicGetMemPA unshift l ⟨i.val,hn⟩)
    · have hle:l.length≤i.val:=(nLeIff _ _).mp (outside _ _ (fun h=>hi ((nLtIff _ _).mp h)))
      obtain ⟨j,ej⟩:=Nat.le.dest hle
      have re:t.rotGetOpt j=some a:=(rotGetAppendAt l t j).symm.trans (ej.symm ▸ ro)
      obtain ⟨hn,hget⟩:=basicOptSomePA shift zero t j a re
      exact Or.inr (hget ▸ basicGetMemPA unshift t ⟨j,hn⟩)
  · intro h
    cases h with
    | inl h=>
      obtain ⟨i,e⟩:=basicMemGetPA shift zero h
      have re:(l++t).rotGetOpt i.val=some a:=(rotGetAppendLeft l t i.val i.isLt).trans ((rotGetSome l _ i.isLt).trans (congrArg some e))
      obtain ⟨hn,hr⟩:=basicOptSomePA shift zero (l++t) _ a re
      exact hr ▸ basicGetMemPA unshift (l++t) ⟨_,hn⟩
    | inr h=>
      obtain ⟨i,e⟩:=basicMemGetPA shift zero h
      have re:(l++t).rotGetOpt (l.length+i.val)=some a:=(rotGetAppendAt l t i.val).trans ((rotGetSome t _ i.isLt).trans (congrArg some e))
      obtain ⟨hn,hr⟩:=basicOptSomePA shift zero (l++t) _ a re
      exact hr ▸ basicGetMemPA unshift (l++t) ⟨_,hn⟩
theorem basicConsMemPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (a b:α) (l:List α) :
    a∈b::l↔a=b ∨ a∈l := by
  constructor
  · intro h
    obtain ⟨i,e⟩:=basicMemGetPA shift zero h
    obtain ⟨k,hk⟩:=i
    cases k with
    | zero=>exact Or.inl e.symm
    | succ k=>
      have hi:k<l.length:=(nLtIff _ _).mp (unshift l.length k ((nLtIff _ _).mpr hk))
      exact Or.inr (e ▸ basicGetMemPA unshift l ⟨k,hi⟩)
  · intro h
    cases h with
    | inl h=>exact h.symm ▸ basicGetMemPA unshift (b::l) ⟨0,(nLtIff _ _).mp (zero l.length)⟩
    | inr h=>
      obtain ⟨i,e⟩:=basicMemGetPA shift zero h
      have hi:i.val+1<(b::l).length:=(nLtIff _ _).mp (shift l.length i.val ((nLtIff _ _).mpr i.isLt))
      exact e ▸ basicGetMemPA unshift (b::l) ⟨i.val+1,hi⟩
theorem basicSingletonMemPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (a b:α) : a∈[b]↔a=b := by
  have h:=basicConsMemPA shift unshift zero a b []
  exact ⟨fun hm=>(h.mp hm).elim id (fun h=>nomatch h),fun h'=>h.mpr (Or.inl h')⟩
theorem basicConsExistsPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (p:α → Prop) (a:α) (l:List α) : (∃ x,x∈a::l ∧ p x)↔p a ∨ ∃ x,x∈l ∧ p x := by
  constructor
  · intro h;obtain ⟨x,hx,hp⟩:=h
    cases (basicConsMemPA shift unshift zero x a l).mp hx with
    | inl e=>exact Or.inl (e ▸ hp)
    | inr e=>exact Or.inr ⟨x,e,hp⟩
  · intro h
    cases h with
    | inl h=>exact ⟨a,(basicConsMemPA shift unshift zero a a l).mpr (Or.inl rfl),h⟩
    | inr h=>obtain ⟨x,hx,hp⟩:=h;exact ⟨x,(basicConsMemPA shift unshift zero x a l).mpr (Or.inr hx),hp⟩
theorem basicMapMemPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α → β) (l:List α) (b:β) :
    b∈l.map f↔∃ a,a∈l ∧ f a=b := by
  constructor
  · intro h
    obtain ⟨i,e⟩:=basicMemGetPA shift zero h
    have hi:i.val<l.length:=basicMapLengthCF f l ▸ i.isLt
    exact ⟨l.get ⟨i.val,hi⟩,basicGetMemPA unshift l ⟨i.val,hi⟩,(basicMapReadPA unshift f l i.val hi i.isLt).trans e⟩
  · intro h;obtain ⟨a,ha,e⟩:=h
    obtain ⟨i,eq⟩:=basicMemGetPA shift zero ha
    have hi:i.val<(l.map f).length:=(basicMapLengthCF f l).symm ▸ i.isLt
    have ef:= (basicMapReadPA unshift f l i.val i.isLt hi).symm.trans ((congrArg f eq).trans e)
    exact ef ▸ basicGetMemPA unshift (l.map f) ⟨i.val,hi⟩
theorem basicMapMemInjPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α → β) (inj:Function.Injective f) (l:List α) (a:α) : f a∈l.map f↔a∈l := by
  constructor
  · intro h;obtain ⟨b,hb,e⟩:=(basicMapMemPA shift unshift zero f l (f a)).mp h
    exact inj e ▸ hb
  · intro h;exact (basicMapMemPA shift unshift zero f l (f a)).mpr ⟨a,h,rfl⟩
theorem basicMapMemInvPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α → α) (inv:Function.Involutive f) (l:List α) (a:α) : a∈l.map f↔f a∈l := by
  constructor
  · intro h
    obtain ⟨b,hb,e⟩:=(basicMapMemPA shift unshift zero f l a).mp h
    exact ((inv b).symm.trans (congrArg f e)) ▸ hb
  · intro h;exact (basicMapMemPA shift unshift zero f l a).mpr ⟨f a,h,inv a⟩
theorem basicNatAddRightCancelCF (n m k:Nat) (h:n+k=m+k) : n=m := by
  induction k with
  | zero=>exact h
  | succ k ih=>exact ih (Nat.succ.inj h)
theorem basicNatAddLeftCancelCF (n m k:Nat) (h:k+n=k+m) : n=m := basicNatAddRightCancelCF n m k ((Nat.add_comm n k).trans (h.trans (Nat.add_comm k m)))
theorem basicAppendLeftInjPA {α:Type u} (shift:VecShift) (zero:VecZero) (t l r:List α) (e:l++t=r++t) : l=r := by
  have el : l.length+t.length=r.length+t.length:=(rotAppendLen l t).symm.trans ((congrArg List.length e).trans (rotAppendLen r t))
  have hlen : l.length=r.length:=basicNatAddRightCancelCF _ _ _ el
  apply basicExtGetPA shift zero l r hlen
  intro i hi hj
  apply Option.some.inj
  rw [←rotGetSome l i hi,←rotGetSome r i hj,←rotGetAppendLeft l t i hi,←rotGetAppendLeft r t i hj,e]
theorem basicAppendRightInjPA {α:Type u} (shift:VecShift) (zero:VecZero) (s l r:List α) (e:s++l=s++r) : l=r := by
  have el:s.length+l.length=s.length+r.length:=(rotAppendLen s l).symm.trans ((congrArg List.length e).trans (rotAppendLen s r))
  have hlen:l.length=r.length:=basicNatAddLeftCancelCF _ _ _ el
  apply basicExtGetPA shift zero l r hlen
  intro i hi hj
  apply Option.some.inj
  rw [←rotGetSome l i hi,←rotGetSome r i hj,←rotGetAppendAt s l i,←rotGetAppendAt s r i,e]
theorem basicSeparatorPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (l t r s:List α) (a b:α) (hl:b∉l) (hr:b∉r) (h:l++a::r=t++b::s) :
    l=t ∧ a=b ∧ r=s := by
  induction l generalizing t with
  | nil=>cases t with
    | nil=>
      change a::r=b::s at h
      cases h
      exact ⟨rfl,rfl,rfl⟩
    | cons x t=>
      have hm:b∈t++b::s:=(basicAppendMemPA shift unshift zero outside t (b::s) b).mpr (Or.inr (List.Mem.head _))
      have er:r=t++b::s:=List.cons.inj h |>.2
      exact False.elim (hr (er.symm ▸ hm))
  | cons x l ih=>cases t with
    | nil=>
      have ex:x=b:=List.cons.inj h |>.1
      exact False.elim (hl (ex ▸ List.Mem.head _))
    | cons y t=>
      have ex:x=y:=List.cons.inj h |>.1
      cases ex
      have et:l++a::r=t++b::s:=List.cons.inj h |>.2
      obtain ⟨el,ea,er⟩:=ih t (fun hm=>hl (List.Mem.tail _ hm)) et
      exact ⟨congrArg (List.cons x) el,ea,er⟩
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u v
theorem basicGetEqualCF {α:Type u} (l t:List α) (e:l=t) (i:Nat) (hi:i<l.length) (hj:i<t.length) : l.get ⟨i,hi⟩=t.get ⟨i,hj⟩ := by cases e;rfl
theorem basicMapLeftInvPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α → β) (g:β → α) (h:Function.LeftInverse f g) : Function.LeftInverse (List.map f) (List.map g) := by
  intro l
  have e:((l.map g).map f).length=l.length:=(basicMapLengthCF f (l.map g)).trans (basicMapLengthCF g l)
  apply basicExtGetPA shift zero _ _ e
  intro i hi hj
  have hg:i<(l.map g).length:=(basicMapLengthCF g l).symm ▸ hj
  exact (basicMapReadPA unshift f (l.map g) i hg hi).symm.trans ((congrArg f (basicMapReadPA unshift g l i hj hg).symm).trans (h (l.get ⟨i,hj⟩)))
theorem basicMapLeftInvIffPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α → β) (g:β → α) :
    Function.LeftInverse (List.map f) (List.map g)↔Function.LeftInverse f g := by
  constructor
  · intro h b
    have e:[f (g b)]=[b]:=h [b]
    exact (basicSingletonMemPA shift unshift zero (f (g b)) b).mp (e ▸ List.Mem.head [])
  · exact basicMapLeftInvPA shift unshift zero f g
theorem basicMapInjPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α → β) (h:Function.Injective f) : Function.Injective (List.map f) := by
  intro l t e
  have el:l.length=t.length:=(basicMapLengthCF f l).symm.trans ((congrArg List.length e).trans (basicMapLengthCF f t))
  apply basicExtGetPA shift zero l t el
  intro i hi hj
  have hm:i<(l.map f).length:=(basicMapLengthCF f l).symm ▸ hi
  have hn:i<(t.map f).length:=(basicMapLengthCF f t).symm ▸ hj
  apply h
  exact (basicMapReadPA unshift f l i hi hm).trans ((basicGetEqualCF (l.map f) (t.map f) e i hm hn).trans (basicMapReadPA unshift f t i hj hn).symm)
theorem basicMapInjIffPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α → β) : Function.Injective (List.map f)↔Function.Injective f := by
  constructor
  · intro h a b e
    have ex:[a]=[b]:=h (congrArg (fun x=>[x]) e)
    exact (basicSingletonMemPA shift unshift zero a b).mp (ex ▸ List.Mem.head [])
  · exact basicMapInjPA shift unshift zero f
theorem basicMapSurjPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α → β) (h:Function.Surjective f) : Function.Surjective (List.map f) := by
  intro t
  induction t with
  | nil=>exact ⟨[],rfl⟩
  | cons b t ih=>
    obtain ⟨a,ea⟩:=h b
    obtain ⟨l,el⟩:=ih
    refine ⟨a::l,?_⟩
    have eLen:((a::l).map f).length=(b::t).length:=congrArg Nat.succ (congrArg List.length el)
    apply basicExtGetPA shift zero _ _ eLen
    intro i hi hj
    cases i with
    | zero=>exact ea
    | succ i=>
      have hl:i<(l.map f).length:=(nLtIff _ _).mp (unshift (l.map f).length i ((nLtIff _ _).mpr hi))
      have ht:i<t.length:=(nLtIff _ _).mp (unshift t.length i ((nLtIff _ _).mpr hj))
      exact basicGetEqualCF (l.map f) t el i hl ht
theorem basicMapSurjIffPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α → β) : Function.Surjective (List.map f)↔Function.Surjective f := by
  constructor
  · intro h b
    obtain ⟨l,e⟩:=h [b]
    have hm:b∈l.map f:=e.symm ▸ List.Mem.head []
    obtain ⟨a,ha,ea⟩:=(basicMapMemPA shift unshift zero f l b).mp hm
    exact ⟨a,ea⟩
  · exact basicMapSurjPA shift unshift zero f
theorem basicMapCongrPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (f g:α → β) (h:∀ a∈l,f a=g a) : l.map f=l.map g := by
  apply basicExtGetPA shift zero _ _ ((basicMapLengthCF f l).trans (basicMapLengthCF g l).symm)
  intro i hi hj
  have hl:i<l.length:=basicMapLengthCF f l ▸ hi
  exact (basicMapReadPA unshift f l i hl hi).symm.trans ((h _ (basicGetMemPA unshift l ⟨i,hl⟩)).trans (basicMapReadPA unshift g l i hl hj))
theorem basicFilterMapEqLenPA {α:Type u} {β:Type v} (s:BasicLEShift) (f:α → Option β) (l:List α) : (l.filterMap f).length≤l.length := by
  induction l with
  | nil=>exact Nat.le_refl _
  | cons a l ih=>
    change (match f a with | none=>l.filterMap f | some b=>b::l.filterMap f).length≤l.length+1
    cases e:f a with
    | none=>exact Nat.le.step ih
    | some b=>exact (nLeIff _ _).mp (s _ _ ((nLeIff _ _).mpr ih))
theorem basicFilterMapEqMapPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (s:BasicLEShift) (f:α → Option β) (g:α → β) (l:List α) :
    l.filterMap f=l.map g↔∀ a∈l,f a=some (g a) := by
  induction l with
  | nil=>exact ⟨fun _ a h=>(nomatch h),fun _=>rfl⟩
  | cons a l ih=>
    constructor
    · intro h
      change (match f a with | none=>l.filterMap f | some b=>b::l.filterMap f)=g a::l.map g at h
      cases e:f a with
      | none=>
        rw [e] at h
        have el:(l.filterMap f).length=l.length+1:=(congrArg List.length h).trans (congrArg Nat.succ (basicMapLengthCF g l))
        exact False.elim (Nat.not_succ_le_self _ (el ▸ basicFilterMapEqLenPA s f l))
      | some b=>
        rw [e] at h
        have he:b=g a:=List.cons.inj h |>.1
        have ht:l.filterMap f=l.map g:=List.cons.inj h |>.2
        intro x hx
        cases (basicConsMemPA shift unshift zero x a l).mp hx with
        | inl eq=>exact eq.symm ▸ (e.trans (congrArg some he))
        | inr hx=>exact ih.mp ht x hx
    · intro h
      have ha:=h a ((basicConsMemPA shift unshift zero a a l).mpr (Or.inl rfl))
      have ht:=ih.mpr (fun x hx=>h x ((basicConsMemPA shift unshift zero x a l).mpr (Or.inr hx)))
      change (match f a with | none=>l.filterMap f | some b=>b::l.filterMap f)=g a::l.map g
      rw [ha];exact congrArg (List.cons (g a)) ht
theorem basicFilterMapCongrPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f g:α → Option β) (l:List α) (h:∀ a∈l,f a=g a) : l.filterMap f=l.filterMap g := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    have ha:=h a ((basicConsMemPA shift unshift zero a a l).mpr (Or.inl rfl))
    have ht:=ih (fun x hx=>h x ((basicConsMemPA shift unshift zero x a l).mpr (Or.inr hx)))
    change (match f a with | none=>l.filterMap f | some b=>b::l.filterMap f)=(match g a with | none=>l.filterMap g | some b=>b::l.filterMap g)
    rw [ha,ht]
theorem basicFlatMapPurePA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α → β) (l:List α) : l.flatMap (fun a=>[f a])=l.map f := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change f a::l.flatMap (fun a=>[f a])=f a::l.map f
    have eLen:(f a::l.flatMap (fun a=>[f a])).length=(f a::l.map f).length:=congrArg (fun t=>t.length+1) ih
    apply basicExtGetPA shift zero _ _ eLen
    intro i hi hj
    cases i with
    | zero=>rfl
    | succ i=>
      have h1:i<(l.flatMap (fun a=>[f a])).length:=(nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hi))
      have h2:i<(l.map f).length:=(nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hj))
      exact basicGetEqualCF _ _ ih i h1 h2
theorem basicFilterMapFlatPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α → Option β) (l:List α) : l.filterMap f=l.flatMap (fun a=>(f a).toList) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change (match f a with | none=>l.filterMap f | some b=>b::l.filterMap f)=(f a).toList++l.flatMap (fun a=>(f a).toList)
    cases e:f a with
    | none=>exact ih
    | some b=>
      change b::l.filterMap f=b::l.flatMap (fun a=>(f a).toList)
      have eLen:(b::l.filterMap f).length=(b::l.flatMap (fun a=>(f a).toList)).length:=congrArg (fun t=>t.length+1) ih
      apply basicExtGetPA shift zero _ _ eLen
      intro i hi hj
      cases i with
      | zero=>rfl
      | succ i=>
        have h1:i<(l.filterMap f).length:=(nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hi))
        have h2:i<(l.flatMap (fun a=>(f a).toList)).length:=(nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hj))
        exact basicGetEqualCF _ _ ih i h1 h2
theorem basicFilterMapMemPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α → Option β) (l:List α) (b:β) (h:b∈l.filterMap f) : ∃ a,a∈l ∧ f a=some b := by
  induction l with
  | nil=>exact nomatch h
  | cons a l ih=>
    change b∈(match f a with | none=>l.filterMap f | some x=>x::l.filterMap f) at h
    cases e:f a with
    | none=>
      rw [e] at h
      obtain ⟨x,hx,he⟩:=ih h
      exact ⟨x,(basicConsMemPA shift unshift zero x a l).mpr (Or.inr hx),he⟩
    | some x=>
      rw [e] at h
      change b∈x::l.filterMap f at h
      cases (basicConsMemPA shift unshift zero b x (l.filterMap f)).mp h with
      | inl h=>exact ⟨a,(basicConsMemPA shift unshift zero a a l).mpr (Or.inl rfl),h.symm ▸ e⟩
      | inr h=>
        obtain ⟨c,hc,he⟩:=ih h
        exact ⟨c,(basicConsMemPA shift unshift zero c a l).mpr (Or.inr hc),he⟩
theorem basicFilterMapNonePA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) : l.filterMap (fun _=>(none:Option β))=[] := by
  cases e:l.filterMap (fun _=>(none:Option β)) with
  | nil=>rfl
  | cons b t=>
    have hm : b∈l.filterMap (fun _=>(none:Option β)):=e.symm ▸ List.Mem.head _
    obtain ⟨a,ha,he⟩:=basicFilterMapMemPA shift unshift zero _ l b hm
    exact nomatch he
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u v w z
theorem basicTakeStepPA {α:Type u} (unshift:VecUnshift) (l:List α) (i:Nat) (h:i<l.length) : l.take (i+1)=l.take i++[l.get ⟨i,h⟩] := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>cases i with
    | zero=>rfl
    | succ i=>exact congrArg (List.cons a) (ih i ((nLtIff _ _).mp (unshift l.length i ((nLtIff _ _).mpr h))))
theorem basicTakeAllCF {α:Type u} (l:List α) : l.take l.length=l := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih
theorem basicTakeAppendCF {α:Type u} (l t:List α) : (l++t).take l.length=l := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih
theorem basicFoldlAppendCF {α:Type u} {β:Type v} (f:β → α → β) (b:β) (l t:List α) : (l++t).foldl f b=t.foldl f (l.foldl f b) := by
  induction l generalizing b with | nil=>rfl | cons a l ih=>exact ih (f b a)
theorem basicFoldlStepPA {α:Type u} {β:Type v} (unshift:VecUnshift) (f:β → α → β) (b:β) (l:List α) (i:Nat) (h:i<l.length) :
    (l.take (i+1)).foldl f b=f ((l.take i).foldl f b) (l.get ⟨i,h⟩) := by
  rw [basicTakeStepPA unshift l i h,basicFoldlAppendCF];rfl
theorem basicFoldlExtPA {α:Type u} {β:Type v} (unshift:VecUnshift) (f g:β → α → β) (b:β) (l:List α) (H:∀ b:β,∀ a∈l,f b a=g b a) : l.foldl f b=l.foldl g b := by
  have h : ∀ n:Nat,n≤l.length → (l.take n).foldl f b=(l.take n).foldl g b := by
    intro n
    induction n with
    | zero=>intro _;rfl
    | succ i ih=>
      intro hl
      have hi:i<l.length:=hl
      rw [basicFoldlStepPA unshift f b l i hi,basicFoldlStepPA unshift g b l i hi,ih (Nat.le_of_lt hi)]
      exact H _ _ (basicGetMemPA unshift l ⟨i,hi⟩)
  exact (congrArg (fun l=>l.foldl f b) (basicTakeAllCF l).symm).trans ((h l.length (Nat.le_refl _)).trans (congrArg (fun l=>l.foldl g b) (basicTakeAllCF l)))
theorem basicFoldlFixedPA {α:Type u} {β:Type v} (unshift:VecUnshift) (f:β → α → β) (b:β) (hf:∀ a,f b a=b) (l:List α) : l.foldl f b=b := by
  have h:∀ n:Nat,n≤l.length → (l.take n).foldl f b=b := by
    intro n
    induction n with
    | zero=>intro _;rfl
    | succ i ih=>
      intro hl
      have hi:i<l.length:=hl
      rw [basicFoldlStepPA unshift f b l i hi,ih (Nat.le_of_lt hi),hf]
  exact (congrArg (fun l=>l.foldl f b) (basicTakeAllCF l).symm).trans (h l.length (Nat.le_refl _))
theorem basicFoldlHomPA {ι:Type u} {α:Type v} {β:Type w} {γ:Type z} (unshift:VecUnshift) (l:List ι) (f:α → β → γ) (op₁:α → ι → α) (op₂:β → ι → β) (op₃:γ → ι → γ) (a:α) (b:β) (h:∀ a b i,f (op₁ a i) (op₂ b i)=op₃ (f a b) i) :
    l.foldl op₃ (f a b)=f (l.foldl op₁ a) (l.foldl op₂ b) := by
  have hh:∀ n:Nat,n≤l.length → (l.take n).foldl op₃ (f a b)=f ((l.take n).foldl op₁ a) ((l.take n).foldl op₂ b) := by
    intro n
    induction n with
    | zero=>intro _;rfl
    | succ i ih=>
      intro hl
      have hi:i<l.length:=hl
      rw [basicFoldlStepPA unshift op₃ (f a b) l i hi,basicFoldlStepPA unshift op₁ a l i hi,basicFoldlStepPA unshift op₂ b l i hi,ih (Nat.le_of_lt hi)]
      exact (h _ _ _).symm
  have hfull:=hh l.length (Nat.le_refl _)
  rw [basicTakeAllCF] at hfull
  exact hfull
theorem basicFoldlConcatPA {α:Type u} {β:Type v} (unshift:VecUnshift) (f:β → α → β) (b:β) (a:α) (l:List α) :
    (l++[a]).foldl f b=f (l.foldl f b) a := by
  have el:(l++[a]).length=l.length+1:=rotAppendLen l [a]
  have hi:l.length<(l++[a]).length:=el.symm ▸ Nat.lt_succ_self _
  have eFull:(l++[a]).take (l.length+1)=l++[a]:=el ▸ basicTakeAllCF (l++[a])
  have er:(l++[a]).get ⟨l.length,hi⟩=a:=Option.some.inj ((rotGetSome (l++[a]) l.length hi).symm.trans (rotGetAppendAt l [a] 0))
  rw [←eFull,basicFoldlStepPA unshift f b (l++[a]) l.length hi,basicTakeAppendCF,er]
theorem basicReverseFoldlPA {α:Type u} {β:Type v} (shift:VecShift) (zero:VecZero) (strict:SortStrict) (f:α → β → β) (b:β) (l:List α) : l.reverse.foldl (fun acc a=>f a acc) b=l.foldr f b := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    rw [basicReverseConsPA shift zero strict,basicFoldlAppendCF,ih]
    rfl
theorem basicReverseMemPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (comp:VecComplement) (l:List α) (a:α) (h:a∈l.reverse) : a∈l := by
  obtain ⟨i,e⟩:=basicMemGetPA shift zero h
  have hi:i.val<l.length:=rotRevLen l ▸ i.isLt
  let j:=l.length-(i.val+1)
  have he:i.val+j+1=l.length:=rotCompWitness i.val l.length hi
  have hj:j<l.length:=(nLtIff _ _).mp (comp l.length i.val j he)
  exact ((basicReverseReadCF l i.val j i.isLt hj he).symm.trans e) ▸ basicGetMemPA unshift l ⟨j,hj⟩
theorem basicFoldrExtPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (comp:VecComplement) (f g:α → β → β) (b:β) (l:List α) (H:∀ a∈l,∀ b,f a b=g a b) : l.foldr f b=l.foldr g b :=
  (basicReverseFoldlPA shift zero strict f b l).symm.trans ((basicFoldlExtPA unshift (fun b a=>f a b) (fun b a=>g a b) b l.reverse (fun b a ha=>H a (basicReverseMemPA shift unshift zero comp l a ha) b)).trans (basicReverseFoldlPA shift zero strict g b l))
theorem basicFoldrFixedPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (f:α → β → β) (b:β) (hf:∀ a,f a b=b) (l:List α) : l.foldr f b=b :=
  (basicReverseFoldlPA shift zero strict f b l).symm.trans (basicFoldlFixedPA unshift (fun b a=>f a b) b hf l.reverse)
theorem basicFoldrHomPA {ι:Type u} {α:Type v} {β:Type w} {γ:Type z} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (l:List ι) (f:α → β → γ) (op₁:ι → α → α) (op₂:ι → β → β) (op₃:ι → γ → γ) (a:α) (b:β) (h:∀ a b i,f (op₁ i a) (op₂ i b)=op₃ i (f a b)) :
    l.foldr op₃ (f a b)=f (l.foldr op₁ a) (l.foldr op₂ b) := by
  rw [←basicReverseFoldlPA shift zero strict op₃ (f a b) l,←basicReverseFoldlPA shift zero strict op₁ a l,←basicReverseFoldlPA shift zero strict op₂ b l]
  exact basicFoldlHomPA unshift l.reverse f (fun a i=>op₁ i a) (fun b i=>op₂ i b) (fun c i=>op₃ i c) a b h
theorem basicFoldrConcatPA {α:Type u} {β:Type v} (shift:VecShift) (zero:VecZero) (strict:SortStrict) (comp:VecComplement) (f:α → β → β) (b:β) (a:α) (l:List α) : (l++[a]).foldr f b=l.foldr f (f a b) := by
  rw [←basicReverseFoldlPA shift zero strict f b (l++[a]),basicReverseConcatPA shift zero strict comp]
  exact basicReverseFoldlPA shift zero strict f (f a b) l
theorem basicFoldConsReverseCF {α:Type u} (l t:List α) : l.foldl (fun acc a=>a::acc) t=l.reverseAux t := by
  induction l generalizing t with | nil=>rfl | cons a l ih=>exact ih (a::t)
theorem basicReverseFoldConsPA {α:Type u} (shift:VecShift) (zero:VecZero) (comp:VecComplement) (l:List α) : (l.foldl (fun acc a=>a::acc) []).reverse=l := by
  rw [basicFoldConsReverseCF];exact basicReverseInvPA shift zero comp l
theorem basicFoldInjPA {α:Type u} (unshift:VecUnshift) (l:List (α → α)) (f:α → α) (h:∀ g∈l,Function.Injective g) (hf:Function.Injective f) : Function.Injective (l.foldl Function.comp f) := by
  have hh:∀ n:Nat,n≤l.length → Function.Injective ((l.take n).foldl Function.comp f) := by
    intro n
    induction n with
    | zero=>intro _;exact hf
    | succ i ih=>
      intro hl
      have hi:i<l.length:=hl
      rw [basicFoldlStepPA unshift Function.comp f l i hi]
      intro x y e
      exact h _ (basicGetMemPA unshift l ⟨i,hi⟩) (ih (Nat.le_of_lt hi) e)
  have hs:=hh l.length (Nat.le_refl _)
  rw [basicTakeAllCF] at hs
  exact hs
theorem basicFoldlMFromCF {α:Type u} {β:Type v} {m:Type v → Type w} [Monad m] [LawfulMonad m] (f:β → α → m β) (l:List α) (mb:m β) :
    (mb >>= fun b=>l.foldlM f b)=l.foldl (fun mb a=>mb >>= fun b=>f b a) mb := by
  induction l generalizing mb with
  | nil=>exact bind_pure mb
  | cons a l ih=>
    change (mb >>= fun b=>f b a >>= fun b'=>l.foldlM f b')=l.foldl (fun mb a=>mb >>= fun b=>f b a) (mb >>= fun b=>f b a)
    exact (bind_assoc mb (fun b=>f b a) (fun b=>l.foldlM f b)).symm.trans (ih _)
theorem basicFoldrMPA {α:Type u} {β:Type v} {m:Type v → Type w} [Monad m] [LawfulMonad m] (shift:VecShift) (zero:VecZero) (strict:SortStrict) (f:α → β → m β) (b:β) (l:List α) :
    l.foldrM f b=l.foldr (fun a mb=>mb >>= f a) (pure b) := by
  have h:=basicFoldlMFromCF (fun b a=>f a b) l.reverse (pure b)
  rw [pure_bind] at h
  exact h.trans (basicReverseFoldlPA shift zero strict (fun a mb=>mb >>= f a) (pure b) l)
theorem basicFoldlMPA {α:Type u} {β:Type v} {m:Type v → Type w} [Monad m] [LawfulMonad m] (shift:VecShift) (zero:VecZero) (strict:SortStrict) (comp:VecComplement) (f:β → α → m β) (b:β) (l:List α) :
    l.foldlM f b=l.foldl (fun mb a=>mb >>= fun b=>f b a) (pure b) := by
  have h:=basicFoldrMPA shift zero strict (fun a b=>f b a) b l.reverse
  change l.reverse.reverse.foldlM f b=l.reverse.foldr (fun a mb=>mb >>= fun b=>f b a) (pure b) at h
  rw [basicReverseInvPA shift zero comp] at h
  have hf:=basicReverseFoldlPA shift zero strict (fun a mb=>mb >>= fun b=>f b a) (pure b) l.reverse
  rw [basicReverseInvPA shift zero comp] at hf
  exact h.trans hf.symm
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u v w
theorem basicMapComposePA {α:Type u} {β:Type v} {γ:Type w} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (h:β → γ) (g:α → β) (l:List α) : l.map (h∘g)=(l.map g).map h := by
  apply basicExtGetPA shift zero _ _ ((basicMapLengthCF (h∘g) l).trans ((basicMapLengthCF h (l.map g)).trans (basicMapLengthCF g l)).symm)
  intro i hi hj
  have hl:i<l.length:=basicMapLengthCF (h∘g) l ▸ hi
  have hm:i<(l.map g).length:=(basicMapLengthCF g l).symm ▸ hl
  exact (basicMapReadPA unshift (h∘g) l i hl hi).symm.trans ((congrArg h (basicMapReadPA unshift g l i hl hm)).trans (basicMapReadPA unshift h (l.map g) i hm hj))
theorem basicAppendNilRightPA {α:Type u} (shift:VecShift) (zero:VecZero) (l:List α) : l++[]=l := by
  apply basicExtGetPA shift zero _ _ (rotAppendLen l [])
  intro i hi hj
  apply Option.some.inj
  rw [←rotGetSome (l++[]) i hi,←rotGetSome l i hj]
  exact rotGetAppendLeft l [] i hj
theorem basicAppendAssocPA {α:Type u} (shift:VecShift) (zero:VecZero) (l t s:List α) : (l++t)++s=l++(t++s) := by
  have e:((l++t)++s).length=(l++(t++s)).length:=by rw [rotAppendLen,rotAppendLen l t,rotAppendLen l (t++s),rotAppendLen t s,Nat.add_assoc]
  apply basicExtGetPA shift zero _ _ e
  intro i hi hj
  apply Option.some.inj
  rw [←rotGetSome ((l++t)++s) i hi,←rotGetSome (l++(t++s)) i hj]
  by_cases hs:i<l.length
  · have hlt:i<(l++t).length:=by rw [rotAppendLen];exact Nat.lt_of_lt_of_le hs (Nat.le_add_right _ _)
    rw [rotGetAppendLeft (l++t) s i hlt,rotGetAppendLeft l t i hs,rotGetAppendLeft l (t++s) i hs]
  · obtain ⟨j,ej⟩:=Nat.le.dest (Nat.le_of_not_gt hs)
    rw [←ej]
    by_cases ht:j<t.length
    · have hlt:l.length+j<(l++t).length:=by rw [rotAppendLen];exact Nat.add_lt_add_left ht _
      rw [rotGetAppendLeft (l++t) s _ hlt,rotGetAppendAt l t j,rotGetAppendAt l (t++s) j,rotGetAppendLeft t s j ht]
    · obtain ⟨k,ek⟩:=Nat.le.dest (Nat.le_of_not_gt ht)
      rw [←ek]
      calc
       ((l++t)++s).rotGetOpt (l.length+(t.length+k)) = ((l++t)++s).rotGetOpt ((l++t).length+k) := by rw [rotAppendLen,Nat.add_assoc]
       _ = s.rotGetOpt k := rotGetAppendAt (l++t) s k
       _ = (t++s).rotGetOpt (t.length+k) := (rotGetAppendAt t s k).symm
       _ = (l++(t++s)).rotGetOpt (l.length+(t.length+k)) := (rotGetAppendAt l (t++s) _).symm
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u v w z
theorem permAuxFirstLenCF {α:Type u} {β:Type v} (t:α) (ts ys:List α) (r:List β) (f:List α → β) :
    (List.permutationsAux2 t ts r ys f).1.length=ys.length+ts.length := by
  induction ys generalizing f with
  | nil=>exact (Nat.zero_add _).symm
  | cons a ys ih=>exact (congrArg Nat.succ (ih _)).trans (Nat.succ_add _ _).symm
theorem permAuxFirstReadPA {α:Type u} {β:Type v} (unshift:VecUnshift) (t:α) (ts ys:List α) (r:List β) (f:List α → β) (i:Nat)
    (h:i<(List.permutationsAux2 t ts r ys f).1.length) (h':i<(ys++ts).length) :
    (List.permutationsAux2 t ts r ys f).1.get ⟨i,h⟩=(ys++ts).get ⟨i,h'⟩ := by
  induction ys generalizing f i with
  | nil=>rfl
  | cons a ys ih=>
    cases i with
    | zero=>rfl
    | succ i=>
      have j:i<(List.permutationsAux2 t ts r ys (fun x=>f (a::x))).1.length:=(nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr h))
      have j':i<(ys++ts).length:=(nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr h'))
      exact ih _ _ j j'
theorem permAuxFirstPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (t:α) (ts ys:List α) (r:List β) (f:List α → β) :
    (List.permutationsAux2 t ts r ys f).1=ys++ts := by
  apply basicExtGetPA shift zero _ _ ((permAuxFirstLenCF t ts ys r f).trans (rotAppendLen ys ts).symm)
  exact permAuxFirstReadPA unshift t ts ys r f
theorem permAuxSecondConsPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (t:α) (ts:List α) (r:List β) (y:α) (ys:List α) (f:List α → β) :
    (List.permutationsAux2 t ts r (y::ys) f).2=f (t::y::ys++ts)::(List.permutationsAux2 t ts r ys (fun x=>f (y::x))).2 := by
  change f (t::y::(List.permutationsAux2 t ts r ys (fun x=>f (y::x))).1)::(List.permutationsAux2 t ts r ys (fun x=>f (y::x))).2=_
  rw [permAuxFirstPA shift unshift zero]
  rfl
theorem permAuxSecondLenCF {α:Type u} {β:Type v} (t:α) (ts ys:List α) (r:List β) (f:List α → β) :
    (List.permutationsAux2 t ts r ys f).2.length=ys.length+r.length := by
  induction ys generalizing f with
  | nil=>exact (Nat.zero_add _).symm
  | cons a ys ih=>exact (congrArg Nat.succ (ih _)).trans (Nat.succ_add _ _).symm
theorem permAuxSecondAppendPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (t:α) (ts ys:List α) (r:List β) (f:List α → β) :
    (List.permutationsAux2 t ts [] ys f).2++r=(List.permutationsAux2 t ts r ys f).2 := by
  induction ys generalizing f with
  | nil=>rfl
  | cons a ys ih=>
    rw [permAuxSecondConsPA shift unshift zero,permAuxSecondConsPA shift unshift zero]
    exact congrArg (List.cons (f (t::a::ys++ts))) (ih _)
theorem permAuxSecondCompPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (t:α) (ts ys:List α) (r:List β) (f:List α → β) :
    (List.permutationsAux2 t [] r ys (fun x=>f (x++ts))).2=(List.permutationsAux2 t ts r ys f).2 := by
  induction ys generalizing f with
  | nil=>rfl
  | cons a ys ih=>
    rw [permAuxSecondConsPA shift unshift zero,permAuxSecondConsPA shift unshift zero,rotAppendNil]
    exact congrArg (List.cons (f (t::a::ys++ts))) (ih (fun x=>f (a::x)))
theorem permAuxMapAppendCF {α:Type u} {β:Type v} (g:α → β) (ys ts:List α) : (ys++ts).map g=ys.map g++ts.map g := by
  induction ys with
  | nil=>rfl
  | cons x xs ih=>exact congrArg (List.cons (g x)) ih
theorem permAuxMapPA {α:Type u} {β:Type v} {α':Type w} {β':Type z} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero)
    (g:α → α') (g':β → β') (t:α) (ts ys:List α) (r:List β) (f:List α → β) (f':List α' → β') (H:∀ a,g' (f a)=f' (a.map g)) :
    (List.permutationsAux2 t ts r ys f).2.map g'=(List.permutationsAux2 (g t) (ts.map g) (r.map g') (ys.map g) f').2 := by
  induction ys generalizing f f' with
  | nil=>rfl
  | cons a ys ih=>
    change (List.permutationsAux2 t ts r (a::ys) f).2.map g'=(List.permutationsAux2 (g t) (ts.map g) (r.map g') (g a::ys.map g) f').2
    rw [permAuxSecondConsPA shift unshift zero,permAuxSecondConsPA shift unshift zero]
    change g' (f (t::a::ys++ts)) :: _ = f' (g t::g a::ys.map g++ts.map g) :: _
    have e:g' (f (t::a::ys++ts))=f' (g t::g a::ys.map g++ts.map g) := by
      rw [H]
      congr 1
      have ea:=permAuxMapAppendCF g ys ts
      exact congrArg (List.cons (g t)) (congrArg (List.cons (g a)) ea)
    rw [e]
    exact congrArg (List.cons _) (ih (fun x=>f (a::x)) (fun x=>f' (g a::x)) (fun x=>H (a::x)))
theorem permMapIdCF {α:Type u} (l:List α) : l.map id=l := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih
theorem permAuxMapIdPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (t:α) (ts ys:List α) (f:List α → β) :
    (List.permutationsAux2 t ts [] ys id).2.map f=(List.permutationsAux2 t ts [] ys f).2 := by
  have e:=permAuxMapPA shift unshift zero id f t ts ys [] id f (fun a=>congrArg f (permMapIdCF a).symm)
  rw [permMapIdCF ts,permMapIdCF ys] at e
  exact e
theorem permAuxSpecPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (t:α) (ts ys:List α) (r:List β) (f:List α → β) :
    (List.permutationsAux2 t ts r ys f).2=((List.permutationsAux2 t [] [] ys id).2.map fun x=>f (x++ts))++r := by
  rw [permAuxMapIdPA shift unshift zero,permAuxSecondCompPA shift unshift zero,permAuxSecondAppendPA shift unshift zero]
theorem permAuxPrimeMapPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α → β) (t:α) (ts:List α) :
    (List.permutations'Aux t ts).map (List.map f)=List.permutations'Aux (f t) (ts.map f) := by
  induction ts with
  | nil=>rfl
  | cons a ts ih=>
    change (f t::f a::ts.map f)::((List.permutations'Aux t ts).map (List.cons a)).map (List.map f)=(f t::f a::ts.map f)::(List.permutations'Aux (f t) (ts.map f)).map (List.cons (f a))
    apply congrArg (List.cons (f t::f a::ts.map f))
    rw [←ih,←basicMapComposePA shift unshift zero,←basicMapComposePA shift unshift zero]
    apply basicMapCongrPA shift unshift zero
    intro x _;rfl
theorem permAuxPrimeEqPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (t:α) (ts:List α) :
    List.permutations'Aux t ts=(List.permutationsAux2 t [] [ts++[t]] ts id).2 := by
  induction ts with
  | nil=>rfl
  | cons a ts ih=>
    rw [permAuxSecondConsPA shift unshift zero]
    change (t::a::ts)::(List.permutations'Aux t ts).map (List.cons a)=(t::a::ts++[])::(List.permutationsAux2 t [] [(a::ts)++[t]] ts (fun x=>a::x)).2
    rw [rotAppendNil (t::a::ts)]
    apply congrArg (List.cons (t::a::ts))
    rw [ih,←permAuxSecondAppendPA shift unshift zero,permAuxMapAppendCF,permAuxMapIdPA shift unshift zero,permAuxSecondAppendPA shift unshift zero]
    rfl
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u v
theorem permAuxFirstEqCF {α:Type u} {β:Type v} (t:α) (ts ys:List α) (r:List β) (f g:List α → β) : (List.permutationsAux2 t ts r ys f).1=(List.permutationsAux2 t ts r ys g).1 := by
  induction ys generalizing f g with
  | nil=>rfl
  | cons a ys ih=>exact congrArg (List.cons a) (ih _ _)
theorem permAuxMapCongrCF {α:Type u} {β:Type v} (t:α) (ts ys:List α) (r:List β) (f g:List α → β) (h:∀ x,f x=g x) : (List.permutationsAux2 t ts r ys f).2=(List.permutationsAux2 t ts r ys g).2 := by
  induction ys generalizing f g with
  | nil=>rfl
  | cons a ys ih=>
    have e1:(List.permutationsAux2 t ts r ys (fun x=>f (a::x))).1=(List.permutationsAux2 t ts r ys (fun x=>g (a::x))).1 := permAuxFirstEqCF t ts ys r _ _
    change f (t::a::(List.permutationsAux2 t ts r ys (fun x=>f (a::x))).1)::(List.permutationsAux2 t ts r ys (fun x=>f (a::x))).2=g (t::a::(List.permutationsAux2 t ts r ys (fun x=>g (a::x))).1)::(List.permutationsAux2 t ts r ys (fun x=>g (a::x))).2
    rw [e1,h,ih _ _ (fun x=>h (a::x))]
theorem permAuxMemPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (t:α) (ts ys l q:List α) :
    q∈(List.permutationsAux2 t ts [] ys (fun x=>l++x)).2 ↔ ∃ l1 l2:List α,l2≠[] ∧ ys=l1++l2 ∧ q=l++l1++t::l2++ts := by
  induction ys generalizing l with
  | nil=>
    constructor
    · intro h;nomatch h
    · rintro ⟨x,y,hy,e,_⟩
      cases x with
      | nil=>exact False.elim (hy e.symm)
      | cons a x=>nomatch e
  | cons a ys ih=>
    rw [permAuxSecondConsPA shift unshift zero]
    have e : (List.permutationsAux2 t ts [] ys (fun x=>l++a::x)).2 = (List.permutationsAux2 t ts [] ys (fun x=>(l++[a])++x)).2 := by
      apply permAuxMapCongrCF
      intro x
      exact (rotAppendAssoc l [a] x).symm
    rw [e]
    apply (basicConsMemPA shift unshift zero _ _ _).trans
    constructor
    · intro h
      cases h with
      | inl h=>
        refine ⟨[],a::ys,(fun h=>nomatch h),rfl,?_⟩
        rw [rotAppendNil l];exact h.trans (rotAppendAssoc l (t::a::ys) ts).symm
      | inr h=>
        obtain ⟨x,y,hy,e,hq⟩:=(ih (l++[a])).mp h
        refine ⟨a::x,y,hy,congrArg (List.cons a) e,?_⟩
        rw [hq,rotAppendAssoc l [a] x]
        rfl
    · rintro ⟨x,y,hy,e,hq⟩
      cases x with
      | nil=>
        apply Or.inl
        rw [rotAppendNil l] at hq
        exact hq.trans ((congrArg (fun z=>l++t::z++ts) e.symm).trans (rotAppendAssoc l (t::a::ys) ts))
      | cons b x=>
        have he:a::ys=b::(x++y):=e
        have hab:a=b:=(List.cons.inj he).1
        have ht:ys=x++y:=(List.cons.inj he).2
        subst b
        apply Or.inr
        apply (ih (l++[a])).mpr
        refine ⟨x,y,hy,ht,?_⟩
        rw [hq,rotAppendAssoc l [a] x]
        rfl
theorem permAuxMemIdPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (t:α) (ts ys q:List α) :
    q∈(List.permutationsAux2 t ts [] ys id).2 ↔ ∃ l1 l2:List α,l2≠[] ∧ ys=l1++l2 ∧ q=l1++t::l2++ts :=
  permAuxMemPA shift unshift zero t ts ys [] q
theorem permAuxFoldPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (t:α) (ts:List α) (r L:List (List α)) :
    L.foldr (fun y r=>(List.permutationsAux2 t ts r y id).2) r=(L.flatMap fun y=>(List.permutationsAux2 t ts [] y id).2)++r := by
  induction L with
  | nil=>rfl
  | cons a L ih=>
    change (List.permutationsAux2 t ts (L.foldr (fun y r=>(List.permutationsAux2 t ts r y id).2) r) a id).2=((List.permutationsAux2 t ts [] a id).2++L.flatMap (fun y=>(List.permutationsAux2 t ts [] y id).2))++r
    rw [←permAuxSecondAppendPA shift unshift zero,ih,rotAppendAssoc]
theorem permFlatMemPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (f:α → List β) (l:List α) (q:β) :
    q∈l.flatMap f ↔ ∃ a,a∈l ∧ q∈f a := by
  induction l with
  | nil=>exact ⟨fun h=>(nomatch h),fun ⟨_,h,_⟩=>(nomatch h)⟩
  | cons a l ih=>
    change q∈f a++l.flatMap f↔_
    apply (basicAppendMemPA shift unshift zero outside _ _ _).trans
    constructor
    · intro h
      cases h with
      | inl h=>exact ⟨a,List.Mem.head _,h⟩
      | inr h=>obtain ⟨b,hb,hq⟩:=ih.mp h;exact ⟨b,List.Mem.tail _ hb,hq⟩
    · rintro ⟨b,hb,hq⟩
      cases (basicConsMemPA shift unshift zero b a l).mp hb with
      | inl e=>exact Or.inl (e ▸ hq)
      | inr hb=>exact Or.inr (ih.mpr ⟨b,hb,hq⟩)
theorem permAuxFoldMemPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (t:α) (ts:List α) (r L:List (List α)) (q:List α) :
    q∈L.foldr (fun y r=>(List.permutationsAux2 t ts r y id).2) r ↔ q∈r ∨ ∃ l1 l2:List α,l1++l2∈L ∧ l2≠[] ∧ q=l1++t::l2++ts := by
  rw [permAuxFoldPA shift unshift zero]
  apply (basicAppendMemPA shift unshift zero outside _ _ _).trans
  constructor
  · intro h
    cases h with
    | inr h=>exact Or.inl h
    | inl h=>
      obtain ⟨a,ha,hq⟩:=(permFlatMemPA shift unshift zero outside _ L q).mp h
      obtain ⟨x,y,hy,e,hq⟩:=(permAuxMemIdPA shift unshift zero t ts a q).mp hq
      exact Or.inr ⟨x,y,e ▸ ha,hy,hq⟩
  · intro h
    cases h with
    | inl h=>exact Or.inr h
    | inr h=>
      obtain ⟨x,y,hxy,hy,hq⟩:=h
      exact Or.inl ((permFlatMemPA shift unshift zero outside _ L q).mpr ⟨x++y,hxy,(permAuxMemIdPA shift unshift zero t ts (x++y) q).mpr ⟨x,y,hy,rfl,hq⟩⟩)
end Peanlib.ScopeListSum

-- Reused independently verified Peanlib.ListPermRecClean from finite-structural permutation-factorial cohort.
namespace Peanlib.ListPermRecClean
@[elab_as_elim]
def recCF {α:Type u} {C:List α → List α → Sort v} (H0:∀ is,C [] is)
    (H1:∀ t ts is,C ts (t::is) → C is [] → C (t::ts) is) : ∀ l₁ l₂,C l₁ l₂
  | [],is => H0 is
  | t::ts,is => H1 t ts is (recCF H0 H1 ts (t::is)) (recCF H0 H1 is [])
  termination_by ts is => (ts.length+is.length,ts.length)
  decreasing_by
  · change Prod.Lex (fun a b:Nat=>a<b) (fun a b:Nat=>a<b) (ts.length+(is.length+1),ts.length) ((ts.length+1)+is.length,ts.length+1)
    rw [Nat.succ_add]
    exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · change Prod.Lex (fun a b:Nat=>a<b) (fun a b:Nat=>a<b) (is.length+0,is.length) ((ts.length+1)+is.length,ts.length+1)
    apply Prod.Lex.left
    exact Eq.mp (congrArg (fun z=>z<(ts.length+1)+is.length) (Nat.zero_add is.length)) (Nat.add_lt_add_right (Nat.succ_pos ts.length) is.length)
theorem recNil {α:Type u} {C:List α → List α → Sort v} (H0:∀ is,C [] is)
    (H1:∀ t ts is,C ts (t::is) → C is [] → C (t::ts) is) (l:List α) : recCF H0 H1 [] l=H0 l := by
  delta recCF
  delta recCF._unary
  rw [WellFounded.fix_eq]
theorem recCons {α:Type u} {C:List α → List α → Sort v} (H0:∀ is,C [] is)
    (H1:∀ t ts is,C ts (t::is) → C is [] → C (t::ts) is) (t:α) (ts is:List α) :
    recCF H0 H1 (t::ts) is=H1 t ts is (recCF H0 H1 ts (t::is)) (recCF H0 H1 is []) := by
  delta recCF
  delta recCF._unary
  rw [WellFounded.fix_eq]
def permAuxCF {α:Type u} (ts is:List α) : List (List α) :=
  recCF (fun _ => []) (fun t ts is ih1 ih2=>(is::ih2).foldr (fun y r=>(List.permutationsAux2 t ts r y id).2) ih1) ts is
def permCF {α:Type u} (l:List α) : List (List α) := l::permAuxCF l []
theorem auxNil {α:Type u} (l:List α) : permAuxCF [] l=[] := by
  delta permAuxCF
  exact recNil _ _ _
theorem auxCons {α:Type u} (t:α) (ts is:List α) :
    permAuxCF (t::ts) is=(permCF is).foldr (fun y r=>(List.permutationsAux2 t ts r y id).2) (permAuxCF ts (t::is)) := by
  delta permCF
  delta permAuxCF
  exact recCons _ _ _ _ _
end Peanlib.ListPermRecClean

namespace Peanlib.ScopeListSum
open Peanlib.ListPermRecClean
universe u v
theorem permAppendCommCF {α:Type u} (l r:List α) : (l++r).Perm (r++l) := by
  induction l with
  | nil=>rw [rotAppendNil r];exact List.Perm.refl r
  | cons a l ih=>exact (ih.cons a).trans List.perm_middle.symm
theorem permMemPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {l r:List α} (p:l.Perm r) (x:α) (h:x∈l) : x∈r := by
  induction p with
  | nil=>nomatch h
  | cons a p ih=>
    cases (basicConsMemPA shift unshift zero x a _).mp h with
    | inl e=>exact (basicConsMemPA shift unshift zero x a _).mpr (Or.inl e)
    | inr h=>exact (basicConsMemPA shift unshift zero x a _).mpr (Or.inr (ih h))
  | swap a b l=>
    cases (basicConsMemPA shift unshift zero x b _).mp h with
    | inl e=>exact (basicConsMemPA shift unshift zero x a _).mpr (Or.inr ((basicConsMemPA shift unshift zero x b _).mpr (Or.inl e)))
    | inr h=>
      cases (basicConsMemPA shift unshift zero x a _).mp h with
      | inl e=>exact (basicConsMemPA shift unshift zero x a _).mpr (Or.inl e)
      | inr h=>exact (basicConsMemPA shift unshift zero x a _).mpr (Or.inr ((basicConsMemPA shift unshift zero x b _).mpr (Or.inr h)))
  | trans p1 p2 ih1 ih2=>exact ih2 (ih1 h)
theorem permAuxSoundPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (ts is:List α) :
    ∀ q,q∈permAuxCF ts is → q.Perm (ts++is) := by
  apply recCF (C:=fun ts is=>∀ q,q∈permAuxCF ts is → q.Perm (ts++is))
  · intro is q h;rw [auxNil] at h;nomatch h
  · intro t ts is ih1 ih2 q h
    rw [auxCons] at h
    cases (permAuxFoldMemPA shift unshift zero outside t ts _ _ q).mp h with
    | inl h=>exact (ih1 q h).trans List.perm_middle
    | inr h=>
      obtain ⟨l1,l2,h,hn,eq⟩:=h
      have hp:(l1++l2).Perm is := by
        cases (basicConsMemPA shift unshift zero (l1++l2) is _).mp h with
        | inl e=>exact e.symm ▸ List.Perm.refl _
        | inr h=>have p:=ih2 (l1++l2) h;rw [rotAppendNil is] at p;exact p
      subst q
      exact ((List.perm_middle.append_right ts).trans ((hp.cons t).append_right ts)).trans ((permAppendCommCF is ts).cons t)
theorem permSoundPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (l q:List α) (h:q∈permCF l) : q.Perm l := by
  cases (basicConsMemPA shift unshift zero q l _).mp h with
  | inl e=>exact e.symm ▸ List.Perm.refl _
  | inr h=>have p:=permAuxSoundPA shift unshift zero outside l [] q h;rw [rotAppendNil l] at p;exact p
theorem permMapFlatMapCF {α:Type u} {β:Type v} {γ:Type w} (g:β → γ) (f:α → List β) (l:List α) :
    (l.flatMap f).map g=l.flatMap (fun x=>(f x).map g) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change (f a++l.flatMap f).map g=(f a).map g++l.flatMap (fun x=>(f x).map g)
    rw [permAuxMapAppendCF,ih]
theorem permFlatMapMapCF {α:Type u} {β:Type v} {γ:Type w} (g:α → β) (f:β → List γ) (l:List α) :
    (l.map g).flatMap f=l.flatMap (fun x=>f (g x)) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg (fun r=>f (g a)++r) ih
theorem permFlatMapCongrCF {α:Type u} {β:Type v} (f g:α → List β) (l:List α) (h:∀ x,f x=g x) :
    l.flatMap f=l.flatMap g := by
  induction l with
  | nil=>rfl
  | cons a l ih=>change f a++l.flatMap f=g a++l.flatMap g;rw [h a,ih]
theorem permPrimeMapPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α → β) (ts:List α) :
    ts.permutations'.map (List.map f)=(ts.map f).permutations' := by
  induction ts with
  | nil=>rfl
  | cons a ts ih=>
    change (ts.permutations'.flatMap (List.permutations'Aux a)).map (List.map f)=((ts.map f).permutations').flatMap (List.permutations'Aux (f a))
    rw [permMapFlatMapCF,←ih,permFlatMapMapCF]
    exact permFlatMapCongrCF _ _ _ (fun x=>permAuxPrimeMapPA shift unshift zero f a x)
end Peanlib.ScopeListSum

-- Clean native Array fold and accumulator scan from prior Peanlib finite-structural LookmapClean proof.
namespace Peanlib.LookmapClean
theorem appNil {α:Type u} (l:List α) : l++[]=l := by induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih
theorem appAssoc {α:Type u} (a b c:List α) : (a++b)++c=a++(b++c) := by induction a with | nil=>rfl | cons x a ih=>exact congrArg (List.cons x) ih
theorem concatAppend {α:Type u} (l:List α) (a:α) : l.concat a=l++[a] := by induction l with | nil=>rfl | cons b l ih=>exact congrArg (List.cons b) ih
theorem pushList {α:Type u} (xs:Array α) (a:α) : (xs.push a).toList=xs.toList++[a] := by cases xs with | mk l=>exact concatAppend l a
theorem takeStep {α:Type u} (l:List α) (i:Nat) (h:i<l.length) : l.take (i+1)=l.take i++[l[i]] := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>cases i with
    | zero=>rfl
    | succ i=>exact congrArg (List.cons a) (ih i (Nat.lt_of_succ_lt_succ h))
theorem takeFull {α:Type u} (l:List α) : l.take l.length=l := by induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih
-- Actual native foldrM has explicit index; all accumulator steps remain native, with no quotient axioms.
theorem foldNative {α:Type u} (xs:Array α) (i:Nat) (h:i≤xs.size) (l:List α) :
    Array.foldrM.fold (m:=Id) (fun a b=>a::b) xs 0 i h l=xs.toList.take i++l := by
  induction i generalizing l with
  | zero=>rfl
  | succ i ih=>
    have hi:i<xs.size:=Nat.lt_of_lt_of_le (Nat.lt_succ_self i) h
    change Array.foldrM.fold (m:=Id) (fun a b=>a::b) xs 0 i (Nat.le_of_lt hi) (xs[i]::l)=_
    rw [ih (Nat.le_of_lt hi)]
    have et:=takeStep xs.toList i (show i<xs.toList.length from hi)
    rw [et,Array.getElem_toList]
    exact (appAssoc (xs.toList.take i) [xs[i]] l).symm
theorem appendArray {α:Type u} (xs:Array α) (l:List α) : xs.toListAppend l=xs.toList++l := by
  unfold Array.toListAppend Array.foldr
  change Array.foldrM (m:=Id) (fun a b=>a::b) l xs xs.size 0=_
  unfold Array.foldrM
  rw [dif_pos (Nat.le_refl xs.size)]
  by_cases h:0<xs.size
  · rw [if_pos h]
    exact (foldNative xs xs.size (Nat.le_refl _) l).trans (congrArg (fun a=>a++l) (takeFull xs.toList))
  · rw [if_neg h]
    have e:xs.toList=[]:=by
      cases xs with
      | mk t=>cases t with | nil=>rfl | cons a t=>exact False.elim (h (Nat.succ_pos _))
    rw [e];rfl
def scan {α:Type u} (f:α → Option α) : List α → List α
  | []=>[]
  | a::l=>match f a with | none=>a::scan f l | some b=>b::l
theorem goScan {α:Type u} (f:α → Option α) (l:List α) (acc:Array α) : List.lookmap.go f l acc=acc.toList++scan f l := by
  induction l generalizing acc with
  | nil=>exact (appNil _).symm
  | cons a l ih=>
    rw [List.lookmap.go,scan]
    cases f a with
    | some b=>exact appendArray acc (b::l)
    | none=>
      change List.lookmap.go f l (acc.push a)=acc.toList++a::scan f l
      exact (ih (acc.push a)).trans ((congrArg (fun x=>x++scan f l) (pushList acc a)).trans (appAssoc acc.toList [a] (scan f l)))
theorem scanEq {α:Type u} (f:α → Option α) (l:List α) : l.lookmap f=scan f l := goScan f l #[]
theorem consSome {α:Type u} (f:α → Option α) (a b:α) (l:List α) (h:f a=some b) : (a::l).lookmap f=b::l := by
  rw [scanEq,scan,h]
theorem consNone {α:Type u} (f:α → Option α) (a:α) (l:List α) (h:f a=none) : (a::l).lookmap f=a::l.lookmap f := by
  rw [scanEq,scan,h];exact congrArg (List.cons a) (scanEq f l).symm
end Peanlib.LookmapClean

namespace Peanlib.ScopeListSum
open Peanlib.LookmapClean
universe u v
theorem lookmapArrayFoldPA {α:Type u} (unshift:VecUnshift) (xs:Array α) (i:Nat) (h:i≤xs.size) (l:List α) :
    Array.foldrM.fold (m:=Id) (fun a b=>a::b) xs 0 i h l=xs.toList.take i++l := by
  induction i generalizing l with
  | zero=>rfl
  | succ i ih=>
    have hi:i<xs.size:=Nat.lt_of_lt_of_le (Nat.lt_succ_self i) h
    change Array.foldrM.fold (m:=Id) (fun a b=>a::b) xs 0 i (Nat.le_of_lt hi) (xs[i]::l)=_
    rw [ih (Nat.le_of_lt hi)]
    have et:=basicTakeStepPA unshift xs.toList i (show i<xs.toList.length from hi)
    rw [et]
    have e:xs.toList.get ⟨i,hi⟩=xs[i]:=Array.getElem_toList hi
    rw [e]
    exact (rotAppendAssoc (xs.toList.take i) [xs[i]] l).symm
theorem lookmapAppendArrayPA {α:Type u} (unshift:VecUnshift) (xs:Array α) (l:List α) : xs.toListAppend l=xs.toList++l := by
  unfold Array.toListAppend Array.foldr
  change Array.foldrM (m:=Id) (fun a b=>a::b) l xs xs.size 0=_
  unfold Array.foldrM
  rw [dif_pos (Nat.le_refl xs.size)]
  by_cases h:0<xs.size
  · rw [if_pos h]
    exact (lookmapArrayFoldPA unshift xs xs.size (Nat.le_refl _) l).trans (congrArg (fun a=>a++l) (basicTakeAllCF xs.toList))
  · rw [if_neg h]
    have e:xs.toList=[]:=by cases xs with | mk t=>cases t with | nil=>rfl | cons a t=>exact False.elim (h (Nat.succ_pos _))
    rw [e];rfl
theorem lookmapGoScanPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α → Option α) (l:List α) (acc:Array α) :
    List.lookmap.go f l acc=acc.toList++scan f l := by
  induction l generalizing acc with
  | nil=>exact (basicAppendNilRightPA shift zero _).symm
  | cons a l ih=>
    rw [List.lookmap.go,scan]
    cases f a with
    | some b=>exact lookmapAppendArrayPA unshift acc (b::l)
    | none=>
      change List.lookmap.go f l (acc.push a)=acc.toList++a::scan f l
      exact (ih (acc.push a)).trans ((congrArg (fun x=>x++scan f l) (pushList acc a)).trans (basicAppendAssocPA shift zero acc.toList [a] (scan f l)))
theorem lookmapEqScanPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α → Option α) (l:List α) :
    l.lookmap f=scan f l := lookmapGoScanPA shift unshift zero f l #[]
theorem lookmapGoAppendPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α → Option α) (l:List α) (acc:Array α) :
    List.lookmap.go f l acc=acc.toListAppend (l.lookmap f) :=
  (lookmapGoScanPA shift unshift zero f l acc).trans ((congrArg (fun x=>acc.toList++x) (lookmapEqScanPA shift unshift zero f l).symm).trans (lookmapAppendArrayPA unshift acc (l.lookmap f)).symm)
theorem lookmapConsPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α → Option α) (a:α) (l:List α) :
    (a::l).lookmap f=match f a with | none=>a::l.lookmap f | some b=>b::l := by
  rw [lookmapEqScanPA shift unshift zero,scan]
  cases f a with
  | none=>exact congrArg (List.cons a) (lookmapEqScanPA shift unshift zero f l).symm
  | some b=>rfl
theorem lookmapMapPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α → Option α) (g:α → β) (h:∀ a,∀ b∈f a,g a=g b) (l:List α) :
    (l.lookmap f).map g=l.map g := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    rw [lookmapConsPA shift unshift zero]
    cases e:f a
    case none=>exact congrArg (List.cons (g a)) ih
    case some b=>exact congrArg (fun x=>x::l.map g) (h a b e).symm
theorem lookmapCongrPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f g:α → Option α) (l:List α) (h:∀ a∈l,f a=g a) :
    l.lookmap f=l.lookmap g := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    rw [lookmapConsPA shift unshift zero,lookmapConsPA shift unshift zero,h a ((basicConsMemPA shift unshift zero a a l).mpr (Or.inl rfl))]
    cases g a with
    | some b=>rfl
    | none=>exact congrArg (List.cons a) (ih (fun x hx=>h x ((basicConsMemPA shift unshift zero x a l).mpr (Or.inr hx))))
theorem lookmapIdPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α → Option α) (h:∀ a,∀ b∈f a,a=b) (l:List α) :
    l.lookmap f=l := by
  have e:=lookmapMapPA shift unshift zero f id h l
  rw [permMapIdCF,permMapIdCF] at e
  exact e
theorem lookmapLengthPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α → Option α) (l:List α) : (l.lookmap f).length=l.length :=
  (basicMapLengthCF (fun _:α=>()) _).symm.trans ((congrArg List.length (lookmapMapPA shift unshift zero f (fun _=>()) (fun _ _ _=>rfl) l)).trans (basicMapLengthCF (fun _:α=>()) l))
theorem lookmapPairTransportPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {R:α → α → Prop} (sym:∀ a b,R a b → R b a) {l r:List α} (p:l.Perm r) (h:l.Pairwise R) :
    r.Pairwise R := by
  induction p with
  | nil=>exact h
  | cons a p ih=>
    cases h with
    | cons hn hs=>exact List.Pairwise.cons (fun b hb=>hn b (permMemPA shift unshift zero p.symm b hb)) (ih hs)
  | swap a b l=>
    cases h with
    | cons hn hs=>
      cases hs with
      | cons hn2 hs2=>
        apply List.Pairwise.cons
        · intro x hx
          cases (basicConsMemPA shift unshift zero x b l).mp hx with
          | inl he=>exact he.symm ▸ sym b a (hn a (List.Mem.head _))
          | inr hm=>exact hn2 x hm
        · exact List.Pairwise.cons (fun x hx=>hn x (List.Mem.tail _ hx)) hs2
  | trans p q ih1 ih2=>exact ih2 (ih1 h)
theorem lookmapPermPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α → Option α) {l r:List α}
    (h:l.Pairwise (fun a b=>∀ c∈f a,∀ d∈f b,a=b∧c=d)) (p:l.Perm r) : (l.lookmap f).Perm (r.lookmap f) := by
  induction p with
  | nil=>exact List.Perm.nil
  | cons a p ih=>
    cases h with
    | cons hn hs=>
      rw [lookmapConsPA shift unshift zero,lookmapConsPA shift unshift zero]
      cases f a with
      | none=>exact (ih hs).cons a
      | some b=>exact p.cons b
  | swap a b l=>
    rw [lookmapConsPA shift unshift zero f b (a::l),lookmapConsPA shift unshift zero f a (b::l)]
    cases ea:f a <;> cases eb:f b
    case none.none=>
      change (b::(a::l).lookmap f).Perm (a::(b::l).lookmap f)
      rw [lookmapConsPA shift unshift zero f a l,ea,lookmapConsPA shift unshift zero f b l,eb]
      exact List.Perm.swap _ _ _
    case none.some d=>
      change (d::a::l).Perm (a::(b::l).lookmap f)
      rw [lookmapConsPA shift unshift zero f b l,eb]
      exact List.Perm.swap _ _ _
    case some.none c=>
      change (b::(a::l).lookmap f).Perm (c::b::l)
      rw [lookmapConsPA shift unshift zero f a l,ea]
      exact List.Perm.swap _ _ _
    case some.some c d=>
      change (d::a::l).Perm (c::b::l)
      cases h with
      | cons hn hs=>
        obtain ⟨he,hv⟩:=hn a (List.Mem.head _) d eb c ea
        subst b
        subst d
        exact List.Perm.refl _
  | trans p q ih1 ih2=>
    exact (ih1 h).trans (ih2 (lookmapPairTransportPA shift unshift zero (fun a b hab c hc d hd=>let e:=hab d hd c hc;⟨e.1.symm,e.2.symm⟩) p h))
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u v

theorem sigmaKeyMemPA {α:Type u} {β:α →  Type v} (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (l:List (Sigma β)) :
    a∈l.keys ↔ ∃ b:β a,Sigma.mk a b∈l := by
  change a∈l.map Sigma.fst ↔ _
  constructor
  · intro h
    obtain ⟨p,hp,e⟩:=(basicMapMemPA s us z Sigma.fst l a).mp h
    cases p with | mk k b=>cases e;exact ⟨b,hp⟩
  · intro h;obtain ⟨b,h⟩:=h
    exact (basicMapMemPA s us z Sigma.fst l a).mpr ⟨Sigma.mk a b,h,rfl⟩

theorem sigmaKeyBackPA {α:Type u} {β:α →  Type v} (s:VecShift) (us:VecUnshift) (z:VecZero) {p:Sigma β} {l:List (Sigma β)} (h:p∈l) : p.1∈l.keys := by
  cases p with | mk a b=>exact (sigmaKeyMemPA s us z a l).mpr ⟨b,h⟩

theorem sigmaKeyNoPA {α:Type u} {β:α →  Type v} (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (l:List (Sigma β)) :
    a∉l.keys ↔ ∀ b:β a,Sigma.mk a b∉l := by
  constructor
  · intro h b hb;exact h ((sigmaKeyMemPA s us z a l).mpr ⟨b,hb⟩)
  · intro h hk;obtain ⟨b,hb⟩:=(sigmaKeyMemPA s us z a l).mp hk;exact h b hb

theorem sigmaKeyNePA {α:Type u} {β:α →  Type v} (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (l:List (Sigma β)) :
    a∉l.keys ↔ ∀ p:Sigma β,p∈l →  a≠p.1 := by
  constructor
  · intro h p hp e;exact h (e.symm ▸ sigmaKeyBackPA s us z hp)
  · intro h hk;obtain ⟨b,hb⟩:=(sigmaKeyMemPA s us z a l).mp hk;exact h ⟨a,b⟩ hb rfl

theorem sigmaNodupConsPA {α:Type u} {β:α →  Type v} (s:VecShift) (us:VecUnshift) (z:VecZero) (p:Sigma β) (l:List (Sigma β)) :
    (p::l).NodupKeys ↔ p.1∉l.keys ∧ l.NodupKeys := nodupConsPA s us z p.1 l.keys

theorem sigmaNodupPairPA {α:Type u} {β:α →  Type v} (s:VecShift) (us:VecUnshift) (z:VecZero) (l:List (Sigma β)) :
    l.NodupKeys ↔ List.Pairwise (fun p q:Sigma β=>p.1≠q.1) l := by
  induction l with
  | nil=>exact ⟨fun _=>.nil,fun _=>.nil⟩
  | cons p l ih=>
    constructor
    · intro h
      obtain ⟨no,rest⟩:=(sigmaNodupConsPA s us z p l).mp h
      exact .cons ((sigmaKeyNePA s us z p.1 l).mp no) (ih.mp rest)
    · intro h
      cases h with | cons hn ht=> exact (sigmaNodupConsPA s us z p l).mpr ⟨(sigmaKeyNePA s us z p.1 l).mpr hn,ih.mpr ht⟩

theorem sigmaKeyEqPA {α:Type u} {β:α →  Type v} (s:VecShift) (us:VecUnshift) (z:VecZero) (strict:SortStrict) (l:List (Sigma β)) (nd:l.NodupKeys) {p q:Sigma β} (hp:p∈l) (hq:q∈l) (e:p.1=q.1) : p=q := by
  obtain ⟨i,ei⟩:=basicMemGetPA s z hp
  obtain ⟨j,ej⟩:=basicMemGetPA s z hq
  have il:i.val<l.keys.length:=(basicMapLengthCF Sigma.fst l).symm ▸ i.isLt
  have jl:j.val<l.keys.length:=(basicMapLengthCF Sigma.fst l).symm ▸ j.isLt
  have xi : l.keys.get ⟨i.val,il⟩=p.1 := (basicMapReadPA us Sigma.fst l i.val i.isLt il).symm.trans (congrArg Sigma.fst ei)
  have xj : l.keys.get ⟨j.val,jl⟩=q.1 := (basicMapReadPA us Sigma.fst l j.val j.isLt jl).symm.trans (congrArg Sigma.fst ej)
  have finEq:= (nodupInjectivePA s us z strict l.keys).mp nd (xi.trans (e.trans xj.symm))
  have vals:i.val=j.val:=congrArg (fun k:Fin l.keys.length=>k.val) finEq
  have ij:i=j:=Fin.eq_of_val_eq vals
  cases ij
  exact ei.symm.trans ej

theorem sigmaKeyMkEqPA {α:Type u} {β:α →  Type v} (s:VecShift) (us:VecUnshift) (z:VecZero) (strict:SortStrict) (a:α) (b c:β a) (l:List (Sigma β)) (nd:l.NodupKeys) (hb:Sigma.mk a b∈l) (hc:Sigma.mk a c∈l) : b=c := by
  have e:=sigmaKeyEqPA s us z strict l nd hb hc rfl
  exact eq_of_heq (Sigma.mk.inj e).2

theorem sigmaSubMemCF {α:Type u} {l r:List α} (h:l.Sublist r) {a:α} (ha:a∈l) : a∈r := by
  induction h with
  | slnil=>exact False.elim (nomatch ha)
  | cons p h ih=>exact .tail _ (ih ha)
  | cons_cons p h ih=>cases ha with | head=>exact .head _ | tail _ hh=>exact .tail _ (ih hh)

theorem sigmaPairSubCF {α:Type u} {R:α →  α →  Prop} {l r:List α} (h:l.Sublist r) (pp:List.Pairwise R r) : List.Pairwise R l := by
  induction h with
  | slnil=>exact .nil
  | cons p h ih=>cases pp with | cons hq ht=>exact ih ht
  | cons_cons p h ih=>
    cases pp with
    | cons hq ht=>
      apply List.Pairwise.cons _ (ih ht)
      intro q hmem
      exact hq q (sigmaSubMemCF h hmem)

theorem sigmaKeySubPA {α:Type u} {β:α →  Type v} (s:VecShift) (us:VecUnshift) (z:VecZero) {l r:List (Sigma β)} (h:l.Sublist r) (nd:r.NodupKeys) : l.NodupKeys :=
  (sigmaNodupPairPA s us z l).mpr (sigmaPairSubCF h ((sigmaNodupPairPA s us z r).mp nd))

theorem sigmaKeyAppendCF {α:Type u} {β:α →  Type v} (l r:List (Sigma β)) : (l++r).keys=l.keys++r.keys := by
  induction l with | nil=>rfl | cons p l ih=>exact congrArg (List.cons p.1) ih

theorem sigmaKeyMiddlePA {α:Type u} {β:α →  Type v} (s:VecShift) (us:VecUnshift) (z:VecZero) (p:Sigma β) (l r:List (Sigma β)) :
    (l++p::r).NodupKeys ↔ (p::(l++r)).NodupKeys := by
  change (l++p::r).keys.Nodup ↔ (p::(l++r)).keys.Nodup
  rw [sigmaKeyAppendCF]
  change (l.keys++p.1::r.keys).Nodup ↔ (p.1::(l++r).keys).Nodup
  rw [sigmaKeyAppendCF]
  exact nodupMiddlePA s us z p.1 l.keys r.keys

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u
abbrev BasicLenUnique := ∀ n m:Nat,NLe n m → NLe m n → n=m
def basicUpFinPA (shift:VecShift) {n:Nat} (i:Fin n) : Fin (n+1) := ⟨i.val+1,(nLtIff _ _).mp (shift n i.val ((nLtIff _ _).mpr i.isLt))⟩
def basicZeroFinPA (zero:VecZero) (n:Nat) : Fin (n+1) := ⟨0,(nLtIff _ _).mp (zero n)⟩
def basicDownFinPA (unshift:VecUnshift) {n:Nat} (i:Fin (n+1)) (h:0<i.val) : Fin n :=
  match i with
  | ⟨0,_hi⟩=>False.elim (Nat.lt_irrefl _ h)
  | ⟨k+1,hi⟩=>⟨k,(nLtIff _ _).mp (unshift n k ((nLtIff _ _).mpr hi))⟩
theorem basicDownFinValuePA (unshift:VecUnshift) {n:Nat} (i:Fin (n+1)) (h:0<i.val) : (basicDownFinPA unshift i h).val+1=i.val := by
  obtain ⟨i,hi⟩:=i
  cases i with | zero=>exact False.elim (Nat.lt_irrefl _ h) | succ i=>rfl
theorem basicDownFinOrderPA (unshift:VecUnshift) {n:Nat} (i j:Fin (n+1)) (hi:0<i.val) (hj:0<j.val) (h:i.val<j.val) : (basicDownFinPA unshift i hi).val<(basicDownFinPA unshift j hj).val := by
  have e:(basicDownFinPA unshift i hi).val+1<(basicDownFinPA unshift j hj).val+1:=by rw [basicDownFinValuePA,basicDownFinValuePA];exact h
  exact (nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr e))
theorem basicDownReadPA {α:Type u} (unshift:VecUnshift) (b:α) (l:List α) (i:Fin (b::l).length) (h:0<i.val) : l.get (basicDownFinPA unshift i h)=(b::l).get i := by
  obtain ⟨i,hi⟩:=i
  cases i with | zero=>exact False.elim (Nat.lt_irrefl _ h) | succ i=>rfl
def basicEmbeddingCF {α:Type u} (l t:List α) : Prop := ∃ f:Fin l.length → Fin t.length,
    (∀ i j,i.val<j.val → (f i).val<(f j).val) ∧ ∀ i,l.get i=t.get (f i)
theorem basicNilSubCF {α:Type u} (l:List α) : ([]:List α).Sublist l := by induction l with | nil=>exact List.Sublist.slnil | cons a l ih=>exact List.Sublist.cons _ ih
theorem basicEmbeddingSkipPA {α:Type u} (shift:VecShift) (l t:List α) (b:α) (h:basicEmbeddingCF l t) : basicEmbeddingCF l (b::t) := by
  obtain ⟨f,hf,hr⟩:=h
  exact ⟨fun i=>basicUpFinPA shift (f i),fun i j hij=>(nLtIff _ _).mp (shift _ _ ((nLtIff _ _).mpr (hf i j hij))),hr⟩
def basicEmbKeepMapPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {l t:List α} (a:α) (f:Fin l.length → Fin t.length) (i:Fin (a::l).length) : Fin (a::t).length :=
  match i with
  | ⟨0,_⟩=>basicZeroFinPA zero _
  | ⟨k+1,h⟩=>basicUpFinPA shift (f ⟨k,(nLtIff _ _).mp (unshift l.length k ((nLtIff _ _).mpr h))⟩)
theorem basicEmbeddingKeepPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (a:α) (l t:List α) (h:basicEmbeddingCF l t) : basicEmbeddingCF (a::l) (a::t) := by
  obtain ⟨f,hf,hr⟩:=h
  refine ⟨basicEmbKeepMapPA shift unshift zero a f,?_,?_⟩
  · intro i j hij
    obtain ⟨i,hi⟩:=i;obtain ⟨j,hj⟩:=j
    cases i with
    | zero=>cases j with
      | zero=>exact False.elim (Nat.lt_irrefl _ hij)
      | succ j=>exact (nLtIff _ _).mp (zero _)
    | succ i=>cases j with
      | zero=>exact False.elim (Nat.not_lt_zero _ hij)
      | succ j=>
        have hi':i<l.length:=(nLtIff _ _).mp (unshift l.length i ((nLtIff _ _).mpr hi))
        have hj':j<l.length:=(nLtIff _ _).mp (unshift l.length j ((nLtIff _ _).mpr hj))
        have h':i<j:=(nLtIff _ _).mp (unshift j i ((nLtIff _ _).mpr hij))
        exact (nLtIff _ _).mp (shift _ _ ((nLtIff _ _).mpr (hf ⟨i,hi'⟩ ⟨j,hj'⟩ h')))
  · intro i
    obtain ⟨i,hi⟩:=i
    cases i with
    | zero=>rfl
    | succ i=>exact hr ⟨i,(nLtIff _ _).mp (unshift l.length i ((nLtIff _ _).mpr hi))⟩
theorem basicSubToEmbedPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {l t:List α} (h:l.Sublist t) : basicEmbeddingCF l t := by
  induction h with
  | slnil=>exact ⟨fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i⟩
  | @cons l t a h ih=>exact basicEmbeddingSkipPA shift l t a ih
  | @cons_cons l t a h ih=>exact basicEmbeddingKeepPA shift unshift zero a l t ih
theorem basicEmbedTailDecompPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (a b:α) (l t:List α) (h:basicEmbeddingCF (a::l) (b::t)) :
    basicEmbeddingCF (a::l) t ∨ a=b ∧ basicEmbeddingCF l t := by
  obtain ⟨f,hf,hr⟩:=h
  let i0:Fin (a::l).length:=basicZeroFinPA zero l.length
  have e0:=hr i0
  cases e:(f i0).val with
  | zero=>
    have hfe:f i0=basicZeroFinPA zero t.length:=Fin.eq_of_val_eq e
    have eq:a=b:=by rw [hfe] at e0;exact e0
    right
    refine ⟨eq,?_⟩
    have hpos:∀ i:Fin l.length,0<(f (basicUpFinPA shift i)).val:=fun i=>by
      have h':=hf i0 (basicUpFinPA shift i) ((nLtIff _ _).mp (zero i.val))
      exact e ▸ h'
    refine ⟨fun i=>basicDownFinPA unshift (f (basicUpFinPA shift i)) (hpos i),?_,?_⟩
    · intro i j hij
      exact basicDownFinOrderPA unshift _ _ (hpos i) (hpos j) (hf _ _ ((nLtIff _ _).mp (shift _ _ ((nLtIff _ _).mpr hij))))
    · intro i
      exact (hr (basicUpFinPA shift i)).trans (basicDownReadPA unshift b t _ (hpos i)).symm
  | succ k=>
    left
    have hpos:∀ i:Fin (a::l).length,0<(f i).val:=fun i=>by
      by_cases hi:i.val=0
      · have eq:i=i0:=Fin.eq_of_val_eq hi
        rw [eq,e];exact (nLtIff _ _).mp (zero k)
      · have hp:0<i.val:=Nat.pos_of_ne_zero hi
        have hh:=hf i0 i hp
        exact Nat.lt_trans (e.symm ▸ (nLtIff _ _).mp (zero k)) hh
    refine ⟨fun i=>basicDownFinPA unshift (f i) (hpos i),?_,?_⟩
    · intro i j hij;exact basicDownFinOrderPA unshift _ _ (hpos i) (hpos j) (hf i j hij)
    · intro i;exact (hr i).trans (basicDownReadPA unshift b t _ (hpos i)).symm
theorem basicEmbedToSubPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l t:List α) (h:basicEmbeddingCF l t) : l.Sublist t := by
  induction t generalizing l with
  | nil=>cases l with
    | nil=>exact List.Sublist.slnil
    | cons a l=>
      obtain ⟨f,_,_⟩:=h
      exact False.elim (Nat.not_lt_zero _ (f (basicZeroFinPA zero l.length)).isLt)
  | cons b t ih=>cases l with
    | nil=>exact basicNilSubCF (b::t)
    | cons a l=>
      cases basicEmbedTailDecompPA shift unshift zero a b l t h with
      | inl h=>exact List.Sublist.cons _ (ih _ h)
      | inr bran=>
        obtain ⟨he,htail⟩:=bran
        cases he
        exact List.Sublist.cons_cons _ (ih _ htail)
theorem basicConsSublistIffPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (a b:α) (l t:List α) : (a::l).Sublist (b::t)↔(a::l).Sublist t ∨ a=b ∧ l.Sublist t := by
  constructor
  · intro h
    cases basicEmbedTailDecompPA shift unshift zero a b l t (basicSubToEmbedPA shift unshift zero h) with
    | inl h=>exact Or.inl (basicEmbedToSubPA shift unshift zero _ _ h)
    | inr h=>exact Or.inr ⟨h.1,basicEmbedToSubPA shift unshift zero _ _ h.2⟩
  · intro h
    cases h with
    | inl h=>exact basicEmbedToSubPA shift unshift zero _ _ (basicEmbeddingSkipPA shift _ _ b (basicSubToEmbedPA shift unshift zero h))
    | inr h=>obtain ⟨e,h⟩:=h;cases e;exact basicEmbedToSubPA shift unshift zero _ _ (basicEmbeddingKeepPA shift unshift zero a l t (basicSubToEmbedPA shift unshift zero h))
theorem basicSubLenPA {α:Type u} (s:BasicLEShift) {l t:List α} (h:l.Sublist t) : l.length≤t.length := by
  induction h with
  | slnil=>exact Nat.le_refl _
  | cons a h ih=>exact Nat.le.step ih
  | cons_cons a h ih=>exact (nLeIff _ _).mp (s _ _ ((nLeIff _ _).mpr ih))
theorem basicSubEqLenPA {α:Type u} (s:BasicLEShift) {l t:List α} (h:l.Sublist t) (he:l.length=t.length) : l=t := by
  induction h with
  | slnil=>rfl
  | @cons l t a h ih=>exact False.elim (Nat.not_succ_le_self _ (he ▸ basicSubLenPA s h))
  | cons_cons a h ih=>exact congrArg (List.cons a) (ih (Nat.succ.inj he))
theorem basicSubAntisymmPA {α:Type u} (s:BasicLEShift) (unique:BasicLenUnique) {l t:List α} (h:l.Sublist t) (g:t.Sublist l) : l=t :=
  basicSubEqLenPA s h (unique _ _ ((nLeIff _ _).mpr (basicSubLenPA s h)) ((nLeIff _ _).mpr (basicSubLenPA s g)))
theorem basicSubSingletonPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (s:BasicLEShift) (a:α) (l:List α) : l.Sublist [a]↔l=[] ∨ l=[a] := by
  constructor
  · intro h
    cases l with
    | nil=>exact Or.inl rfl
    | cons b l=>
      have he:(b::l).length≤1:=basicSubLenPA s h
      cases l with
      | nil=>exact Or.inr (basicSubEqLenPA s h rfl)
      | cons c l=>exact False.elim (Nat.not_succ_le_self 1 (Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) he))
  · intro h
    cases h with
    | inl e=>cases e;exact basicNilSubCF [a]
    | inr e=>cases e;exact basicEmbedToSubPA shift unshift zero _ _ (basicEmbeddingKeepPA shift unshift zero a [] [] (basicSubToEmbedPA shift unshift zero List.Sublist.slnil))
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u v

theorem sigmaEraseHitCF {α:Type u} {β:α →  Type v} [DecidableEq α] (a:α) (p:Sigma β) (l:List (Sigma β)) (h:a=p.1) : List.kerase a (p::l)=l := by
  change (bif decide (a=p.1) then l else p::List.kerase a l)=l
  rw [decide_eq_true h];rfl

theorem sigmaEraseMissCF {α:Type u} {β:α →  Type v} [DecidableEq α] (a:α) (p:Sigma β) (l:List (Sigma β)) (h:a≠p.1) : List.kerase a (p::l)=p::List.kerase a l := by
  change (bif decide (a=p.1) then l else p::List.kerase a l)=p::List.kerase a l
  rw [decide_eq_false h];rfl

theorem sigmaEraseEmbPA {α:Type u} {β:α →  Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (l:List (Sigma β)) : basicEmbeddingCF (List.kerase a l) l := by
  induction l with
  | nil=>exact basicSubToEmbedPA s us z List.Sublist.slnil
  | cons p l ih=>
    by_cases e:a=p.1
    · rw [sigmaEraseHitCF a p l e]
      exact basicEmbeddingSkipPA s l l p ⟨id,fun _ _ h=>h,fun _=>rfl⟩
    · rw [sigmaEraseMissCF a p l e]
      exact basicEmbeddingKeepPA s us z p _ _ ih

theorem sigmaEraseSubPA {α:Type u} {β:α →  Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (l:List (Sigma β)) : (List.kerase a l).Sublist l := basicEmbedToSubPA s us z _ _ (sigmaEraseEmbPA s us z a l)

theorem sigmaEraseSplitPA {α:Type u} {β:α →  Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (l:List (Sigma β)) (h:a∈l.keys) :
    ∃ (b:β a) (pre suf:List (Sigma β)),a∉pre.keys∧l=pre++Sigma.mk a b::suf∧List.kerase a l=pre++suf := by
  induction l with
  | nil=>exact False.elim (nomatch h)
  | cons p l ih=>
    by_cases e:a=p.1
    · cases p with
      | mk k b=>cases e;exact ⟨b,[],l,(fun h=>nomatch h),rfl,sigmaEraseHitCF _ _ _ rfl⟩
    · have ht:a∈l.keys := by
        change a∈p.1::l.keys at h
        cases (basicConsMemPA s us z a p.1 l.keys).mp h with | inl x=>exact False.elim (e x) | inr x=>exact x
      obtain ⟨b,pre,suf,hn,el,ee⟩:=ih ht
      refine ⟨b,p::pre,suf,?_,congrArg (List.cons p) el, (sigmaEraseMissCF a p l e).trans (congrArg (List.cons p) ee)⟩
      intro hh
      cases (basicConsMemPA s us z a p.1 pre.keys).mp hh with | inl ex=>exact e ex | inr hh=>exact hn hh

theorem sigmaEraseAppendLeftPA {α:Type u} {β:α →  Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (l r:List (Sigma β)) (h:a∈l.keys) : List.kerase a (l++r)=List.kerase a l++r := by
  induction l with
  | nil=>exact False.elim (nomatch h)
  | cons p l ih=>
    by_cases e:a=p.1
    · exact (sigmaEraseHitCF a p (l++r) e).trans (congrArg (fun t=>t++r) (sigmaEraseHitCF a p l e).symm)
    · have ht:a∈l.keys := by
        change a∈p.1::l.keys at h
        cases (basicConsMemPA s us z a p.1 l.keys).mp h with | inl ex=>exact False.elim (e ex) | inr ht=>exact ht
      change List.kerase a (p::(l++r))=List.kerase a (p::l)++r
      rw [sigmaEraseMissCF a p (l++r) e,sigmaEraseMissCF a p l e]
      exact congrArg (List.cons p) (ih ht)

theorem sigmaEraseAppendRightPA {α:Type u} {β:α →  Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (l r:List (Sigma β)) (h:a∉l.keys) : List.kerase a (l++r)=l++List.kerase a r := by
  induction l with
  | nil=>rfl
  | cons p l ih=>
    have no:a≠p.1:=fun e=>h ((basicConsMemPA s us z a p.1 l.keys).mpr (Or.inl e))
    have nt:a∉l.keys:=fun e=>h ((basicConsMemPA s us z a p.1 l.keys).mpr (Or.inr e))
    change List.kerase a (p::(l++r))=p::(l++List.kerase a r)
    rw [sigmaEraseMissCF a p (l++r) no]
    exact congrArg (List.cons p) (ih nt)

theorem sigmaLookupHitCF {α:Type u} {β:α →  Type v} [DecidableEq α] (a:α) (b:β a) (l:List (Sigma β)) : List.lookupAll a (Sigma.mk a b::l)=b::List.lookupAll a l := by
  change (if h:a=a then (@Eq.recOn α a (fun x _=>β x) a h b)::List.lookupAll a l else List.lookupAll a l)=_
  exact dif_pos rfl

theorem sigmaLookupMissCF {α:Type u} {β:α →  Type v} [DecidableEq α] (a:α) (p:Sigma β) (l:List (Sigma β)) (h:a≠p.1) : List.lookupAll a (p::l)=List.lookupAll a l := by
  cases p with | mk k b=>change (if e:k=a then Eq.recOn e b::List.lookupAll a l else List.lookupAll a l)=_;rw [dif_neg (fun e=>h e.symm)]

theorem sigmaLookupEmbPA {α:Type u} {β:α →  Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (l:List (Sigma β)) : basicEmbeddingCF ((List.lookupAll a l).map (Sigma.mk a)) l := by
  induction l with
  | nil=>exact basicSubToEmbedPA s us z List.Sublist.slnil
  | cons p l ih=>
    cases p with
    | mk k b=>
      by_cases e:k=a
      · cases e
        rw [sigmaLookupHitCF]
        exact basicEmbeddingKeepPA s us z (Sigma.mk a b) _ _ ih
      · rw [sigmaLookupMissCF a (Sigma.mk k b) l (fun e'=>e e'.symm)]
        exact basicEmbeddingSkipPA s _ _ (Sigma.mk k b) ih

theorem sigmaLookupSubPA {α:Type u} {β:α →  Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (l:List (Sigma β)) : ((List.lookupAll a l).map (Sigma.mk a)).Sublist l := basicEmbedToSubPA s us z _ _ (sigmaLookupEmbPA s us z a l)

theorem sigmaLookupMemPA {α:Type u} {β:α →  Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (b:β a) (l:List (Sigma β)) : b∈List.lookupAll a l ↔ Sigma.mk a b∈l := by
  constructor
  · intro h
    exact sigmaSubMemCF (sigmaLookupSubPA s us z a l) ((basicMapMemPA s us z (Sigma.mk a) _ _).mpr ⟨b,h,rfl⟩)
  · intro h
    induction l with
    | nil=>exact False.elim (nomatch h)
    | cons p l ih=>
      cases p with | mk k c=>
        by_cases e:k=a
        · cases e
          rw [sigmaLookupHitCF]
          cases (basicConsMemPA s us z (Sigma.mk a b) (Sigma.mk a c) l).mp h with
          | inl eq=>exact (basicConsMemPA s us z b c _).mpr (Or.inl (eq_of_heq (Sigma.mk.inj eq).2))
          | inr ht=>exact (basicConsMemPA s us z b c _).mpr (Or.inr (ih ht))
        · rw [sigmaLookupMissCF a (Sigma.mk k c) l (fun e'=>e e'.symm)]
          cases (basicConsMemPA s us z (Sigma.mk a b) (Sigma.mk k c) l).mp h with
          | inl eq=>exact False.elim (e (congrArg Sigma.fst eq).symm)
          | inr ht=>exact ih ht

theorem sigmaEraseAbsentPA {α:Type u} {β:α →  Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (l:List (Sigma β)) (h:a∉l.keys) : List.kerase a l=l := by
  induction l with
  | nil=>rfl
  | cons p l ih=>
    have no:a≠p.1:=fun e=>h ((basicConsMemPA s us z a p.1 l.keys).mpr (Or.inl e))
    have nt:a∉l.keys:=fun e=>h ((basicConsMemPA s us z a p.1 l.keys).mpr (Or.inr e))
    exact (sigmaEraseMissCF a p l no).trans (congrArg (List.cons p) (ih nt))

theorem sigmaEraseKeySubsetPA {α:Type u} {β:α →  Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a b:α) (l:List (Sigma β)) (h:b∈(List.kerase a l).keys) : b∈l.keys := by
  obtain ⟨c,hc⟩:=(sigmaKeyMemPA s us z b _).mp h
  exact (sigmaKeyMemPA s us z b l).mpr ⟨c,sigmaSubMemCF (sigmaEraseSubPA s us z a l) hc⟩

def sigmaDecMemCF {α:Type u} [DecidableEq α] (a:α) : (l:List α) →  Decidable (a∈l)
  | []=>isFalse (fun h=>nomatch h)
  | b::l=>match (inferInstance:Decidable (a=b)) with
    | isTrue e=>isTrue (e ▸ List.Mem.head l)
    | isFalse e=>match sigmaDecMemCF a l with
      | isTrue h=>isTrue (.tail _ h)
      | isFalse h=>isFalse (fun x=>by cases x with | head=>exact e rfl | tail _ x=>exact h x)

theorem sigmaEraseCommPA {α:Type u} {β:α →  Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a b:α) (l:List (Sigma β)) : List.kerase b (List.kerase a l)=List.kerase a (List.kerase b l) := by
  by_cases e:a=b
  · cases e;rfl
  letI : Decidable (a∈l.keys):=sigmaDecMemCF a l.keys
  by_cases ha:a∈l.keys
  · letI : Decidable (b∈l.keys):=sigmaDecMemCF b l.keys
    by_cases hb:b∈l.keys
    · obtain ⟨c,pre,suf,na,eq,er⟩:=sigmaEraseSplitPA s us z a l ha
      subst l
      rw [er]
      letI : Decidable (b∈pre.keys):=sigmaDecMemCF b pre.keys
      by_cases hp:b∈pre.keys
      · rw [sigmaEraseAppendLeftPA s us z b pre suf hp,sigmaEraseAppendLeftPA s us z b pre (Sigma.mk a c::suf) hp]
        have na':a∉(List.kerase b pre).keys:=fun h=>na (sigmaEraseKeySubsetPA s us z b a pre h)
        rw [sigmaEraseAppendRightPA s us z a (List.kerase b pre) (Sigma.mk a c::suf) na',sigmaEraseHitCF a (Sigma.mk a c) suf rfl]
      · rw [sigmaEraseAppendRightPA s us z b pre suf hp,sigmaEraseAppendRightPA s us z b pre (Sigma.mk a c::suf) hp,sigmaEraseMissCF b (Sigma.mk a c) suf (fun x=>e x.symm)]
        rw [sigmaEraseAppendRightPA s us z a pre (Sigma.mk a c::List.kerase b suf) na,sigmaEraseHitCF a (Sigma.mk a c) (List.kerase b suf) rfl]
    · rw [sigmaEraseAbsentPA s us z b l hb,sigmaEraseAbsentPA s us z b (List.kerase a l) (fun h=>hb (sigmaEraseKeySubsetPA s us z a b l h))]
  · rw [sigmaEraseAbsentPA s us z a l ha,sigmaEraseAbsentPA s us z a (List.kerase b l) (fun h=>ha (sigmaEraseKeySubsetPA s us z b a l h))]
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u v

def sigmaReplaceFn {α:Type u} {β:α →  Type v} [DecidableEq α] (a:α) (b:β a) (p:Sigma β) : Option (Sigma β) := if a=p.1 then some (Sigma.mk a b) else none

theorem sigmaReplaceAbsentPA {α:Type u} {β:α →  Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (b:β a) (l:List (Sigma β)) (h:∀ c:β a,Sigma.mk a c∉l) : List.kreplace a b l=l := by
  change l.lookmap (sigmaReplaceFn a b)=l
  have he:=lookmapCongrPA s us z (sigmaReplaceFn a b) (fun _=>none) l (fun p hp=>by
    unfold sigmaReplaceFn
    have no:a≠p.1 := (sigmaKeyNePA s us z a l).mp ((sigmaKeyNoPA s us z a l).mpr h) p hp
    rw [if_neg no])
  exact he.trans (lookmapIdPA s us z (fun _=>none) (fun _ _ h=>nomatch h) l)

theorem sigmaReplaceSelfPA {α:Type u} {β:α →  Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (strict:SortStrict) (a:α) (b:β a) (l:List (Sigma β)) (nd:l.NodupKeys) (h:Sigma.mk a b∈l) : List.kreplace a b l=l := by
  change l.lookmap (sigmaReplaceFn a b)=l
  let g:=fun p:Sigma β=> if a=p.1 then some p else none
  have eq:=lookmapCongrPA s us z (sigmaReplaceFn a b) g l (fun p hp=>by
    unfold sigmaReplaceFn g
    by_cases e:a=p.1
    · rw [if_pos e,if_pos e]
      exact congrArg some (sigmaKeyEqPA s us z strict l nd h hp e)
    · rw [if_neg e,if_neg e])
  exact eq.trans (lookmapIdPA s us z g (fun p q h=>by
    dsimp [g] at h
    by_cases e:a=p.1
    · rw [if_pos e] at h;exact Option.some.inj h
    · rw [if_neg e] at h;exact nomatch h) l)

theorem sigmaReplaceKeysPA {α:Type u} {β:α →  Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (b:β a) (l:List (Sigma β)) : (List.kreplace a b l).keys=l.keys := by
  change (l.lookmap (sigmaReplaceFn a b)).map Sigma.fst=l.map Sigma.fst
  apply lookmapMapPA s us z (sigmaReplaceFn a b) Sigma.fst _ l
  intro p q h
  change (if a=p.1 then some (Sigma.mk a b) else none)=some q at h
  by_cases e:a=p.1
  · rw [if_pos e] at h
    exact e.symm.trans (congrArg Sigma.fst (Option.some.inj h))
  · rw [if_neg e] at h;exact nomatch h

theorem sigmaReplaceNodupPA {α:Type u} {β:α →  Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (b:β a) (l:List (Sigma β)) : (List.kreplace a b l).NodupKeys ↔ l.NodupKeys := by
  change (List.kreplace a b l).keys.Nodup↔l.keys.Nodup
  rw [sigmaReplaceKeysPA s us z a b l]

theorem sigmaUnionErasePA {α:Type u} {β:α →  Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (l r:List (Sigma β)) : List.kunion (List.kerase a l) (List.kerase a r)=List.kerase a (List.kunion l r) := by
  induction l generalizing r with
  | nil=>rfl
  | cons p l ih=>
    by_cases e:a=p.1
    · rw [sigmaEraseHitCF a p l e]
      change List.kunion l (List.kerase a r)=List.kerase a (p::List.kunion l (List.kerase p.1 r))
      rw [sigmaEraseHitCF a p _ e,e]
    · rw [sigmaEraseMissCF a p l e]
      change p::List.kunion (List.kerase a l) (List.kerase p.1 (List.kerase a r))=List.kerase a (p::List.kunion l (List.kerase p.1 r))
      rw [sigmaEraseCommPA s us z a p.1 r,sigmaEraseMissCF a p _ e,ih]

theorem sigmaUnionPermPA {α:Type u} {β:α →  Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) {l r:List (Sigma β)} (p:l.Perm r) (q:List (Sigma β)) : (List.kunion l q).Perm (List.kunion r q) := by
  induction p generalizing q with
  | nil=>exact List.Perm.refl _
  | cons a p ih=>exact .cons _ (ih (List.kerase a.1 q))
  | swap a b l=>
    change (b::a::List.kunion l (List.kerase a.1 (List.kerase b.1 q))).Perm (a::b::List.kunion l (List.kerase b.1 (List.kerase a.1 q)))
    rw [sigmaEraseCommPA s us z b.1 a.1 q]
    exact .swap _ _ _
  | trans p q' ihp ihq=>exact .trans (ihp q) (ihq q)
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u v w

theorem sigmaMap1KeysCF {α:Type u} {δ:Type v} {γ:Type w} (f:α →  δ) (l:List (Sigma (fun _:α=>γ))) : (l.map (@Sigma.map α δ (fun _:α=>γ) (fun _:δ=>γ) f (fun _=>id))).keys=l.keys.map f := by
  induction l with | nil=>rfl | cons p l ih=>exact congrArg (List.cons (f p.1)) ih

theorem sigmaMap1NodupPA {α:Type u} {δ:Type v} {γ:Type w} (s:VecShift) (us:VecUnshift) (z:VecZero) (f:α →  δ) (inj:Function.Injective f) (l:List (Sigma (fun _:α=>γ))) (nd:l.NodupKeys) : (l.map (@Sigma.map α δ (fun _:α=>γ) (fun _:δ=>γ) f (fun _=>id))).NodupKeys := by
  change (l.map (@Sigma.map α δ (fun _:α=>γ) (fun _:δ=>γ) f (fun _=>id))).keys.Nodup
  rw [sigmaMap1KeysCF]
  exact nodupMapOnPA s us z f l.keys (fun x _ y _ e=>inj e) nd

theorem sigmaMap2KeysPA {α:Type u} {β:α →  Type v} {γ:α →  Type w} (s:VecShift) (us:VecUnshift) (z:VecZero) (f:(a:α) →  β a →  γ a) (l:List (Sigma β)) : (l.map (Sigma.map id f)).keys=l.keys := by
  let F:Sigma β →  Sigma γ:=Sigma.map id f
  let q:=l.map F
  have el:q.keys.length=l.keys.length := (basicMapLengthCF Sigma.fst q).trans ((basicMapLengthCF F l).trans (basicMapLengthCF Sigma.fst l).symm)
  apply basicExtGetPA s z q.keys l.keys el
  intro i hi hj
  have hq:i<q.length := basicMapLengthCF Sigma.fst q ▸ hi
  have hl:i<l.length := basicMapLengthCF Sigma.fst l ▸ hj
  have h1:=basicMapReadPA us F l i hl hq
  have h2:=basicMapReadPA us Sigma.fst q i hq hi
  have h3:=basicMapReadPA us Sigma.fst l i hl hj
  exact h2.symm.trans ((congrArg Sigma.fst h1).symm.trans h3)

theorem sigmaMap2NodupPA {α:Type u} {β:α →  Type v} {γ:α →  Type w} (s:VecShift) (us:VecUnshift) (z:VecZero) (f:(a:α) →  β a →  γ a) (l:List (Sigma β)) (nd:l.NodupKeys) : (l.map (Sigma.map id f)).NodupKeys := by
  change (l.map (Sigma.map id f)).keys.Nodup
  rw [sigmaMap2KeysPA s us z f l]
  exact nd

theorem sigmaPermMapCF {α:Type u} {β:Type v} (f:α →  β) {l r:List α} (p:l.Perm r) : (l.map f).Perm (r.map f) := by
  induction p with
  | nil=>exact .nil
  | cons a p ih=>exact .cons _ ih
  | swap a b l=>exact .swap _ _ _
  | trans a b ih1 ih2=>exact .trans ih1 ih2

theorem sigmaPermMemPA {α:Type u} (s:VecShift) (us:VecUnshift) (z:VecZero) {l r:List α} (p:l.Perm r) {a:α} (h:a∈l) : a∈r := by
  induction p with
  | nil=>exact False.elim (nomatch h)
  | cons b p ih=>cases (basicConsMemPA s us z a b _).mp h with | inl e=>exact (basicConsMemPA s us z a b _).mpr (Or.inl e) | inr h=>exact (basicConsMemPA s us z a b _).mpr (Or.inr (ih h))
  | swap b c l=>
    cases (basicConsMemPA s us z a c (b::l)).mp h with
    | inl e=>exact (basicConsMemPA s us z a b (c::l)).mpr (Or.inr ((basicConsMemPA s us z a c l).mpr (Or.inl e)))
    | inr h=>cases (basicConsMemPA s us z a b l).mp h with
      | inl e=>exact (basicConsMemPA s us z a b (c::l)).mpr (Or.inl e)
      | inr h=>exact (basicConsMemPA s us z a b (c::l)).mpr (Or.inr ((basicConsMemPA s us z a c l).mpr (Or.inr h)))
  | trans p q ih1 ih2=>exact ih2 (ih1 h)

theorem sigmaPermNodupListPA {α:Type u} (s:VecShift) (us:VecUnshift) (z:VecZero) {l r:List α} (p:l.Perm r) (nd:l.Nodup) : r.Nodup := by
  induction p with
  | nil=>exact nd
  | cons a p ih=>
    obtain ⟨no,nt⟩:=(nodupConsPA s us z a _).mp nd
    exact (nodupConsPA s us z a _).mpr ⟨fun hm=>no (sigmaPermMemPA s us z p.symm hm),ih nt⟩
  | swap a b l=>
    obtain ⟨nb,nt⟩:=(nodupConsPA s us z b (a::l)).mp nd
    obtain ⟨na,nl⟩:=(nodupConsPA s us z a l).mp nt
    refine (nodupConsPA s us z a (b::l)).mpr ⟨?_,(nodupConsPA s us z b l).mpr ⟨fun h=>nb (.tail _ h),nl⟩⟩
    intro h
    cases (basicConsMemPA s us z a b l).mp h with
    | inl e=>exact nb (e ▸ List.Mem.head l)
    | inr h=>exact na h
  | trans p q ih1 ih2=>exact ih2 (ih1 nd)

theorem sigmaPermKeysPA {α:Type u} {β:α →  Type v} (s:VecShift) (us:VecUnshift) (z:VecZero) {l r:List (Sigma β)} (p:l.Perm r) : l.NodupKeys ↔ r.NodupKeys := by
  have q:=sigmaPermMapCF Sigma.fst p
  exact ⟨sigmaPermNodupListPA s us z q,sigmaPermNodupListPA s us z q.symm⟩

theorem sigmaMemberSplitCF {α:Type u} {a:α} {l:List α} (h:a∈l) : ∃ pre suf,l=pre++a::suf := by
  induction h with | head l=>exact ⟨[],l,rfl⟩ | tail b h ih=>obtain ⟨pre,suf,e⟩:=ih;exact ⟨b::pre,suf,congrArg (List.cons b) e⟩

theorem sigmaMoveHeadCF {α:Type u} (a:α) (pre suf:List α) : (pre++a::suf).Perm (a::(pre++suf)) := by
  induction pre with | nil=>exact List.Perm.refl _ | cons b pre ih=>exact (List.Perm.cons b ih).trans (.swap _ _ _)

theorem sigmaPermExtPA {α:Type u} (s:VecShift) (us:VecUnshift) (z:VecZero) (l r:List α) (nl:l.Nodup) (nr:r.Nodup) (h:∀ a,a∈l↔a∈r) : l.Perm r := by
  induction l generalizing r with
  | nil=>cases r with | nil=>exact .nil | cons a r=>exact False.elim (nomatch ((h a).mpr (.head _)))
  | cons a l ih=>
    obtain ⟨pre,suf,er⟩:=sigmaMemberSplitCF ((h a).mp (.head _))
    subst r
    have move:=sigmaMoveHeadCF a pre suf
    have nd:=sigmaPermNodupListPA s us z move nr
    have no:∀ x,x∈a::l↔x∈a::(pre++suf) := fun x=>⟨fun hx=>sigmaPermMemPA s us z move ((h x).mp hx),fun hx=>(h x).mpr (sigmaPermMemPA s us z move.symm hx)⟩
    obtain ⟨nleft,nl⟩:=(nodupConsPA s us z a l).mp nl
    obtain ⟨nright,nr⟩:=(nodupConsPA s us z a (pre++suf)).mp nd
    have eq:∀ x,x∈l↔x∈pre++suf := by
      intro x;constructor
      · intro hx;cases (basicConsMemPA s us z x a _).mp ((no x).mp (.tail _ hx)) with
        | inl ex=>exact False.elim (nleft (ex ▸ hx))
        | inr hx=>exact hx
      · intro hx;cases (basicConsMemPA s us z x a _).mp ((no x).mpr (.tail _ hx)) with
        | inl ex=>exact False.elim (nright (ex ▸ hx))
        | inr hx=>exact hx
    exact (List.Perm.cons a (ih _ nl nr eq)).trans move.symm


theorem sigmaFlattenKeyMemPA {α:Type u} {β:α →  Type v} (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (L:List (List (Sigma β))) :
    a∈L.flatten.keys ↔ ∃ l,l∈L ∧ a∈l.keys := by
  induction L with
  | nil=>exact ⟨(fun h=>nomatch h),(fun ⟨l,h,_⟩=>nomatch h)⟩
  | cons l L ih=>
    change a∈(l++L.flatten).keys ↔ _
    rw [sigmaKeyAppendCF]
    constructor
    · intro h;cases (nodupAppendMemCF a l.keys L.flatten.keys).mp h with
      | inl h=>exact ⟨l,.head _,h⟩
      | inr h=>obtain ⟨r,hr,hk⟩:=ih.mp h;exact ⟨r,.tail _ hr,hk⟩
    · intro h;obtain ⟨r,hr,hk⟩:=h
      apply (nodupAppendMemCF a l.keys L.flatten.keys).mpr
      cases (basicConsMemPA s us z r l L).mp hr with
      | inl e=>exact Or.inl (e ▸ hk)
      | inr hr=>exact Or.inr (ih.mpr ⟨r,hr,hk⟩)

theorem sigmaNodupFlattenPA {α:Type u} {β:α →  Type v} (s:VecShift) (us:VecUnshift) (z:VecZero) (L:List (List (Sigma β))) :
    L.flatten.NodupKeys ↔ (∀ l∈L,l.NodupKeys) ∧ List.Pairwise List.Disjoint (L.map List.keys) := by
  induction L with
  | nil=>exact ⟨(fun _=>⟨(fun _ h=>nomatch h),List.Pairwise.nil⟩),fun _=>List.Pairwise.nil⟩
  | cons l L ih=>
    change (l++L.flatten).keys.Nodup ↔ _
    rw [sigmaKeyAppendCF]
    constructor
    · intro h
      obtain ⟨nl,nt,d⟩:=(nodupAppendPA s us z l.keys L.flatten.keys).mp h
      obtain ⟨all,pw⟩:=ih.mp nt
      refine ⟨?_,List.Pairwise.cons ?_ pw⟩
      · intro r hr;cases (basicConsMemPA s us z r l L).mp hr with | inl e=>exact e.symm ▸ nl | inr hr=>exact all r hr
      · intro r hr a ha hb
        obtain ⟨q,hq,e⟩:=(basicMapMemPA s us z (List.keys (β:=β)) L r).mp hr
        exact d ha ((sigmaFlattenKeyMemPA s us z a L).mpr ⟨q,hq,e.symm ▸ hb⟩)
    · intro h
      have nl:l.NodupKeys:=h.1 _ (.head _)
      have all:∀ r∈L,r.NodupKeys:=fun r hr=>h.1 r (.tail _ hr)
      cases h.2 with | cons hd hp=>
        apply (nodupAppendPA s us z l.keys L.flatten.keys).mpr
        refine ⟨nl,ih.mpr ⟨all,hp⟩,?_⟩
        intro a ha hb
        obtain ⟨r,hr,hk⟩:=(sigmaFlattenKeyMemPA s us z a L).mp hb
        exact hd r.keys ((basicMapMemPA s us z (List.keys (β:=β)) L r.keys).mpr ⟨r,hr,rfl⟩) ha hk
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u v

theorem sigmaListErasePrefixPA {α:Type u} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (l r:List α) (h:a∉l) : (l++r).erase a=l++r.erase a := by
  induction l with
  | nil=>rfl
  | cons b l ih=>
    have n:a≠b:=fun e=>h ((basicConsMemPA s us z a b l).mpr (Or.inl e))
    have nt:a∉l:=fun hm=>h ((basicConsMemPA s us z a b l).mpr (Or.inr hm))
    have bf:(b==a)=false:=by cases e:b==a with | false=>rfl | true=>exact False.elim (n (eq_of_beq e).symm)
    change (match b==a with | true=>l++r | false=>b::(l++r).erase a)=_
    rw [bf]
    exact congrArg (List.cons b) (ih nt)

theorem sigmaListEraseAbsentPA {α:Type u} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (l:List α) (h:a∉l) : l.erase a=l := by
  induction l with
  | nil=>rfl
  | cons b l ih=>
    have n:a≠b:=fun e=>h ((basicConsMemPA s us z a b l).mpr (Or.inl e))
    have nt:a∉l:=fun hm=>h ((basicConsMemPA s us z a b l).mpr (Or.inr hm))
    have bf:(b==a)=false:=by cases e:b==a with | false=>rfl | true=>exact False.elim (n (eq_of_beq e).symm)
    change (match b==a with | true=>l | false=>b::l.erase a)=_
    rw [bf];exact congrArg (List.cons b) (ih nt)

theorem sigmaEraseKeysProjectPA {α:Type u} {β:α →  Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (l:List (Sigma β)) : (List.kerase a l).keys=l.keys.erase a := by
  letI : Decidable (a∈l.keys):=sigmaDecMemCF a l.keys
  by_cases h:a∈l.keys
  · obtain ⟨b,pre,suf,hn,e,er⟩:=sigmaEraseSplitPA s us z a l h
    subst l
    rw [er,sigmaKeyAppendCF,sigmaKeyAppendCF]
    change pre.keys++suf.keys=(pre.keys++a::suf.keys).erase a
    rw [sigmaListErasePrefixPA s us z a pre.keys (a::suf.keys) hn]
    have head:(a::suf.keys).erase a=suf.keys:=by
      change (match a==a with | true=>suf.keys | false=>a::suf.keys.erase a)=_
      rw [beq_self_eq_true]
    rw [head]
  · rw [sigmaEraseAbsentPA s us z a l h,sigmaListEraseAbsentPA s us z a l.keys h]

theorem alistMemPermPA {α:Type u} {β:α →  Type v} (s:VecShift) (us:VecUnshift) (z:VecZero) {a:α} {l r:AList β} (p:l.entries.Perm r.entries) : a∈l ↔ a∈r := by
  change a∈l.entries.keys↔a∈r.entries.keys
  have q:=sigmaPermMapCF Sigma.fst p
  exact ⟨sigmaPermMemPA s us z q,sigmaPermMemPA s us z q.symm⟩

theorem alistKeysSubsetPA {α:Type u} {β:α →  Type v} (s:VecShift) (us:VecUnshift) (z:VecZero) {l r:AList β} (h:l.entries⊆r.entries) : l.keys⊆r.keys := by
  intro a ha
  obtain ⟨b,hb⟩:=(sigmaKeyMemPA s us z a l.entries).mp ha
  exact (sigmaKeyMemPA s us z a r.entries).mpr ⟨b,h hb⟩

theorem alistReplaceKeysPA {α:Type u} {β:α →  Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (b:β a) (l:AList β) : (List.kreplace a b l.entries).keys=l.keys :=
  sigmaReplaceKeysPA s us z a b l.entries

theorem alistEraseKeysPA {α:Type u} {β:α →  Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (l:AList β) : (List.kerase a l.entries).keys=l.keys.erase a :=
  sigmaEraseKeysProjectPA s us z a l.entries

theorem alistInsertKeysPA {α:Type u} {β:α →  Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (b:β a) (l:AList β) : (Sigma.mk a b::List.kerase a l.entries).keys=a::l.keys.erase a :=
  congrArg (List.cons a) (alistEraseKeysPA s us z a l)
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
theorem scopeExact_alist_res_memPerm : ∀ {α:Type u} {β:α→Type v},∀ {a:α} {l r:AList β},l.entries.Perm r.entries→(a∈l↔a∈r) := by
  intro α β a l r h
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
  exact alistMemPermPA shift unshift zero h

theorem scopeExact_alist_res_keysSubset : ∀ {α:Type u} {β:α→Type v},∀ {l r:AList β},l.entries⊆r.entries→l.keys⊆r.keys := by
  intro α β l r h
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
  exact alistKeysSubsetPA shift unshift zero h

theorem scopeExact_alist_res_replaceKeys : ∀ {α:Type u} {β:α→Type v} [DecidableEq α],∀ (a:α) (b:β a) (l:AList β),(List.kreplace a b l.entries).keys=l.keys := by
  intro α β inst a b l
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
  exact alistReplaceKeysPA shift unshift zero a b l

theorem scopeExact_alist_res_eraseKeys : ∀ {α:Type u} {β:α→Type v} [DecidableEq α],∀ (a:α) (l:AList β),(List.kerase a l.entries).keys=l.keys.erase a := by
  intro α β inst a l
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
  exact alistEraseKeysPA shift unshift zero a l

theorem scopeExact_alist_res_insertKeys : ∀ {α:Type u} {β:α→Type v} [DecidableEq α],∀ {a:α} {b:β a} (l:AList β),(Sigma.mk a b::List.kerase a l.entries).keys=a::l.keys.erase a := by
  intro α β inst a b l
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
  exact alistInsertKeysPA shift unshift zero a b l

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_alist_res_memPerm
#print axioms Peanlib.ScopeListSum.scopeExact_alist_res_keysSubset
#print axioms Peanlib.ScopeListSum.scopeExact_alist_res_replaceKeys
#print axioms Peanlib.ScopeListSum.scopeExact_alist_res_eraseKeys
#print axioms Peanlib.ScopeListSum.scopeExact_alist_res_insertKeys

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `AList.mem_of_perm
  let proof := `Peanlib.ScopeListSum.scopeExact_alist_res_memPerm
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
#print axioms Peanlib.ScopeListSum.scopeExact_alist_res_memPerm

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `AList.keys_subset_keys_of_entries_subset_entries
  let proof := `Peanlib.ScopeListSum.scopeExact_alist_res_keysSubset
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
#print axioms Peanlib.ScopeListSum.scopeExact_alist_res_keysSubset

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `AList.keys_replace
  let proof := `Peanlib.ScopeListSum.scopeExact_alist_res_replaceKeys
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
#print axioms Peanlib.ScopeListSum.scopeExact_alist_res_replaceKeys

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `AList.keys_erase
  let proof := `Peanlib.ScopeListSum.scopeExact_alist_res_eraseKeys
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
#print axioms Peanlib.ScopeListSum.scopeExact_alist_res_eraseKeys

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `AList.keys_insert
  let proof := `Peanlib.ScopeListSum.scopeExact_alist_res_insertKeys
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
#print axioms Peanlib.ScopeListSum.scopeExact_alist_res_insertKeys
