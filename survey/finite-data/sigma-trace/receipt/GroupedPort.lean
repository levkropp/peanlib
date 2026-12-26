import Lean.Util.CollectAxioms
import Mathlib.Data.List.Sigma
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

def SigmaFirst {α:Type u} {β:α →  Type v} (a:α) (b:β a) (l:List (Sigma β)) : Prop :=
  ∃ i:Fin l.length,l.get i=Sigma.mk a b ∧ ∀ j:Fin l.length,j.val<i.val → (l.get j).1≠a

theorem sigmaFirstZeroPA {α:Type u} {β:α →  Type v} (z:VecZero) (a:α) (b c:β a) (l:List (Sigma β)) : SigmaFirst a b (Sigma.mk a c::l) ↔ c=b := by
  constructor
  · intro h
    obtain ⟨i,hi,first⟩:=h
    obtain ⟨i,ib⟩:=i
    cases i with
    | zero=>exact eq_of_heq (Sigma.mk.inj hi).2
    | succ k=>
      let i0:Fin (Sigma.mk a c::l).length:=⟨0,(nLtIff _ _).mp (z l.length)⟩
      exact False.elim (first i0 ((nLtIff 0 (k+1)).mp (z k)) rfl)
  · intro e
    cases e
    exact ⟨⟨0,(nLtIff _ _).mp (z l.length)⟩,rfl,fun j h=>False.elim (Nat.not_lt_zero _ h)⟩

theorem sigmaFirstSkipPA {α:Type u} {β:α →  Type v} (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (b:β a) (p:Sigma β) (l:List (Sigma β)) (e:p.1≠a) : SigmaFirst a b (p::l) ↔ SigmaFirst a b l := by
  constructor
  · intro h
    obtain ⟨i,hi,first⟩:=h
    obtain ⟨i,ib⟩:=i
    cases i with
    | zero=>exact False.elim (e (congrArg Sigma.fst hi))
    | succ k=>
      have hk:k<l.length:=(nLtIff _ _).mp (us l.length k ((nLtIff _ _).mpr ib))
      refine ⟨⟨k,hk⟩,hi,?_⟩
      intro j hj
      have hb:j.val+1<(p::l).length:=(nLtIff _ _).mp (s l.length j.val ((nLtIff _ _).mpr j.isLt))
      exact first ⟨j.val+1,hb⟩ ((nLtIff _ _).mp (s k j.val ((nLtIff _ _).mpr hj)))
  · intro h
    obtain ⟨i,hi,first⟩:=h
    have hb:i.val+1<(p::l).length:=(nLtIff _ _).mp (s l.length i.val ((nLtIff _ _).mpr i.isLt))
    refine ⟨⟨i.val+1,hb⟩,hi,?_⟩
    intro j hj
    obtain ⟨j,jb⟩:=j
    cases j with
    | zero=>exact e
    | succ k=>
      have hk:k<l.length:=(nLtIff _ _).mp (us l.length k ((nLtIff _ _).mpr jb))
      exact first ⟨k,hk⟩ ((nLtIff _ _).mp (us i.val k ((nLtIff _ _).mpr hj)))

theorem sigmaDlookupHitCF {α:Type u} {β:α →  Type v} [DecidableEq α] (a:α) (b:β a) (l:List (Sigma β)) : List.dlookup a (Sigma.mk a b::l)=some b := by
  change (if h:a=a then some (@Eq.recOn α a (fun x _=>β x) a h b) else List.dlookup a l)=_
  exact dif_pos rfl

theorem sigmaDlookupMissCF {α:Type u} {β:α →  Type v} [DecidableEq α] (a:α) (p:Sigma β) (l:List (Sigma β)) (h:a≠p.1) : List.dlookup a (p::l)=List.dlookup a l := by
  cases p with | mk k b=>change (if e:k=a then some (Eq.recOn e b) else List.dlookup a l)=_;rw [dif_neg (fun e=>h e.symm)]

theorem sigmaDlookupFirstPA {α:Type u} {β:α →  Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (b:β a) (l:List (Sigma β)) : List.dlookup a l=some b ↔ SigmaFirst a b l := by
  induction l with
  | nil=>exact ⟨(fun h=>nomatch h),(fun ⟨i,_,_⟩=>Fin.elim0 i)⟩
  | cons p l ih=>
    cases p with | mk k c=>
      by_cases e:k=a
      · cases e;rw [sigmaDlookupHitCF]
        exact (⟨Option.some.inj,congrArg some⟩ : some c=some b↔c=b).trans (sigmaFirstZeroPA z a b c l).symm
      · rw [sigmaDlookupMissCF a (Sigma.mk k c) l (fun e'=>e e'.symm)]
        exact ih.trans (sigmaFirstSkipPA s us z a b (Sigma.mk k c) l e).symm

theorem sigmaLookupHeadFirstPA {α:Type u} {β:α →  Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (b:β a) (l:List (Sigma β)) : (List.lookupAll a l).head?=some b ↔ SigmaFirst a b l := by
  induction l with
  | nil=>exact ⟨(fun h=>nomatch h),(fun ⟨i,_,_⟩=>Fin.elim0 i)⟩
  | cons p l ih=>
    cases p with | mk k c=>
      by_cases e:k=a
      · cases e;rw [sigmaLookupHitCF]
        exact (⟨Option.some.inj,congrArg some⟩ : some c=some b↔c=b).trans (sigmaFirstZeroPA z a b c l).symm
      · rw [sigmaLookupMissCF a (Sigma.mk k c) l (fun e'=>e e'.symm)]
        exact ih.trans (sigmaFirstSkipPA s us z a b (Sigma.mk k c) l e).symm

theorem sigmaOptionSomeExtCF {α:Type u} (x y:Option α) (h:∀ a,x=some a↔y=some a) : x=y := by
  cases x with
  | none=>cases y with | none=>rfl | some b=>exact False.elim (nomatch ((h b).mpr rfl))
  | some a=>exact ((h a).mp rfl).symm

theorem sigmaHeadLookupPA {α:Type u} {β:α →  Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (l:List (Sigma β)) : (List.lookupAll a l).head?=List.dlookup a l := by
  apply sigmaOptionSomeExtCF
  intro b
  exact (sigmaLookupHeadFirstPA s us z a b l).trans (sigmaDlookupFirstPA s us z a b l).symm

theorem sigmaDlookupHitPA {α:Type u} {β:α →  Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (b:β a) (l:List (Sigma β)) : List.dlookup a (Sigma.mk a b::l)=some b :=
  (sigmaDlookupFirstPA s us z a b _).mpr ((sigmaFirstZeroPA z a b b l).mpr rfl)

theorem sigmaDlookupMissPA {α:Type u} {β:α →  Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (p:Sigma β) (l:List (Sigma β)) (e:a≠p.1) : List.dlookup a (p::l)=List.dlookup a l := by
  apply sigmaOptionSomeExtCF
  intro b
  exact (sigmaDlookupFirstPA s us z a b (p::l)).trans ((sigmaFirstSkipPA s us z a b p l (fun h=>e h.symm)).trans (sigmaDlookupFirstPA s us z a b l).symm)

theorem sigmaMapAppendIndexPA {α:Type u} {β:Type v} (s:VecShift) (us:VecUnshift) (z:VecZero) (o:BasicOutside) (f:α →  β) (l r:List α) : (l++r).map f=l.map f++r.map f := by
  have len:(List.map f (l++r)).length=(l.map f++r.map f).length := (basicMapLengthCF f (l++r)).trans ((rotAppendLen l r).trans ((congrArg₂ Nat.add (basicMapLengthCF f l) (basicMapLengthCF f r)).symm.trans (rotAppendLen (l.map f) (r.map f)).symm))
  apply basicExtGetPA s z _ _ len
  intro i hi hj
  have hr:i<(l++r).length := basicMapLengthCF f (l++r) ▸ hi
  have source:=basicMapReadPA us f (l++r) i hr hi
  by_cases h:i<l.length
  · have hm:i<(l.map f).length:=(basicMapLengthCF f l).symm ▸ h
    have el:(l++r).get ⟨i,hr⟩=l.get ⟨i,h⟩ := Option.some.inj ((rotGetSome (l++r) i hr).symm.trans ((rotGetAppendLeft l r i h).trans (rotGetSome l i h)))
    have em:(l.map f++r.map f).get ⟨i,hj⟩=(l.map f).get ⟨i,hm⟩ := Option.some.inj ((rotGetSome (l.map f++r.map f) i hj).symm.trans ((rotGetAppendLeft (l.map f) (r.map f) i hm).trans (rotGetSome (l.map f) i hm)))
    exact source.symm.trans ((congrArg f el).trans ((basicMapReadPA us f l i h hm).trans em.symm))
  · have hle:l.length≤i:=(nLeIff _ _).mp (o _ _ (fun h'=>h ((nLtIff _ _).mp h')))
    obtain ⟨j,e⟩:=Nat.le.dest hle
    have hlt:l.length+j<l.length+r.length := (rotAppendLen l r) ▸ (e.symm ▸ hr)
    have hb:j<r.length:=Nat.lt_of_add_lt_add_left hlt
    have hm:j<(r.map f).length:=(basicMapLengthCF f r).symm ▸ hb
    have el:(l++r).get ⟨i,hr⟩=r.get ⟨j,hb⟩ := Option.some.inj ((rotGetSome (l++r) i hr).symm.trans ((e ▸ rotGetAppendAt l r j).trans (rotGetSome r j hb)))
    have e':(l.map f).length+j=i:=(congrArg (fun k=>k+j) (basicMapLengthCF f l)).trans e
    have em:(l.map f++r.map f).get ⟨i,hj⟩=(r.map f).get ⟨j,hm⟩ := Option.some.inj ((rotGetSome (l.map f++r.map f) i hj).symm.trans ((e' ▸ rotGetAppendAt (l.map f) (r.map f) j).trans (rotGetSome (r.map f) j hm)))
    exact source.symm.trans ((congrArg f el).trans ((basicMapReadPA us f r j hb hm).trans em.symm))
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u v

theorem sigmaFirstExistsPA {α:Type u} {β:α →  Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (l:List (Sigma β)) (h:a∈l.keys) : ∃ b:β a,SigmaFirst a b l := by
  induction l with
  | nil=>exact False.elim (nomatch h)
  | cons p l ih=>
    cases p with | mk k b=>
      by_cases e:k=a
      · cases e;exact ⟨b,(sigmaFirstZeroPA z a b b l).mpr rfl⟩
      · have ht:a∈l.keys := by
          change a∈k::l.keys at h
          cases (basicConsMemPA s us z a k l.keys).mp h with | inl h=>exact False.elim (e h.symm) | inr h=>exact h
        obtain ⟨c,hc⟩:=ih ht
        exact ⟨c,(sigmaFirstSkipPA s us z a c (Sigma.mk k b) l e).mpr hc⟩

theorem sigmaEraseAtFirstPA {α:Type u} {β:α →  Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (l:List (Sigma β)) (i:Fin l.length) (hit:(l.get i).1=a) (first:∀ j:Fin l.length,j.val<i.val → (l.get j).1≠a) : List.kerase a l=l.eraseIdx i.val := by
  induction l with
  | nil=>exact Fin.elim0 i
  | cons p l ih=>
    obtain ⟨n,h⟩:=i
    cases n with
    | zero=>exact sigmaEraseHitCF a p l hit.symm
    | succ n=>
      let i0:Fin (p::l).length:=⟨0,(nLtIff 0 (l.length+1)).mp (z l.length)⟩
      have miss:a≠p.1:=fun e=>first i0 ((nLtIff 0 (n+1)).mp (z n)) e.symm
      have hn:n<l.length:=(nLtIff _ _).mp (us l.length n ((nLtIff _ _).mpr h))
      have hf:∀ j:Fin l.length,j.val<n → (l.get j).1≠a := fun j hj=>
        first ⟨j.val+1,(nLtIff _ _).mp (s l.length j.val ((nLtIff _ _).mpr j.isLt))⟩ ((nLtIff _ _).mp (s n j.val ((nLtIff _ _).mpr hj)))
      exact (sigmaEraseMissCF a p l miss).trans (congrArg (List.cons p) (ih ⟨n,hn⟩ hit hf))

theorem sigmaEraseConsHitPA {α:Type u} {β:α →  Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (p:Sigma β) (l:List (Sigma β)) (h:a=p.1) : List.kerase a (p::l)=l :=
  sigmaEraseAtFirstPA s us z a (p::l) ⟨0,(nLtIff 0 (l.length+1)).mp (z l.length)⟩ h.symm (fun j h=>False.elim (Nat.not_lt_zero _ h))

theorem sigmaEraseConsMissPA {α:Type u} {β:α →  Type v} [DecidableEq α] (s:VecShift) (us:VecUnshift) (z:VecZero) (a:α) (p:Sigma β) (l:List (Sigma β)) (e:a≠p.1) : List.kerase a (p::l)=p::List.kerase a l := by
  letI : Decidable (a∈l.keys):=sigmaDecMemCF a l.keys
  by_cases h:a∈l.keys
  · obtain ⟨b,i,eq,fp⟩:=sigmaFirstExistsPA s us z a l h
    have hit: (l.get i).1=a:=congrArg Sigma.fst eq
    have et:=sigmaEraseAtFirstPA s us z a l i hit fp
    let j:Fin (p::l).length:=⟨i.val+1,(nLtIff _ _).mp (s l.length i.val ((nLtIff _ _).mpr i.isLt))⟩
    have fj:∀ k:Fin (p::l).length,k.val<j.val → ((p::l).get k).1≠a := by
      intro k hk;obtain ⟨k,kb⟩:=k
      cases k with
      | zero=>exact fun h=>e h.symm
      | succ k=>exact fp ⟨k,(nLtIff _ _).mp (us l.length k ((nLtIff _ _).mpr kb))⟩ ((nLtIff _ _).mp (us i.val k ((nLtIff _ _).mpr hk)))
    exact (sigmaEraseAtFirstPA s us z a (p::l) j hit fj).trans (congrArg (List.cons p) et.symm)
  · have no:a∉(p::l).keys:=fun h'=>((basicConsMemPA s us z a p.1 l.keys).mp h').elim e h
    exact (sigmaEraseAbsentPA s us z a (p::l) no).trans (congrArg (List.cons p) (sigmaEraseAbsentPA s us z a l h).symm)

abbrev SigmaHit {α:Type u} {β:α →  Type v} (a:α) (l:List (Sigma β)) := {i:Fin l.length // (l.get i).1=a}

def sigmaHitVal {α:Type u} {β:α →  Type v} (a:α) (l:List (Sigma β)) (i:SigmaHit a l) : β a := cast (congrArg β i.2) (l.get i.1).2

def sigmaHitShift {α:Type u} {β:α →  Type v} (s:VecShift) (a:α) (p:Sigma β) (l:List (Sigma β)) (i:SigmaHit a l) : SigmaHit a (p::l) :=
  ⟨⟨i.1.val+1,(nLtIff _ _).mp (s l.length i.1.val ((nLtIff _ _).mpr i.1.isLt))⟩,i.2⟩

def sigmaHitZero {α:Type u} {β:α →  Type v} (z:VecZero) (a:α) (p:Sigma β) (l:List (Sigma β)) (h:p.1=a) : SigmaHit a (p::l) :=
  ⟨⟨0,(nLtIff _ _).mp (z l.length)⟩,h⟩

def sigmaHitIndexes {α:Type u} {β:α →  Type v} [DecidableEq α] (s:VecShift) (z:VecZero) (a:α) : (l:List (Sigma β)) →  List (SigmaHit a l)
  | []=>[]
  | p::l=>if h:p.1=a then sigmaHitZero z a p l h::(sigmaHitIndexes s z a l).map (sigmaHitShift s a p l)
          else (sigmaHitIndexes s z a l).map (sigmaHitShift s a p l)

theorem sigmaHitMapShiftCF {α:Type u} {β:α →  Type v} (s:VecShift) (a:α) (p:Sigma β) (l:List (Sigma β)) (is:List (SigmaHit a l)) :
    (is.map (sigmaHitShift s a p l)).map (sigmaHitVal a (p::l))=is.map (sigmaHitVal a l) := by
  induction is with | nil=>rfl | cons i is ih=>exact congrArg (List.cons (sigmaHitVal a l i)) ih

theorem sigmaLookupsTracePA {α:Type u} {β:α →  Type v} [DecidableEq α] (s:VecShift) (z:VecZero) (a:α) (l:List (Sigma β)) :
    List.lookupAll a l=(sigmaHitIndexes s z a l).map (sigmaHitVal a l) := by
  induction l with
  | nil=>rfl
  | cons p l ih=>
    cases p with | mk k b=>
      by_cases h:k=a
      · cases h
        rw [sigmaLookupHitCF]
        change b::List.lookupAll a l=(if h:a=a then sigmaHitZero z a (Sigma.mk a b) l h::(sigmaHitIndexes s z a l).map (sigmaHitShift s a (Sigma.mk a b) l) else (sigmaHitIndexes s z a l).map (sigmaHitShift s a (Sigma.mk a b) l)).map (sigmaHitVal a (Sigma.mk a b::l))
        rw [dif_pos rfl]
        change b::List.lookupAll a l=b::(((sigmaHitIndexes s z a l).map (sigmaHitShift s a (Sigma.mk a b) l)).map (sigmaHitVal a (Sigma.mk a b::l)))
        rw [sigmaHitMapShiftCF,ih]
      · rw [sigmaLookupMissCF a (Sigma.mk k b) l (fun h'=>h h'.symm)]
        change List.lookupAll a l=(if e:k=a then sigmaHitZero z a (Sigma.mk k b) l e::(sigmaHitIndexes s z a l).map (sigmaHitShift s a (Sigma.mk k b) l) else (sigmaHitIndexes s z a l).map (sigmaHitShift s a (Sigma.mk k b) l)).map (sigmaHitVal a (Sigma.mk k b::l))
        rw [dif_neg h,sigmaHitMapShiftCF,ih]

theorem sigmaLookupConsHitPA {α:Type u} {β:α →  Type v} [DecidableEq α] (s:VecShift) (z:VecZero) (a:α) (b:β a) (l:List (Sigma β)) : List.lookupAll a (Sigma.mk a b::l)=b::List.lookupAll a l := by
  rw [sigmaLookupsTracePA s z a (Sigma.mk a b::l),sigmaLookupsTracePA s z a l]
  change (if h:a=a then sigmaHitZero z a (Sigma.mk a b) l h::(sigmaHitIndexes s z a l).map (sigmaHitShift s a (Sigma.mk a b) l) else (sigmaHitIndexes s z a l).map (sigmaHitShift s a (Sigma.mk a b) l)).map (sigmaHitVal a (Sigma.mk a b::l))=_
  rw [dif_pos rfl]
  change b::(((sigmaHitIndexes s z a l).map (sigmaHitShift s a (Sigma.mk a b) l)).map (sigmaHitVal a (Sigma.mk a b::l)))=_
  rw [sigmaHitMapShiftCF]

theorem sigmaLookupConsMissPA {α:Type u} {β:α →  Type v} [DecidableEq α] (s:VecShift) (z:VecZero) (a:α) (p:Sigma β) (l:List (Sigma β)) (h:a≠p.1) : List.lookupAll a (p::l)=List.lookupAll a l := by
  rw [sigmaLookupsTracePA s z a (p::l),sigmaLookupsTracePA s z a l]
  change (if e:p.1=a then sigmaHitZero z a p l e::(sigmaHitIndexes s z a l).map (sigmaHitShift s a p l) else (sigmaHitIndexes s z a l).map (sigmaHitShift s a p l)).map (sigmaHitVal a (p::l))=_
  rw [dif_neg (fun e=>h e.symm),sigmaHitMapShiftCF]
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
theorem scopeExact_sigma_res_eraseHeadHit : ∀ {α:Type u} {β:α→Type v} [DecidableEq α],∀ {a:α} {p:Sigma β} {l:List (Sigma β)},a=p.1→List.kerase a (p::l)=l := by
  intro α β inst a p l e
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
  exact sigmaEraseConsHitPA shift unshift zero a p l e

theorem scopeExact_sigma_res_eraseHeadMiss : ∀ {α:Type u} {β:α→Type v} [DecidableEq α],∀ {a:α} {p:Sigma β} {l:List (Sigma β)},a≠p.1→List.kerase a (p::l)=p::List.kerase a l := by
  intro α β inst a p l e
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
  exact sigmaEraseConsMissPA shift unshift zero a p l e

theorem scopeExact_sigma_res_lookupHeadHit : ∀ {α:Type u} {β:α→Type v} [DecidableEq α],∀ (l:List (Sigma β)) (a:α) (b:β a),List.lookupAll a (Sigma.mk a b::l)=b::List.lookupAll a l := by
  intro α β inst l a b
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
  exact sigmaLookupConsHitPA shift zero a b l

theorem scopeExact_sigma_res_lookupHeadMiss : ∀ {α:Type u} {β:α→Type v} [DecidableEq α],∀ (l:List (Sigma β)) {a:α} (p:Sigma β),a≠p.1→List.lookupAll a (p::l)=List.lookupAll a l := by
  intro α β inst l a p e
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
  exact sigmaLookupConsMissPA shift zero a p l e

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_sigma_res_eraseHeadHit
#print axioms Peanlib.ScopeListSum.scopeExact_sigma_res_eraseHeadMiss
#print axioms Peanlib.ScopeListSum.scopeExact_sigma_res_lookupHeadHit
#print axioms Peanlib.ScopeListSum.scopeExact_sigma_res_lookupHeadMiss

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.kerase_cons_eq
  let proof := `Peanlib.ScopeListSum.scopeExact_sigma_res_eraseHeadHit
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
#print axioms Peanlib.ScopeListSum.scopeExact_sigma_res_eraseHeadHit

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.kerase_cons_ne
  let proof := `Peanlib.ScopeListSum.scopeExact_sigma_res_eraseHeadMiss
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
#print axioms Peanlib.ScopeListSum.scopeExact_sigma_res_eraseHeadMiss

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.lookupAll_cons_eq
  let proof := `Peanlib.ScopeListSum.scopeExact_sigma_res_lookupHeadHit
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
#print axioms Peanlib.ScopeListSum.scopeExact_sigma_res_lookupHeadHit

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.lookupAll_cons_ne
  let proof := `Peanlib.ScopeListSum.scopeExact_sigma_res_lookupHeadMiss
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
#print axioms Peanlib.ScopeListSum.scopeExact_sigma_res_lookupHeadMiss
