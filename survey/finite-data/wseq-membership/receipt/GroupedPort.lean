import Lean.Util.CollectAxioms
import Mathlib.Data.WSeq.Basic
import Replay
set_option linter.unusedVariables false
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

namespace Peanlib.SeqPrefix
open Stream' Stream'.Seq Peanlib.ScopeListSum
universe u
abbrev Cert := (((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1)  →  False))  →  False)  →  (((∀ n2 : Nat, (((n1 + n2) = n0)  →  False))  →  False)  →  (n0 = n1)))))  →  ((((∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0)  →  False))  →  False)  →  False)  →  ((∀ n2 : Nat, (((n0 + n2) = n1)  →  False))  →  False))))  →  ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0)  →  False))  →  False)  →  ((∀ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + n2) = (Nat.succ n0))  →  False))  →  False))))  →  ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + n2) = (Nat.succ n0))  →  False))  →  False)  →  ((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0)  →  False))  →  False))))  →  ((((∀ n0 : Nat, ((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ n0))  →  False))  →  False))  →  ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1)  →  False))  →  False)  →  ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ n1))  →  False))  →  False))))  →  ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ n1))  →  False))  →  False)  →  ((∀ n2 : Nat, (((n0 + n2) = n1)  →  False))  →  False))))  →  ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1)  →  False))  →  False)  →  (((n0 = n1)  →  False)  →  ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1)  →  False))  →  False)))))  →  ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1)  →  False))  →  False)  →  (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n2)  →  False))  →  False)  →  ((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n2)  →  False))  →  False))))))  →  ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((Nat.succ (n1 + n2)) = n0)  →  ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0)  →  False))  →  False)))))  →  ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((Nat.succ (n1 + n3)) = n0)  →  (((Nat.succ (n2 + n4)) = n0)  →  (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n2)  →  False))  →  False)  →  ((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3)  →  False))  →  False)))))))))  →  False))  →  False)  →  False))  →  False)  →  False))  →  False)  →  False))  →  False)  →  False))  →  False)  →  False))  →  False)  →  False))  →  False)  →  False))  →  False)  →  False))  →  False)  →  False))  →  False)

theorem sShift (c:Cert) : VecShift := by intro n i h bad;exact c (fun _ r=>r (fun _ r=>r (fun law _=>law n i h bad)))
theorem sUnshift (c:Cert) : VecUnshift := by intro n i h bad;exact c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun law _=>law n i h bad))))
theorem sZero (c:Cert) : VecZero := by intro n bad;exact c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun law _=>law n bad)))))
theorem sOutside (c:Cert) : BasicOutside := by intro n i h bad;exact c (fun _ r=>r (fun law _=>law n i h bad))
theorem sLEShift (c:Cert) : BasicLEShift := by intro n m h bad; exact c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun law _=>law n m h bad))))))
theorem sLEUnshift (c:Cert) : BasicLEUnshift := by intro n m h bad; exact c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun law _=>law n m h bad)))))))

theorem noneStablePA (c:Cert) {α:Type u} (s:Seq α) (m n:Nat) (hm:m≤n) (h:s.get? m=none) : s.get? n=none := by
  induction n generalizing m with
  | zero=>have e:m=0:=Nat.eq_zero_of_le_zero hm;exact e ▸ h
  | succ n ih=>
    by_cases hlt:m<n+1
    · exact s.2 (ih m (Nat.le_of_lt_succ hlt) h)
    · have hge:n+1≤m:=(nLeIff _ _).mp (sOutside c _ _ (fun q=>hlt ((nLtIff _ _).mp q)))
      exact (Nat.le_antisymm hm hge) ▸ h

theorem someStablePA (c:Cert) {α:Type u} (s:Seq α) (m n:Nat) (hm:m≤n) (a:α) (h:s.get? n=some a) : ∃ b:α,s.get? m=some b := by
  cases e:s.get? m with
  | none=>exact False.elim (by have g:=noneStablePA c s m n hm e;rw [h] at g;nomatch g)
  | some b=>exact ⟨b,rfl⟩

theorem destructNoneCF {α:Type u} (s:Seq α) (h:s.get? 0=none) : s.destruct=none := by
  unfold Stream'.Seq.destruct; change (s.get? 0).map (fun a=>(a,s.tail))=none;rw [h];rfl

theorem destructSomeCF {α:Type u} (s:Seq α) (a:α) (h:s.get? 0=some a) : s.destruct=some (a,s.tail) := by
  unfold Stream'.Seq.destruct;change (s.get? 0).map (fun a=>(a,s.tail))=some (a,s.tail);rw [h];rfl

theorem takeReadPA (c:Cert) {α:Type u} (n k:Nat) (s:Seq α) : (s.take k).rotGetOpt n=(if n<k then s.get? n else none) := by
  induction k generalizing s n with
  | zero=>change (none:Option α)=if n<0 then s.get? n else none;rw [if_neg (Nat.not_lt_zero n)]
  | succ k ih=>
    cases h:s.get? 0 with
    | none=>
      change ((match s.destruct with | none=>[] | some (a,t)=>a::t.take k):List α).rotGetOpt n=(if n<k+1 then s.get? n else none)
      rw [destructNoneCF s h]
      change (none:Option α)=if n<k+1 then s.get? n else none
      rw [noneStablePA c s 0 n (Nat.zero_le n) h]
      split_ifs <;> rfl
    | some a=>
      change ((match s.destruct with | none=>[] | some (b,t)=>b::t.take k):List α).rotGetOpt n=(if n<k+1 then s.get? n else none)
      rw [destructSomeCF s a h]
      cases n with
      | zero=>change some a=if 0<k+1 then s.get? 0 else none;rw [if_pos ((nLtIff _ _).mp (sZero c k)),h]
      | succ n=>
        change (s.tail.take k).rotGetOpt n=(if n+1<k+1 then s.get? (n+1) else none)
        rw [ih n s.tail]
        change (if n<k then s.get? (n+1) else none)=(if n+1<k+1 then s.get? (n+1) else none)
        by_cases e:n<k
        · rw [if_pos e,if_pos ((nLtIff _ _).mp (sShift c k n ((nLtIff _ _).mpr e)))]
        · rw [if_neg e,if_neg (fun g=>e ((nLtIff _ _).mp (sUnshift c k n ((nLtIff _ _).mpr g))))]

theorem takeLenPA (c:Cert) {α:Type u} (n:Nat) (s:Seq α) : (s.take n).length≤n := by
  induction n generalizing s with
  | zero=>exact Nat.le_refl 0
  | succ n ih=>
    cases h:s.get? 0 with
    | none=>change ((match s.destruct with | none=>[] | some (a,t)=>a::t.take n):List α).length≤n+1;rw [destructNoneCF s h];exact Nat.zero_le _
    | some a=>
      change ((match s.destruct with | none=>[] | some (b,t)=>b::t.take n):List α).length≤n+1
      rw [destructSomeCF s a h]
      exact (nLeIff _ _).mp (sLEShift c _ _ ((nLeIff _ _).mpr (ih s.tail)))

theorem readMemTakePA (c:Cert) {α:Type u} (s:Seq α) (m n:Nat) (h:m<n) (a:α) (e:s.get? m=some a) : a∈s.take n := by
  have r: (s.take n).rotGetOpt m=some a := (takeReadPA c m n s).trans ((if_pos h).trans e)
  obtain ⟨bound,getEq⟩:=basicOptSomePA (sShift c) (sZero c) _ m a r
  exact getEq ▸ basicGetMemPA (sUnshift c) (s.take n) ⟨m,bound⟩

theorem takeNilPA (c:Cert) {α:Type u} (n:Nat) : (Stream'.Seq.nil:Seq α).take n=[] := by
  apply basicExtOptPA (sShift c) (sZero c) (sLEShift c) (sLEUnshift c) _ _
  intro i _
  have h:=takeReadPA c i n (Stream'.Seq.nil:Seq α)
  change (Stream'.Seq.nil.take n).rotGetOpt i=(if i<n then @none α else none) at h
  rw [h];split_ifs <;> rfl

def seqOfListCF (c:Cert) {α:Type u} (l:List α) : Seq α := by
  refine ⟨l.rotGetOpt,?_⟩
  intro n h
  cases e:l.rotGetOpt (n+1) with
  | none=>rfl
  | some a=>
    obtain ⟨b,_⟩:=basicOptSomePA (sShift c) (sZero c) l (n+1) a e
    have hn:n<l.length:=Nat.lt_of_le_of_lt (Nat.le_succ n) b
    have eq:=rotGetSome l n hn
    rw [h] at eq;nomatch eq

theorem ofListEndPA (c:Cert) {α:Type u} (l:List α) : (seqOfListCF c l).TerminatedAt l.length := basicOptEndPA (sShift c) (sZero c) l

theorem ofListTerminatesPA (c:Cert) {α:Type u} (l:List α) : (seqOfListCF c l).Terminates := ⟨l.length,ofListEndPA c l⟩

theorem ofListInjPA (c:Cert) {α:Type u} : Function.Injective (seqOfListCF c (α:=α)) := by
  intro l r h
  apply basicExtOptPA (sShift c) (sZero c) (sLEShift c) (sLEUnshift c) l r
  intro i _
  exact congrArg (fun s:Seq α=>s.get? i) h
end Peanlib.SeqPrefix

namespace Peanlib.FinTableBase

abbrev NEx (P : Nat  →  Prop) := (∀ x, P x  →  False)  →  False
abbrev NPair (P Q : Prop) := (P  →  Q  →  False)  →  False
abbrev NLe (x y : Nat) := NEx (fun k => x+k=y)
abbrev NLt (x y : Nat) := NLe x.succ y
abbrev modulus (b i : Nat) := (i.succ*b).succ
abbrev Cell (a b i x : Nat) := NPair (NLt x (modulus b i)) (NEx fun q => a=q*modulus b i+x)
abbrev Table (a b n : Nat) (f : Nat  →  Nat) := ∀ i, NLt i n  →  Cell a b i (f i)
abbrev AppendLaw := ∀ a b n y : Nat, NEx fun c => NEx fun d => NPair (Cell c d n y)
    (∀ i x, NLt i n  →  Cell a b i x  →  Cell c d i x)

theorem nLeIff (x y : Nat) : NLe x y ↔ x≤y := by
  constructor
  · intro h
    exact Decidable.byContradiction (fun no => h (fun _ e => no (Nat.le.intro e)))
  · intro h no
    let ⟨k,e⟩ := Nat.le.dest h
    exact no k e

theorem nLtIff (x y : Nat) : NLt x y ↔ x<y := nLeIff _ _

theorem undo (x z : Nat) : x+z-x=z := by
  induction x with
  | zero => exact Nat.zero_add z
  | succ x ih => exact (congrArg (fun a => a-x.succ) (Nat.succ_add x z)).trans ((Nat.succ_sub_succ (x+z) x).trans ih)

theorem readSub {a b z : Nat} (h : a+z=b) : z=b-a := (undo a z).symm.trans (congrArg (fun w => w-a) h)

theorem smaller {m a b r s : Nat} (hlt : a < b) (h : r < m) : m*a+r < m*b+s :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left h (m*a))
    (Nat.le_trans (Nat.mul_le_mul_left m hlt) (Nat.le_add_right _ _))

theorem splitUnique {m a b r s : Nat} (hr : r<m) (hs : s<m) (he : m*a+r=m*b+s) : a=b ∧ r=s := by
  have e : a=b := by
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge (Nat.le_of_eq he) (smaller h hs))
    · exact Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge (Nat.le_of_eq he.symm) (smaller h hr))
  subst b
  exact ⟨rfl,(readSub he).trans (undo _ _)⟩

theorem cellUnique {a b i x y : Nat} (p : Cell a b i x) (q : Cell a b i y) : x=y := by
  apply Decidable.byContradiction
  intro ne
  apply p
  intro hx ex
  apply q
  intro hy ey
  apply ex
  intro u eu
  apply ey
  intro v ev
  have e : modulus b i*u+x=modulus b i*v+y := by
    rw [Nat.mul_comm (modulus b i) u,Nat.mul_comm (modulus b i) v]
    exact eu.symm.trans ev
  exact ne (splitUnique ((nLtIff _ _).mp hx) ((nLtIff _ _).mp hy) e).2

-- This is a double-negative existential, not a choice of a witness code.
-- The only extension primitive is the separately certified PA append law
-- bundled into the unconditional negative export of every scope target.
theorem tableExists (append : AppendLaw) (f : Nat  →  Nat) (n : Nat) :
    NEx fun a => NEx fun b => Table a b n f := by
  induction n with
  | zero =>
    intro no
    apply no 0
    intro no'
    apply no' 0
    intro i hi
    exact False.elim (Nat.not_lt_zero _ ((nLtIff _ _).mp hi))
  | succ n ih =>
    intro no
    apply ih
    intro a ax
    apply ax
    intro b old
    apply append a b n (f n)
    intro c cx
    apply cx
    intro d both
    apply both
    intro last keep
    apply no c
    intro no'
    apply no' d
    intro i hi
    by_cases e : i=n
    · exact e.symm ▸ last
    · have hi' : i<n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ((nLtIff _ _).mp hi)) e
      have live : NLt i n := (nLtIff _ _).mpr hi'
      exact keep i (f i) live (old i live)


end Peanlib.FinTableBase
namespace Peanlib.FinPredicate
open Peanlib.FinTableBase
abbrev CompareLaw := ∀ a b k j : Nat, (∀ i, NLt i k  →  ¬Cell a b i 1)  →  Cell a b j 1  →  NLe k j
abbrev MinimumLaw := ∀ a b n : Nat, NEx (fun i => NPair (NLt i n) (Cell a b i 1))  →  NEx (fun k => NPair (NLt k n) (NPair (Cell a b k 1) (∀ j, NLt j k  →  ¬Cell a b j 1)))
abbrev Cert := NPair AppendLaw (NPair CompareLaw MinimumLaw)
theorem append (cert : Cert) : AppendLaw := fun a b n y no => cert (fun h _ => h a b n y no)
theorem compare (cert : Cert) : CompareLaw := fun a b k j before entry no => cert (fun _ laws => laws (fun law _ => law a b k j before entry no))
theorem minimum (cert : Cert) : MinimumLaw := fun a b n h no => cert (fun _ laws => laws (fun _ law => law a b n h no))
end Peanlib.FinPredicate

namespace Peanlib.NatFindClean
def lbp (p:Nat → Prop) (m n:Nat) := m=n+1 ∧ ∀ k≤n,¬p k
theorem wfLbp (p:Nat → Prop) (h:∃n,p n) : WellFounded (lbp p) := by
  obtain ⟨n,pn⟩ := h
  have bound : ∀ m k, n≤k+m → Acc (lbp p) k := by
    intro m
    induction m with
    | zero =>
      intro k hk
      apply Acc.intro
      intro y ⟨ey,hy⟩
      exact False.elim (hy n (Eq.mp (congrArg (fun z=>n≤z) (Nat.add_zero k)) hk) pn)
    | succ m ih =>
      intro k hk
      apply Acc.intro
      intro y ⟨ey,hy⟩
      subst y
      exact ih (k+1) (Eq.mp (congrArg (fun z=>n≤z) ((Nat.add_succ k m).trans (Nat.succ_add k m).symm)) hk)
  exact ⟨fun k=>bound n k (Nat.le_add_left _ _)⟩
noncomputable def findX (p:Nat → Prop) [DecidablePred p] (H:∃n,p n) : {n // p n ∧ ∀ m<n,¬p m} :=
  @WellFounded.fix _ (fun k=>(∀ n<k,¬p n) → {n // p n ∧ ∀m<n,¬p m}) (lbp p) (wfLbp p H)
    (fun m IH al =>
      if pm:p m then ⟨m,pm,al⟩
      else
        have nh : ∀ n≤m,¬p n := fun n hn =>
          if e:n=m then fun hp=>pm (Eq.mp (congrArg p e) hp) else al n (Nat.lt_of_le_of_ne hn e)
        IH _ ⟨rfl,nh⟩ fun n h=>nh n (Nat.le_of_succ_le_succ h))
    0 fun _ h=>False.elim (Nat.not_lt_zero _ h)
noncomputable def find (p:Nat → Prop) [DecidablePred p] (h:∃n,p n) := (findX p h).1
theorem spec (p:Nat → Prop) [DecidablePred p] (h:∃n,p n) : p (find p h) := (findX p h).2.1
theorem min (p:Nat → Prop) [DecidablePred p] (h:∃n,p n) : ∀ m<find p h,¬p m := (findX p h).2.2
end Peanlib.NatFindClean

namespace Peanlib.NatFindPA
open Peanlib.FinTableBase
open Peanlib.FinPredicate
def indicator (p:Nat → Prop) [DecidablePred p] (i:Nat) : Nat := if p i then 1 else 0
theorem cellIff {n a b:Nat} (p:Nat → Prop) [DecidablePred p] (t:Table a b n (indicator p)) (i:Nat) (hi:i<n) :
    Cell a b i 1 ↔ p i := by
  have hc := t i ((nLtIff _ _).mpr hi)
  constructor
  · intro h
    by_cases hp:p i
    · exact hp
    · exact False.elim (Nat.noConfusion ((cellUnique h hc).trans (if_neg hp)))
  · intro hp
    exact Eq.mp (congrArg (Cell a b i) (if_pos hp)) hc
theorem earliest {n a b:Nat} (p:Nat → Prop) [DecidablePred p] (h:∃n,p n) (t:Table a b n (indicator p)) (hn:NatFindClean.find p h<n) :
    ∀ j, NLt j (NatFindClean.find p h) → ¬Cell a b j 1 := by
  intro j hj hmark
  have hj' := (nLtIff _ _).mp hj
  exact NatFindClean.min p h j hj' ((cellIff p t j (Nat.lt_trans hj' hn)).mp hmark)
theorem boundLeft (a b:Nat) : a<a+b+1 := Nat.lt_succ_of_le (Nat.le_add_right a b)
theorem boundRight (a b:Nat) : b<a+b+1 := Nat.lt_succ_of_le (Nat.le_add_left b a)
theorem spec (cert:Cert) (p:Nat → Prop) [DecidablePred p] (h:∃n,p n) : p (NatFindClean.find p h) := by
  apply Decidable.byContradiction
  intro no
  have hcopy := h
  obtain ⟨j,hj⟩ := hcopy
  let m := NatFindClean.find p h
  let n := m+j+1
  have hm : m<n := boundLeft m j
  have hjn : j<n := boundRight m j
  apply tableExists (append cert) (indicator p) n
  intro a ha
  apply ha
  intro b t
  have ex : NEx (fun i=>NPair (NLt i n) (Cell a b i 1)) :=
    fun no=>no j (fun k=>k ((nLtIff _ _).mpr hjn) ((cellIff p t j hjn).mpr hj))
  apply minimum cert a b n ex
  intro k hk
  apply hk
  intro hkn rest
  apply rest
  intro hmark hprior
  have hk' := (nLtIff _ _).mp hkn
  have hmk := (nLeIff _ _).mp (compare cert a b m k (earliest p h t hm) hmark)
  have hkm := (nLeIff _ _).mp (compare cert a b k m hprior ((cellIff p t m hm).mpr (NatFindClean.spec p h)))
  exact no (Eq.mp (congrArg p (Nat.le_antisymm hkm hmk)) ((cellIff p t k hk').mp hmark))
theorem leOfPos (cert:Cert) (p:Nat → Prop) [DecidablePred p] (h:∃n,p n) (j:Nat) (hj:p j) : NatFindClean.find p h≤j := by
  apply Decidable.byContradiction
  intro no
  let m := NatFindClean.find p h
  let n := m+j+1
  apply tableExists (append cert) (indicator p) n
  intro a ha
  apply ha
  intro b t
  exact no ((nLeIff _ _).mp (compare cert a b m j (earliest p h t (boundLeft m j)) ((cellIff p t j (boundRight m j)).mpr hj)))
theorem min (cert:Cert) (p:Nat → Prop) [DecidablePred p] (h:∃n,p n) (m:Nat) (hm:m<NatFindClean.find p h) : ¬p m :=
  fun hp=>Nat.not_lt_of_ge (leOfPos cert p h m hp) hm
theorem eqIff (cert:Cert) (p:Nat → Prop) [DecidablePred p] (h:∃n,p n) (m:Nat) :
    NatFindClean.find p h=m ↔ p m ∧ ∀ n<m,¬p n := by
  constructor
  · intro e
    subst m
    exact ⟨spec cert p h,min cert p h⟩
  · intro ⟨hm,hmin⟩
    exact Nat.le_antisymm (leOfPos cert p h m hm) (Nat.le_of_not_gt (fun hl=>hmin _ hl (spec cert p h)))
theorem ltIff (cert:Cert) (p:Nat → Prop) [DecidablePred p] (h:∃n,p n) (n:Nat) :
    NatFindClean.find p h<n ↔ ∃ m<n,p m := ⟨fun hh=>⟨NatFindClean.find p h,hh,spec cert p h⟩,
      fun ⟨m,hm,hp⟩=>Nat.lt_of_le_of_lt (leOfPos cert p h m hp) hm⟩
theorem leIff (cert:Cert) (p:Nat → Prop) [DecidablePred p] (h:∃n,p n) (n:Nat) :
    NatFindClean.find p h≤n ↔ ∃ m≤n,p m := ⟨fun hh=>⟨NatFindClean.find p h,hh,spec cert p h⟩,
      fun ⟨m,hm,hp⟩=>Nat.le_trans (leOfPos cert p h m hp) hm⟩
theorem leFindIff (cert:Cert) (p:Nat → Prop) [DecidablePred p] (h:∃n,p n) (n:Nat) :
    n≤NatFindClean.find p h ↔ ∀ m<n,¬p m :=
  ⟨fun hn m hm=>min cert p h m (Nat.lt_of_lt_of_le hm hn),fun hh=>Nat.le_of_not_gt (fun hn=>hh _ hn (spec cert p h))⟩
theorem ltFindIff (cert:Cert) (p:Nat → Prop) [DecidablePred p] (h:∃n,p n) (n:Nat) :
    n<NatFindClean.find p h ↔ ∀ m≤n,¬p m :=
  ⟨fun hn m hm=>min cert p h m (Nat.lt_of_le_of_lt hm hn),fun hh=>Nat.lt_of_not_ge (fun hn=>hh _ hn (spec cert p h))⟩
theorem eqZero (cert:Cert) (p:Nat → Prop) [DecidablePred p] (h:∃n,p n) :
    NatFindClean.find p h=0 ↔ p 0 :=
  ⟨fun e=>Eq.mp (congrArg p e) (spec cert p h),fun hp=>Nat.le_antisymm (leOfPos cert p h 0 hp) (Nat.zero_le _)⟩
theorem pos (cert:Cert) (p:Nat → Prop) [DecidablePred p] (h:∃n,p n) :
    0<NatFindClean.find p h ↔ ¬p 0 :=
  ⟨fun h0 hp=>Nat.not_lt_of_ge (leOfPos cert p h 0 hp) h0,fun hp=>Nat.lt_of_not_ge (fun h0=>hp ((eqZero cert p h).mp (Nat.le_antisymm h0 (Nat.zero_le _))))⟩
theorem monoLe (cert:Cert) (p q:Nat → Prop) [DecidablePred p] [DecidablePred q] (x:Nat)
    (hx:q x) (hpq:∀ n≤x,q n → p n) :
    NatFindClean.find p ⟨x,hpq x (Nat.le_refl x) hx⟩≤NatFindClean.find q ⟨x,hx⟩ :=
  leOfPos cert p _ _ (hpq _ (leOfPos cert q _ x hx) (spec cert q _))
theorem mono (cert:Cert) (p q:Nat → Prop) [DecidablePred p] [DecidablePred q] (h:∀ n,q n → p n)
    (hp:∃n,p n) (hq:∃n,q n) : NatFindClean.find p hp≤NatFindClean.find q hq :=
  leOfPos cert p hp _ (h _ (spec cert q hq))
theorem congrLe (cert:Cert) (p q:Nat → Prop) [DecidablePred p] [DecidablePred q] (x:Nat)
    (hx:p x) (hpq:∀ n≤x,p n↔q n) :
    NatFindClean.find p ⟨x,hx⟩=NatFindClean.find q ⟨x,(hpq x (Nat.le_refl x)).mp hx⟩ :=
  Nat.le_antisymm (monoLe cert p q x ((hpq x (Nat.le_refl x)).mp hx) (fun n hn=>(hpq n hn).mpr))
    (monoLe cert q p x hx (fun n hn=>(hpq n hn).mp))
theorem congrAll (cert:Cert) (p q:Nat → Prop) [DecidablePred p] [DecidablePred q] (hp:∃n,p n) (hq:∃n,q n)
    (h:∀ {n},p n↔q n) : NatFindClean.find p hp=NatFindClean.find q hq :=
  Nat.le_antisymm (mono cert p q (fun _=>h.mpr) hp hq) (mono cert q p (fun _=>h.mp) hq hp)
theorem compSucc (cert:Cert) (p:Nat → Prop) [DecidablePred p] (h₁:∃n,p n) (h₂:∃n,p (n+1)) (h0:¬p 0) :
    NatFindClean.find p h₁=NatFindClean.find (fun n=>p (n+1)) h₂+1 := by
  apply (eqIff cert p h₁ _).mpr
  refine ⟨spec cert (fun n=>p (n+1)) h₂,?_⟩
  intro n hn
  cases n with
  | zero => exact h0
  | succ n => exact min cert (fun n=>p (n+1)) h₂ n (Nat.le_of_succ_le_succ hn)
theorem addShift (cert:Cert) (p:Nat → Prop) [DecidablePred p] (n:Nat) (hm:∃m,p (m+n)) (hn:∃m,p m)
    (h:n≤NatFindClean.find p hn) : NatFindClean.find (fun m=>p (m+n)) hm+n=NatFindClean.find p hn := by
  symm
  apply (eqIff cert p hn _).mpr
  refine ⟨spec cert (fun m=>p (m+n)) hm,?_⟩
  intro j hj hp
  have hjn : n≤j := Nat.le_trans h (leOfPos cert p hn j hp)
  obtain ⟨k,e⟩ := Nat.le.dest hjn
  have e' : k+n=j := (Nat.add_comm k n).trans e
  have hk : k<NatFindClean.find (fun m=>p (m+n)) hm :=
    Nat.lt_of_add_lt_add_right (Eq.mpr (congrArg (fun z=>z<NatFindClean.find (fun m=>p (m+n)) hm+n) e') hj)
  exact min cert (fun m=>p (m+n)) hm k hk (Eq.mpr (congrArg p e') hp)
end Peanlib.NatFindPA

namespace Peanlib.SeqLength
open Stream' Stream'.Seq Peanlib.FinPredicate Peanlib.NatFindClean Peanlib.NatFindPA
universe u v

def termDecCF {α:Type u} (s:Seq α) (n:Nat) : Decidable (s.TerminatedAt n) :=
  decidable_of_iff' ((s.get? n).isNone=true) (by
    change (s.get? n=none)↔((s.get? n).isNone=true)
    cases s.get? n with
    | none=>exact ⟨fun _=>rfl,fun _=>rfl⟩
    | some a=>exact ⟨fun h=>(nomatch h),fun h=>(nomatch h)⟩)

noncomputable def seqLengthCF {α:Type u} (s:Seq α) (h:s.Terminates) : Nat := @Peanlib.NatFindClean.find s.TerminatedAt (termDecCF s) h

theorem lengthSpecPA (c:Cert) {α:Type u} (s:Seq α) (h:s.Terminates) : s.TerminatedAt (seqLengthCF s h) :=
  @Peanlib.NatFindPA.spec c s.TerminatedAt (termDecCF s) h

theorem lengthMinPA (c:Cert) {α:Type u} (s:Seq α) (h:s.Terminates) (n:Nat) (hn:n<seqLengthCF s h) : ¬s.TerminatedAt n :=
  @Peanlib.NatFindPA.min c s.TerminatedAt (termDecCF s) h n hn

theorem lengthBoundPA (c:Cert) {α:Type u} (s:Seq α) (h:s.Terminates) (n:Nat) (hn:s.TerminatedAt n) : seqLengthCF s h≤n :=
  @Peanlib.NatFindPA.leOfPos c s.TerminatedAt (termDecCF s) h n hn

theorem lengthEqPA (c:Cert) {α:Type u} (s:Seq α) (h:s.Terminates) (n:Nat) : seqLengthCF s h=n ↔ s.TerminatedAt n ∧ ∀ m<n,¬s.TerminatedAt m :=
  @Peanlib.NatFindPA.eqIff c s.TerminatedAt (termDecCF s) h n

theorem stableCF {α:Type u} (s:Seq α) {m n:Nat} (h:m≤n) (e:s.TerminatedAt m) : s.TerminatedAt n := by
  induction h with
  | refl=>exact e
  | step _ ih=>exact s.2 ih

theorem nilTermCF (α:Type u) : (Stream'.Seq.nil:Seq α).Terminates := ⟨0,rfl⟩

theorem lengthNilPA (c:Cert) (α:Type u) : seqLengthCF (Stream'.Seq.nil:Seq α) (nilTermCF α)=0 :=
  (@Peanlib.NatFindPA.eqZero c (Stream'.Seq.nil:Seq α).TerminatedAt (termDecCF _) (nilTermCF α)).mpr rfl

theorem consTermCF {α:Type u} (a:α) (s:Seq α) (h:s.Terminates) : (Stream'.Seq.cons a s).Terminates :=
  let ⟨n,e⟩:=h;⟨n+1,e⟩

theorem lengthConsPA (c:Cert) {α:Type u} (a:α) (s:Seq α) (h:s.Terminates) : seqLengthCF (Stream'.Seq.cons a s) (consTermCF a s h)=seqLengthCF s h+1 := by
  apply (lengthEqPA c _ _ _).mpr
  refine ⟨lengthSpecPA c s h,?_⟩
  intro n hn
  cases n with
  | zero=>intro g;nomatch g
  | succ n=>exact lengthMinPA c s h n (Nat.le_of_succ_le_succ hn)

theorem termConsIffPA (c:Cert) {α:Type u} (a:α) (s:Seq α) : (Stream'.Seq.cons a s).Terminates↔s.Terminates := by
  constructor
  · intro h
    have e:=lengthSpecPA c (Stream'.Seq.cons a s) h
    cases q:seqLengthCF (Stream'.Seq.cons a s) h with
    | zero=>rw [q] at e;nomatch e
    | succ n=>rw [q] at e;exact ⟨n,e⟩
  · exact consTermCF a s

theorem leLengthTermPA (c:Cert) {α:Type u} (s:Seq α) (h:s.Terminates) (n:Nat) : seqLengthCF s h≤n↔s.TerminatedAt n :=
  ⟨fun p=>stableCF s p (lengthSpecPA c s h),lengthBoundPA c s h n⟩

theorem leLengthExistsPA (c:Cert) {α:Type u} (s:Seq α) (n:Nat) : (∃ h:s.Terminates,seqLengthCF s h≤n)↔s.TerminatedAt n :=
  ⟨fun ⟨h,e⟩=>(leLengthTermPA c s h n).mp e,fun t=>⟨⟨n,t⟩,lengthBoundPA c s ⟨n,t⟩ n t⟩⟩

theorem ltLengthPA (c:Cert) {α:Type u} (s:Seq α) (h:s.Terminates) (n:Nat) : n<seqLengthCF s h↔∃ a:α,s.get? n=some a := by
  constructor
  · intro e
    cases hn:s.get? n with
    | none=>exact False.elim (lengthMinPA c s h n e hn)
    | some a=>exact ⟨a,rfl⟩
  · rintro ⟨a,e⟩
    apply Nat.lt_of_not_ge
    intro hb
    have hn: s.get? n=none:=(leLengthTermPA c s h n).mp hb
    rw [e] at hn;nomatch hn

theorem ltLengthAllPA (c:Cert) {α:Type u} (s:Seq α) (n:Nat) : (∀ h:s.Terminates,n<seqLengthCF s h)↔∃ a:α,s.get? n=some a := by
  constructor
  · intro H
    cases e:s.get? n with
    | none=>have h:s.Terminates:=⟨n,e⟩;exact False.elim (lengthMinPA c s h n (H h) e)
    | some a=>exact ⟨a,rfl⟩
  · intro H h;exact (ltLengthPA c s h n).mpr H

theorem nonTermIffPA (c:Cert) {α:Type u} (s:Seq α) : ¬s.Terminates↔∀ n,(s.get? n).isSome := by
  constructor
  · intro h n;cases e:s.get? n with
    | none=>exact False.elim (h ⟨n,e⟩)
    | some a=>rfl
  · intro h ht
    have g:=h (seqLengthCF s ht)
    have e:s.get? (seqLengthCF s ht)=none:=lengthSpecPA c s ht
    rw [e] at g;nomatch g
end Peanlib.SeqLength

namespace Peanlib.SeqFinite
open Stream' Stream'.Seq Peanlib.ScopeListSum Peanlib.SeqPrefix Peanlib.SeqLength
universe u
abbrev Cert := type_of% Replay.exportedNegative

theorem prefixCert (c:Cert) : Peanlib.SeqPrefix.Cert := fun h=>c (fun a _=>a h)
theorem findCert (c:Cert) : Peanlib.FinPredicate.Cert := fun h=>c (fun _ b=>b h)

theorem takeLengthEqPA (c:Cert) {α:Type u} (s:Seq α) (n:Nat) (h:∀ h:s.Terminates,n≤seqLengthCF s h) : (s.take n).length=n := by
  apply Nat.le_antisymm (takeLenPA (prefixCert c) n s)
  apply Nat.le_of_not_gt
  intro hlt
  let k:=(s.take n).length
  have rd: (s.take n).rotGetOpt k=(if k<n then s.get? k else none):=takeReadPA (prefixCert c) k n s
  rw [if_pos hlt] at rd
  have e:s.get? k=none:=rd.symm.trans (basicOptEndPA (sShift (prefixCert c)) (sZero (prefixCert c)) (s.take n))
  let ht:s.Terminates:=⟨k,e⟩
  exact Nat.not_lt_of_ge (Nat.le_trans (h ht) (lengthBoundPA (findCert c) s ht k e)) hlt

noncomputable def seqToListCF {α:Type u} (s:Seq α) (h:s.Terminates) : List α := s.take (seqLengthCF s h)

theorem lengthToListPA (c:Cert) {α:Type u} (s:Seq α) (h:s.Terminates) : (seqToListCF s h).length=seqLengthCF s h :=
  takeLengthEqPA c s (seqLengthCF s h) (fun _=>Nat.le_refl _)

theorem readToListPA (c:Cert) {α:Type u} (s:Seq α) (h:s.Terminates) (n:Nat) : (seqToListCF s h).rotGetOpt n=s.get? n := by
  change (s.take (seqLengthCF s h)).rotGetOpt n=s.get? n
  rw [takeReadPA (prefixCert c)]
  by_cases e:n<seqLengthCF s h
  · rw [if_pos e]
  · rw [if_neg e]
    exact (stableCF s (Nat.le_of_not_gt e) (lengthSpecPA (findCert c) s h)).symm

theorem toListOfListPA (c:Cert) {α:Type u} (l:List α) : seqToListCF (seqOfListCF (prefixCert c) l) (ofListTerminatesPA (prefixCert c) l)=l := by
  apply basicExtOptPA (sShift (prefixCert c)) (sZero (prefixCert c)) (sLEShift (prefixCert c)) (sLEUnshift (prefixCert c)) _ _
  intro i _
  exact readToListPA c _ _ i

theorem toListNilPA (c:Cert) (α:Type u) : seqToListCF (Stream'.Seq.nil:Seq α) (nilTermCF α)=[] := by
  unfold seqToListCF
  rw [lengthNilPA (findCert c)]
  rfl

theorem listLastReadPA (c:Cert) {α:Type u} (l:List α) : l.getLast?=l.rotGetOpt (l.length-1) := by
  cases l with
  | nil=>rfl
  | cons a l=>exact basicLastOptReadPA (sUnshift (prefixCert c)) (a::l) (fun h=>(nomatch h))

theorem lastToListPA (c:Cert) {α:Type u} (s:Seq α) (h:s.Terminates) : (seqToListCF s h).getLast?=s.get? (seqLengthCF s h-1) :=
  (listLastReadPA c (seqToListCF s h)).trans ((congrArg (fun n=>(seqToListCF s h).rotGetOpt (n-1)) (lengthToListPA c s h)).trans (readToListPA c s h _))
end Peanlib.SeqFinite

namespace Peanlib.ComputationLength
open Computation Peanlib.FinPredicate Peanlib.NatFindClean Peanlib.NatFindPA
universe u
def marked {α:Type u} (s:Computation α) (n:Nat) : Prop := (s.val n).isSome
def markDec {α:Type u} (s:Computation α) (n:Nat) : Decidable (marked s n) := inferInstanceAs (Decidable ((s.val n).isSome=true))
theorem memMarkerCF {α:Type u} (s:Computation α) (a:α) (h:a∈s) : ∃ n,marked s n := by
  obtain ⟨n,e⟩:=h
  exact ⟨n,by change (s.val n).isSome=true;change some a=s.val n at e;rw [←e];rfl⟩
theorem existsMarkerCF {α:Type u} (s:Computation α) (h:Terminates s) : ∃ n,marked s n :=
  let ⟨⟨a,ha⟩⟩:=h; memMarkerCF s a ha
noncomputable def lengthCF {α:Type u} (s:Computation α) (h:Terminates s) : Nat :=
  @Peanlib.NatFindClean.find (marked s) (markDec s) (existsMarkerCF s h)
theorem markerSpecPA (c:Cert) {α:Type u} (s:Computation α) (h:Terminates s) : marked s (lengthCF s h) :=
  @Peanlib.NatFindPA.spec c (marked s) (markDec s) (existsMarkerCF s h)
theorem markerMinPA (c:Cert) {α:Type u} (s:Computation α) (h:Terminates s) (n:Nat) (hn:n<lengthCF s h) : ¬marked s n :=
  @Peanlib.NatFindPA.min c (marked s) (markDec s) (existsMarkerCF s h) n hn
theorem markerBoundPA (c:Cert) {α:Type u} (s:Computation α) (h:Terminates s) (n:Nat) (hn:marked s n) : lengthCF s h≤n :=
  @Peanlib.NatFindPA.leOfPos c (marked s) (markDec s) (existsMarkerCF s h) n hn
theorem markerEqPA (c:Cert) {α:Type u} (s:Computation α) (h:Terminates s) (n:Nat) : lengthCF s h=n↔marked s n∧∀ m<n,¬marked s m :=
  @Peanlib.NatFindPA.eqIff c (marked s) (markDec s) (existsMarkerCF s h) n
noncomputable def getCF (c:Cert) {α:Type u} (s:Computation α) (h:Terminates s) : α := Option.get _ (markerSpecPA c s h)
theorem optionGetCF {α:Type u} (o:Option α) (h:o.isSome) : some (o.get h)=o := by
  cases o with
  | none=>nomatch h
  | some a=>rfl
theorem getAtPA (c:Cert) {α:Type u} (s:Computation α) (h:Terminates s) : some (getCF c s h)=s.val (lengthCF s h) :=
  optionGetCF _ (markerSpecPA c s h)
theorem stableCF {α:Type u} (s:Computation α) {m n:Nat} (h:m≤n) {a:α} (e:s.val m=some a) : s.val n=some a := by
  induction h with
  | refl=>exact e
  | step _ ih=>exact s.property ih
theorem getMemPA (c:Cert) {α:Type u} (s:Computation α) (h:Terminates s) : getCF c s h∈s := ⟨lengthCF s h,getAtPA c s h⟩
theorem getEqPA (c:Cert) {α:Type u} (s:Computation α) (h:Terminates s) {a:α} (ha:a∈s) : getCF c s h=a := by
  obtain ⟨n,e⟩:=ha
  have en:some a=s.val n:=e
  have hn:marked s n:=by change (s.val n).isSome=true;rw [←en];rfl
  exact Option.some.inj ((stableCF s (markerBoundPA c s h n hn) (getAtPA c s h).symm).symm.trans en.symm)
theorem memUniquePA (c:Cert) {α:Type u} (s:Computation α) {a b:α} (ha:a∈s) (hb:b∈s) : a=b := by
  let h:Terminates s:=⟨⟨a,ha⟩⟩
  exact (getEqPA c s h ha).symm.trans (getEqPA c s h hb)
theorem thinkMemCF {α:Type u} (s:Computation α) {a:α} (h:a∈s) : a∈think s := let ⟨n,e⟩:=h;⟨n+1,e⟩
theorem ofThinkMemCF {α:Type u} (s:Computation α) {a:α} (h:a∈think s) : a∈s := by
  obtain ⟨n,e⟩:=h
  cases n with
  | zero=>nomatch e
  | succ n=>exact ⟨n,e⟩
theorem thinkTermCF {α:Type u} (s:Computation α) (h:Terminates s) : Terminates (think s) :=
  let ⟨⟨a,ha⟩⟩:=h;⟨⟨a,thinkMemCF s ha⟩⟩
theorem pureTermCF {α:Type u} (a:α) : Terminates (Computation.pure a) := ⟨⟨a,0,rfl⟩⟩
theorem lengthPurePA (c:Cert) {α:Type u} (a:α) : lengthCF (Computation.pure a) (pureTermCF a)=0 :=
  (@Peanlib.NatFindPA.eqZero c (marked (Computation.pure a)) (markDec _) (existsMarkerCF _ (pureTermCF a))).mpr rfl
theorem lengthThinkPA (c:Cert) {α:Type u} (s:Computation α) (h:Terminates s) : lengthCF (think s) (thinkTermCF s h)=lengthCF s h+1 := by
  apply (markerEqPA c _ _ _).mpr
  refine ⟨markerSpecPA c s h,?_⟩
  intro n hn
  cases n with
  | zero=>intro e;nomatch e
  | succ n=>exact markerMinPA c s h n (Nat.le_of_succ_le_succ hn)
theorem getThinkPA (c:Cert) {α:Type u} (s:Computation α) (h:Terminates s) :getCF c (think s) (thinkTermCF s h)=getCF c s h :=
  getEqPA c _ _ (thinkMemCF s (getMemPA c s h))
theorem getPurePA (c:Cert) {α:Type u} (a:α) : getCF c (Computation.pure a) (pureTermCF a)=a :=
  getEqPA c _ _ (show a∈Computation.pure a from ⟨0,rfl⟩)
end Peanlib.ComputationLength

namespace Peanlib.ComputationMapFinite
open Computation Peanlib.ComputationLength Peanlib.FinPredicate
universe u v w x
theorem mapReadCF {α:Type u} {β:Type v} (f:α → β) (s:Computation α) (n:Nat) : (map f s).val n=Option.map f (s.val n) := by
  obtain ⟨g,hg⟩:=s
  change Option.casesOn (g n) none (some ∘ f)=Option.map f (g n)
  cases g n <;> rfl
theorem memMapPA (c:Cert) {α:Type u} {β:Type v} (f:α → β) {s:Computation α} {a:α} (h:a∈s) : f a∈map f s := by
  let ht:Terminates s:=⟨⟨a,h⟩⟩
  have e:=getEqPA c s ht h
  have r:=getAtPA c s ht
  rw [e] at r
  exact ⟨lengthCF s ht,(congrArg (Option.map f) r).trans (mapReadCF f s _).symm⟩
theorem memOfMapPA (c:Cert) {α:Type u} {β:Type v} {f:α → β} {s:Computation α} {b:β} (h:b∈map f s) : ∃ a,a∈s∧f a=b := by
  let ht:Terminates (map f s):=⟨⟨b,h⟩⟩
  have e:=getEqPA c (map f s) ht h
  have r:=getAtPA c (map f s) ht
  rw [e,mapReadCF] at r
  cases er:s.val (lengthCF (map f s) ht) with
  | none=>rw [er] at r;nomatch r
  | some a=>rw [er] at r;exact ⟨a,⟨lengthCF (map f s) ht,er.symm⟩,(Option.some.inj r).symm⟩
theorem mapTermIffPA (c:Cert) {α:Type u} {β:Type v} (f:α → β) (s:Computation α) : Terminates (map f s)↔Terminates s :=
  ⟨fun ⟨⟨_,h⟩⟩=>let ⟨a,ha,_⟩:=memOfMapPA c h;⟨⟨a,ha⟩⟩,fun ⟨⟨a,h⟩⟩=>⟨⟨f a,memMapPA c f h⟩⟩⟩
theorem mapCongrPA (c:Cert) {α:Type u} {β:Type v} {s t:Computation α} {f:α → β} (h:Computation.Equiv s t) : Computation.Equiv (map f s) (map f t) := by
  intro b
  refine ⟨?_,?_⟩
  · intro hb
    obtain ⟨a,ha,e⟩:=memOfMapPA c hb
    exact e ▸ memMapPA c f ((h a).mp ha)
  · intro hb
    obtain ⟨a,ha,e⟩:=memOfMapPA c hb
    exact e ▸ memMapPA c f ((h a).mpr ha)
theorem liftMapPA (c:Cert) {α:Type u} {β:Type v} {γ:Type w} {δ:Type x} (R:α → β → Prop) (S:γ → δ → Prop)
    {s:Computation α} {t:Computation β} {f:α → γ} {g:β → δ}
    (h:LiftRel R s t) (r:∀ {a b},R a b → S (f a) (g b)) : LiftRel S (map f s) (map g t) := by
  constructor
  · intro y hy
    obtain ⟨a,ha,e⟩:=memOfMapPA c hy
    obtain ⟨b,hb,rel⟩:=h.1 ha
    exact ⟨g b,memMapPA c g hb,e ▸ r rel⟩
  · intro z hz
    obtain ⟨b,hb,e⟩:=memOfMapPA c hz
    obtain ⟨a,ha,rel⟩:=h.2 hb
    exact ⟨f a,memMapPA c f ha,e ▸ r rel⟩
end Peanlib.ComputationMapFinite

namespace Peanlib.ComputationBindCore
open Computation
universe u v
def emit {α:Type u} {β:Type v} (f:β → α⊕β) (o:α⊕β) := (Computation.Corec.f f o).1
def advance {α:Type u} {β:Type v} (f:β → α⊕β) (o:α⊕β) := (Computation.Corec.f f o).2
def trace {α:Type u} {β:Type v} (f:β → α⊕β) (o:α⊕β) (n:Nat) := emit f (Stream'.iterate (advance f) o n)
theorem iterShiftCF {α:Type u} (g:α → α) (x:α) (n:Nat) : Stream'.iterate g x (n+1)=Stream'.iterate g (g x) n := by
  induction n with
  | zero=>rfl
  | succ n ih=>exact congrArg g ih
theorem traceShiftCF {α:Type u} {β:Type v} (f:β → α⊕β) (o:α⊕β) (n:Nat) :
    trace f o (n+1)=trace f (advance f o) n := congrArg (emit f) (iterShiftCF (advance f) o n)
theorem nextStableCF {α:Type u} {β:Type v} (f:β → α⊕β) (o:α⊕β) {a:α} (h:emit f o=some a) : emit f (advance f o)=some a := by
  cases o with
  | inl x=>exact h
  | inr b=>
    cases e:f b with
    | inl x=>
      have hx:some x=some a:=by simpa only [emit,Computation.Corec.f,e] using h
      have he:advance f (Sum.inr b)=Sum.inl x:=e
      rw [he]
      exact hx
    | inr t=>
      have hx:none=some a:=by simpa only [emit,Computation.Corec.f,e] using h
      nomatch hx
theorem traceStableCF {α:Type u} {β:Type v} (f:β → α⊕β) (o:α⊕β) (n:Nat) {a:α}
    (h:trace f o n=some a) : trace f o (n+1)=some a :=
  nextStableCF f (Stream'.iterate (advance f) o n) h
def corecCF {α:Type u} {β:Type v} (f:β → α⊕β) (b:β) : Computation α :=
  ⟨Stream'.corec' (Computation.Corec.f f) (Sum.inr b),fun n _a h=>traceStableCF f (Sum.inr b) n h⟩
end Peanlib.ComputationBindCore

namespace Peanlib.WSeqClean
open Stream' Stream'.WSeq Peanlib.ComputationBindCore
universe u v
def seqEmit {α:Type u} {β:Type v} (f:β → Option (α×β)) (o:Option β) := (Seq.Corec.f f o).1
def seqAdvance {α:Type u} {β:Type v} (f:β → Option (α×β)) (o:Option β) := (Seq.Corec.f f o).2
theorem seqNextStableCF {α:Type u} {β:Type v} (f:β → Option (α×β)) (o:Option β)
    (h:seqEmit f o=none) : seqEmit f (seqAdvance f o)=none := by
  cases o with
  | none=>rfl
  | some b=>
    cases e:f b with
    | none=>
      have he:seqAdvance f (some b)=none:=by simp only [seqAdvance,Seq.Corec.f,e,-eq_self] <;> rfl
      rw [he];rfl
    | some p=>
      obtain ⟨a,b'⟩:=p
      have he:some a=none:=by simpa only [seqEmit,Seq.Corec.f,e] using h
      nomatch he
def seqCorecCF {α:Type u} {β:Type v} (f:β → Option (α×β)) (b:β) : Seq α :=
  ⟨Stream'.corec' (Seq.Corec.f f) (some b),fun {n} h=>seqNextStableCF f (Stream'.iterate (seqAdvance f) (some b) n) h⟩
def destructStep {α:Type u} (s:WSeq α) : Option (α×WSeq α)⊕WSeq α :=
  match Seq.destruct s with
  | none=>Sum.inl none
  | some (none,s')=>Sum.inr s'
  | some (some a,s')=>Sum.inl (some (a,s'))
def destructCF {α:Type u} (s:WSeq α) : Computation (Option (α×WSeq α)) :=
  Peanlib.ComputationBindCore.corecCF destructStep s
def headCF {α:Type u} (s:WSeq α) : Computation (Option α) := Computation.map (fun o=>Option.map Prod.fst o) (destructCF s)
def flattenStep {α:Type u} (c:Computation (WSeq α)) : Option (Option α×Computation (WSeq α)) :=
  match Computation.destruct c with
  | Sum.inl s=>Seq.omap Computation.pure (Seq.destruct s)
  | Sum.inr c'=>some (none,c')
def flattenCF {α:Type u} (c:Computation (WSeq α)) : WSeq α := seqCorecCF flattenStep c
def tailCF {α:Type u} (s:WSeq α) : WSeq α :=
  flattenCF (Computation.map (fun o=>Option.recOn o WSeq.nil Prod.snd) (destructCF s))
def dropCF {α:Type u} (s:WSeq α) : Nat → WSeq α
  | 0=>s
  | n+1=>tailCF (dropCF s n)
def getCF {α:Type u} (s:WSeq α) (n:Nat) : Computation (Option α) := headCF (dropCF s n)
end Peanlib.WSeqClean

namespace Peanlib.WSeqHeadFinite
open Stream' Stream'.WSeq Peanlib.WSeqClean Peanlib.ComputationLength Peanlib.ComputationMapFinite Peanlib.ComputationBindCore Peanlib.SeqFinite Peanlib.ScopeListSum
universe u
abbrev Cert := type_of% Replay.exportedNegative
theorem destructHeadNilCF {α:Type u} (s:WSeq α) (h:Seq.get? s 0=none) : (destructCF s).val 0=some none := by
  change emit destructStep (Sum.inr s)=some none
  simp only [emit,Computation.Corec.f,destructStep,Seq.destruct,h,-eq_self] <;> rfl
theorem destructHeadSomeCF {α:Type u} (s:WSeq α) (a:α) (h:Seq.get? s 0=some (some a)) :
    (destructCF s).val 0=some (some (a,Seq.tail s)) := by
  change emit destructStep (Sum.inr s)=some (some (a,Seq.tail s))
  simp only [emit,Computation.Corec.f,destructStep,Seq.destruct,h,-eq_self] <;> rfl
theorem destructThinkStepCF {α:Type u} (s:WSeq α) (h:Seq.get? s 0=some none) (n:Nat) :
    (destructCF s).val (n+1)=(destructCF (Seq.tail s)).val n := by
  change trace destructStep (Sum.inr s) (n+1)=trace destructStep (Sum.inr (Seq.tail s)) n
  rw [traceShiftCF]
  have he:advance destructStep (Sum.inr s)=Sum.inr (Seq.tail s) := by
    simp only [advance,Computation.Corec.f,destructStep,Seq.destruct,h,-eq_self] <;> rfl
  rw [he]
  rfl
theorem observedWithinPA (c:Cert) {α:Type u} (s:WSeq α) (n:Nat) (a:α) (h:Seq.get? s n=some (some a)) :
    ∃ k,k≤n∧marked (destructCF s) k := by
  induction n generalizing s with
  | zero=>
    refine ⟨0,Nat.le_refl 0,?_⟩
    change ((destructCF s).val 0).isSome=true
    rw [destructHeadSomeCF s a h];rfl
  | succ n ih=>
    cases e:Seq.get? s 0 with
    | none=>
      refine ⟨0,Nat.zero_le _,?_⟩
      change ((destructCF s).val 0).isSome=true
      rw [destructHeadNilCF s e];rfl
    | some o=>
      cases o with
      | none=>
        obtain ⟨k,hk,hmark⟩:=ih (Seq.tail s) h
        refine ⟨k+1,(nLeIff _ _).mp (Peanlib.SeqPrefix.sLEShift (prefixCert c) _ _ ((nLeIff _ _).mpr hk)),?_⟩
        change ((destructCF s).val (k+1)).isSome=true
        rw [destructThinkStepCF s e];exact hmark
      | some b=>
        refine ⟨0,Nat.zero_le _,?_⟩
        change ((destructCF s).val 0).isSome=true
        rw [destructHeadSomeCF s b e];rfl
theorem headTermIffPA (c:Cert) {α:Type u} (s:WSeq α) : Computation.Terminates (headCF s)↔Computation.Terminates (destructCF s) :=
  mapTermIffPA (findCert c) (fun o=>Option.map Prod.fst o) (destructCF s)
theorem headTermOfMemPA (c:Cert) {α:Type u} {s:WSeq α} {a:α} (h:a∈s) : Computation.Terminates (headCF s) := by
  obtain ⟨n,e⟩:=h
  obtain ⟨k,hk,hmark⟩:=observedWithinPA c s n a e.symm
  have ht:Computation.Terminates (destructCF s):=⟨⟨((destructCF s).val k).get hmark,k,optionGetCF _ hmark⟩⟩
  exact (headTermIffPA c s).mpr ht
end Peanlib.WSeqHeadFinite

namespace Peanlib.WSeqFlattenTerm
open Stream' Stream'.WSeq Peanlib.WSeqClean Peanlib.WSeqHeadFinite Peanlib.ComputationLength Peanlib.ComputationMapFinite Peanlib.ComputationBindCore Peanlib.SeqFinite Peanlib.ScopeListSum
universe u v
abbrev Cert := type_of% Replay.exportedNegative
def seqTraceCF {α:Type u} {β:Type v} (f:β → Option (α×β)) (o:Option β) (n:Nat) : Option α :=
  seqEmit f (Stream'.iterate (seqAdvance f) o n)
theorem seqTraceShiftCF {α:Type u} {β:Type v} (f:β → Option (α×β)) (o:Option β) (n:Nat) :
    seqTraceCF f o (n+1)=seqTraceCF f (seqAdvance f o) n :=
  congrArg (seqEmit f) (iterShiftCF (seqAdvance f) o n)
theorem flattenReadWaitCF {α:Type u} (d:Computation (WSeq α)) (n:Nat) (h:d.val n=none) :
    Seq.get? (flattenCF d) n=some none := by
  induction n generalizing d with
  | zero=>
    change seqEmit flattenStep (some d)=some none
    simp only [seqEmit,Seq.Corec.f,flattenStep,Computation.destruct,h,-eq_self] <;> rfl
  | succ n ih=>
    cases e:d.val 0 with
    | none=>
      change seqTraceCF flattenStep (some d) (n+1)=some none
      rw [seqTraceShiftCF]
      have he:seqAdvance flattenStep (some d)=some d.tail:=by
        simp only [seqAdvance,Seq.Corec.f,flattenStep,Computation.destruct,e,-eq_self] <;> rfl
      rw [he]
      exact ih d.tail h
    | some w=>
      have he:=stableCF d (Nat.zero_le (n+1)) e
      exact False.elim (Option.some_ne_none _ (he.symm.trans h))
theorem destructWaitZeroCF {α:Type u} (s:WSeq α) (h:Seq.get? s 0=some none) : (destructCF s).val 0=none := by
  change emit destructStep (Sum.inr s)=none
  simp only [emit,Computation.Corec.f,destructStep,Seq.destruct,h,-eq_self] <;> rfl
theorem observedNonWaitPA (c:Cert) {α:Type u} (s:WSeq α) (n:Nat) (hm:marked (destructCF s) n) :
    ∃ k,k≤n∧Seq.get? s k≠some none := by
  induction n generalizing s with
  | zero=>
    refine ⟨0,Nat.le_refl 0,?_⟩
    intro h
    change ((destructCF s).val 0).isSome=true at hm
    rw [destructWaitZeroCF s h] at hm
    nomatch hm
  | succ n ih=>
    cases e:Seq.get? s 0 with
    | none=>exact ⟨0,Nat.zero_le _,fun h=>by rw [e] at h;nomatch h⟩
    | some o=>
      cases o with
      | none=>
        change ((destructCF s).val (n+1)).isSome=true at hm
        rw [destructThinkStepCF s e] at hm
        obtain ⟨k,hk,he⟩:=ih (Seq.tail s) hm
        exact ⟨k+1,(nLeIff _ _).mp (Peanlib.SeqPrefix.sLEShift (prefixCert c) _ _ ((nLeIff _ _).mpr hk)),he⟩
      | some a=>exact ⟨0,Nat.zero_le _,fun h=>by rw [e] at h;nomatch h⟩
theorem flattenTermPA (c:Cert) {α:Type u} (d:Computation (WSeq α)) (h:Computation.Terminates (destructCF (flattenCF d))) : Computation.Terminates d := by
  obtain ⟨k,hk,he⟩:=observedNonWaitPA c (flattenCF d) _ (markerSpecPA (findCert c) _ h)
  cases e:d.val k with
  | none=>exact False.elim (he (flattenReadWaitCF d k e))
  | some s=>exact ⟨⟨s,k,e.symm⟩⟩
theorem headTailTermPA (c:Cert) {α:Type u} (s:WSeq α) (h:Computation.Terminates (headCF (tailCF s))) : Computation.Terminates (headCF s) := by
  have hd:Computation.Terminates (destructCF (tailCF s)):=(headTermIffPA c _).mp h
  let f:Option (α×WSeq α) → WSeq α:=fun o=>Option.recOn o WSeq.nil Prod.snd
  let d:Computation (WSeq α):=Computation.map f (destructCF s)
  have hd':Computation.Terminates (destructCF (flattenCF d)):=hd
  have hf:Computation.Terminates d:=flattenTermPA c d hd'
  have hs:Computation.Terminates (destructCF s):=(mapTermIffPA (findCert c) f _).mp hf
  exact (headTermIffPA c s).mpr hs
theorem getTermLePA (c:Cert) {α:Type u} {s:WSeq α} {m n:Nat} (h:m≤n) (ht:Computation.Terminates (Peanlib.WSeqClean.getCF s n)) :
    Computation.Terminates (Peanlib.WSeqClean.getCF s m) := by
  induction h with
  | refl=>exact ht
  | step _ ih=>exact ih (headTailTermPA c _ ht)
theorem headTermOfGetPA (c:Cert) {α:Type u} {s:WSeq α} {n:Nat} (h:Computation.Terminates (Peanlib.WSeqClean.getCF s n)) : Computation.Terminates (headCF s) :=
  getTermLePA c (Nat.zero_le n) h
theorem destructTermOfGetPA (c:Cert) {α:Type u} {s:WSeq α} {n:Nat} (h:Computation.Terminates (Peanlib.WSeqClean.getCF s n)) : Computation.Terminates (destructCF s) :=
  (headTermIffPA c s).mp (headTermOfGetPA c h)
end Peanlib.WSeqFlattenTerm

namespace Peanlib.WSeqMembership
open Stream' Stream'.WSeq Peanlib.WSeqClean Peanlib.WSeqHeadFinite Peanlib.WSeqFlattenTerm Peanlib.ComputationLength Peanlib.ComputationMapFinite Peanlib.ComputationBindCore Peanlib.SeqFinite Peanlib.ScopeListSum
universe u v
abbrev Cert := type_of% Replay.exportedNegative
theorem seqTraceNoneCF {α:Type u} {β:Type v} (f:β → Option (α×β)) (n:Nat) : seqTraceCF f none n=none := by
  induction n with
  | zero=>rfl
  | succ n ih=>exact (seqTraceShiftCF f none n).trans ih
theorem flattenWaitStepCF {α:Type u} (d:Computation (WSeq α)) (e:d.val 0=none) (n:Nat) :
    Seq.get? (flattenCF d) (n+1)=Seq.get? (flattenCF d.tail) n := by
  change seqTraceCF flattenStep (some d) (n+1)=seqTraceCF flattenStep (some d.tail) n
  rw [seqTraceShiftCF]
  have he:seqAdvance flattenStep (some d)=some d.tail:=by
    simp only [seqAdvance,Seq.Corec.f,flattenStep,Computation.destruct,e,-eq_self] <;> rfl
  rw [he]
theorem flattenResultReadPA (c:Cert) {α:Type u} (d:Computation (WSeq α)) (s:WSeq α) (e:d.val 0=some s) (n:Nat) :
    Seq.get? (flattenCF d) n=Seq.get? s n := by
  induction n generalizing d s with
  | zero=>
    change seqEmit flattenStep (some d)=Seq.get? s 0
    cases h:Seq.get? s 0 <;> simp only [seqEmit,Seq.Corec.f,flattenStep,Computation.destruct,e,Seq.destruct,Seq.omap,h,-eq_self] <;> rfl
  | succ n ih=>
    change seqTraceCF flattenStep (some d) (n+1)=Seq.get? s (n+1)
    rw [seqTraceShiftCF]
    cases h:Seq.get? s 0 with
    | none=>
      have he:seqAdvance flattenStep (some d)=none:=by
        simp only [seqAdvance,Seq.Corec.f,flattenStep,Computation.destruct,e,Seq.destruct,Seq.omap,h,-eq_self] <;> rfl
      rw [he,seqTraceNoneCF]
      exact (Peanlib.SeqPrefix.noneStablePA (prefixCert c) s 0 (n+1) (Nat.zero_le _) h).symm
    | some a=>
      have he:seqAdvance flattenStep (some d)=some (Computation.pure (Seq.tail s)):=by
        simp only [seqAdvance,Seq.Corec.f,flattenStep,Computation.destruct,e,Seq.destruct,Seq.omap,h,-eq_self] <;> rfl
      rw [he]
      exact ih (Computation.pure (Seq.tail s)) (Seq.tail s) rfl
theorem flattenMemOriginPA (c:Cert) {α:Type u} (d:Computation (WSeq α)) (n:Nat) (a:α)
    (h:Seq.get? (flattenCF d) n=some (some a)) : ∃ s,s∈d∧a∈s := by
  induction n generalizing d with
  | zero=>
    cases e:d.val 0 with
    | none=>have he:=flattenReadWaitCF d 0 e;rw [he] at h;nomatch h
    | some s=>exact ⟨s,⟨0,e.symm⟩,⟨0,( (flattenResultReadPA c d s e 0).symm.trans h).symm⟩⟩
  | succ n ih=>
    cases e:d.val 0 with
    | none=>
      rw [flattenWaitStepCF d e] at h
      obtain ⟨s,⟨k,hk⟩,ha⟩:=ih d.tail h
      exact ⟨s,⟨k+1,hk⟩,ha⟩
    | some s=>exact ⟨s,⟨0,e.symm⟩,⟨n+1,((flattenResultReadPA c d s e _).symm.trans h).symm⟩⟩
theorem memTailLiftCF {α:Type u} (s:WSeq α) {a:α} (h:WSeq.Mem (Seq.tail s) a) : a∈s := by
  obtain ⟨k,e⟩:=h
  exact ⟨k+1,e⟩
theorem destructResultAtPA (c:Cert) {α:Type u} (s:WSeq α) (n:Nat) (a:α) (t:WSeq α)
    (h:(destructCF s).val n=some (some (a,t))) : a∈s∧∀ b∈t,b∈s := by
  induction n generalizing s with
  | zero=>
    cases e:Seq.get? s 0 with
    | none=>rw [destructHeadNilCF s e] at h;nomatch h
    | some o=>
      cases o with
      | none=>rw [destructWaitZeroCF s e] at h;nomatch h
      | some b=>
        have eq:=Option.some.inj (Option.some.inj ((destructHeadSomeCF s b e).symm.trans h))
        have eb:=congrArg Prod.fst eq
        have et:(Seq.tail s : WSeq α)=t:=congrArg Prod.snd eq
        exact ⟨⟨0,(congrArg (fun x=>some (some x)) eb).symm.trans e.symm⟩,fun x hx=>memTailLiftCF s (et.symm ▸ hx)⟩
  | succ n ih=>
    cases e:Seq.get? s 0 with
    | none=>
      have he:=stableCF (destructCF s) (Nat.zero_le (n+1)) (destructHeadNilCF s e)
      have eq:=he.symm.trans h
      nomatch eq
    | some o=>
      cases o with
      | none=>
        rw [destructThinkStepCF s e] at h
        obtain ⟨ha,ht⟩:=ih (Seq.tail s) h
        exact ⟨memTailLiftCF s ha,fun x hx=>memTailLiftCF s (ht x hx)⟩
      | some b=>
        have he:=stableCF (destructCF s) (Nat.zero_le (n+1)) (destructHeadSomeCF s b e)
        have eq:=Option.some.inj (Option.some.inj (he.symm.trans h))
        have eb:=congrArg Prod.fst eq
        have et:(Seq.tail s : WSeq α)=t:=congrArg Prod.snd eq
        exact ⟨⟨0,(congrArg (fun x=>some (some x)) eb).symm.trans e.symm⟩,fun x hx=>memTailLiftCF s (et.symm ▸ hx)⟩
theorem destructResultMemPA (c:Cert) {α:Type u} (s:WSeq α) (a:α) (t:WSeq α) (h:some (a,t)∈destructCF s) : a∈s∧∀ b∈t,b∈s := by
  let ht:Computation.Terminates (destructCF s):=⟨⟨some (a,t),h⟩⟩
  have e:=getEqPA (findCert c) (destructCF s) ht h
  have r:=getAtPA (findCert c) (destructCF s) ht
  rw [e] at r
  exact destructResultAtPA c s _ a t r.symm
theorem tailMemOriginPA (c:Cert) {α:Type u} (s:WSeq α) (a:α) (h:a∈tailCF s) :
    ∃ b t,some (b,t)∈destructCF s∧a∈t := by
  obtain ⟨n,e⟩:=h
  let f:Option (α×WSeq α) → WSeq α:=fun o=>Option.recOn o WSeq.nil Prod.snd
  let d:Computation (WSeq α):=Computation.map f (destructCF s)
  obtain ⟨w,hw,ha⟩:=flattenMemOriginPA c d n a e.symm
  obtain ⟨o,ho,eo⟩:=memOfMapPA (findCert c) hw
  cases o with
  | none=>
    change (WSeq.nil:WSeq α)=w at eo
    have hnil:a∈(WSeq.nil:WSeq α):=eo.symm ▸ ha
    obtain ⟨i,hi⟩:=hnil
    nomatch hi
  | some p=>
    have he:p.2=w:=eo
    exact ⟨p.1,p.2,ho,he.symm ▸ ha⟩
theorem memOfTailPA (c:Cert) {α:Type u} {s:WSeq α} {a:α} (h:a∈tailCF s) : a∈s := by
  obtain ⟨b,t,hb,ha⟩:=tailMemOriginPA c s a h
  exact (destructResultMemPA c s b t hb).2 a ha
theorem memOfDropPA (c:Cert) {α:Type u} {s:WSeq α} {a:α} {n:Nat} (h:a∈dropCF s n) : a∈s := by
  induction n with
  | zero=>exact h
  | succ n ih=>exact ih (memOfTailPA c h)
theorem getMemPA (c:Cert) {α:Type u} {s:WSeq α} {a:α} {n:Nat}
    (h:some a∈Peanlib.WSeqClean.getCF s n) : a∈s := by
  obtain ⟨o,ho,e⟩:=memOfMapPA (findCert c) h
  cases o with
  | none=>nomatch e
  | some p=>
    obtain ⟨b,t⟩:=p
    have eq:b=a:=Option.some.inj e
    exact memOfDropPA c (eq ▸ (destructResultMemPA c _ b t ho).1)
theorem destructSomeOfTailSomePA (c:Cert) {α:Type u} {s:WSeq α} {a:α×WSeq α} (h:some a∈destructCF (tailCF s)) :
    ∃ a',some a'∈destructCF s := by
  have ha: a.1∈tailCF s:=(destructResultMemPA c _ a.1 a.2 h).1
  obtain ⟨b,t,hb,_⟩:=tailMemOriginPA c s a.1 ha
  exact ⟨(b,t),hb⟩
theorem headSomeOfTailSomePA (c:Cert) {α:Type u} {s:WSeq α} {a:α}
    (h:some a∈headCF (tailCF s)) : ∃ a',some a'∈headCF s := by
  obtain ⟨o,ho,e⟩:=memOfMapPA (findCert c) h
  cases o with
  | none=>nomatch e
  | some p=>
    obtain ⟨p',hp⟩:=destructSomeOfTailSomePA c ho
    exact ⟨p'.1,memMapPA (findCert c) (fun o=>Option.map Prod.fst o) hp⟩
theorem headSomeOfGetSomePA (c:Cert) {α:Type u} {s:WSeq α} {a:α} {n:Nat}
    (h:some a∈Peanlib.WSeqClean.getCF s n) : ∃ a',some a'∈headCF s := by
  induction n generalizing a with
  | zero=>exact ⟨a,h⟩
  | succ n ih=>
    obtain ⟨b,hb⟩:=headSomeOfTailSomePA c h
    exact ih hb
end Peanlib.WSeqMembership

universe u
open Stream' Stream'.WSeq Peanlib.WSeqClean Peanlib.WSeqHeadFinite Peanlib.WSeqFlattenTerm Peanlib.WSeqMembership

namespace Peanlib.ScopeListSum
theorem scopeExact_wseq_mem_d62de94dbaa9fc27 : ∀ {α:Type u} {s:WSeq α} {a:α},a∈tailCF s→a∈s := by
  intro α s a h
  exact memOfTailPA Replay.exportedNegative h

theorem scopeExact_wseq_mem_c2a4647e517471b6 : ∀ {α:Type u} {s:WSeq α} {a:α} {n:Nat},a∈dropCF s n→a∈s := by
  intro α s a n h
  exact memOfDropPA Replay.exportedNegative h

theorem scopeExact_wseq_mem_c9cd6b7be0534b09 : ∀ {α:Type u} {s:WSeq α} {a:α} {n:Nat},some a∈Peanlib.WSeqClean.getCF s n→a∈s := by
  intro α s a n h
  exact Peanlib.WSeqMembership.getMemPA Replay.exportedNegative h

theorem scopeExact_wseq_mem_e3637fe2d1dd454f : ∀ {α:Type u} {s:WSeq α} {a:α×WSeq α},some a∈destructCF (tailCF s)→∃ a',some a'∈destructCF s := by
  intro α s a h
  exact destructSomeOfTailSomePA Replay.exportedNegative h

theorem scopeExact_wseq_mem_2af4474207a4d215 : ∀ {α:Type u} {s:WSeq α} {a:α},some a∈headCF (tailCF s)→∃ a',some a'∈headCF s := by
  intro α s a h
  exact headSomeOfTailSomePA Replay.exportedNegative h

theorem scopeExact_wseq_mem_0199d7ac91ebca0f : ∀ {α:Type u} {s:WSeq α} {a:α} {n:Nat},some a∈Peanlib.WSeqClean.getCF s n→∃ a',some a'∈headCF s := by
  intro α s a n h
  exact headSomeOfGetSomePA Replay.exportedNegative h

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_wseq_mem_d62de94dbaa9fc27
#print axioms Peanlib.ScopeListSum.scopeExact_wseq_mem_c2a4647e517471b6
#print axioms Peanlib.ScopeListSum.scopeExact_wseq_mem_c9cd6b7be0534b09
#print axioms Peanlib.ScopeListSum.scopeExact_wseq_mem_e3637fe2d1dd454f
#print axioms Peanlib.ScopeListSum.scopeExact_wseq_mem_2af4474207a4d215
#print axioms Peanlib.ScopeListSum.scopeExact_wseq_mem_0199d7ac91ebca0f

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Stream'.WSeq.mem_of_mem_tail
  let proof := `Peanlib.ScopeListSum.scopeExact_wseq_mem_d62de94dbaa9fc27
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
#print axioms Peanlib.ScopeListSum.scopeExact_wseq_mem_d62de94dbaa9fc27

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Stream'.WSeq.mem_of_mem_dropn
  let proof := `Peanlib.ScopeListSum.scopeExact_wseq_mem_c2a4647e517471b6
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
#print axioms Peanlib.ScopeListSum.scopeExact_wseq_mem_c2a4647e517471b6

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Stream'.WSeq.get?_mem
  let proof := `Peanlib.ScopeListSum.scopeExact_wseq_mem_c9cd6b7be0534b09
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
#print axioms Peanlib.ScopeListSum.scopeExact_wseq_mem_c9cd6b7be0534b09

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Stream'.WSeq.destruct_some_of_destruct_tail_some
  let proof := `Peanlib.ScopeListSum.scopeExact_wseq_mem_e3637fe2d1dd454f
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
#print axioms Peanlib.ScopeListSum.scopeExact_wseq_mem_e3637fe2d1dd454f

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Stream'.WSeq.head_some_of_head_tail_some
  let proof := `Peanlib.ScopeListSum.scopeExact_wseq_mem_2af4474207a4d215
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
#print axioms Peanlib.ScopeListSum.scopeExact_wseq_mem_2af4474207a4d215

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Stream'.WSeq.head_some_of_get?_some
  let proof := `Peanlib.ScopeListSum.scopeExact_wseq_mem_0199d7ac91ebca0f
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
#print axioms Peanlib.ScopeListSum.scopeExact_wseq_mem_0199d7ac91ebca0f
