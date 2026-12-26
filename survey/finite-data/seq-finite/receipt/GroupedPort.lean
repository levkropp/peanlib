import Lean.Util.CollectAxioms
import Mathlib.Data.Seq.Basic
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

universe u
open Stream' Stream'.Seq Peanlib.SeqPrefix Peanlib.SeqLength Peanlib.SeqFinite

namespace Peanlib.ScopeListSum
theorem scopeExact_seq_finite_7de3a1e3515faf65 : ∀ {α:Type u} {s:Seq α} {n:Nat},(∀ h:s.Terminates,n≤seqLengthCF s h)→(s.take n).length=n := by
  intro α s n H
  exact takeLengthEqPA Replay.exportedNegative s n H

theorem scopeExact_seq_finite_597b5c95b843b1fa : ∀ {α:Type u} (s:Seq α) (h:s.Terminates), (seqToListCF s h).length=seqLengthCF s h := by
  intro α s h
  exact lengthToListPA Replay.exportedNegative s h

theorem scopeExact_seq_finite_e934474bf1cb2bb3 : ∀ {α:Type u} (s:Seq α) (h:s.Terminates) (n:Nat), (seqToListCF s h).rotGetOpt n=s.get? n := by
  intro α s h n
  exact readToListPA Replay.exportedNegative s h n

theorem scopeExact_seq_finite_8c28a4be909f84bc : ∀ {α:Type u} (l:List α),seqToListCF (seqOfListCF (prefixCert Replay.exportedNegative) l) (ofListTerminatesPA (prefixCert Replay.exportedNegative) l)=l := by
  intro α l
  exact toListOfListPA Replay.exportedNegative l

theorem scopeExact_seq_finite_74f8fac7d7236e41 : ∀ {α:Type u},seqToListCF (Stream'.Seq.nil:Seq α) (nilTermCF α)=[] := by
  intro α
  exact toListNilPA Replay.exportedNegative α

theorem scopeExact_seq_finite_f13835a889ab9dc3 : ∀ {α:Type u} (s:Seq α) (h:s.Terminates), (seqToListCF s h).getLast?=s.get? (seqLengthCF s h-1) := by
  intro α s h
  exact lastToListPA Replay.exportedNegative s h

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_seq_finite_7de3a1e3515faf65
#print axioms Peanlib.ScopeListSum.scopeExact_seq_finite_597b5c95b843b1fa
#print axioms Peanlib.ScopeListSum.scopeExact_seq_finite_e934474bf1cb2bb3
#print axioms Peanlib.ScopeListSum.scopeExact_seq_finite_8c28a4be909f84bc
#print axioms Peanlib.ScopeListSum.scopeExact_seq_finite_74f8fac7d7236e41
#print axioms Peanlib.ScopeListSum.scopeExact_seq_finite_f13835a889ab9dc3

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Stream'.Seq.length_take_of_le_length
  let proof := `Peanlib.ScopeListSum.scopeExact_seq_finite_7de3a1e3515faf65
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
#print axioms Peanlib.ScopeListSum.scopeExact_seq_finite_7de3a1e3515faf65

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Stream'.Seq.length_toList
  let proof := `Peanlib.ScopeListSum.scopeExact_seq_finite_597b5c95b843b1fa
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
#print axioms Peanlib.ScopeListSum.scopeExact_seq_finite_597b5c95b843b1fa

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Stream'.Seq.getElem?_toList
  let proof := `Peanlib.ScopeListSum.scopeExact_seq_finite_e934474bf1cb2bb3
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
#print axioms Peanlib.ScopeListSum.scopeExact_seq_finite_e934474bf1cb2bb3

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Stream'.Seq.toList_ofList
  let proof := `Peanlib.ScopeListSum.scopeExact_seq_finite_8c28a4be909f84bc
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
#print axioms Peanlib.ScopeListSum.scopeExact_seq_finite_8c28a4be909f84bc

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Stream'.Seq.toList_nil
  let proof := `Peanlib.ScopeListSum.scopeExact_seq_finite_74f8fac7d7236e41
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
#print axioms Peanlib.ScopeListSum.scopeExact_seq_finite_74f8fac7d7236e41

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Stream'.Seq.getLast?_toList
  let proof := `Peanlib.ScopeListSum.scopeExact_seq_finite_f13835a889ab9dc3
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
#print axioms Peanlib.ScopeListSum.scopeExact_seq_finite_f13835a889ab9dc3
