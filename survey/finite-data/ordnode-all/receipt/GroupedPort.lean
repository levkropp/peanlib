import Lean.Util.CollectAxioms
import Mathlib.Data.Ordmap.Invariants
import Mathlib.Data.List.Basic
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
universe u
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
namespace Peanlib.OrdnodeTraverse
open Ordnode Peanlib.ScopeListSum
universe u
abbrev Cert := type_of% Replay.exportedNegative

theorem trShift (c:Cert) : VecShift := by intro n i h bad;exact c (fun _ r=>r (fun _ r=>r (fun law _=>law n i h bad)))
theorem trUnshift (c:Cert) : VecUnshift := by intro n i h bad;exact c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun law _=>law n i h bad))))
theorem trZero (c:Cert) : VecZero := by intro n bad;exact c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun law _=>law n bad)))))
theorem trOutside (c:Cert) : BasicOutside := by intro n i h bad;exact c (fun _ r=>r (fun law _=>law n i h bad))

theorem foldrTraversePA (c:Cert) {α:Type u} (t:Ordnode α) (z:List α) : t.foldr List.cons z=t.toList++z := by
  induction t generalizing z with
  | nil=>rfl
  | node s l x r ihl ihr=>
    change l.foldr List.cons (x::r.foldr List.cons z)=l.foldr List.cons (x::r.toList)++z
    calc
      _ = l.toList++(x::r.foldr List.cons z) := ihl _
      _ = l.toList++(x::(r.toList++z)) := congrArg (fun q=>l.toList++(x::q)) (ihr z)
      _ = (l.toList++(x::r.toList))++z := (basicAppendAssocPA (trShift c) (trZero c) l.toList (x::r.toList) z).symm
      _ = _ := congrArg (fun t=>t++z) (ihl (x::r.toList)).symm

theorem toListNodePA (c:Cert) {α:Type u} (s:Nat) (l:Ordnode α) (x:α) (r:Ordnode α) : (Ordnode.node s l x r).toList=l.toList++x::r.toList :=
  foldrTraversePA c l (x::r.toList)

theorem memNodePA (c:Cert) {α:Type u} (s:Nat) (l:Ordnode α) (x:α) (r:Ordnode α) (a:α) : a∈(Ordnode.node s l x r).toList↔a∈l.toList∨a=x∨a∈r.toList := by
  rw [toListNodePA c]
  exact (basicAppendMemPA (trShift c) (trUnshift c) (trZero c) (trOutside c) l.toList (x::r.toList) a).trans
    ⟨fun h=>h.elim Or.inl (fun k=>Or.inr ((basicConsMemPA (trShift c) (trUnshift c) (trZero c) a x r.toList).mp k)),
     fun h=>h.elim Or.inl (fun k=>Or.inr ((basicConsMemPA (trShift c) (trUnshift c) (trZero c) a x r.toList).mpr k))⟩

theorem allTraversePA (c:Cert) {α:Type u} (p:α → Prop) (t:Ordnode α) : t.All p ↔ ∀ a,a∈t.toList  →  p a := by
  induction t with
  | nil=>
    constructor
    · intro _ _ h;nomatch h
    · intro _;exact ⟨⟩
  | node s l x r ihl ihr=>
    constructor
    · intro h a hm;rcases (memNodePA c s l x r a).mp hm with hL|hX|hR
      · exact ihl.mp h.1 a hL
      · exact hX.symm ▸ h.2.1
      · exact ihr.mp h.2.2 a hR
    · intro h;exact ⟨ihl.mpr (fun a hm=>h a ((memNodePA c s l x r a).mpr (Or.inl hm))),h x ((memNodePA c s l x r x).mpr (Or.inr (Or.inl rfl))),ihr.mpr (fun a hm=>h a ((memNodePA c s l x r a).mpr (Or.inr (Or.inr hm))))⟩

theorem anyTraversePA (c:Cert) {α:Type u} (p:α → Prop) (t:Ordnode α) : t.Any p ↔ ∃ a,a∈t.toList ∧ p a := by
  induction t with
  | nil=>exact ⟨fun h=>False.elim h,fun ⟨_,h,_⟩=>nomatch h⟩
  | node s l x r ihl ihr=>
    constructor
    · intro h;rcases h with hL|hX|hR
      · obtain ⟨a,hm,hp⟩:=ihl.mp hL;exact ⟨a,(memNodePA c s l x r a).mpr (Or.inl hm),hp⟩
      · exact ⟨x,(memNodePA c s l x r x).mpr (Or.inr (Or.inl rfl)),hX⟩
      · obtain ⟨a,hm,hp⟩:=ihr.mp hR;exact ⟨a,(memNodePA c s l x r a).mpr (Or.inr (Or.inr hm)),hp⟩
    · rintro ⟨a,hm,hp⟩;rcases (memNodePA c s l x r a).mp hm with hL|hX|hR
      · exact Or.inl (ihl.mpr ⟨a,hL,hp⟩)
      · exact Or.inr (Or.inl (hX ▸ hp))
      · exact Or.inr (Or.inr (ihr.mpr ⟨a,hR,hp⟩))

theorem ememTraversePA (c:Cert) {α:Type u} (a:α) (t:Ordnode α) : Ordnode.Emem a t↔a∈t.toList := by
  constructor
  · intro h;obtain ⟨b,hm,hp⟩:=(anyTraversePA c (Eq a) t).mp h;exact hp.symm ▸ hm
  · intro h;exact (anyTraversePA c (Eq a) t).mpr ⟨a,h,rfl⟩

theorem allEmemPA (c:Cert) {α:Type u} (p:α → Prop) (t:Ordnode α) : t.All p↔∀ a,Ordnode.Emem a t → p a :=
  (allTraversePA c p t).trans ⟨fun h a hm=>h a ((ememTraversePA c a t).mp hm),fun h a hm=>h a ((ememTraversePA c a t).mpr hm)⟩

theorem anyEmemPA (c:Cert) {α:Type u} (p:α → Prop) (t:Ordnode α) : t.Any p↔∃ a,Ordnode.Emem a t∧p a :=
  (anyTraversePA c p t).trans ⟨fun ⟨a,hm,hp⟩=>⟨a,(ememTraversePA c a t).mpr hm,hp⟩,fun ⟨a,hm,hp⟩=>⟨a,(ememTraversePA c a t).mp hm,hp⟩⟩

theorem ememAllPA (c:Cert) {α:Type u} (a:α) (t:Ordnode α) : Ordnode.Emem a t↔∀ p,t.All p → p a :=
  ⟨fun h p hp=>(allEmemPA c p t).mp hp a h,fun h=>h _ ((allEmemPA c (fun b=>Ordnode.Emem b t) t).mpr (fun _ hm=>hm))⟩

theorem lengthRealPA (c:Cert) {α:Type u} (t:Ordnode α) : t.toList.length=t.realSize := by
  induction t with
  | nil=>rfl
  | node s l x r ihl ihr=>rw [toListNodePA c,rotAppendLen];change l.toList.length+r.toList.length.succ=l.realSize+r.realSize+1;rw [ihl,ihr];rfl

theorem realSizeCF {α:Type u} (t:Ordnode α) (h:t.Sized) : t.realSize=t.size := by
  induction t with
  | nil=>rfl
  | node s l x r ihl ihr=>change l.realSize+r.realSize+1=s;rw [ihl h.2.1,ihr h.2.2];exact h.1.symm

theorem lengthSizedPA (c:Cert) {α:Type u} (t:Ordnode α) (h:t.Sized) : t.toList.length=t.size := (lengthRealPA c t).trans (realSizeCF t h)

theorem equivListPA (c:Cert) {α:Type u} (l r:Ordnode α) (hl:l.Sized) (hr:r.Sized) : Ordnode.Equiv l r↔l.toList=r.toList :=
  ⟨fun h=>h.2,fun h=>⟨(lengthSizedPA c l hl).symm.trans ((congrArg List.length h).trans (lengthSizedPA c r hr)),h⟩⟩
end Peanlib.OrdnodeTraverse

namespace Peanlib.OrdnodeTraverse
open Ordnode Peanlib.ScopeListSum
universe u

theorem allImpPA (c:Cert) {α:Type u} {p q:α → Prop} (H:∀ a,p a → q a) (t:Ordnode α) (h:t.All p) : t.All q :=
  (allTraversePA c q t).mpr (fun a hm=>H a ((allTraversePA c p t).mp h a hm))
theorem anyImpPA (c:Cert) {α:Type u} {p q:α → Prop} (H:∀ a,p a → q a) (t:Ordnode α) (h:t.Any p) : t.Any q := by
  obtain ⟨a,hm,hp⟩:=(anyTraversePA c p t).mp h
  exact (anyTraversePA c q t).mpr ⟨a,hm,H a hp⟩

theorem allSingletonPA (c:Cert) {α:Type u} (p:α → Prop) (x:α) : (Ordnode.singleton x).All p↔p x := by
  have e:(Ordnode.singleton x).toList=[x]:=toListNodePA c 1 Ordnode.nil x Ordnode.nil
  constructor
  · intro h;exact (allTraversePA c p _).mp h x (e.symm ▸ (basicSingletonMemPA (trShift c) (trUnshift c) (trZero c) x x).mpr rfl)
  · intro h;apply (allTraversePA c p _).mpr
    intro a hm;exact ((basicSingletonMemPA (trShift c) (trUnshift c) (trZero c) a x).mp (e ▸ hm)).symm ▸ h

theorem anySingletonPA (c:Cert) {α:Type u} (p:α → Prop) (x:α) : (Ordnode.singleton x).Any p↔p x := by
  have e:(Ordnode.singleton x).toList=[x]:=toListNodePA c 1 Ordnode.nil x Ordnode.nil
  constructor
  · intro h;obtain ⟨a,hm,hp⟩:=(anyTraversePA c p _).mp h
    exact ((basicSingletonMemPA (trShift c) (trUnshift c) (trZero c) a x).mp (e ▸ hm)) ▸ hp
  · intro h;exact (anyTraversePA c p _).mpr ⟨x,e.symm ▸ (basicSingletonMemPA (trShift c) (trUnshift c) (trZero c) x x).mpr rfl,h⟩

theorem dualMemTraversePA (c:Cert) {α:Type u} (t:Ordnode α) (a:α) : a∈(Ordnode.dual t).toList↔a∈t.toList := by
  induction t with
  | nil=>exact Iff.rfl
  | node s l x r ihl ihr=>
    change a∈(Ordnode.node s (Ordnode.dual r) x (Ordnode.dual l)).toList↔a∈(Ordnode.node s l x r).toList
    apply (memNodePA c s (Ordnode.dual r) x (Ordnode.dual l) a).trans
    apply Iff.trans _ (memNodePA c s l x r a).symm
    constructor
    · intro h;rcases h with h|h|h
      · exact Or.inr (Or.inr (ihr.mp h))
      · exact Or.inr (Or.inl h)
      · exact Or.inl (ihl.mp h)
    · intro h;rcases h with h|h|h
      · exact Or.inr (Or.inr (ihl.mpr h))
      · exact Or.inr (Or.inl h)
      · exact Or.inl (ihr.mpr h)

theorem allDualTraversePA (c:Cert) {α:Type u} (p:α → Prop) (t:Ordnode α) : (Ordnode.dual t).All p↔t.All p :=
  (allTraversePA c p (Ordnode.dual t)).trans ((show (∀ a,a∈(Ordnode.dual t).toList → p a)↔∀ a,a∈t.toList → p a from
    ⟨fun h a hm=>h a ((dualMemTraversePA c t a).mpr hm),fun h a hm=>h a ((dualMemTraversePA c t a).mp hm)⟩).trans (allTraversePA c p t).symm)

theorem allNodeTraversePA (c:Cert) {α:Type u} (p:α → Prop) (l:Ordnode α) (x:α) (r:Ordnode α) : (Ordnode.node' l x r).All p↔l.All p∧p x∧r.All p := by
  constructor
  · intro h
    have H:∀ a,a∈(Ordnode.node' l x r).toList → p a:=(allTraversePA c p _).mp h
    refine ⟨?_,?_,?_⟩
    · exact (allTraversePA c p l).mpr (fun a hm=>H a ((memNodePA c _ l x r a).mpr (Or.inl hm)))
    · exact H x ((memNodePA c _ l x r x).mpr (Or.inr (Or.inl rfl)))
    · exact (allTraversePA c p r).mpr (fun a hm=>H a ((memNodePA c _ l x r a).mpr (Or.inr (Or.inr hm))))
  · rintro ⟨hl,hx,hr⟩
    apply (allTraversePA c p _).mpr
    intro a hm
    rcases (memNodePA c _ l x r a).mp hm with hm|e|hm
    · exact (allTraversePA c p l).mp hl a hm
    · exact e.symm ▸ hx
    · exact (allTraversePA c p r).mp hr a hm

theorem allNode3LPA (c:Cert) {α:Type u} (p:α → Prop) (l:Ordnode α) (x:α) (m:Ordnode α) (y:α) (r:Ordnode α) : (Ordnode.node3L l x m y r).All p↔l.All p∧p x∧m.All p∧p y∧r.All p := by
  apply (allNodeTraversePA c p (Ordnode.node' l x m) y r).trans
  constructor
  · intro h;have g:=(allNodeTraversePA c p l x m).mp h.1
    exact ⟨g.1,g.2.1,g.2.2,h.2.1,h.2.2⟩
  · intro h;exact ⟨(allNodeTraversePA c p l x m).mpr ⟨h.1,h.2.1,h.2.2.1⟩,h.2.2.2⟩

theorem allNode3RPA (c:Cert) {α:Type u} (p:α → Prop) (l:Ordnode α) (x:α) (m:Ordnode α) (y:α) (r:Ordnode α) : (Ordnode.node3R l x m y r).All p↔l.All p∧p x∧m.All p∧p y∧r.All p := by
  apply (allNodeTraversePA c p l x (Ordnode.node' m y r)).trans
  exact ⟨fun h=>⟨h.1,h.2.1,(allNodeTraversePA c p m y r).mp h.2.2⟩,fun h=>⟨h.1,h.2.1,(allNodeTraversePA c p m y r).mpr h.2.2⟩⟩

theorem allNode4LPA (c:Cert) {α:Type u} (p:α → Prop) (l:Ordnode α) (x:α) (m:Ordnode α) (y:α) (r:Ordnode α) : (Ordnode.node4L l x m y r).All p↔l.All p∧p x∧m.All p∧p y∧r.All p := by
  cases m with
  | nil=>exact allNode3LPA c p l x Ordnode.nil y r
  | node s ml z mr=>
    change (Ordnode.node' (Ordnode.node' l x ml) z (Ordnode.node' mr y r)).All p↔l.All p∧p x∧(Ordnode.node s ml z mr).All p∧p y∧r.All p
    apply (allNodeTraversePA c p (Ordnode.node' l x ml) z (Ordnode.node' mr y r)).trans
    constructor
    · intro h
      have q:=(allNodeTraversePA c p l x ml).mp h.1
      have w:=(allNodeTraversePA c p mr y r).mp h.2.2
      exact ⟨q.1,q.2.1,⟨q.2.2,h.2.1,w.1⟩,w.2⟩
    · intro h
      exact ⟨(allNodeTraversePA c p l x ml).mpr ⟨h.1,h.2.1,h.2.2.1.1⟩,h.2.2.1.2.1,(allNodeTraversePA c p mr y r).mpr ⟨h.2.2.1.2.2,h.2.2.2⟩⟩

theorem allNode4RPA (c:Cert) {α:Type u} (p:α → Prop) (l:Ordnode α) (x:α) (m:Ordnode α) (y:α) (r:Ordnode α) : (Ordnode.node4R l x m y r).All p↔l.All p∧p x∧m.All p∧p y∧r.All p := by
  cases m with
  | nil=>exact allNode3RPA c p l x Ordnode.nil y r
  | node s ml z mr=>exact allNode4LPA c p l x (Ordnode.node s ml z mr) y r

theorem allRotateLPA (c:Cert) {α:Type u} (p:α → Prop) (l:Ordnode α) (x:α) (r:Ordnode α) : (Ordnode.rotateL l x r).All p↔l.All p∧p x∧r.All p := by
  cases r with
  | nil=>exact allNodeTraversePA c p l x Ordnode.nil
  | node s m y r=>
    change (if m.size<Ordnode.ratio*r.size then Ordnode.node3L l x m y r else Ordnode.node4L l x m y r).All p↔l.All p∧p x∧(Ordnode.node s m y r).All p
    split_ifs
    · exact allNode3LPA c p l x m y r
    · exact allNode4LPA c p l x m y r

theorem allRotateRPA (c:Cert) {α:Type u} (p:α → Prop) (l:Ordnode α) (x:α) (r:Ordnode α) : (Ordnode.rotateR l x r).All p↔l.All p∧p x∧r.All p := by
  cases l with
  | nil=>exact allNodeTraversePA c p Ordnode.nil x r
  | node s l y m=>
    change (if m.size<Ordnode.ratio*l.size then Ordnode.node3R l y m x r else Ordnode.node4R l y m x r).All p↔(Ordnode.node s l y m).All p∧p x∧r.All p
    split_ifs
    · exact (allNode3RPA c p l y m x r).trans ⟨fun h=>⟨⟨h.1,h.2.1,h.2.2.1⟩,h.2.2.2⟩,fun h=>⟨h.1.1,h.1.2.1,h.1.2.2,h.2⟩⟩
    · exact (allNode4RPA c p l y m x r).trans ⟨fun h=>⟨⟨h.1,h.2.1,h.2.2.1⟩,h.2.2.2⟩,fun h=>⟨h.1.1,h.1.2.1,h.1.2.2,h.2⟩⟩

theorem allBalanceTraversePA (c:Cert) {α:Type u} (p:α → Prop) (l:Ordnode α) (x:α) (r:Ordnode α) : (Ordnode.balance' l x r).All p↔l.All p∧p x∧r.All p := by
  unfold Ordnode.balance';split_ifs
  · exact allNodeTraversePA c p l x r
  · exact allRotateLPA c p l x r
  · exact allRotateRPA c p l x r
  · exact allNodeTraversePA c p l x r
end Peanlib.OrdnodeTraverse

universe u
open Peanlib.OrdnodeTraverse

namespace Peanlib.ScopeListSum
theorem scopeExact_ordnode_all_be05e714ed973440 : type_of% @Ordnode.All.imp := by
  intro α p q H t h
  exact allImpPA Replay.exportedNegative H t h

theorem scopeExact_ordnode_all_b49d1c873b5cd555 : type_of% @Ordnode.Any.imp := by
  intro α p q H t h
  exact anyImpPA Replay.exportedNegative H t h

theorem scopeExact_ordnode_all_713d490fad95f9ed : type_of% @Ordnode.all_singleton := by
  intro α p x
  exact allSingletonPA Replay.exportedNegative p x

theorem scopeExact_ordnode_all_ac608e36034d32e7 : type_of% @Ordnode.any_singleton := by
  intro α p x
  exact anySingletonPA Replay.exportedNegative p x

theorem scopeExact_ordnode_all_885feedc1e6468da : type_of% @Ordnode.all_dual := by
  intro α p t
  exact allDualTraversePA Replay.exportedNegative p t

theorem scopeExact_ordnode_all_5bce0aa736644399 : type_of% @Ordnode.all_node3L := by
  intro α p l x m y r
  exact allNode3LPA Replay.exportedNegative p l x m y r

theorem scopeExact_ordnode_all_0264539a2fd04c30 : type_of% @Ordnode.all_node3R := by
  intro α p l x m y r
  exact allNode3RPA Replay.exportedNegative p l x m y r

theorem scopeExact_ordnode_all_be0cd3349e132106 : type_of% @Ordnode.all_node4L := by
  intro α p l x m y r
  exact allNode4LPA Replay.exportedNegative p l x m y r

theorem scopeExact_ordnode_all_98b14343eea92154 : type_of% @Ordnode.all_node4R := by
  intro α p l x m y r
  exact allNode4RPA Replay.exportedNegative p l x m y r

theorem scopeExact_ordnode_all_754310c3882aa4d2 : type_of% @Ordnode.all_rotateL := by
  intro α p l x r
  exact allRotateLPA Replay.exportedNegative p l x r

theorem scopeExact_ordnode_all_e3554d528ee8a4e4 : type_of% @Ordnode.all_rotateR := by
  intro α p l x r
  exact allRotateRPA Replay.exportedNegative p l x r

theorem scopeExact_ordnode_all_e52eddd8795ee176 : type_of% @Ordnode.all_balance' := by
  intro α p l x r
  exact allBalanceTraversePA Replay.exportedNegative p l x r

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_all_be05e714ed973440
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_all_b49d1c873b5cd555
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_all_713d490fad95f9ed
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_all_ac608e36034d32e7
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_all_885feedc1e6468da
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_all_5bce0aa736644399
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_all_0264539a2fd04c30
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_all_be0cd3349e132106
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_all_98b14343eea92154
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_all_754310c3882aa4d2
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_all_e3554d528ee8a4e4
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_all_e52eddd8795ee176

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Ordnode.All.imp
  let proof := `Peanlib.ScopeListSum.scopeExact_ordnode_all_be05e714ed973440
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
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_all_be05e714ed973440

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Ordnode.Any.imp
  let proof := `Peanlib.ScopeListSum.scopeExact_ordnode_all_b49d1c873b5cd555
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
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_all_b49d1c873b5cd555

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Ordnode.all_singleton
  let proof := `Peanlib.ScopeListSum.scopeExact_ordnode_all_713d490fad95f9ed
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
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_all_713d490fad95f9ed

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Ordnode.any_singleton
  let proof := `Peanlib.ScopeListSum.scopeExact_ordnode_all_ac608e36034d32e7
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
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_all_ac608e36034d32e7

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Ordnode.all_dual
  let proof := `Peanlib.ScopeListSum.scopeExact_ordnode_all_885feedc1e6468da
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
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_all_885feedc1e6468da

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Ordnode.all_node3L
  let proof := `Peanlib.ScopeListSum.scopeExact_ordnode_all_5bce0aa736644399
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
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_all_5bce0aa736644399

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Ordnode.all_node3R
  let proof := `Peanlib.ScopeListSum.scopeExact_ordnode_all_0264539a2fd04c30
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
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_all_0264539a2fd04c30

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Ordnode.all_node4L
  let proof := `Peanlib.ScopeListSum.scopeExact_ordnode_all_be0cd3349e132106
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
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_all_be0cd3349e132106

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Ordnode.all_node4R
  let proof := `Peanlib.ScopeListSum.scopeExact_ordnode_all_98b14343eea92154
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
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_all_98b14343eea92154

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Ordnode.all_rotateL
  let proof := `Peanlib.ScopeListSum.scopeExact_ordnode_all_754310c3882aa4d2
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
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_all_754310c3882aa4d2

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Ordnode.all_rotateR
  let proof := `Peanlib.ScopeListSum.scopeExact_ordnode_all_e3554d528ee8a4e4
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
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_all_e3554d528ee8a4e4

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Ordnode.all_balance'
  let proof := `Peanlib.ScopeListSum.scopeExact_ordnode_all_e52eddd8795ee176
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
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_all_e52eddd8795ee176
