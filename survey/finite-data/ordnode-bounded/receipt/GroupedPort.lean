import Lean.Util.CollectAxioms
import Mathlib.Data.Ordmap.Invariants
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bits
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

namespace Peanlib.Compare
set_option genInjectivity false

def delta (x y : Nat) : Nat := x - y + (y - x)
def below (a b : Nat) : Prop := ∃ k : Nat, a + k = b
def gap (a b z : Nat) : Prop := (a + z = b  →  False)  →  b + z = a

theorem leIff (x y : Nat) : below x y ↔ x ≤ y :=
  ⟨fun ⟨_, e⟩ => Nat.le.intro e, Nat.le.dest⟩

theorem ltIff (x y : Nat) : below x.succ y ↔ x < y :=
  leIff _ _

theorem dvdIff (x y : Nat) : (∃ z : Nat, x * z = y) ↔ x ∣ y :=
  ⟨fun ⟨z,e⟩ => ⟨z,e.symm⟩, fun ⟨z,e⟩ => ⟨z,e.symm⟩⟩

theorem biIff {P Q R S : Prop} (h : P ↔ R) (k : Q ↔ S) :
    ((P  →  Q) ∧ (Q  →  P)) ↔ (R ↔ S) :=
  ⟨fun f => ⟨(imp_congr h k).mp f.1, (imp_congr k h).mp f.2⟩,
   fun f => ⟨(imp_congr h k).mpr f.mp, (imp_congr k h).mpr f.mpr⟩⟩

theorem orIff (em : ∀ P : Prop, P ∨ ¬P) {P Q R S : Prop} (h : P ↔ R) (k : Q ↔ S) :
    ((P  →  False)  →  Q) ↔ (R ∨ S) :=
  ⟨fun f => (em P).elim (fun p => .inl (h.mp p)) (fun n => .inr (k.mp (f n))),
   fun f n => f.elim (fun r => False.elim (n (h.mpr r))) k.mpr⟩

-- Prove these calculations from the recursion equations to avoid
-- importing extensionality through simplification lemmas.
theorem subZero {x y : Nat} (h : x ≤ y) : x - y = 0 := by
  induction x generalizing y with
  | zero => exact Nat.zero_sub _
  | succ x ih =>
    cases y with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ y => exact (Nat.succ_sub_succ x y).trans (ih (Nat.le_of_succ_le_succ h))

theorem undo (x z : Nat) : x + z - x = z := by
  induction x with
  | zero => exact Nat.zero_add z
  | succ x ih =>
    exact (congrArg (fun a => a - x.succ) (Nat.succ_add x z)).trans
      ((Nat.succ_sub_succ (x + z) x).trans ih)

theorem readSub {x y z : Nat} (h : x + z = y) : z = y - x :=
  (undo x z).symm.trans (congrArg (fun a => a - x) h)

theorem addSub {x y : Nat} (h : x ≤ y) : x + (y - x) = y :=
  let ⟨_,h⟩ := Nat.le.dest h
  (congrArg (fun a => x + a) (readSub h)).symm.trans h

theorem subIff (x y z : Nat) :
    ((below y x  →  y + z = x) ∧ (below x y  →  z = 0)) ↔ z = x - y := by
  constructor
  · intro h
    exact (Nat.le_total y x).elim
      (fun g => readSub (h.1 (Nat.le.dest g)))
      (fun g => (h.2 (Nat.le.dest g)).trans (subZero g).symm)
  · intro h
    subst z
    exact ⟨fun g => addSub ((leIff _ _).mp g), fun g => subZero ((leIff _ _).mp g)⟩

theorem distIff (x y z : Nat) : gap x y z ↔ z = delta x y := by
  constructor
  · intro h
    by_cases f : x + z = y
    · have e := subZero (Nat.le.intro f)
      exact (readSub f).trans ((Nat.zero_add _).symm.trans
        (congrArg (fun a => a + (y - x)) e.symm))
    · have g := h f
      exact (readSub g).trans (congrArg (fun a => (x - y) + a) (subZero (Nat.le.intro g)).symm)
  · intro h
    subst z
    intro f
    cases Nat.le_total x y with
    | inl le =>
      have e : delta x y = y - x :=
        (congrArg (fun a => a + (y - x)) (subZero le)).trans (Nat.zero_add _)
      exact False.elim (f ((congrArg (fun a => x + a) e).trans (addSub le)))
    | inr le =>
      have e : delta x y = x - y := congrArg (fun a => (x - y) + a) (subZero le)
      exact (congrArg (fun a => y + a) e).trans (addSub le)

theorem minRight {x y : Nat} (g : y ≤ x) : min x y = y := by
  by_cases h : x ≤ y
  · exact (Nat.min_eq_left h).trans (Nat.le_antisymm h g)
  · exact if_neg h

theorem maxLeft {x y : Nat} (g : y ≤ x) : max x y = x := by
  by_cases h : x ≤ y
  · exact (Nat.max_eq_right h).trans (Nat.le_antisymm g h)
  · exact if_neg h

theorem minIff (x y z : Nat) :
    ((below x y  →  z = x) ∧ (below y x  →  z = y)) ↔ z = min x y := by
  constructor
  · intro h
    exact (Nat.le_total x y).elim
      (fun g => (h.1 (Nat.le.dest g)).trans (Nat.min_eq_left g).symm)
      (fun g => (h.2 (Nat.le.dest g)).trans (minRight g).symm)
  · intro h
    exact ⟨fun g => h.trans (Nat.min_eq_left ((leIff _ _).mp g)),
           fun g => h.trans (minRight ((leIff _ _).mp g))⟩

theorem maxIff (x y z : Nat) :
    ((below x y  →  z = y) ∧ (below y x  →  z = x)) ↔ z = max x y := by
  constructor
  · intro h
    exact (Nat.le_total x y).elim
      (fun g => (h.1 (Nat.le.dest g)).trans (Nat.max_eq_right g).symm)
      (fun g => (h.2 (Nat.le.dest g)).trans (maxLeft g).symm)
  · intro h
    exact ⟨fun g => h.trans (Nat.max_eq_right ((leIff _ _).mp g)),
           fun g => h.trans (maxLeft ((leIff _ _).mp g))⟩

-- These statements use the unconditional negative export. Recover only
-- the specific decidable facts needed for this arithmetic fragment.
def nle (x y : Nat) : Prop := (∀ k : Nat, x + k = y  →  False)  →  False

theorem nleIff (x y : Nat) : nle x y ↔ x ≤ y :=
  ⟨fun h => Decidable.byContradiction (fun bad => h (fun _ e => bad (Nat.le.intro e))),
   fun h bad => let ⟨k,e⟩ := Nat.le.dest h; bad k e⟩

theorem nltIff (x y : Nat) : nle x.succ y ↔ x < y := nleIff _ _

theorem nside (x y a b c d : Nat) :
    (((nle x y  →  a = b)  →  (nle y x  →  c = d)  →  False)  →  False) ↔
      ((below x y  →  a = b) ∧ (below y x  →  c = d)) := by
  have xy := (nleIff x y).trans (leIff x y).symm
  have yx := (nleIff y x).trans (leIff y x).symm
  exact ⟨fun k => ⟨fun h => Decidable.byContradiction (fun f => k (fun p _ => f (p (xy.mpr h)))),
                    fun h => Decidable.byContradiction (fun f => k (fun _ q => f (q (yx.mpr h))))⟩,
         fun k f => f (fun h => k.1 (xy.mp h)) (fun h => k.2 (yx.mp h))⟩

theorem nsubIff (x y z : Nat) :
    (((nle y x  →  y + z = x)  →  (nle x y  →  z = 0)  →  False)  →  False) ↔ z = x - y :=
  (nside _ _ _ _ _ _).trans (subIff x y z)

theorem nminIff (x y z : Nat) :
    (((nle x y  →  z = x)  →  (nle y x  →  z = y)  →  False)  →  False) ↔ z = min x y :=
  (nside _ _ _ _ _ _).trans (minIff x y z)

theorem nmaxIff (x y z : Nat) :
    (((nle x y  →  z = y)  →  (nle y x  →  z = x)  →  False)  →  False) ↔ z = max x y :=
  (nside _ _ _ _ _ _).trans (maxIff x y z)

-- Quotients and remainders. The fuel arguments in the two Lean
-- definitions decrease in lockstep, so we can reason about both at once.
theorem splitFuel (m : Nat) (hm : 0 < m) (fuel n : Nat) (hn : n < fuel) :
    m * Nat.div.go m hm fuel n hn + Nat.modCore.go m hm fuel n hn = n := by
  induction fuel generalizing n with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ k ih =>
    rw [Nat.div.go, Nat.modCore.go]
    by_cases h : m ≤ n
    · rw [dif_pos h, dif_pos h, Nat.mul_succ, Nat.add_comm (_ * _), Nat.add_assoc]
      exact (congrArg (fun r => m + r) (ih _ (Nat.div_rec_fuel_lemma hm h hn))).trans (addSub h)
    · rw [dif_neg h, dif_neg h]
      exact Nat.zero_add _

theorem splitCore {m : Nat} (hm : 0 < m) (n : Nat) :
    m * (n / m) + Nat.modCore n m = n := by
  change m * Nat.div n m + Nat.modCore n m = n
  unfold Nat.div Nat.modCore
  rw [dif_pos hm, dif_pos hm]
  exact splitFuel m hm _ n _

theorem remSmall {m n : Nat} (h : n < m) : Nat.modCore n m = n := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le n) h
  unfold Nat.modCore
  rw [dif_pos hm, Nat.modCore.go, dif_neg (Nat.not_le_of_lt h)]

theorem splitNat {m : Nat} (hm : 0 < m) (n : Nat) :
    m * (n / m) + n % m = n := by
  have e : n % m = Nat.modCore n m := by
    cases n with
    | zero => exact (remSmall hm).symm
    | succ n =>
      change (if m ≤ n.succ then Nat.modCore n.succ m else n.succ) = _
      by_cases h : m ≤ n.succ
      · exact if_pos h
      · exact (if_neg h).trans (remSmall (Nat.lt_of_not_ge h)).symm
  exact (congrArg (fun r => m * (n / m) + r) e).trans (splitCore hm n)

theorem byZero (n : Nat) : n / 0 = 0 := by
  change Nat.div n 0 = _
  unfold Nat.div
  exact dif_neg (Nat.not_lt_zero _)

theorem modZero (n : Nat) : n % 0 = n := by
  cases n with
  | zero => rfl
  | succ n =>
    change (if 0 ≤ n.succ then Nat.modCore n.succ 0 else n.succ) = n.succ
    unfold Nat.modCore
    rw [if_pos (Nat.zero_le _), dif_neg (Nat.not_lt_zero _)]

theorem smaller {m a b r s : Nat} (hlt : a < b) (h : r < m) :
    m * a + r < m * b + s :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left h (m * a))
    (Nat.le_trans (Nat.mul_le_mul_left m hlt) (Nat.le_add_right _ _))

theorem splitUnique {m a b r s : Nat} (hr : r < m) (hs : s < m)
    (he : m * a + r = m * b + s) : a = b ∧ r = s := by
  have eq : a = b := by
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge (Nat.le_of_eq he) (smaller h hs))
    · exact Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge (Nat.le_of_eq he.symm) (smaller h hr))
  subst b
  exact ⟨rfl,(readSub he).trans (undo _ _)⟩
-- Decide divisibility via the remainder, without an axiom-dependent
-- decision instance. The zero-divisor case is included.
theorem dvdMod (m n : Nat) : m ∣ n ↔ n % m = 0 := by
  constructor
  · rintro ⟨q,hq⟩
    cases m with
    | zero => exact (modZero n).trans (hq.trans (Nat.zero_mul q))
    | succ m =>
      have h := Nat.succ_pos m
      exact (splitUnique (Nat.mod_lt n h) h ((splitNat h n).trans hq)).2
  · intro e
    cases m with
    | zero => exact ⟨0,(modZero n).symm.trans e⟩
    | succ m =>
      exact ⟨n / m.succ,(splitNat (Nat.succ_pos m) n).symm.trans (congrArg (_ + ·) e)⟩

class Stable (P : Prop) : Prop where
  take : (¬¬P)  →  P

instance eqStable (a b : Nat) : Stable (a = b) := ⟨Decidable.byContradiction⟩
instance ltStable (a b : Nat) : Stable (a < b) := ⟨Decidable.byContradiction⟩
instance leStable (a b : Nat) : Stable (a ≤ b) := ⟨Decidable.byContradiction⟩
instance notStable (p : Prop) : Stable (¬p) := ⟨fun h p => h (fun no => no p)⟩
instance falseStable : Stable False := ⟨fun h => h id⟩
instance dvdStable (a b : Nat) : Stable (a ∣ b) :=
  ⟨fun h => (dvdMod a b).mpr (Decidable.byContradiction fun k => h (fun p => k ((dvdMod _ _).mp p)))⟩
instance impStable {P Q : Prop} [Stable Q] : Stable (P  →  Q) :=
  ⟨fun h p => Stable.take fun f => h (fun k => f (k p))⟩
instance allStable {P : Nat  →  Prop} [∀ n, Stable (P n)] : Stable (∀ n, P n) :=
  ⟨fun h n => Stable.take fun f => h (fun k => f (k n))⟩
instance andStable {P Q : Prop} [Stable P] [Stable Q] : Stable (P ∧ Q) :=
  ⟨fun h => ⟨Stable.take fun f => h fun t => f t.1, Stable.take fun f => h fun t => f t.2⟩⟩
instance iffStable {P Q : Prop} [Stable P] [Stable Q] : Stable (P ↔ Q) :=
  ⟨fun h => ⟨fun p => Stable.take fun f => h fun t => f (t.mp p),
              fun q => Stable.take fun f => h fun t => f (t.mpr q)⟩⟩

theorem nDvdIff (a b : Nat) :
    ((∀ k : Nat, a * k = b  →  False)  →  False) ↔ a ∣ b :=
  ⟨fun k => Stable.take (fun f => k fun t h => f ⟨t,h.symm⟩),
   fun ⟨t,h⟩ k => k t h.symm⟩

theorem nAndIff {P Q R S : Prop} [Stable R] [Stable S] (a : P ↔ R) (b : Q ↔ S) :
    ((P  →  Q  →  False)  →  False) ↔ R ∧ S :=
  ⟨fun h => ⟨Stable.take fun k => h fun p _ => k (a.mp p),
             Stable.take fun k => h fun _ q => k (b.mp q)⟩,
   fun h k => k (a.mpr h.1) (b.mpr h.2)⟩

theorem nBiIff {P Q R S : Prop} [Stable R] [Stable S] (a : P ↔ R) (b : Q ↔ S) :
    (((P  →  Q)  →  (Q  →  P)  →  False)  →  False) ↔ (R ↔ S) :=
  (nAndIff (imp_congr a b) (imp_congr b a)).trans
    ⟨fun ⟨r,s⟩ => ⟨r,s⟩,fun h => ⟨h.mp,h.mpr⟩⟩

class Splits (P : Prop) : Prop where
  split : P ∨ ¬P

instance splitEq (a b : Nat) : Splits (a = b) := ⟨Decidable.em _⟩
instance splitLt (a b : Nat) : Splits (a < b) := ⟨Decidable.em _⟩
instance splitLe (a b : Nat) : Splits (a ≤ b) := ⟨Decidable.em _⟩
instance splitDvd (a b : Nat) : Splits (a ∣ b) :=
  ⟨(Decidable.em (b % a = 0)).elim
    (fun e => Or.inl ((dvdMod a b).mpr e))
    (fun e => Or.inr (fun h => e ((dvdMod a b).mp h)))⟩
instance orStable {P Q : Prop} [Splits P] [Stable Q] : Stable (P ∨ Q) :=
  ⟨fun h => Splits.split.elim Or.inl
    (fun f => Or.inr (Stable.take fun k => h (fun x => x.elim f k)))⟩

theorem nOrIff {P Q R S : Prop} [Splits R] (a : P ↔ R) (b : Q ↔ S) :
    ((P  →  False)  →  Q) ↔ (R ∨ S) :=
  ⟨fun h => Splits.split.elim Or.inl (fun e => Or.inr (b.mp (h fun p => e (a.mp p)))),
   fun h f => h.elim (fun r => False.elim (f (a.mpr r))) b.mpr⟩

theorem shifted {m : Nat} (h : 0 < m) (n u : Nat) :
    m * (u + n / m) + n % m = n + m * u :=
  (congrArg (· + n % m) (Nat.mul_add m u (n / m))).trans
    ((Nat.add_assoc _ _ _).trans ((congrArg (m*u + ·) (splitNat h n)).trans (Nat.add_comm _ _)))

theorem readBalanced {m a b u v : Nat} (h : a + m * u = b + m * v) :
    a % m = b % m := by
  cases m with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_mul] at h
    exact (modZero a).trans (h.trans (modZero b).symm)
  | succ m =>
    have p := Nat.succ_pos m
    exact (splitUnique (Nat.mod_lt a p) (Nat.mod_lt b p)
      ((shifted p a u).trans (h.trans (shifted p b v).symm))).2

theorem writeBalanced {m a b : Nat} (h : a % m = b % m) :
    a + m * (b / m) = b + m * (a / m) := by
  cases m with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_mul]
    exact (modZero a).symm.trans (h.trans (modZero b))
  | succ m =>
    have p := Nat.succ_pos m
    rw [← shifted p a, ← shifted p b, Nat.add_comm (b / m.succ), h]

abbrev sameMod (m a b : Nat) := a % m = b % m

theorem nModEqIff (m a b : Nat) :
    ((∀ u : Nat, ((∀ v : Nat, a + m * u = b + m * v  →  False)  →  False)  →  False)  →  False)
       ↔ a % m = b % m :=
  ⟨fun h => Decidable.byContradiction (fun bad => h fun _ k => k fun _ e => bad (readBalanced e)),
   fun e bad => bad (b / m) (fun k => k (a / m) (writeBalanced e))⟩

def nRem (a m r : Nat) : Prop :=
  ((m = 0  →  r = a)  → 
    (nle 1 m  →  ((nle r.succ m  →  ((∀ q : Nat, m * q + r = a  →  False)  →  False)  →  False)  →  False))  → 
    False)  →  False

theorem nmodIff (a m r : Nat) : nRem a m r ↔ r = a % m := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro bad
    apply h
    intro hz hp
    cases m with
    | zero => exact bad ((hz rfl).trans (modZero a).symm)
    | succ m =>
      have p := Nat.succ_pos m
      apply hp ((nltIff _ _).mpr p)
      intro hr ex
      apply ex
      intro q e
      exact bad (splitUnique ((nltIff _ _).mp hr) (Nat.mod_lt a p) (e.trans (splitNat p a).symm)).2
  · intro h
    subst r
    intro k
    apply k
    · intro e; subst m; exact modZero a
    · intro hm deny
      have p := (nltIff 0 m).mp hm
      exact deny ((nltIff _ _).mpr (Nat.mod_lt a p)) (fun no => no (a / m) (splitNat p a))

def nQuot (a m q : Nat) : Prop :=
  ((m = 0  →  q = 0)  → 
    (nle 1 m  →  ((∀ r : Nat, ((nle r.succ m  →  m * q + r = a  →  False)  →  False)  →  False)  →  False))  → 
    False)  →  False

theorem ndivIff (a m q : Nat) : nQuot a m q ↔ q = a / m := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro bad
    apply h
    intro hz hp
    cases m with
    | zero => exact bad ((hz rfl).trans (byZero a).symm)
    | succ m =>
      have p := Nat.succ_pos m
      apply hp ((nltIff _ _).mpr p)
      intro r hr
      apply hr
      intro lt e
      exact bad (splitUnique ((nltIff _ _).mp lt) (Nat.mod_lt a p) (e.trans (splitNat p a).symm)).1
  · intro h
    subst q
    intro k
    apply k
    · intro e; subst m; exact byZero a
    · intro hm deny
      have p := (nltIff 0 m).mp hm
      exact deny (a % m) (fun no => no ((nltIff _ _).mpr (Nat.mod_lt a p)) (splitNat p a))

theorem mulAssoc (a b c : Nat) : a * b * c = a * (b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ b, Nat.mul_add, ih]

end Peanlib.Compare

namespace Peanlib.ScopeListSum
open Peanlib.Compare
theorem digitDecrease {b n : Nat} (hb : 2 ≤ b) (hn : 0<n) : n/b<n := by
  apply Nat.lt_of_not_ge
  intro h
  have bp : 0<b := Nat.lt_of_lt_of_le (by decide : 0<2) hb
  have split := splitNat bp n
  have qle : n+n ≤ n/b+n/b := Nat.add_le_add h h
  have dle : n/b+n/b ≤ b*(n/b) := by
    have a := Nat.mul_le_mul_right (n/b) hb
    rw [show 2*(n/b)=(n/b)+(n/b) from (Nat.succ_mul 1 _).trans (congrArg (fun x=>x+n/b) (Nat.one_mul _))] at a
    exact a
  have rle : b*(n/b) ≤ n := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq split)
  have bad := Nat.le_trans (Nat.le_trans qle dle) rle
  exact Nat.not_lt_of_ge bad ((Nat.add_zero n) ▸ Nat.add_lt_add_left hn n)
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

abbrev NatPS := PSigma (fun _ : Nat => Nat)

def bitPairMeasure (p : NatPS) : Nat := PSigma.casesOn p (fun n _=>n)

def cleanBitwiseStep (f : Bool → Bool → Bool) (p : NatPS)
    (rec : (q : NatPS)  →  InvImage (fun x y : Nat=>x<y) bitPairMeasure q p  →  Nat) : Nat :=
  PSigma.casesOn (motive := fun p : NatPS => ((q : NatPS)  →  InvImage (fun x y : Nat=>x<y) bitPairMeasure q p  →  Nat) → Nat) p
    (fun n m r =>
      if h : n=0 then
        if _h' : f false true=true then m else 0
      else if _h' : m=0 then
        if _h'' : f true false=true then n else 0
      else
        let n' := n/2
        let m' := m/2
        let b1 := n%2=1
        let b2 := m%2=1
        let val := r ⟨n',m'⟩ (digitDecrease (Nat.le_refl 2) (Nat.pos_of_ne_zero h))
        if _h'' : f (decide b1) (decide b2)=true then val+val+1 else val+val) rec

def cleanNatBitwise (f : Bool → Bool → Bool) (n m : Nat) : Nat :=
  WellFounded.Nat.fix bitPairMeasure (cleanBitwiseStep f) ⟨n,m⟩

def cleanLand (n m : Nat) : Nat := cleanNatBitwise and n m

end Peanlib.ScopeListSum


namespace Peanlib.OrdnodeBounded
open Ordnode
universe u v

def cleanNotBit2 {α:Type u} (o:Option α):Prop := Peanlib.ScopeListSum.cleanLand 1 (Nat.shiftRight 2 o.ctorIdx)≠1

def optSomeSparseCF {α:Type u} {motive:Option α → Sort v} (o:Option α) (someF:(a:α) → motive (some a)) (noneF:cleanNotBit2 o → motive o) : motive o :=
  Option.rec (motive:=fun q=>(cleanNotBit2 q → motive q) → motive q) (fun e=>e (by change Peanlib.ScopeListSum.cleanLand 1 2≠1;decide)) (fun a _=>someF a) o noneF

def boundedStepCF {α:Type u} [Preorder α] (t:Ordnode α)
    (rec:Ordnode.below (motive:=fun _ : Ordnode α=>Option α → Option α → Prop) t) (lo hi:Option α) : Prop :=
  Ordnode.casesOn (motive:=fun t=>Ordnode.below (motive:=fun _ : Ordnode α=>Option α → Option α → Prop) t → Prop) t
    (optSomeSparseCF (motive:=fun _=>Ordnode.below (motive:=fun _ : Ordnode α=>Option α → Option α → Prop) Ordnode.nil → Prop) lo
      (fun a=>optSomeSparseCF (motive:=fun _=>Ordnode.below (motive:=fun _ : Ordnode α=>Option α → Option α → Prop) Ordnode.nil → Prop) hi (fun b _=>a<b) (fun _ _=>True)) (fun _ _=>True))
    (fun _ _ x _ r=>r.1.1 lo (some x) ∧ r.2.1 (some x) hi) rec

def boundedCF {α:Type u} [Preorder α] (t:Ordnode α) (lo hi:Option α) : Prop :=
  Ordnode.brecOn (motive:=fun _ : Ordnode α=>Option α → Option α → Prop) t boundedStepCF lo hi

def boundPairCF {α:Type u} [Preorder α] (lo hi:Option α) : Prop :=
  optSomeSparseCF (motive:=fun _=>Prop) lo (fun a=>optSomeSparseCF (motive:=fun _=>Prop) hi (fun b=>a<b) (fun _=>True)) (fun _=>True)

def chainBoundsCF {α:Type u} [Preorder α] (lo:Option α) : List α → Option α → Prop
  | [], hi=>boundPairCF lo hi
  | a::l,hi=>boundPairCF lo (some a) ∧ chainBoundsCF (some a) l hi
end Peanlib.OrdnodeBounded

namespace Peanlib.OrdnodeBounded
open Ordnode Peanlib.OrdnodeTraverse Peanlib.ScopeListSum
universe u

theorem chainSplitCF {α:Type u} [Preorder α] (lo:Option α) (l:List α) (x:α) (r:List α) (hi:Option α) :
    chainBoundsCF lo (l++x::r) hi ↔ chainBoundsCF lo l (some x) ∧ chainBoundsCF (some x) r hi := by
  induction l generalizing lo with
  | nil=>exact Iff.rfl
  | cons a l ih=>
    change (boundPairCF lo (some a) ∧ chainBoundsCF (some a) (l++x::r) hi) ↔
      (boundPairCF lo (some a) ∧ chainBoundsCF (some a) l (some x)) ∧ chainBoundsCF (some x) r hi
    exact ⟨fun h=>⟨⟨h.1,((ih _).mp h.2).1⟩,((ih _).mp h.2).2⟩,fun h=>⟨h.1.1,(ih _).mpr ⟨h.1.2,h.2⟩⟩⟩

theorem boundedListPA (c:Cert) {α:Type u} [Preorder α] (t:Ordnode α) (lo hi:Option α) :
    boundedCF t lo hi↔chainBoundsCF lo t.toList hi := by
  induction t generalizing lo hi with
  | nil=>cases lo <;> cases hi <;> exact Iff.rfl
  | node s l x r ihl ihr=>
    rw [toListNodePA c]
    change (boundedCF l lo (some x) ∧ boundedCF r (some x) hi) ↔ chainBoundsCF lo (l.toList++x::r.toList) hi
    exact ⟨fun h=>(chainSplitCF lo l.toList x r.toList hi).mpr ⟨(ihl lo (some x)).mp h.1,(ihr (some x) hi).mp h.2⟩,
      fun h=>let p:=(chainSplitCF lo l.toList x r.toList hi).mp h;⟨(ihl lo (some x)).mpr p.1,(ihr (some x) hi).mpr p.2⟩⟩

theorem chainWeakLeftCF {α:Type u} [Preorder α] (l:List α) (lo hi:Option α) (h:chainBoundsCF lo l hi) : chainBoundsCF none l hi := by
  cases l with
  | nil=>exact ⟨⟩
  | cons a l=>exact ⟨⟨⟩,h.2⟩

theorem chainWeakRightCF {α:Type u} [Preorder α] (l:List α) (lo hi:Option α) (h:chainBoundsCF lo l hi) : chainBoundsCF lo l none := by
  induction l generalizing lo with
  | nil=>cases lo <;> exact ⟨⟩
  | cons a l ih=>exact ⟨h.1,ih (some a) h.2⟩

theorem chainMonoLeftCF {α:Type u} [Preorder α] (l:List α) (hi:Option α) {x y:α} (e:x≤y) (h:chainBoundsCF (some y) l hi) : chainBoundsCF (some x) l hi := by
  cases l with
  | nil=>cases hi with | none=>exact ⟨⟩ | some z=>exact lt_of_le_of_lt e h
  | cons a l=>exact ⟨lt_of_le_of_lt e h.1,h.2⟩

theorem chainMonoRightCF {α:Type u} [Preorder α] (l:List α) (lo:Option α) {x y:α} (e:x≤y) (h:chainBoundsCF lo l (some x)) : chainBoundsCF lo l (some y) := by
  induction l generalizing lo with
  | nil=>cases lo with | none=>exact ⟨⟩ | some z=>exact lt_of_lt_of_le h e
  | cons a l ih=>exact ⟨h.1,ih (some a) h.2⟩

theorem chainEndpointsCF {α:Type u} [Preorder α] (l:List α) (x y:α) (h:chainBoundsCF (some x) l (some y)) : x<y := by
  induction l generalizing x with
  | nil=>exact h
  | cons a l ih=>exact lt_trans h.1 (ih a h.2)

theorem chainToNilCF {α:Type u} [Preorder α] (l:List α) (lo hi:Option α) (h:chainBoundsCF lo l hi) : boundPairCF lo hi := by
  cases lo with
  | none=>exact ⟨⟩
  | some x=>cases hi with
    | none=>exact ⟨⟩
    | some y=>exact chainEndpointsCF l x y h

theorem chainMemLtPA (c:Cert) {α:Type u} [Preorder α] (l:List α) (lo:Option α) (x:α) (h:chainBoundsCF lo l (some x)) (a:α) (hm:a∈l) : a<x := by
  induction l generalizing lo with
  | nil=>nomatch hm
  | cons b l ih=>
    rcases (basicConsMemPA (trShift c) (trUnshift c) (trZero c) a b l).mp hm with e|hm
    · exact e.symm ▸ chainEndpointsCF l b x h.2
    · exact ih (some b) h.2 hm

theorem chainMemGtPA (c:Cert) {α:Type u} [Preorder α] (l:List α) (hi:Option α) (x:α) (h:chainBoundsCF (some x) l hi) (a:α) (hm:a∈l) : x<a := by
  induction l generalizing x with
  | nil=>nomatch hm
  | cons b l ih=>
    rcases (basicConsMemPA (trShift c) (trUnshift c) (trZero c) a b l).mp hm with e|hm
    · exact e.symm ▸ h.1
    · exact lt_trans h.1 (ih b h.2 hm)

theorem chainOfLtPA (c:Cert) {α:Type u} [Preorder α] (l:List α) (lo hi:Option α) (x:α) (h:chainBoundsCF lo l hi) (g:boundPairCF lo (some x)) (hall:∀ a,a∈l → a<x) : chainBoundsCF lo l (some x) := by
  induction l generalizing lo with
  | nil=>exact g
  | cons a l ih=>
    have mem:=basicConsMemPA (trShift c) (trUnshift c) (trZero c) a a l
    exact ⟨h.1,ih (some a) h.2 (hall a (mem.mpr (Or.inl rfl))) (fun b hb=>hall b ((basicConsMemPA (trShift c) (trUnshift c) (trZero c) b a l).mpr (Or.inr hb)))⟩

theorem chainOfGtPA (c:Cert) {α:Type u} [Preorder α] (l:List α) (lo hi:Option α) (x:α) (h:chainBoundsCF lo l hi) (g:boundPairCF (some x) hi) (hall:∀ a,a∈l → x<a) : chainBoundsCF (some x) l hi := by
  cases l with
  | nil=>exact g
  | cons a l=>exact ⟨hall a ((basicConsMemPA (trShift c) (trUnshift c) (trZero c) a a l).mpr (Or.inl rfl)),h.2⟩
end Peanlib.OrdnodeBounded

namespace Peanlib.OrdnodeBounded
open Ordnode Peanlib.OrdnodeTraverse
universe u

theorem nilPairIffCF {α:Type u} [Preorder α] (lo hi:Option α) : boundedCF (Ordnode.nil:Ordnode α) lo hi↔boundPairCF lo hi := by cases lo <;> cases hi <;> exact Iff.rfl

theorem weakLeftPA (c:Cert) {α:Type u} [Preorder α] (t:Ordnode α) (lo hi:Option α) (h:boundedCF t lo hi) : boundedCF t none hi :=
  (boundedListPA c t none hi).mpr (chainWeakLeftCF t.toList lo hi ((boundedListPA c t lo hi).mp h))
theorem weakRightPA (c:Cert) {α:Type u} [Preorder α] (t:Ordnode α) (lo hi:Option α) (h:boundedCF t lo hi) : boundedCF t lo none :=
  (boundedListPA c t lo none).mpr (chainWeakRightCF t.toList lo hi ((boundedListPA c t lo hi).mp h))
theorem weakBothPA (c:Cert) {α:Type u} [Preorder α] (t:Ordnode α) (lo hi:Option α) (h:boundedCF t lo hi) : boundedCF t none none :=
  weakRightPA c t none hi (weakLeftPA c t lo hi h)

theorem monoLeftPA (c:Cert) {α:Type u} [Preorder α] (t:Ordnode α) (hi:Option α) {x y:α} (e:x≤y) (h:boundedCF t (some y) hi) : boundedCF t (some x) hi :=
  (boundedListPA c t (some x) hi).mpr (chainMonoLeftCF t.toList hi e ((boundedListPA c t (some y) hi).mp h))
theorem monoRightPA (c:Cert) {α:Type u} [Preorder α] (t:Ordnode α) (lo:Option α) {x y:α} (e:x≤y) (h:boundedCF t lo (some x)) : boundedCF t lo (some y) :=
  (boundedListPA c t lo (some y)).mpr (chainMonoRightCF t.toList lo e ((boundedListPA c t lo (some x)).mp h))

theorem boundedLtPA (c:Cert) {α:Type u} [Preorder α] (t:Ordnode α) (x y:α) (h:boundedCF t (some x) (some y)) : x<y :=
  chainEndpointsCF t.toList x y ((boundedListPA c t (some x) (some y)).mp h)
theorem boundedNilPA (c:Cert) {α:Type u} [Preorder α] (t:Ordnode α) (lo hi:Option α) (h:boundedCF t lo hi) : boundedCF (Ordnode.nil:Ordnode α) lo hi :=
  (nilPairIffCF lo hi).mpr (chainToNilCF t.toList lo hi ((boundedListPA c t lo hi).mp h))

theorem boundedTransLeftPA (c:Cert) {α:Type u} [Preorder α] (t₁ t₂:Ordnode α) (lo hi:Option α) (x:α) (h:boundedCF t₁ lo (some x)) (g:boundedCF t₂ (some x) hi) : boundedCF t₂ lo hi := by
  cases lo with
  | none=>exact weakLeftPA c t₂ (some x) hi g
  | some a=>exact monoLeftPA c t₂ hi (le_of_lt (boundedLtPA c t₁ a x h)) g

theorem boundedTransRightPA (c:Cert) {α:Type u} [Preorder α] (t₁ t₂:Ordnode α) (lo hi:Option α) (x:α) (h:boundedCF t₁ lo (some x)) (g:boundedCF t₂ (some x) hi) : boundedCF t₁ lo hi := by
  cases hi with
  | none=>exact weakRightPA c t₁ lo (some x) h
  | some a=>exact monoRightPA c t₁ lo (le_of_lt (boundedLtPA c t₂ x a g)) h

theorem boundedMemLtPA (c:Cert) {α:Type u} [Preorder α] (t:Ordnode α) (lo:Option α) (x:α) (h:boundedCF t lo (some x)) : t.All (fun a=>a<x) :=
  (allTraversePA c (fun a=>a<x) t).mpr (fun a hm=>chainMemLtPA c t.toList lo x ((boundedListPA c t lo (some x)).mp h) a hm)
theorem boundedMemGtPA (c:Cert) {α:Type u} [Preorder α] (t:Ordnode α) (hi:Option α) (x:α) (h:boundedCF t (some x) hi) : t.All (fun a=>x<a) :=
  (allTraversePA c (fun a=>x<a) t).mpr (fun a hm=>chainMemGtPA c t.toList hi x ((boundedListPA c t (some x) hi).mp h) a hm)

theorem boundedOfLtPA (c:Cert) {α:Type u} [Preorder α] (t:Ordnode α) (lo hi:Option α) (x:α) (h:boundedCF t lo hi) (g:boundedCF (Ordnode.nil:Ordnode α) lo (some x)) (ha:t.All (fun a=>a<x)) : boundedCF t lo (some x) :=
  (boundedListPA c t lo (some x)).mpr (chainOfLtPA c t.toList lo hi x ((boundedListPA c t lo hi).mp h) ((nilPairIffCF lo (some x)).mp g) ((allTraversePA c (fun a=>a<x) t).mp ha))
theorem boundedOfGtPA (c:Cert) {α:Type u} [Preorder α] (t:Ordnode α) (lo hi:Option α) (x:α) (h:boundedCF t lo hi) (g:boundedCF (Ordnode.nil:Ordnode α) (some x) hi) (ha:t.All (fun a=>x<a)) : boundedCF t (some x) hi :=
  (boundedListPA c t (some x) hi).mpr (chainOfGtPA c t.toList lo hi x ((boundedListPA c t lo hi).mp h) ((nilPairIffCF (some x) hi).mp g) ((allTraversePA c (fun a=>x<a) t).mp ha))

theorem boundedSeparatePA (c:Cert) {α:Type u} [Preorder α] (l r:Ordnode α) (lo hi:Option α) (x:α) (h:boundedCF l lo (some x)) (g:boundedCF r (some x) hi) : l.All (fun a=>r.All (fun b=>a<b)) := by
  apply (allTraversePA c (fun a=>r.All (fun b=>a<b)) l).mpr
  intro a ha
  have ax:=chainMemLtPA c l.toList lo x ((boundedListPA c l lo (some x)).mp h) a ha
  apply (allTraversePA c (fun b=>a<b) r).mpr
  intro b hb
  exact lt_trans ax (chainMemGtPA c r.toList hi x ((boundedListPA c r (some x) hi).mp g) b hb)
end Peanlib.OrdnodeBounded

universe u
open Peanlib.OrdnodeTraverse Peanlib.OrdnodeBounded

namespace Peanlib.ScopeListSum
theorem scopeExact_ordnode_bounded_3305ef856f5b355b : ∀ {α:Type u} [Preorder α],∀ {t:Ordnode α} {lo hi:Option α},boundedCF t lo hi → boundedCF t none hi := by
  intro α inst t lo hi h
  exact weakLeftPA Replay.exportedNegative t lo hi h

theorem scopeExact_ordnode_bounded_af0bfa260bdc91c4 : ∀ {α:Type u} [Preorder α],∀ {t:Ordnode α} {lo hi:Option α},boundedCF t lo hi → boundedCF t lo none := by
  intro α inst t lo hi h
  exact weakRightPA Replay.exportedNegative t lo hi h

theorem scopeExact_ordnode_bounded_b34215c92321ba04 : ∀ {α:Type u} [Preorder α],∀ {t:Ordnode α} {lo hi:Option α},boundedCF t lo hi → boundedCF t none none := by
  intro α inst t lo hi h
  exact weakBothPA Replay.exportedNegative t lo hi h

theorem scopeExact_ordnode_bounded_6492e03221424049 : ∀ {α:Type u} [Preorder α],∀ {x y:α},x≤y → ∀ {t:Ordnode α} {hi:Option α},boundedCF t (some y) hi → boundedCF t (some x) hi := by
  intro α inst x y e t hi h
  exact monoLeftPA Replay.exportedNegative t hi e h

theorem scopeExact_ordnode_bounded_4cfb29b9e1c7b188 : ∀ {α:Type u} [Preorder α],∀ {x y:α},x≤y → ∀ {t:Ordnode α} {lo:Option α},boundedCF t lo (some x) → boundedCF t lo (some y) := by
  intro α inst x y e t lo h
  exact monoRightPA Replay.exportedNegative t lo e h

theorem scopeExact_ordnode_bounded_106c687bd8c48fbb : ∀ {α:Type u} [Preorder α],∀ {t:Ordnode α} {x y:α},boundedCF t (some x) (some y) → x<y := by
  intro α inst t x y h
  exact boundedLtPA Replay.exportedNegative t x y h

theorem scopeExact_ordnode_bounded_676d1ea9062662dd : ∀ {α:Type u} [Preorder α],∀ {t:Ordnode α} {lo hi:Option α},boundedCF t lo hi → boundedCF (Ordnode.nil:Ordnode α) lo hi := by
  intro α inst t lo hi h
  exact boundedNilPA Replay.exportedNegative t lo hi h

theorem scopeExact_ordnode_bounded_227861f80784da54 : ∀ {α:Type u} [Preorder α],∀ {t₁ t₂:Ordnode α} {x:α} {lo hi:Option α},boundedCF t₁ lo (some x) → boundedCF t₂ (some x) hi → boundedCF t₂ lo hi := by
  intro α inst t₁ t₂ x lo hi h g
  exact boundedTransLeftPA Replay.exportedNegative t₁ t₂ lo hi x h g

theorem scopeExact_ordnode_bounded_3740ca4a1f0f385a : ∀ {α:Type u} [Preorder α],∀ {t₁ t₂:Ordnode α} {x:α} {lo hi:Option α},boundedCF t₁ lo (some x) → boundedCF t₂ (some x) hi → boundedCF t₁ lo hi := by
  intro α inst t₁ t₂ x lo hi h g
  exact boundedTransRightPA Replay.exportedNegative t₁ t₂ lo hi x h g

theorem scopeExact_ordnode_bounded_d593ce1f37d04753 : ∀ {α:Type u} [Preorder α],∀ {t:Ordnode α} {lo:Option α} {x:α},boundedCF t lo (some x) → t.All (fun a=>a<x) := by
  intro α inst t lo x h
  exact boundedMemLtPA Replay.exportedNegative t lo x h

theorem scopeExact_ordnode_bounded_0b9bc22ad4a2607f : ∀ {α:Type u} [Preorder α],∀ {t:Ordnode α} {hi:Option α} {x:α},boundedCF t (some x) hi → t.All (fun a=>x<a) := by
  intro α inst t hi x h
  exact boundedMemGtPA Replay.exportedNegative t hi x h

theorem scopeExact_ordnode_bounded_729d68266b9f250a : ∀ {α:Type u} [Preorder α],∀ {t:Ordnode α} {lo hi:Option α} {x:α},boundedCF t lo hi → boundedCF (Ordnode.nil:Ordnode α) lo (some x) → t.All (fun a=>a<x) → boundedCF t lo (some x) := by
  intro α inst t lo hi x h g a
  exact boundedOfLtPA Replay.exportedNegative t lo hi x h g a

theorem scopeExact_ordnode_bounded_7bbce3e981d09873 : ∀ {α:Type u} [Preorder α],∀ {t:Ordnode α} {lo hi:Option α} {x:α},boundedCF t lo hi → boundedCF (Ordnode.nil:Ordnode α) (some x) hi → t.All (fun a=>x<a) → boundedCF t (some x) hi := by
  intro α inst t lo hi x h g a
  exact boundedOfGtPA Replay.exportedNegative t lo hi x h g a

theorem scopeExact_ordnode_bounded_6190e47a6946889e : ∀ {α:Type u} [Preorder α],∀ {t₁ t₂:Ordnode α} {lo hi:Option α} {x:α},boundedCF t₁ lo (some x) → boundedCF t₂ (some x) hi → t₁.All (fun a=>t₂.All (fun b=>a<b)) := by
  intro α inst t₁ t₂ lo hi x h g
  exact boundedSeparatePA Replay.exportedNegative t₁ t₂ lo hi x h g

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_bounded_3305ef856f5b355b
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_bounded_af0bfa260bdc91c4
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_bounded_b34215c92321ba04
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_bounded_6492e03221424049
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_bounded_4cfb29b9e1c7b188
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_bounded_106c687bd8c48fbb
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_bounded_676d1ea9062662dd
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_bounded_227861f80784da54
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_bounded_3740ca4a1f0f385a
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_bounded_d593ce1f37d04753
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_bounded_0b9bc22ad4a2607f
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_bounded_729d68266b9f250a
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_bounded_7bbce3e981d09873
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_bounded_6190e47a6946889e

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Ordnode.Bounded.weak_left
  let proof := `Peanlib.ScopeListSum.scopeExact_ordnode_bounded_3305ef856f5b355b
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
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_bounded_3305ef856f5b355b

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Ordnode.Bounded.weak_right
  let proof := `Peanlib.ScopeListSum.scopeExact_ordnode_bounded_af0bfa260bdc91c4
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
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_bounded_af0bfa260bdc91c4

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Ordnode.Bounded.weak
  let proof := `Peanlib.ScopeListSum.scopeExact_ordnode_bounded_b34215c92321ba04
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
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_bounded_b34215c92321ba04

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Ordnode.Bounded.mono_left
  let proof := `Peanlib.ScopeListSum.scopeExact_ordnode_bounded_6492e03221424049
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
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_bounded_6492e03221424049

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Ordnode.Bounded.mono_right
  let proof := `Peanlib.ScopeListSum.scopeExact_ordnode_bounded_4cfb29b9e1c7b188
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
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_bounded_4cfb29b9e1c7b188

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Ordnode.Bounded.to_lt
  let proof := `Peanlib.ScopeListSum.scopeExact_ordnode_bounded_106c687bd8c48fbb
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
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_bounded_106c687bd8c48fbb

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Ordnode.Bounded.to_nil
  let proof := `Peanlib.ScopeListSum.scopeExact_ordnode_bounded_676d1ea9062662dd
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
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_bounded_676d1ea9062662dd

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Ordnode.Bounded.trans_left
  let proof := `Peanlib.ScopeListSum.scopeExact_ordnode_bounded_227861f80784da54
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
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_bounded_227861f80784da54

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Ordnode.Bounded.trans_right
  let proof := `Peanlib.ScopeListSum.scopeExact_ordnode_bounded_3740ca4a1f0f385a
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
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_bounded_3740ca4a1f0f385a

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Ordnode.Bounded.mem_lt
  let proof := `Peanlib.ScopeListSum.scopeExact_ordnode_bounded_d593ce1f37d04753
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
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_bounded_d593ce1f37d04753

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Ordnode.Bounded.mem_gt
  let proof := `Peanlib.ScopeListSum.scopeExact_ordnode_bounded_0b9bc22ad4a2607f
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
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_bounded_0b9bc22ad4a2607f

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Ordnode.Bounded.of_lt
  let proof := `Peanlib.ScopeListSum.scopeExact_ordnode_bounded_729d68266b9f250a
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
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_bounded_729d68266b9f250a

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Ordnode.Bounded.of_gt
  let proof := `Peanlib.ScopeListSum.scopeExact_ordnode_bounded_7bbce3e981d09873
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
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_bounded_7bbce3e981d09873

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Ordnode.Bounded.to_sep
  let proof := `Peanlib.ScopeListSum.scopeExact_ordnode_bounded_6190e47a6946889e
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
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_bounded_6190e47a6946889e
