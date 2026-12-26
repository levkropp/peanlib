import Lean.Util.CollectAxioms
import Mathlib.Computability.TuringMachine.Tape
import Mathlib.Data.Stream.Init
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

namespace Peanlib.FunctionIterate
open Function
universe u v
abbrev C := (((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0))))  →  ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + (Nat.succ n1)) = (Nat.succ (n0 + n1)))))  →  ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 * (Nat.succ n1)) = ((n0 * n1) + n0))))  →  ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 * n1) = (n1 * n0))))  →  ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n1) + n2) = (n0 + (n1 + n2))))))  →  ((((∀ n0 : Nat, ((n0 + 0) = n0))  →  ((∀ n0 : Nat, ((n0 * 0) = 0))  →  False))  →  False)  →  False))  →  False)  →  False))  →  False)  →  False))  →  False)  →  False))  →  False)  →  False))  →  False)
theorem addComm (c:C) (a b:Nat) : a+b=b+a := Decidable.byContradiction (fun no=>c (fun h _=>no (h a b)))
theorem addSucc (c:C) (a b:Nat) : a+b.succ=(a+b).succ := Decidable.byContradiction (fun no=>c (fun _ r=>r (fun h _=>no (h a b))))
theorem mulSucc (c:C) (a b:Nat) : a*b.succ=a*b+a := Decidable.byContradiction (fun no=>c (fun _ r=>r (fun _ r=>r (fun h _=>no (h a b)))))
theorem mulComm (c:C) (a b:Nat) : a*b=b*a := Decidable.byContradiction (fun no=>c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun h _=>no (h a b))))))
theorem addAssoc (c:C) (a b d:Nat) : (a+b)+d=a+(b+d) := Decidable.byContradiction (fun no=>c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun h _=>no (h a b d)))))))
theorem addZero (c:C) (a:Nat) : a+0=a := Decidable.byContradiction (fun no=>c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun h _=>no (h a))))))))
theorem mulZero (c:C) (a:Nat) : a*0=0 := Decidable.byContradiction (fun no=>c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ h=>no (h a))))))))
end Peanlib.FunctionIterate

namespace Peanlib.StreamTake
open Stream' Peanlib.ScopeListSum Peanlib.SeqPrefix
universe u v
abbrev Cert := type_of% Replay.exportedNegative
theorem pc (c:Cert) : Peanlib.SeqPrefix.Cert := fun h=>c (fun a _=>a h)
theorem ac (c:Cert) : Peanlib.FunctionIterate.C := fun h=>c (fun _ b=>b h)
theorem takeReadPA (c:Cert) {α:Type u} (s:Stream' α) (n i:Nat) : (s.take n).rotGetOpt i=(if i<n then some (s.get i) else none) := by
  induction n generalizing s i with
  | zero=>change (none:Option α)=if i<0 then some (s.get i) else none;rw [if_neg (Nat.not_lt_zero i)]
  | succ n ih=>
    cases i with
    | zero=>change some (s.get 0)=if 0<n+1 then some (s.get 0) else none;rw [if_pos ((nLtIff _ _).mp (sZero (pc c) n))]
    | succ i=>
      change (s.tail.take n).rotGetOpt i=(if i+1<n+1 then some (s.get (i+1)) else none)
      rw [ih]
      change (if i<n then some (s.get (i+1)) else none)=(if i+1<n+1 then some (s.get (i+1)) else none)
      by_cases h:i<n
      · rw [if_pos h,if_pos ((nLtIff _ _).mp (sShift (pc c) n i ((nLtIff _ _).mpr h)))]
      · rw [if_neg h,if_neg (fun g=>h ((nLtIff _ _).mp (sUnshift (pc c) n i ((nLtIff _ _).mpr g))))]
theorem readSomePA (c:Cert) {α:Type u} (s:Stream' α) {n i:Nat} (h:i<n) : (s.take n).rotGetOpt i=some (s.get i) :=
  (takeReadPA c s n i).trans (if_pos h)
theorem lengthTakePA (c:Cert) {α:Type u} (s:Stream' α) (n:Nat) : (s.take n).length=n := by
  induction n generalizing s with
  | zero=>rfl
  | succ n ih=>
    change (s.tail.take n).length+1=n+1
    exact Nat.le_antisymm ((nLeIff _ _).mp (sLEShift (pc c) _ _ ((nLeIff _ _).mpr (Nat.le_of_eq (ih s.tail)))))
      ((nLeIff _ _).mp (sLEShift (pc c) _ _ ((nLeIff _ _).mpr (Nat.le_of_eq (ih s.tail).symm))))
theorem getTakePA (c:Cert) {α:Type u} (s:Stream' α) {n i:Nat} (h:i<(s.take n).length) : (s.take n).get ⟨i,h⟩=s.get i := by
  apply Option.some.inj
  exact (rotGetSome (s.take n) i h).symm.trans (readSomePA c s (lengthTakePA c s n ▸ h))
theorem appendReadLeftPA (c:Cert) {α:Type u} (l:List α) (s:Stream' α) (i:Nat) (h:i<l.length) :
    (appendStream' l s).get i=l.get ⟨i,h⟩ := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>
    cases i with
    | zero=>rfl
    | succ i=>exact ih i ((nLtIff _ _).mp (sUnshift (pc c) l.length i ((nLtIff _ _).mpr h)))
theorem succAddPA (c:Cert) (m n:Nat) : (m+1)+n=(m+n)+1 :=
  (Peanlib.FunctionIterate.addComm (ac c) (m+1) n).trans ((Peanlib.FunctionIterate.addSucc (ac c) n m).trans (congrArg (fun k=>k+1) (Peanlib.FunctionIterate.addComm (ac c) n m)))
theorem appendReadRightPA (c:Cert) {α:Type u} (l:List α) (s:Stream' α) (i:Nat) :
    (appendStream' l s).get (l.length+i)=s.get i := by
  induction l with
  | nil=>change s.get (0+i)=s.get i;rw [show 0+i=i from (Peanlib.FunctionIterate.addComm (ac c) 0 i).trans (Peanlib.FunctionIterate.addZero (ac c) i)]
  | cons a l ih=>change (a::appendStream' l s).get ((l.length+1)+i)=s.get i;rw [succAddPA c];exact ih
theorem appendTakePA (c:Cert) {α:Type u} (l:List α) (s:Stream' α) (n:Nat) :
    l++s.take n=(appendStream' l s).take (l.length+n) := by
  induction l with
  | nil=>change s.take n=s.take (0+n);rw [Peanlib.FunctionIterate.addComm (ac c) 0 n,Peanlib.FunctionIterate.addZero (ac c) n]
  | cons a l ih=>
    change a::(l++s.take n)=(a::appendStream' l s).take ((l.length+1)+n)
    rw [succAddPA c]
    exact congrArg (List.cons a) ih
theorem takeAddPA (c:Cert) {α:Type u} (s:Stream' α) (m n:Nat) :
    s.take (m+n)=s.take m++(s.drop m).take n := by
  induction m generalizing s with
  | zero=>rw [Peanlib.FunctionIterate.addComm (ac c) 0 n,Peanlib.FunctionIterate.addZero (ac c) n];rfl
  | succ m ih=>
    rw [succAddPA c]
    change s.head::s.tail.take (m+n)=s.head::(s.tail.take m++(s.drop (m+1)).take n)
    exact congrArg (List.cons s.head) (ih s.tail)
theorem takeSuccPA (c:Cert) {α:Type u} (s:Stream' α) (n:Nat) : s.take (n+1)=s.take n++[s.get n] := by
  have e:=takeAddPA c s n 1
  change s.take (n+1)=s.take n++[s.get (0+n)] at e
  rw [Peanlib.FunctionIterate.addComm (ac c) 0 n,Peanlib.FunctionIterate.addZero (ac c) n] at e
  exact e
theorem dropLastConcatCF {α:Type u} (l:List α) (a:α) : (l++[a]).dropLast=l := by
  induction l with
  | nil=>rfl
  | cons b l ih=>
    cases l with
    | nil=>rfl
    | cons x l=>exact congrArg (List.cons b) ih
theorem takeDropLastPA (c:Cert) {α:Type u} (s:Stream' α) (n:Nat) : (s.take n).dropLast=s.take (n-1) := by
  cases n with
  | zero=>rfl
  | succ n=>rw [takeSuccPA c];exact dropLastConcatCF _ _
end Peanlib.StreamTake

namespace Peanlib.StreamTakeFurther
open Stream' Peanlib.ScopeListSum Peanlib.StreamTake
universe u v
theorem takeLenAppendCF {α:Type u} (l r:List α) : (l++r).take l.length=l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg (List.cons a) ih
theorem dropLenAppendCF {α:Type u} (l r:List α) : (l++r).drop l.length=r := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact ih
theorem takeAllCF {α:Type u} (l:List α) (n:Nat) (h:l.length≤n) : l.take n=l := by
  induction l generalizing n with
  | nil=>cases n <;> rfl
  | cons a l ih=>
    cases n with
    | zero=>exact False.elim (Nat.not_succ_le_zero _ h)
    | succ n=>exact congrArg (List.cons a) (ih n (Nat.le_of_succ_le_succ h))
theorem leAddWitnessCF {m n:Nat} (h:m≤n) : ∃ k,n=m+k := by
  induction h with
  | refl=>exact ⟨0,rfl⟩
  | step _ ih=>obtain ⟨k,e⟩:=ih;exact ⟨k+1,congrArg Nat.succ e⟩
theorem minRightCF {n m:Nat} (h:m≤n) : min n m=m := by
  rw [Nat.min_def]
  by_cases h':n≤m
  · rw [if_pos h'];exact Nat.le_antisymm h' h
  · rw [if_neg h']
theorem minLeftCF {n m:Nat} (h:n≤m) : min n m=n := by rw [Nat.min_def,if_pos h]
theorem takeTakePA (c:Cert) {α:Type u} (s:Stream' α) (m n:Nat) : (s.take n).take m=s.take (min n m) := by
  rcases Nat.le_total m n with h|h
  · obtain ⟨k,e⟩:=leAddWitnessCF h
    have mn:min n m=m:=minRightCF h
    rw [mn,e,takeAddPA c]
    have len:=lengthTakePA c s m
    have hr:=takeLenAppendCF (s.take m) ((s.drop m).take k)
    rw [len] at hr
    exact hr
  · rw [minLeftCF h]
    exact takeAllCF (s.take n) m ((lengthTakePA c s n).symm ▸ h)
theorem takeDropPA (c:Cert) {α:Type u} (s:Stream' α) (m n:Nat) : (s.drop m).take n=(s.take (m+n)).drop m := by
  rw [takeAddPA c]
  have len:=lengthTakePA c s m
  exact (len ▸ dropLenAppendCF (s.take m) ((s.drop m).take n)).symm
theorem takePrefixPA (c:Cert) {α:Type u} (s:Stream' α) (m n:Nat) (h:m≤n) : s.take m<+:s.take n := by
  obtain ⟨k,e⟩:=leAddWitnessCF h
  exact ⟨(s.drop m).take k, (takeAddPA c s m k).symm.trans (congrArg (fun i=>s.take i) e.symm)⟩
theorem lengthAppendPA (c:Cert) {α:Type u} (l r:List α) : (l++r).length=l.length+r.length := by
  induction l with
  | nil=>change r.length=0+r.length;rw [Peanlib.FunctionIterate.addComm (ac c) 0 r.length,Peanlib.FunctionIterate.addZero (ac c) r.length]
  | cons a l ih=>change (l++r).length+1=(l.length+1)+r.length;rw [succAddPA c,ih]
theorem takePrefixIffPA (c:Cert) {α:Type u} (s:Stream' α) (m n:Nat) : s.take m<+:s.take n↔m≤n := by
  refine ⟨?_,takePrefixPA c s m n⟩
  intro h
  obtain ⟨t,e⟩:=h
  have el:=congrArg List.length e
  rw [lengthAppendPA c,lengthTakePA c,lengthTakePA c] at el
  exact el ▸ Nat.le_add_right m t.length
theorem appendTakeBoundPA (c:Cert) {α:Type u} (l:List α) (s:Stream' α) (n:Nat) (h:n≤l.length) :
    (appendStream' l s).take n=l.take n := by
  induction l generalizing n with
  | nil=>have e:n=0:=Nat.eq_zero_of_le_zero h;subst n;rfl
  | cons a l ih=>
    cases n with
    | zero=>rfl
    | succ n=>
      exact congrArg (List.cons a) (ih n ((nLeIff _ _).mp (Peanlib.SeqPrefix.sLEUnshift (pc c) n l.length ((nLeIff _ _).mpr h))))
theorem appendLeftInjectivePA (c:Cert) {α:Type u} (l r:List α) (s t:Stream' α)
    (h:appendStream' l s=appendStream' r t) (hl:l.length=r.length) : l=r := by
  have he: (appendStream' l s).take l.length=(appendStream' r t).take l.length := congrArg (Stream'.take l.length) h
  rw [appendTakeBoundPA c l s l.length (Nat.le_refl _),appendTakeBoundPA c r t l.length (Nat.le_of_eq hl)] at he
  exact (takeAllCF l l.length (Nat.le_refl _)).symm.trans (he.trans (takeAllCF r l.length (Nat.le_of_eq hl.symm)))
theorem mapOptReadCF {α:Type u} {β:Type v} (f:α → β) (l:List α) (i:Nat) : (l.map f).rotGetOpt i=Option.map f (l.rotGetOpt i) := by
  induction l generalizing i with
  | nil=>cases i <;> rfl
  | cons a l ih=>cases i with | zero=>rfl | succ i=>exact ih i
theorem mapTakePA (c:Cert) {α:Type u} {β:Type v} (s:Stream' α) (f:α → β) (n:Nat) : (s.take n).map f=(s.map f).take n := by
  apply basicExtOptPA (Peanlib.SeqPrefix.sShift (pc c)) (Peanlib.SeqPrefix.sZero (pc c)) (Peanlib.SeqPrefix.sLEShift (pc c)) (Peanlib.SeqPrefix.sLEUnshift (pc c)) _ _
  intro i _
  rw [mapOptReadCF,Peanlib.StreamTake.takeReadPA c,Peanlib.StreamTake.takeReadPA c]
  by_cases h:i<n
  · rw [if_pos h,if_pos h];rfl
  · rw [if_neg h,if_neg h];rfl
end Peanlib.StreamTakeFurther

namespace Peanlib.TapeBlank
open Turing Peanlib.StreamTake Peanlib.StreamTakeFurther Peanlib.ScopeListSum
universe u
theorem repLenPA (c:Cert) {α:Type u} (a:α) (n:Nat) : (List.replicate n a).length=n := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change (List.replicate n a).length+1=n+1
    exact Nat.le_antisymm ((nLeIff _ _).mp (Peanlib.SeqPrefix.sLEShift (pc c) _ _ ((nLeIff _ _).mpr (Nat.le_of_eq ih))))
      ((nLeIff _ _).mp (Peanlib.SeqPrefix.sLEShift (pc c) _ _ ((nLeIff _ _).mpr (Nat.le_of_eq ih.symm))))
theorem repAddPA (c:Cert) {α:Type u} (a:α) (i j:Nat) : List.replicate (i+j) a=List.replicate i a++List.replicate j a := by
  induction i with
  | zero=>rw [Peanlib.FunctionIterate.addComm (ac c) 0 j,Peanlib.FunctionIterate.addZero (ac c) j];rfl
  | succ i ih=>rw [succAddPA c];exact congrArg (List.cons a) ih
theorem appendAssocCF {α:Type u} (x y z:List α) : (x++y)++z=x++(y++z) := by
  induction x with
  | nil=>rfl
  | cons a x ih=>exact congrArg (List.cons a) ih
theorem appendNilCF {α:Type u} (x:List α) : x++[]=x := by
  induction x with
  | nil=>rfl
  | cons a x ih=>exact congrArg (List.cons a) ih
theorem leCancelLeftCF (a i j:Nat) (h:a+i≤a+j) : i≤j := by
  induction a with
  | zero=>rw [Nat.zero_add,Nat.zero_add] at h;exact h
  | succ a ih=>rw [Nat.succ_add,Nat.succ_add] at h;exact ih (Nat.le_of_succ_le_succ h)
theorem eqCancelRightCF (a b c:Nat) (h:a+c=b+c) : a=b := by
  induction c with
  | zero=>exact h
  | succ c ih=>exact ih (Nat.succ.inj h)
theorem leAddRightCF {a b:Nat} (h:a≤b) (c:Nat) : a+c≤b+c := by
  induction c with
  | zero=>exact h
  | succ c ih=>exact Nat.succ_le_succ ih
theorem appendCancelRightPA (c:Cert) {α:Type u} (l r t:List α) (h:l++t=r++t) : l=r := by
  have len:=congrArg List.length h
  rw [lengthAppendPA c,lengthAppendPA c] at len
  have hl:l.length=r.length:=eqCancelRightCF _ _ _ len
  apply basicExtGetPA (Peanlib.SeqPrefix.sShift (pc c)) (Peanlib.SeqPrefix.sZero (pc c)) _ _ hl
  intro i hi hj
  apply Option.some.inj
  exact (rotGetSome l i hi).symm.trans ((rotGetAppendLeft l t i hi).symm.trans ((congrArg (fun a=>a.rotGetOpt i) h).trans ((rotGetAppendLeft r t i hj).trans (rotGetSome r i hj))))
theorem blankRefCF {α:Type u} [Inhabited α] (l:List α) : BlankExtends l l := ⟨0,(appendNilCF l).symm⟩
theorem blankTransPA (c:Cert) {α:Type u} [Inhabited α] {l r t:List α} (h1:BlankExtends l r) (h2:BlankExtends r t) : BlankExtends l t := by
  obtain ⟨i,ei⟩:=h1
  obtain ⟨j,ej⟩:=h2
  subst r
  subst t
  exact ⟨i+j,(appendAssocCF _ _ _).trans (congrArg (fun z=>l++z) (repAddPA c default i j).symm)⟩
theorem blankBelowPA (c:Cert) {α:Type u} [Inhabited α] {l r t:List α} (h1:BlankExtends l r) (h2:BlankExtends l t) (h:r.length≤t.length) : BlankExtends r t := by
  obtain ⟨i,ei⟩:=h1
  obtain ⟨j,ej⟩:=h2
  subst r
  subst t
  rw [lengthAppendPA c,lengthAppendPA c,repLenPA c,repLenPA c] at h
  obtain ⟨k,e⟩:=leAddWitnessCF (leCancelLeftCF _ _ _ h)
  exact ⟨k,(congrArg (fun x=>l++List.replicate x default) e).trans ((congrArg (fun x=>l++x) (repAddPA c default i k)).trans (appendAssocCF _ _ _).symm)⟩
theorem blankAbovePA (c:Cert) {α:Type u} [Inhabited α] {l r t:List α} (h1:BlankExtends r l) (h2:BlankExtends t l) (h:r.length≤t.length) : BlankExtends r t := by
  obtain ⟨i,ei⟩:=h1
  obtain ⟨j,ej⟩:=h2
  have eq:r++List.replicate i default=t++List.replicate j default:=ei.symm.trans ej
  have el:=congrArg List.length eq
  rw [lengthAppendPA c,lengthAppendPA c,repLenPA c,repLenPA c] at el
  have hj:r.length+j≤r.length+i:=el ▸ leAddRightCF h j
  obtain ⟨k,e⟩:=leAddWitnessCF (leCancelLeftCF _ _ _ hj)
  have ei':k+j=i:=(Peanlib.FunctionIterate.addComm (ac c) k j).trans e.symm
  have hEq:(r++List.replicate k default)++List.replicate j default=t++List.replicate j default:=
    (appendAssocCF _ _ _).trans ((congrArg (fun x=>r++x) (repAddPA c default k j).symm).trans ((congrArg (fun z=>r++List.replicate z default) ei').trans eq))
  exact ⟨k,(appendCancelRightPA c _ _ _ hEq).symm⟩
theorem blankRelTransPA (c:Cert) {α:Type u} [Inhabited α] {l r t:List α} (h1:BlankRel l r) (h2:BlankRel r t) : BlankRel l t := by
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2
  · exact Or.inl (blankTransPA c h1 h2)
  · rcases Nat.le_total l.length t.length with h|h
    · exact Or.inl (blankAbovePA c h1 h2 h)
    · exact Or.inr (blankAbovePA c h2 h1 h)
  · rcases Nat.le_total l.length t.length with h|h
    · exact Or.inl (blankBelowPA c h1 h2 h)
    · exact Or.inr (blankBelowPA c h2 h1 h)
  · exact Or.inr (blankTransPA c h2 h1)
theorem blankEquivPA (c:Cert) (α:Type u) [Inhabited α] : Equivalence (@BlankRel α _) :=
  ⟨fun l=>Or.inl (blankRefCF l),fun h=>h.elim Or.inr Or.inl,fun h1 h2=>blankRelTransPA c h1 h2⟩
end Peanlib.TapeBlank

universe u v
open Turing Peanlib.TapeBlank

namespace Peanlib.ScopeListSum
theorem scopeExact_tape_blank_b0ce6a2714e79e09 : type_of% @Turing.BlankExtends.trans := by
  intro α inst l r t h1 h2
  exact blankTransPA Replay.exportedNegative h1 h2

theorem scopeExact_tape_blank_84663747c88dd84d : type_of% @Turing.BlankExtends.below_of_le := by
  intro α inst l r t h1 h2 h
  exact blankBelowPA Replay.exportedNegative h1 h2 h

theorem scopeExact_tape_blank_02a1a086bd4bbe90 : type_of% @Turing.BlankExtends.above_of_le := by
  intro α inst l r t h1 h2 h
  exact blankAbovePA Replay.exportedNegative h1 h2 h

theorem scopeExact_tape_blank_b2ee262ff1af510e : type_of% @Turing.BlankRel.trans := by
  intro α inst l r t h1 h2
  exact blankRelTransPA Replay.exportedNegative h1 h2

theorem scopeExact_tape_blank_b65ca3e884ae060a : type_of% @Turing.BlankRel.equivalence := by
  intro α inst
  exact blankEquivPA Replay.exportedNegative α

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_tape_blank_b0ce6a2714e79e09
#print axioms Peanlib.ScopeListSum.scopeExact_tape_blank_84663747c88dd84d
#print axioms Peanlib.ScopeListSum.scopeExact_tape_blank_02a1a086bd4bbe90
#print axioms Peanlib.ScopeListSum.scopeExact_tape_blank_b2ee262ff1af510e
#print axioms Peanlib.ScopeListSum.scopeExact_tape_blank_b65ca3e884ae060a

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Turing.BlankExtends.trans
  let proof := `Peanlib.ScopeListSum.scopeExact_tape_blank_b0ce6a2714e79e09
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
#print axioms Peanlib.ScopeListSum.scopeExact_tape_blank_b0ce6a2714e79e09

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Turing.BlankExtends.below_of_le
  let proof := `Peanlib.ScopeListSum.scopeExact_tape_blank_84663747c88dd84d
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
#print axioms Peanlib.ScopeListSum.scopeExact_tape_blank_84663747c88dd84d

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Turing.BlankExtends.above_of_le
  let proof := `Peanlib.ScopeListSum.scopeExact_tape_blank_02a1a086bd4bbe90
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
#print axioms Peanlib.ScopeListSum.scopeExact_tape_blank_02a1a086bd4bbe90

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Turing.BlankRel.trans
  let proof := `Peanlib.ScopeListSum.scopeExact_tape_blank_b2ee262ff1af510e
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
#print axioms Peanlib.ScopeListSum.scopeExact_tape_blank_b2ee262ff1af510e

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Turing.BlankRel.equivalence
  let proof := `Peanlib.ScopeListSum.scopeExact_tape_blank_b65ca3e884ae060a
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
#print axioms Peanlib.ScopeListSum.scopeExact_tape_blank_b65ca3e884ae060a
