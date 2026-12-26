import Lean.Util.CollectAxioms
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.SplitBy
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
universe u
theorem splitLoopAccPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α → α → Bool) (l:List α) (a:α) (g:List α) (gs:List (List α)) :
    List.splitBy.loop r l a g gs=gs.reverse++List.splitBy.loop r l a g [] := by
  induction l generalizing a g gs with
  | nil=>
    change ((a::g).reverse::gs).reverse=gs.reverse++[(a::g).reverse]
    exact rotReverseCons _ _
  | cons b l ih=>
    change (match r a b with | true=>List.splitBy.loop r l b (a::g) gs | false=>List.splitBy.loop r l b [] ((a::g).reverse::gs)) =
       gs.reverse++(match r a b with | true=>List.splitBy.loop r l b (a::g) [] | false=>List.splitBy.loop r l b [] [(a::g).reverse])
    cases e:r a b
    case true=>exact ih b (a::g) gs
    case false=>
      rw [ih b [] ((a::g).reverse::gs),ih b [] [(a::g).reverse],rotReverseCons]
      exact basicAppendAssocPA shift zero gs.reverse [(a::g).reverse] _
theorem splitLoopFlattenPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α → α → Bool) (l:List α) (a:α) (g:List α) :
    (List.splitBy.loop r l a g []).flatten=g.reverse++a::l := by
  induction l generalizing a g with
  | nil=>
    change (a::g).reverse++[]=g.reverse++[a]
    rw [rotAppendNil,rotReverseCons]
  | cons b l ih=>
    change (match r a b with | true=>List.splitBy.loop r l b (a::g) [] | false=>List.splitBy.loop r l b [] [(a::g).reverse]).flatten=g.reverse++a::b::l
    cases e:r a b
    case true=>
      rw [ih b (a::g),rotReverseCons]
      exact basicAppendAssocPA shift zero g.reverse [a] (b::l)
    case false=>
      rw [splitLoopAccPA shift zero r l b [] [(a::g).reverse]]
      change (a::g).reverse++(List.splitBy.loop r l b [] []).flatten=g.reverse++a::b::l
      rw [ih b [],rotReverseCons]
      exact basicAppendAssocPA shift zero g.reverse [a] (b::l)
theorem splitFlattenPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α → α → Bool) (l:List α) :
    (l.splitBy r).flatten=l := by cases l with | nil=>rfl | cons a l=>exact splitLoopFlattenPA shift zero r l a []
theorem splitEqNilPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α → α → Bool) (l:List α) :
    l.splitBy r=[]↔l=[] := by
  constructor
  · intro h;exact (splitFlattenPA shift zero r l).symm.trans (congrArg List.flatten h)
  · intro h;subst l;rfl
theorem splitNeNilPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α → α → Bool) (l:List α) :
    l.splitBy r≠[]↔l≠[] := ⟨fun h e=>h ((splitEqNilPA shift zero r l).mpr e),fun h e=>h ((splitEqNilPA shift zero r l).mp e)⟩
theorem splitRevConsNonemptyCF {α:Type u} (a:α) (g:List α) : (a::g).reverse≠[] := by
  intro h
  have e:=(rotRevLen (a::g)).symm.trans (congrArg List.length h)
  nomatch e
theorem splitLoopNoEmptyPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:α → α → Bool) (l:List α) (a:α) (g:List α) :
    []∉List.splitBy.loop r l a g [] := by
  induction l generalizing a g with
  | nil=>
    change []∉[(a::g).reverse]
    intro h
    exact splitRevConsNonemptyCF a g ((basicSingletonMemPA shift unshift zero [] _).mp h).symm
  | cons b l ih=>
    change []∉(match r a b with | true=>List.splitBy.loop r l b (a::g) [] | false=>List.splitBy.loop r l b [] [(a::g).reverse])
    cases e:r a b
    case true=>exact ih b (a::g)
    case false=>
      rw [splitLoopAccPA shift zero r l b [] [(a::g).reverse]]
      intro h
      cases (basicConsMemPA shift unshift zero [] _ _).mp h with
      | inl eq=>exact splitRevConsNonemptyCF a g eq.symm
      | inr hm=>exact ih b [] hm
theorem splitNoEmptyPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:α → α → Bool) (l:List α) :
    []∉l.splitBy r := by cases l with | nil=>intro h;nomatch h | cons a l=>exact splitLoopNoEmptyPA shift unshift zero r l a []
theorem splitChunkNonemptyPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:α → α → Bool) (l m:List α) (h:m∈l.splitBy r) : m≠[] :=
  fun e=>splitNoEmptyPA shift unshift zero r l (e ▸ h)
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u
theorem splitLoopAccCF {α:Type u} (r:α → α → Bool) (l:List α) (a:α) (g:List α) (gs:List (List α)) :
    List.splitBy.loop r l a g gs=gs.reverse++List.splitBy.loop r l a g [] := by
  induction l generalizing a g gs with
  | nil=>exact rotReverseCons _ _
  | cons b l ih=>
    change (match r a b with | true=>List.splitBy.loop r l b (a::g) gs | false=>List.splitBy.loop r l b [] ((a::g).reverse::gs)) =
       gs.reverse++(match r a b with | true=>List.splitBy.loop r l b (a::g) [] | false=>List.splitBy.loop r l b [] [(a::g).reverse])
    cases e:r a b
    case true=>exact ih b (a::g) gs
    case false=>
      rw [ih b [] ((a::g).reverse::gs),ih b [] [(a::g).reverse],rotReverseCons]
      exact rotAppendAssoc gs.reverse [(a::g).reverse] _
theorem splitLoopNeNilCF {α:Type u} (r:α → α → Bool) (l:List α) (a:α) (g:List α) (gs:List (List α)) :
    List.splitBy.loop r l a g gs≠[] := by
  induction l generalizing a g gs with
  | nil=>exact splitRevConsNonemptyCF _ _
  | cons b l ih=>
    change (match r a b with | true=>List.splitBy.loop r l b (a::g) gs | false=>List.splitBy.loop r l b [] ((a::g).reverse::gs))≠[]
    cases e:r a b
    case true=>exact ih b (a::g) gs
    case false=>exact ih b [] ((a::g).reverse::gs)
theorem splitNeNilCF {α:Type u} (r:α → α → Bool) (l:List α) (h:l≠[]) : l.splitBy r≠[] := by
  cases l with | nil=>exact False.elim (h rfl) | cons a l=>exact splitLoopNeNilCF r l a [] []
theorem splitMemConsCF {α:Type u} {x a:α} {l:List α} (h:x∈a::l) : x=a ∨ x∈l := by
  cases h with | head=>exact Or.inl rfl | tail _ h=>exact Or.inr h
theorem splitLoopNoEmptyCF {α:Type u} (r:α → α → Bool) (l:List α) (a:α) (g:List α) :
    []∉List.splitBy.loop r l a g [] := by
  induction l generalizing a g with
  | nil=>
    change []∉[(a::g).reverse]
    intro h;cases splitMemConsCF h with | inl e=>exact splitRevConsNonemptyCF a g e.symm | inr h=>nomatch h
  | cons b l ih=>
    change []∉(match r a b with | true=>List.splitBy.loop r l b (a::g) [] | false=>List.splitBy.loop r l b [] [(a::g).reverse])
    cases e:r a b
    case true=>exact ih b (a::g)
    case false=>
      rw [splitLoopAccCF r l b [] [(a::g).reverse]]
      intro h
      cases splitMemConsCF h with
      | inl e=>exact splitRevConsNonemptyCF a g e.symm
      | inr h=>exact ih b [] h
theorem splitNoEmptyCF {α:Type u} (r:α → α → Bool) (l:List α) : []∉l.splitBy r := by
  cases l with | nil=>intro h;nomatch h | cons a l=>exact splitLoopNoEmptyCF r l a []
theorem splitHeadMemCF {α:Type u} (l:List α) (h:l≠[]) : l.head h∈l := by
  cases l with | nil=>exact False.elim (h rfl) | cons a l=>exact List.Mem.head _
theorem splitLastMemCF {α:Type u} (l:List α) (h:l≠[]) : l.getLast h∈l := by
  induction l with
  | nil=>exact False.elim (h rfl)
  | cons a l ih=>
    cases l with
    | nil=>exact List.Mem.head _
    | cons b l=>exact List.Mem.tail a (ih (fun h=>nomatch h))
theorem splitNestedHeadNECF {α:Type u} (r:α → α → Bool) (l:List α) (h:l≠[]) :
    (l.splitBy r).head (splitNeNilCF r l h)≠[] :=
  fun e=>splitNoEmptyCF r l (e ▸ splitHeadMemCF _ _)
theorem splitNestedLastNECF {α:Type u} (r:α → α → Bool) (l:List α) (h:l≠[]) :
    (l.splitBy r).getLast (splitNeNilCF r l h)≠[] :=
  fun e=>splitNoEmptyCF r l (e ▸ splitLastMemCF _ _)
theorem splitAppendNeCF {α:Type u} (l r:List α) (hr:r≠[]) : l++r≠[] := by
  cases l with | nil=>exact hr | cons a l=>intro h;nomatch h
theorem splitAppendLeftNeCF {α:Type u} (l r:List α) (hl:l≠[]) : l++r≠[] := by
  cases l with | nil=>exact False.elim (hl rfl) | cons a l=>intro h;nomatch h
theorem splitFlattenNeCF {α:Type u} (l:List (List α)) (h:l≠[]) (hn:[]∉l) : l.flatten≠[] := by
  cases l with
  | nil=>exact False.elim (h rfl)
  | cons a l=>exact splitAppendLeftNeCF a l.flatten (fun e=>hn (e ▸ List.Mem.head _))
theorem splitHeadFlattenCF {α:Type u} (l:List (List α)) (h:l≠[]) (hh:l.head h≠[]) (hf:l.flatten≠[]) :
    (l.head h).head hh=l.flatten.head hf := by
  cases l with
  | nil=>exact False.elim (h rfl)
  | cons a l=>cases a with | nil=>exact False.elim (hh rfl) | cons a s=>rfl
theorem splitLastConsCF {α:Type u} (a:α) (l:List α) (h:l≠[]) : (a::l).getLast (fun e=>nomatch e)=l.getLast h := by
  cases l with | nil=>exact False.elim (h rfl) | cons b l=>rfl
theorem splitLastAppendCF {α:Type u} (l r:List α) (hr:r≠[]) :
    (l++r).getLast (splitAppendNeCF l r hr)=r.getLast hr := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    have hh:l++r≠[]:=splitAppendNeCF l r hr
    exact (splitLastConsCF a (l++r) hh).trans ih
theorem splitLastFlattenCF {α:Type u} (l:List (List α)) (h:l≠[]) (hn:[]∉l) (hf:l.flatten≠[]) :
    (l.getLast h).getLast (fun e=>hn (e ▸ splitLastMemCF l h))=l.flatten.getLast hf := by
  induction l with
  | nil=>exact False.elim (h rfl)
  | cons a l ih=>
    cases l with
    | nil=>
      change a.getLast _=(a++[]).getLast _
      have e:a++[]=a:=rotAppendNil a
      have eh:∀ (x y:List α),x=y → ∀ hx:x≠[],∀ hy:y≠[],x.getLast hx=y.getLast hy:=by intro x y e;cases e;intro _ _;rfl
      exact eh _ _ e.symm _ _
    | cons b l=>
      have hn':[]∉b::l:=fun h=>hn (List.Mem.tail _ h)
      have hf':(b::l).flatten≠[]:=splitFlattenNeCF _ (fun h=>nomatch h) hn'
      exact (ih (fun h=>nomatch h) hn' hf').trans (splitLastAppendCF a (b::l).flatten hf').symm
theorem splitHeadPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α → α → Bool) (l:List α) (h:l≠[]) :
    ((l.splitBy r).head (splitNeNilCF r l h)).head (splitNestedHeadNECF r l h)=l.head h := by
  have e:=splitFlattenPA shift zero r l
  have eh:∀ (x y:List α),x=y → ∀ hx:x≠[],∀ hy:y≠[],x.head hx=y.head hy:=by intro x y e;cases e;intro _ _;rfl
  exact (splitHeadFlattenCF (l.splitBy r) _ _ (splitFlattenNeCF _ (splitNeNilCF r l h) (splitNoEmptyCF r l))).trans (eh _ _ e _ _)
theorem splitLastPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α → α → Bool) (l:List α) (h:l≠[]) :
    ((l.splitBy r).getLast (splitNeNilCF r l h)).getLast (splitNestedLastNECF r l h)=l.getLast h := by
  have e:=splitFlattenPA shift zero r l
  have eh:∀ (x y:List α),x=y → ∀ hx:x≠[],∀ hy:y≠[],x.getLast hx=y.getLast hy:=by intro x y e;cases e;intro _ _;rfl
  exact (splitLastFlattenCF (l.splitBy r) _ (splitNoEmptyCF r l) (splitFlattenNeCF _ (splitNeNilCF r l h) (splitNoEmptyCF r l))).trans (eh _ _ e _ _)
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u
theorem splitChainConsCF {α:Type u} {R:α → α → Prop} (a:α) (l:List α) (h:∀ b∈l.head?,R a b) (hl:l.IsChain R) :
    (a::l).IsChain R := by
  cases l with
  | nil=>exact List.IsChain.singleton a
  | cons b l=>exact List.IsChain.cons_cons (h b rfl) hl
theorem splitChainTailCF {α:Type u} {R:α → α → Prop} {a:α} {l:List α} (h:(a::l).IsChain R) : l.IsChain R := by
  cases h with | singleton=>exact List.IsChain.nil | cons_cons _ h=>exact h
theorem splitChainFirstCF {α:Type u} {R:α → α → Prop} {a b:α} {l:List α} (h:(a::b::l).IsChain R) : R a b := by
  cases h with | cons_cons h _=>exact h
theorem splitChainAppendOneCF {α:Type u} {R:α → α → Prop} (l:List α) (a:α) (h:l≠[]) (hl:l.IsChain R) (hr:R (l.getLast h) a) : (l++[a]).IsChain R := by
  induction l with
  | nil=>exact False.elim (h rfl)
  | cons b l ih=>
    cases l with
    | nil=>exact List.IsChain.cons_cons hr (List.IsChain.singleton a)
    | cons c l=>exact List.IsChain.cons_cons (splitChainFirstCF hl) (ih (fun h=>nomatch h) (splitChainTailCF hl) hr)
theorem splitRevLastCF {α:Type u} (a:α) (l:List α) :
    (a::l).reverse.getLast (splitRevConsNonemptyCF a l)=a := by
  have e:=rotReverseCons a l
  have h:∀ (x y:List α),x=y → ∀ hx:x≠[],∀ hy:y≠[],x.getLast hx=y.getLast hy:=by intro x y e;cases e;intro _ _;rfl
  exact (h _ _ e _ (splitAppendNeCF l.reverse [a] (fun e=>nomatch e))).trans (splitLastAppendCF l.reverse [a] (fun e=>nomatch e))
theorem splitChainReverseCF {α:Type u} {R:α → α → Prop} {l:List α} (h:l.IsChain R) :
    l.reverse.IsChain (fun a b=>R b a) := by
  induction h with
  | nil=>exact List.IsChain.nil
  | singleton a=>exact List.IsChain.singleton a
  | @cons_cons a b l hab htail ih=>
    rw [rotReverseCons]
    apply splitChainAppendOneCF (R:=fun x y=>R y x) (b::l).reverse a (splitRevConsNonemptyCF b l) ih
    exact (splitRevLastCF b l).symm ▸ hab
theorem splitLoopMemChainPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:α → α → Bool) (l:List α) (a:α) (g m:List α)
    (hga:∀ b∈g.head?,r b a=true) (hg:g.IsChain (fun y x=>r x y=true)) (hm:m∈List.splitBy.loop r l a g []) :
    m.IsChain (fun x y=>r x y=true) := by
  induction l generalizing a g with
  | nil=>
    have e:m=(a::g).reverse:=(basicSingletonMemPA shift unshift zero m _).mp hm
    exact e.symm ▸ splitChainReverseCF (splitChainConsCF (R:=fun y x=>r x y=true) a g hga hg)
  | cons b l ih=>
    change m∈(match r a b with | true=>List.splitBy.loop r l b (a::g) [] | false=>List.splitBy.loop r l b [] [(a::g).reverse]) at hm
    cases e:r a b
    case true=>
      rw [e] at hm
      apply ih b (a::g) _ (splitChainConsCF (R:=fun y x=>r x y=true) a g hga hg) hm
      intro c hc
      have he:a=c:=Option.some.inj hc
      exact he ▸ e
    case false=>
      rw [e,splitLoopAccPA shift zero r l b [] [(a::g).reverse]] at hm
      cases (basicConsMemPA shift unshift zero m _ _).mp hm with
      | inl eq=>exact eq.symm ▸ splitChainReverseCF (splitChainConsCF (R:=fun y x=>r x y=true) a g hga hg)
      | inr hm=>exact ih b [] (fun _ h=>nomatch h) List.IsChain.nil hm
theorem splitMemChainPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:α → α → Bool) (l m:List α) (h:m∈l.splitBy r) : m.IsChain (fun x y=>r x y=true) := by
  cases l with | nil=>nomatch h | cons a l=>exact splitLoopMemChainPA shift unshift zero r l a [] m (fun _ h=>nomatch h) List.IsChain.nil h
abbrev splitBoundary {α:Type u} (r:α → α → Bool) (l m:List α) := ∃ (hl:l≠[]) (hm:m≠[]),r (l.getLast hl) (m.head hm)=false
theorem splitHeadAppendCF {α:Type u} (l r:List α) (hl:l≠[]) : (l++r).head (splitAppendLeftNeCF l r hl)=l.head hl := by
  cases l with | nil=>exact False.elim (hl rfl) | cons a l=>rfl
theorem splitBoundaryEqCF {α:Type u} (r:α → α → Bool) (l m q:List α) (e:m=q) (h:splitBoundary r l m) : splitBoundary r l q := e ▸ h
theorem splitBoundaryGrowCF {α:Type u} (r:α → α → Bool) (l m:List α) (a:α) (h:splitBoundary r l m) : splitBoundary r l (m++[a]) := by
  obtain ⟨hl,hm,hr⟩:=h
  exact ⟨hl,splitAppendLeftNeCF m [a] hm,(splitHeadAppendCF m [a] hm).symm ▸ hr⟩
theorem splitLoopBoundaryPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:α → α → Bool) (l:List α) (a:α) (g:List α) (gs:List (List α))
    (hne:[]∉gs) (hgs:gs.IsChain (fun b a=>splitBoundary r a b)) (hga:∀ m∈gs.head?,splitBoundary r m (g.reverse++[a])) :
    (List.splitBy.loop r l a g gs).IsChain (splitBoundary r) := by
  induction l generalizing a g gs with
  | nil=>
    change ((a::g).reverse::gs).reverse.IsChain _
    apply splitChainReverseCF
    apply splitChainConsCF _ _ _ hgs
    intro m hm
    exact (rotReverseCons a g).symm ▸ hga m hm
  | cons b l ih=>
    change (match r a b with | true=>List.splitBy.loop r l b (a::g) gs | false=>List.splitBy.loop r l b [] ((a::g).reverse::gs)).IsChain _
    cases e:r a b
    case true=>
      apply ih b (a::g) gs hne hgs
      intro m hm
      exact (rotReverseCons a g).symm ▸ splitBoundaryGrowCF r m (g.reverse++[a]) b (hga m hm)
    case false=>
      apply ih b [] ((a::g).reverse::gs)
      · intro h
        cases (basicConsMemPA shift unshift zero [] _ _).mp h with
        | inl eq=>exact splitRevConsNonemptyCF a g eq.symm
        | inr hm=>exact hne hm
      · apply splitChainConsCF _ _ _ hgs
        intro m hm
        exact (rotReverseCons a g).symm ▸ hga m hm
      · intro m hm
        have eq:(a::g).reverse=m:=Option.some.inj hm
        subst m
        refine ⟨splitRevConsNonemptyCF a g,(fun h=>nomatch h),?_⟩
        rw [splitRevLastCF]
        exact e
theorem splitBoundaryPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:α → α → Bool) (l:List α) :
    (l.splitBy r).IsChain (splitBoundary r) := by
  cases l with
  | nil=>exact List.IsChain.nil
  | cons a l=>exact splitLoopBoundaryPA shift unshift zero r l a [] [] (fun h=>nomatch h) List.IsChain.nil (fun _ h=>nomatch h)
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u
theorem splitChainSuffixCF {α:Type u} {R:α → α → Prop} (l m:List α) (h:(l++m).IsChain R) : m.IsChain R := by
  induction l with
  | nil=>exact h
  | cons a l ih=>exact ih (splitChainTailCF h)
theorem splitLastOptCF {α:Type u} (l:List α) (h:l≠[]) : l.getLast?=some (l.getLast h) := by
  induction l with
  | nil=>exact False.elim (h rfl)
  | cons a l ih=>cases l with | nil=>rfl | cons b l=>exact ih (fun h=>nomatch h)
theorem splitHeadOptCF {α:Type u} (l:List α) (h:l≠[]) : l.head?=some (l.head h) := by
  cases l with | nil=>exact False.elim (h rfl) | cons a l=>rfl
theorem splitLoopAppendPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α → α → Bool) (l g m:List α) (a:α)
    (h:(g.reverse++a::l).IsChain (fun x y=>r x y=true))
    (ha:∀ x∈m.head?,r ((a::l).getLast (fun e=>nomatch e)) x=false) :
    List.splitBy.loop r (l++m) a g []=(g.reverse++a::l)::m.splitBy r := by
  induction l generalizing a g with
  | nil=>
    cases m with
    | nil=>exact congrArg (fun x=>[x]) (rotReverseCons a g)
    | cons b m=>
      have e:r a b=false:=ha b rfl
      change (match r a b with | true=>List.splitBy.loop r m b (a::g) [] | false=>List.splitBy.loop r m b [] [(a::g).reverse])=(g.reverse++[a])::List.splitBy.loop r m b [] []
      rw [e,splitLoopAccPA shift zero r m b [] [(a::g).reverse]]
      exact congrArg (fun x=>x::List.splitBy.loop r m b [] []) (rotReverseCons a g)
  | cons b l ih=>
    have e:r a b=true:=splitChainFirstCF (R:=fun x y:α=>r x y=true) (splitChainSuffixCF g.reverse (a::b::l) h)
    have he:((a::g).reverse++b::l)=g.reverse++a::b::l := by rw [rotReverseCons,basicAppendAssocPA shift zero];rfl
    change (match r a b with | true=>List.splitBy.loop r (l++m) b (a::g) [] | false=>List.splitBy.loop r (l++m) b [] [(a::g).reverse])=(g.reverse++a::b::l)::m.splitBy r
    rw [e]
    exact (ih (a::g) b (he.symm ▸ h) ha).trans (congrArg (fun x=>x::m.splitBy r) he)
theorem splitByAppendChainPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α → α → Bool) (l m:List α) (hn:l≠[])
    (h:l.IsChain (fun x y=>r x y=true)) (ha:∀ x∈m.head?,r (l.getLast hn) x=false) :
    (l++m).splitBy r=l::m.splitBy r := by
  cases l with
  | nil=>exact False.elim (hn rfl)
  | cons a l=>exact splitLoopAppendPA shift zero r l [] m a h ha
theorem splitByOneChainPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α → α → Bool) (l:List α) (hn:l≠[]) (h:l.IsChain (fun x y=>r x y=true)) :
    l.splitBy r=[l] := by
  have e:=splitByAppendChainPA shift zero r l [] hn h (fun _ h=>nomatch h)
  rw [rotAppendNil l] at e
  exact e
theorem splitByReconstructPA {α:Type u} (shift:VecShift) (_unshift:VecUnshift) (zero:VecZero) (r:α → α → Bool) (l:List (List α))
    (hn:[]∉l) (hc:∀ m∈l,m.IsChain (fun x y=>r x y=true)) (hb:l.IsChain (splitBoundary r)) :
    l.flatten.splitBy r=l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    have ha:a≠[]:=fun e=>hn (e ▸ List.Mem.head _)
    have hn':[]∉l:=fun h=>hn (List.Mem.tail _ h)
    have hc':∀ m∈l,m.IsChain (fun x y=>r x y=true):=fun m h=>hc m (List.Mem.tail _ h)
    have hb':l.IsChain (splitBoundary r):=splitChainTailCF hb
    have hd:∀ x∈l.flatten.head?,r (a.getLast ha) x=false := by
      cases l with
      | nil=>intro _ hm;nomatch hm
      | cons b l=>
        have hbn:b≠[]:=fun e=>hn' (e ▸ List.Mem.head _)
        obtain ⟨ha0,hb0,e⟩:=splitChainFirstCF hb
        intro x hx
        have he:(b++l.flatten).head (splitAppendLeftNeCF b l.flatten hbn)=x:=Option.some.inj ((splitHeadOptCF (b++l.flatten) (splitAppendLeftNeCF b l.flatten hbn)).symm.trans hx)
        have he2:b.head hbn=x:=(splitHeadAppendCF b l.flatten hbn).symm.trans he
        exact he2 ▸ e
    change (a++l.flatten).splitBy r=a::l
    rw [splitByAppendChainPA shift zero r a l.flatten ha (hc a (List.Mem.head _)) hd,ih hn' hc' hb']
theorem splitByCharacterPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:α → α → Bool) (m:List α) (l:List (List α)) :
    m.splitBy r=l ↔ m=l.flatten ∧ []∉l ∧ (∀ q∈l,q.IsChain (fun x y=>r x y=true)) ∧ l.IsChain (splitBoundary r) := by
  constructor
  · intro e;subst l
    exact ⟨(splitFlattenPA shift zero r m).symm,splitNoEmptyPA shift unshift zero r m,fun q h=>splitMemChainPA shift unshift zero r m q h,splitBoundaryPA shift unshift zero r m⟩
  · rintro ⟨e,hn,hc,hb⟩
    rw [e]
    exact splitByReconstructPA shift unshift zero r l hn hc hb
theorem splitChainConcatCF {α:Type u} {R:α → α → Prop} (l m:List α) (hl:l≠[]) (hm:m≠[]) (hc:l.IsChain R) (hd:m.IsChain R)
    (h:R (l.getLast hl) (m.head hm)) : (l++m).IsChain R := by
  induction l with
  | nil=>exact False.elim (hl rfl)
  | cons a l ih=>
    cases l with
    | nil=>
      apply splitChainConsCF a m _ hd
      intro b hb
      have he:m.head hm=b:=Option.some.inj ((splitHeadOptCF m hm).symm.trans hb)
      exact he ▸ h
    | cons b l=>exact List.IsChain.cons_cons (splitChainFirstCF hc) (ih (fun e=>nomatch e) (splitChainTailCF hc) h)
theorem splitFlattenAppendCF {α:Type u} (l m:List (List α)) : (l++m).flatten=l.flatten++m.flatten := by
  induction l with
  | nil=>rfl
  | cons a l ih=>change a++(l++m).flatten=(a++l.flatten)++m.flatten;rw [ih,rotAppendAssoc]
theorem splitByAppendPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (r:α → α → Bool) (l m:List α)
    (ha:∀ x∈l.getLast?,∀ y∈m.head?,r x y=false) :
    (l++m).splitBy r=l.splitBy r++m.splitBy r := by
  cases l with
  | nil=>rfl
  | cons a l=>
    cases m with
    | nil=>rw [rotAppendNil (a::l),show ([]:List α).splitBy r=[] from rfl,rotAppendNil]
    | cons b m=>
      let s:=(a::l).splitBy r
      let t:=(b::m).splitBy r
      have hs:s≠[]:=splitNeNilCF r (a::l) (fun e=>nomatch e)
      have ht:t≠[]:=splitNeNilCF r (b::m) (fun e=>nomatch e)
      apply (splitByCharacterPA shift unshift zero r ((a::l)++b::m) (s++t)).mpr
      refine ⟨?_,?_,?_,?_⟩
      · rw [splitFlattenAppendCF]
        exact (congrArg₂ List.append (splitFlattenPA shift zero r (a::l)) (splitFlattenPA shift zero r (b::m))).symm
      · intro h
        cases (basicAppendMemPA shift unshift zero outside s t []).mp h with
        | inl h=>exact splitNoEmptyPA shift unshift zero r (a::l) h
        | inr h=>exact splitNoEmptyPA shift unshift zero r (b::m) h
      · intro q h
        cases (basicAppendMemPA shift unshift zero outside s t q).mp h with
        | inl h=>exact splitMemChainPA shift unshift zero r (a::l) q h
        | inr h=>exact splitMemChainPA shift unshift zero r (b::m) q h
      · apply splitChainConcatCF s t hs ht (splitBoundaryPA shift unshift zero r (a::l)) (splitBoundaryPA shift unshift zero r (b::m))
        refine ⟨splitNestedLastNECF r (a::l) (fun e=>nomatch e),splitNestedHeadNECF r (b::m) (fun e=>nomatch e),?_⟩
        rw [splitLastPA shift zero r (a::l) (fun e=>nomatch e),splitHeadPA shift zero r (b::m) (fun e=>nomatch e)]
        exact ha _ (splitLastOptCF (a::l) (fun e=>nomatch e)) _ (splitHeadOptCF (b::m) (fun e=>nomatch e))
theorem splitByAppendConsPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (r:α → α → Bool) (l m:List α) (a:α)
    (h:∀ x∈l.getLast?,r x a=false) : (l++a::m).splitBy r=l.splitBy r++(a::m).splitBy r := by
  apply splitByAppendPA shift unshift zero outside r l (a::m)
  intro x hx y hy
  exact (Option.some.inj hy) ▸ h x hx
end Peanlib.ScopeListSum

universe u v w z

namespace Peanlib.ScopeListSum
theorem scopeExact_splitby_complete_5521835260264c34 : ∀ {α:Type u} {m:List α} {r:α→α→Bool} {l g:List α} {a:α},(g.reverse++a::l).IsChain (fun x y=>r x y=true)→(∀ x∈m.head?,r ((a::l).getLast (fun e=>nomatch e)) x=false)→List.splitBy.loop r (l++m) a g []=(g.reverse++a::l)::m.splitBy r := by
  intro α m r l g a h ha
  have leShift : BasicLEShift := by
    intro n m h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n m h bad
  have comp : VecComplement := by
    intro n i j h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n i j h bad
  have leUnshift : BasicLEUnshift := by
    intro n m h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n m h bad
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
  have outside : BasicOutside := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro law _
    exact law n i h bad
  exact splitLoopAppendPA shift zero r l g m a h ha

theorem scopeExact_splitby_complete_7826dfe448f123f6 : ∀ {α:Type u} {r:α→α→Bool} {l:List α},l≠[]→l.IsChain (fun x y=>r x y=true)→l.splitBy r=[l] := by
  intro α r l hn h
  have leShift : BasicLEShift := by
    intro n m h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n m h bad
  have comp : VecComplement := by
    intro n i j h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n i j h bad
  have leUnshift : BasicLEUnshift := by
    intro n m h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n m h bad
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
  have outside : BasicOutside := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro law _
    exact law n i h bad
  exact splitByOneChainPA shift zero r l hn h

theorem scopeExact_splitby_complete_e519167bc9c07c32 : ∀ {α:Type u} {m:List α} {r:α→α→Bool} {l:List α} (hn:l≠[]),l.IsChain (fun x y=>r x y=true)→(∀ x∈m.head?,r (l.getLast hn) x=false)→(l++m).splitBy r=l::m.splitBy r := by
  intro α m r l hn h ha
  have leShift : BasicLEShift := by
    intro n m h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n m h bad
  have comp : VecComplement := by
    intro n i j h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n i j h bad
  have leUnshift : BasicLEUnshift := by
    intro n m h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n m h bad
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
  have outside : BasicOutside := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro law _
    exact law n i h bad
  exact splitByAppendChainPA shift zero r l m hn h ha

theorem scopeExact_splitby_complete_77eae585e384e582 : ∀ {α:Type u} {r:α→α→Bool} {l:List (List α)},[]∉l→(∀ m∈l,m.IsChain (fun x y=>r x y=true))→l.IsChain (splitBoundary r)→l.flatten.splitBy r=l := by
  intro α r l hn hc hb
  have leShift : BasicLEShift := by
    intro n m h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n m h bad
  have comp : VecComplement := by
    intro n i j h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n i j h bad
  have leUnshift : BasicLEUnshift := by
    intro n m h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n m h bad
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
  have outside : BasicOutside := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro law _
    exact law n i h bad
  exact splitByReconstructPA shift unshift zero r l hn hc hb

theorem scopeExact_splitby_complete_4e3716629c6cd03b : ∀ {α:Type u} {m:List α} {r:α→α→Bool} {l:List (List α)},m.splitBy r=l↔m=l.flatten∧[]∉l∧(∀ q∈l,q.IsChain (fun x y=>r x y=true))∧l.IsChain (splitBoundary r) := by
  intro α m r l
  have leShift : BasicLEShift := by
    intro n m h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n m h bad
  have comp : VecComplement := by
    intro n i j h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n i j h bad
  have leUnshift : BasicLEUnshift := by
    intro n m h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n m h bad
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
  have outside : BasicOutside := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro law _
    exact law n i h bad
  exact splitByCharacterPA shift unshift zero r m l

theorem scopeExact_splitby_complete_409a15b83d9be301 : ∀ {α:Type u} {r:α→α→Bool} {l m:List α},(∀ x∈l.getLast?,∀ y∈m.head?,r x y=false)→(l++m).splitBy r=l.splitBy r++m.splitBy r := by
  intro α r l m ha
  have leShift : BasicLEShift := by
    intro n m h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n m h bad
  have comp : VecComplement := by
    intro n i j h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n i j h bad
  have leUnshift : BasicLEUnshift := by
    intro n m h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n m h bad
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
  have outside : BasicOutside := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro law _
    exact law n i h bad
  exact splitByAppendPA shift unshift zero outside r l m ha

theorem scopeExact_splitby_complete_8a2775a76c686d20 : ∀ {α:Type u} {r:α→α→Bool} {l:List α} {a:α} (m:List α),(∀ x∈l.getLast?,r x a=false)→(l++a::m).splitBy r=l.splitBy r++(a::m).splitBy r := by
  intro α r l a m ha
  have leShift : BasicLEShift := by
    intro n m h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n m h bad
  have comp : VecComplement := by
    intro n i j h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n i j h bad
  have leUnshift : BasicLEUnshift := by
    intro n m h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law n m h bad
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
  have outside : BasicOutside := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro law _
    exact law n i h bad
  exact splitByAppendConsPA shift unshift zero outside r l m a ha

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_splitby_complete_5521835260264c34
#print axioms Peanlib.ScopeListSum.scopeExact_splitby_complete_7826dfe448f123f6
#print axioms Peanlib.ScopeListSum.scopeExact_splitby_complete_e519167bc9c07c32
#print axioms Peanlib.ScopeListSum.scopeExact_splitby_complete_77eae585e384e582
#print axioms Peanlib.ScopeListSum.scopeExact_splitby_complete_4e3716629c6cd03b
#print axioms Peanlib.ScopeListSum.scopeExact_splitby_complete_409a15b83d9be301
#print axioms Peanlib.ScopeListSum.scopeExact_splitby_complete_8a2775a76c686d20

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := (Name.str (Name.str (Name.num `_private.Mathlib.Data.List.SplitBy 0) "List") "splitByLoop_append")
  unless source.toString == "_private.Mathlib.Data.List.SplitBy.0.List.splitByLoop_append" do throwError "actual numeric source name mismatch"
  let proof := `Peanlib.ScopeListSum.scopeExact_splitby_complete_5521835260264c34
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
#print axioms Peanlib.ScopeListSum.scopeExact_splitby_complete_5521835260264c34

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.splitBy_of_isChain
  let proof := `Peanlib.ScopeListSum.scopeExact_splitby_complete_7826dfe448f123f6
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
#print axioms Peanlib.ScopeListSum.scopeExact_splitby_complete_7826dfe448f123f6

run_cmd liftTermElabM do
  let env ← getEnv
  let source := (Name.str (Name.str (Name.num `_private.Mathlib.Data.List.SplitBy 0) "List") "splitBy_append_of_isChain")
  unless source.toString == "_private.Mathlib.Data.List.SplitBy.0.List.splitBy_append_of_isChain" do throwError "actual numeric source name mismatch"
  let proof := `Peanlib.ScopeListSum.scopeExact_splitby_complete_e519167bc9c07c32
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
#print axioms Peanlib.ScopeListSum.scopeExact_splitby_complete_e519167bc9c07c32

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.splitBy_flatten
  let proof := `Peanlib.ScopeListSum.scopeExact_splitby_complete_77eae585e384e582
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
#print axioms Peanlib.ScopeListSum.scopeExact_splitby_complete_77eae585e384e582

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.splitBy_eq_iff
  let proof := `Peanlib.ScopeListSum.scopeExact_splitby_complete_4e3716629c6cd03b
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
#print axioms Peanlib.ScopeListSum.scopeExact_splitby_complete_4e3716629c6cd03b

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.splitBy_append
  let proof := `Peanlib.ScopeListSum.scopeExact_splitby_complete_409a15b83d9be301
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
#print axioms Peanlib.ScopeListSum.scopeExact_splitby_complete_409a15b83d9be301

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.splitBy_append_cons
  let proof := `Peanlib.ScopeListSum.scopeExact_splitby_complete_8a2775a76c686d20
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
#print axioms Peanlib.ScopeListSum.scopeExact_splitby_complete_8a2775a76c686d20
