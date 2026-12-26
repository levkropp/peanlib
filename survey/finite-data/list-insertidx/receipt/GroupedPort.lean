import Lean.Util.CollectAxioms
import Mathlib.Data.List.Permutation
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
theorem insertIdxEraseSelfPA {α:Type u} (l:List α) (n:Nat) (h:n≠l.length) (a:α) :
    (l.eraseIdx n).insertIdx n a=l.set n a := by
  induction l generalizing n with
  | nil=>cases n with | zero=>exact False.elim (h rfl) | succ n=>rfl
  | cons b l ih=>
    cases n with
    | zero=>rfl
    | succ n=>exact congrArg (List.cons b) (ih n (fun e=>h (congrArg Nat.succ e)))
theorem insertIdxEraseGetPA {α:Type u} (unshift:VecUnshift) (l:List α) (n:Nat) (h:n<l.length) :
    (l.eraseIdx n).insertIdx n (l.get ⟨n,h⟩)=l := by
  induction l generalizing n with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>
    cases n with
    | zero=>rfl
    | succ n=>exact congrArg (List.cons a) (ih n ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr h))))
theorem eraseIdxInsertSelfCF {α:Type u} (l:List α) (n:Nat) (a:α) : (l.insertIdx n a).eraseIdx n=l := by
  induction l generalizing n with
  | nil=>cases n <;> rfl
  | cons b l ih=>cases n with | zero=>rfl | succ n=>exact congrArg (List.cons b) (ih n)
theorem insertIdxSublistCF {α:Type u} (l:List α) (n:Nat) (a:α) : l.Sublist (l.insertIdx n a) := by
  induction l generalizing n with
  | nil=>cases n with | zero=>exact List.Sublist.cons a List.Sublist.slnil | succ n=>exact List.Sublist.slnil
  | cons b l ih=>
    cases n with
    | zero=>exact List.Sublist.cons a (List.Sublist.refl _)
    | succ n=>exact List.Sublist.cons_cons b (ih n)
theorem insertIdxSublistPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (n:Nat) (a:α) : l.Sublist (l.insertIdx n a) :=
  basicEmbedToSubPA shift unshift zero _ _ (basicSubToEmbedPA shift unshift zero (insertIdxSublistCF l n a))
theorem insertIdxSubsetPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (n:Nat) (a:α) : l⊆l.insertIdx n a := by
  intro x hx
  obtain ⟨i,e⟩:=basicMemGetPA shift zero hx
  obtain ⟨emb,_,h⟩:=basicSubToEmbedPA shift unshift zero (insertIdxSublistCF l n a)
  exact ((h i).symm.trans e) ▸ basicGetMemPA unshift _ (emb i)
theorem insertIdxMemCF {α:Type u} (l:List α) (n:Nat) (a b:α) (h:a∈l.insertIdx n b) : a=b ∨ a∈l := by
  induction l generalizing n with
  | nil=>
    cases n with
    | zero=>cases h with | head=>exact Or.inl rfl | tail _ h=>nomatch h
    | succ n=>nomatch h
  | cons c l ih=>
    cases n with
    | zero=>
      cases h with
      | head=>exact Or.inl rfl
      | tail _ h=>exact Or.inr h
    | succ n=>
      cases h with
      | head=>exact Or.inr (List.Mem.head _)
      | tail _ h=>exact (ih n h).elim Or.inl (fun h=>Or.inr (List.Mem.tail _ h))
theorem insertIdxMemPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (n:Nat) (a b:α) (h:a∈l.insertIdx n b) : a=b ∨ a∈l := by
  induction l generalizing n with
  | nil=>exact insertIdxMemCF [] n a b h
  | cons c l ih=>
    cases n with
    | zero=>exact (basicConsMemPA shift unshift zero a b (c::l)).mp h
    | succ n=>
      cases (basicConsMemPA shift unshift zero a c (l.insertIdx n b)).mp h with
      | inl e=>exact Or.inr (e.symm ▸ List.Mem.head _)
      | inr hm=>exact (ih n hm).elim Or.inl (fun hm=>Or.inr (List.Mem.tail _ hm))
theorem eraseIdxMemCF {α:Type u} (l:List α) (n:Nat) (a:α) (h:a∈l.eraseIdx n) : a∈l := by
  induction l generalizing n with
  | nil=>cases n <;> nomatch h
  | cons b l ih=>
    cases n with
    | zero=>exact List.Mem.tail _ h
    | succ n=>
      cases h with
      | head=>exact List.Mem.head _
      | tail _ h=>exact List.Mem.tail _ (ih n h)
theorem insertIdxPmapProofCF {α:Type u} {p:α → Prop} (l:List α) (n:Nat) (a:α) (hl:∀ x∈l,p x) (ha:p a) :
    ∀ x∈l.insertIdx n a,p x := fun x h=>(insertIdxMemCF l n x a h).elim (fun e=>e.symm ▸ ha) (hl x)
theorem eraseIdxPmapProofCF {α:Type u} {p:α → Prop} (l:List α) (n:Nat) (hl:∀ x∈l,p x) : ∀ x∈l.eraseIdx n,p x :=
  fun x h=>hl x (eraseIdxMemCF l n x h)
theorem insertIdxPmapCF {α:Type u} {β:Type v} {p:α → Prop} (f:∀ a,p a → β) (l:List α) (a:α) (n:Nat) (hl:∀ x∈l,p x) (ha:p a) :
    (l.pmap f hl).insertIdx n (f a ha)=(l.insertIdx n a).pmap f (insertIdxPmapProofCF l n a hl ha) := by
  induction l generalizing n with
  | nil=>cases n <;> rfl
  | cons b l ih=>
    cases n with
    | zero=>rfl
    | succ n=>exact congrArg (List.cons (f b (hl b (List.Mem.head _)))) (ih n (fun x hx=>hl x (List.Mem.tail _ hx)))
theorem eraseIdxPmapCF {α:Type u} {β:Type v} {p:α → Prop} (f:∀ a,p a → β) (l:List α) (hl:∀ x∈l,p x) (n:Nat) :
    (l.pmap f hl).eraseIdx n=(l.eraseIdx n).pmap f (eraseIdxPmapProofCF l n hl) := by
  induction l generalizing n with
  | nil=>cases n <;> rfl
  | cons b l ih=>
    cases n with
    | zero=>rfl
    | succ n=>exact congrArg (List.cons (f b (hl b (List.Mem.head _)))) (ih (fun x hx=>hl x (List.Mem.tail _ hx)) n)
theorem insertIdxMapCF {α:Type u} {β:Type v} (f:α → β) (l:List α) (n:Nat) (a:α) :
    (l.insertIdx n a).map f=(l.map f).insertIdx n (f a) := by
  induction l generalizing n with
  | nil=>cases n <;> rfl
  | cons b l ih=>cases n with | zero=>rfl | succ n=>exact congrArg (List.cons (f b)) (ih n)
theorem eraseIdxMapCF {α:Type u} {β:Type v} (f:α → β) (l:List α) (n:Nat) :
    (l.map f).eraseIdx n=(l.eraseIdx n).map f := by
  induction l generalizing n with
  | nil=>cases n <;> rfl
  | cons b l ih=>cases n with | zero=>rfl | succ n=>exact congrArg (List.cons (f b)) (ih n)
theorem insertIdxReadBeforePA {α:Type u} (unshift:VecUnshift) (l:List α) (x:α) (n k:Nat) (hn:k<n) (hk:k<l.length) (hk':k<(l.insertIdx n x).length) :
    (l.insertIdx n x).get ⟨k,hk'⟩=l.get ⟨k,hk⟩ := by
  induction l generalizing n k with
  | nil=>exact False.elim (Nat.not_lt_zero _ hk)
  | cons a l ih=>
    cases n with
    | zero=>exact False.elim (Nat.not_lt_zero _ hn)
    | succ n=>
      cases k with
      | zero=>rfl
      | succ k=>exact ih n k ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hn))) ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hk))) ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hk')))
theorem insertIdxReadSelfPA {α:Type u} (unshift:VecUnshift) (u':BasicLEUnshift) (l:List α) (x:α) (n:Nat) (hn:n≤l.length) (hn':n<(l.insertIdx n x).length) :
    (l.insertIdx n x).get ⟨n,hn'⟩=x := by
  induction l generalizing n with
  | nil=>have e:n=0:=Nat.le_antisymm hn (Nat.zero_le _);subst n;rfl
  | cons a l ih=>
    cases n with
    | zero=>rfl
    | succ n=>exact ih n ((nLeIff _ _).mp (u' _ _ ((nLeIff _ _).mpr hn))) ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hn')))
theorem insertIdxReadAfterPA {α:Type u} (unshift:VecUnshift) (l:List α) (x:α) (n k:Nat) (hk:n+k<l.length) (hk':n+k+1<(l.insertIdx n x).length) :
    (l.insertIdx n x).get ⟨n+k+1,hk'⟩=l.get ⟨n+k,hk⟩ := by
  induction l generalizing n k with
  | nil=>exact False.elim (Nat.not_lt_zero _ hk)
  | cons a l ih=>
    cases n with
    | zero=>rfl
    | succ n=>
      have e:n+1+k=n+k+1:=Nat.succ_add _ _
      have h1:n+k<l.length:=(nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr (e ▸ hk)))
      have hb:n+k+1+1<(l.insertIdx n x).length+1:=Eq.mp (congrArg (fun z=>z<(l.insertIdx n x).length+1) (congrArg Nat.succ e)) hk'
      have h2:n+k+1<(l.insertIdx n x).length:=(nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hb))
      apply Option.some.inj
      rw [←rotGetSome ((a::l).insertIdx (n+1) x) _ hk',←rotGetSome (a::l) _ hk,e]
      change (l.insertIdx n x).rotGetOpt (n+k+1)=l.rotGetOpt (n+k)
      exact (rotGetSome _ _ h2).trans ((congrArg some (ih n k h1 h2)).trans (rotGetSome _ _ h1).symm)
theorem insertIdxTakePA {α:Type u} (u':BasicLEUnshift) (l:List α) (a:α) (i j:Nat) (h:i≤j) :
    (l.insertIdx j a).take i=l.take i := by
  induction l generalizing i j with
  | nil=>cases j with
    | zero=>have e:i=0:=Nat.le_antisymm h (Nat.zero_le _);subst i;rfl
    | succ j=>rfl
  | cons b l ih=>
    cases i with
    | zero=>rfl
    | succ i=>
      cases j with
      | zero=>nomatch h
      | succ j=>exact congrArg (List.cons b) (ih i j ((nLeIff _ _).mp (u' _ _ ((nLeIff _ _).mpr h))))
theorem eraseIdxTakePA {α:Type u} (u':BasicLEUnshift) (l:List α) (i j:Nat) (h:i≤j) :
    (l.eraseIdx j).take i=l.take i := by
  induction l generalizing i j with
  | nil=>cases j <;> cases i <;> rfl
  | cons b l ih=>
    cases i with
    | zero=>rfl
    | succ i=>
      cases j with
      | zero=>nomatch h
      | succ j=>exact congrArg (List.cons b) (ih i j ((nLeIff _ _).mp (u' _ _ ((nLeIff _ _).mpr h))))
end Peanlib.ScopeListSum

universe u v w z

namespace Peanlib.ScopeListSum
theorem scopeExact_insertidx_4bcf7de252b0769a : ∀ {α:Type u} (l:List α) (n:Nat) (a:α),l.Sublist (l.insertIdx n a) := by
  intro α l n a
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
  exact insertIdxSublistPA shift unshift zero l n a

theorem scopeExact_insertidx_634a6807d8e53d5e : ∀ {α:Type u} (l:List α) (n:Nat) (a:α),l⊆l.insertIdx n a := by
  intro α l n a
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
  exact insertIdxSubsetPA shift unshift zero l n a

theorem scopeExact_insertidx_b54fee16011e8ae4 : ∀ {α:Type u} {l:List α} {n:Nat},n≠l.length→∀ a:α,(l.eraseIdx n).insertIdx n a=l.set n a := by
  intro α l n h a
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
  have he:=insertIdxEraseSelfPA l n h a
  exact basicExtGetPA shift zero _ _ (congrArg List.length he) (fun i hi hj=>basicGetEqualCF _ _ he i hi hj)

theorem scopeExact_insertidx_780d3c738937d0c9 : ∀ {α:Type u} {l:List α} {n:Nat} (h:n<l.length),(l.eraseIdx n).insertIdx n (l.get ⟨n,h⟩)=l := by
  intro α l n h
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
  exact insertIdxEraseGetPA unshift l n h

theorem scopeExact_insertidx_ea35866cd26ab47e : ∀ {α:Type u} {l:List α} {n:Nat} {a b:α},a∈l.insertIdx n b→a=b∨a∈l := by
  intro α l n a b h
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
  exact insertIdxMemPA shift unshift zero l n a b h

theorem scopeExact_insertidx_1cf284ea35eebe64 : ∀ {α:Type u} (n:Nat) (a:α) (l:List α),l.insertIdx n a⊆a::l := by
  intro α n a l b hb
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
  exact (basicConsMemPA shift unshift zero b a l).mpr (insertIdxMemPA shift unshift zero l n b a hb)

theorem scopeExact_insertidx_1c5e5fa2f1998490 : ∀ {α:Type u} {β:Type v} {p:α→Prop} (f:∀ a,p a→β) {l:List α} {a:α} {n:Nat} (hl:∀ x∈l,p x) (ha:p a),(l.pmap f hl).insertIdx n (f a ha)=(l.insertIdx n a).pmap f (insertIdxPmapProofCF l n a hl ha) := by
  intro α β p f l a n hl ha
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
  have he:=insertIdxPmapCF f l a n hl ha
  exact basicExtGetPA shift zero _ _ (congrArg List.length he) (fun i hi hj=>basicGetEqualCF _ _ he i hi hj)

theorem scopeExact_insertidx_2e5d481393149167 : ∀ {α:Type u} {β:Type v} (f:α→β) (l:List α) (n:Nat) (a:α),(l.insertIdx n a).map f=(l.map f).insertIdx n (f a) := by
  intro α β f l n a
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
  have he:=insertIdxMapCF f l n a
  exact basicExtGetPA shift zero _ _ (congrArg List.length he) (fun i hi hj=>basicGetEqualCF _ _ he i hi hj)

theorem scopeExact_insertidx_6085df0d702c8b20 : ∀ {α:Type u} {β:Type v} {p:α→Prop} (f:∀ a,p a→β) {l:List α} (hl:∀ a∈l,p a) (n:Nat),(l.pmap f hl).eraseIdx n=(l.eraseIdx n).pmap f (eraseIdxPmapProofCF l n hl) := by
  intro α β p f l hl n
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
  have he:=eraseIdxPmapCF f l hl n
  exact basicExtGetPA shift zero _ _ (congrArg List.length he) (fun i hi hj=>basicGetEqualCF _ _ he i hi hj)

theorem scopeExact_insertidx_3c0a14ee8a83d8bc : ∀ {α:Type u} {β:Type v} (f:α→β) (l:List α) (n:Nat),(l.map f).eraseIdx n=(l.eraseIdx n).map f := by
  intro α β f l n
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
  have he:=eraseIdxMapCF f l n
  exact basicExtGetPA shift zero _ _ (congrArg List.length he) (fun i hi hj=>basicGetEqualCF _ _ he i hi hj)

theorem scopeExact_insertidx_4337f72cc0533885 : ∀ {α:Type u} (l:List α) (x:α) (n k:Nat) (_hn:k<n) (hk:k<l.length) (hk2:k<(l.insertIdx n x).length),(l.insertIdx n x).get ⟨k,hk2⟩=l.get ⟨k,hk⟩ := by
  intro α l x n k hn hk hk2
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
  exact insertIdxReadBeforePA unshift l x n k hn hk hk2

theorem scopeExact_insertidx_5f452796a2563e26 : ∀ {α:Type u} (l:List α) (x:α) (n:Nat) (_hn:n≤l.length) (hn2:n<(l.insertIdx n x).length),(l.insertIdx n x).get ⟨n,hn2⟩=x := by
  intro α l x n hn hn2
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
  exact insertIdxReadSelfPA unshift leUnshift l x n hn hn2

theorem scopeExact_insertidx_d9aa37f7ddc32747 : ∀ {α:Type u} (l:List α) (x:α) (n k:Nat) (hk:n+k<l.length) (hk2:n+k+1<(l.insertIdx n x).length),(l.insertIdx n x).get ⟨n+k+1,hk2⟩=l.get ⟨n+k,hk⟩ := by
  intro α l x n k hk hk2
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
  exact insertIdxReadAfterPA unshift l x n k hk hk2

theorem scopeExact_insertidx_461f8dead24a5137 : ∀ {α:Type u} (l:List α) (x:α) (n k:Nat) (hk:n+k<l.length) (hk2:n+k+1<(l.insertIdx n x).length),(l.insertIdx n x).get ⟨n+k+1,hk2⟩=l.get ⟨n+k,hk⟩ := by
  intro α l x n k hk hk2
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
  exact insertIdxReadAfterPA unshift l x n k hk hk2

theorem scopeExact_insertidx_0605d03d4dfd5ff5 : ∀ {α:Type u} (n:Nat) (x:α),Function.Injective (fun l:List α=>l.insertIdx n x) := by
  intro α n x l r e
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
  have he:=(eraseIdxInsertSelfCF l n x).symm.trans ((congrArg (fun s:List α=>s.eraseIdx n) e).trans (eraseIdxInsertSelfCF r n x))
  exact basicExtGetPA shift zero l r (congrArg List.length he) (fun i hi hj=>basicGetEqualCF _ _ he i hi hj)

theorem scopeExact_insertidx_23276de4bd27dbc6 : ∀ {α:Type u} (l:List α) (x:α) (i j:Nat),i≤j→(l.insertIdx j x).take i=l.take i := by
  intro α l x i j h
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
  exact insertIdxTakePA leUnshift l x i j h

theorem scopeExact_insertidx_5b766a905c61019a : ∀ {α:Type u} (l:List α) (i j:Nat),i≤j→(l.eraseIdx j).take i=l.take i := by
  intro α l i j h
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
  exact eraseIdxTakePA leUnshift l i j h

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_insertidx_4bcf7de252b0769a
#print axioms Peanlib.ScopeListSum.scopeExact_insertidx_634a6807d8e53d5e
#print axioms Peanlib.ScopeListSum.scopeExact_insertidx_b54fee16011e8ae4
#print axioms Peanlib.ScopeListSum.scopeExact_insertidx_780d3c738937d0c9
#print axioms Peanlib.ScopeListSum.scopeExact_insertidx_ea35866cd26ab47e
#print axioms Peanlib.ScopeListSum.scopeExact_insertidx_1cf284ea35eebe64
#print axioms Peanlib.ScopeListSum.scopeExact_insertidx_1c5e5fa2f1998490
#print axioms Peanlib.ScopeListSum.scopeExact_insertidx_2e5d481393149167
#print axioms Peanlib.ScopeListSum.scopeExact_insertidx_6085df0d702c8b20
#print axioms Peanlib.ScopeListSum.scopeExact_insertidx_3c0a14ee8a83d8bc
#print axioms Peanlib.ScopeListSum.scopeExact_insertidx_4337f72cc0533885
#print axioms Peanlib.ScopeListSum.scopeExact_insertidx_5f452796a2563e26
#print axioms Peanlib.ScopeListSum.scopeExact_insertidx_d9aa37f7ddc32747
#print axioms Peanlib.ScopeListSum.scopeExact_insertidx_461f8dead24a5137
#print axioms Peanlib.ScopeListSum.scopeExact_insertidx_0605d03d4dfd5ff5
#print axioms Peanlib.ScopeListSum.scopeExact_insertidx_23276de4bd27dbc6
#print axioms Peanlib.ScopeListSum.scopeExact_insertidx_5b766a905c61019a

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.sublist_insertIdx
  let proof := `Peanlib.ScopeListSum.scopeExact_insertidx_4bcf7de252b0769a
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
#print axioms Peanlib.ScopeListSum.scopeExact_insertidx_4bcf7de252b0769a

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.subset_insertIdx
  let proof := `Peanlib.ScopeListSum.scopeExact_insertidx_634a6807d8e53d5e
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
#print axioms Peanlib.ScopeListSum.scopeExact_insertidx_634a6807d8e53d5e

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.insertIdx_eraseIdx_self
  let proof := `Peanlib.ScopeListSum.scopeExact_insertidx_b54fee16011e8ae4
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
#print axioms Peanlib.ScopeListSum.scopeExact_insertidx_b54fee16011e8ae4

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.insertIdx_eraseIdx_getElem
  let proof := `Peanlib.ScopeListSum.scopeExact_insertidx_780d3c738937d0c9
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
#print axioms Peanlib.ScopeListSum.scopeExact_insertidx_780d3c738937d0c9

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.eq_or_mem_of_mem_insertIdx
  let proof := `Peanlib.ScopeListSum.scopeExact_insertidx_ea35866cd26ab47e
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
#print axioms Peanlib.ScopeListSum.scopeExact_insertidx_ea35866cd26ab47e

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.insertIdx_subset_cons
  let proof := `Peanlib.ScopeListSum.scopeExact_insertidx_1cf284ea35eebe64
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
#print axioms Peanlib.ScopeListSum.scopeExact_insertidx_1cf284ea35eebe64

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.insertIdx_pmap
  let proof := `Peanlib.ScopeListSum.scopeExact_insertidx_1c5e5fa2f1998490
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
#print axioms Peanlib.ScopeListSum.scopeExact_insertidx_1c5e5fa2f1998490

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.map_insertIdx
  let proof := `Peanlib.ScopeListSum.scopeExact_insertidx_2e5d481393149167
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
#print axioms Peanlib.ScopeListSum.scopeExact_insertidx_2e5d481393149167

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.eraseIdx_pmap
  let proof := `Peanlib.ScopeListSum.scopeExact_insertidx_6085df0d702c8b20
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
#print axioms Peanlib.ScopeListSum.scopeExact_insertidx_6085df0d702c8b20

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.eraseIdx_map
  let proof := `Peanlib.ScopeListSum.scopeExact_insertidx_3c0a14ee8a83d8bc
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
#print axioms Peanlib.ScopeListSum.scopeExact_insertidx_3c0a14ee8a83d8bc

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.get_insertIdx_of_lt
  let proof := `Peanlib.ScopeListSum.scopeExact_insertidx_4337f72cc0533885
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
#print axioms Peanlib.ScopeListSum.scopeExact_insertidx_4337f72cc0533885

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.get_insertIdx_self
  let proof := `Peanlib.ScopeListSum.scopeExact_insertidx_5f452796a2563e26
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
#print axioms Peanlib.ScopeListSum.scopeExact_insertidx_5f452796a2563e26

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.getElem_insertIdx_add_succ
  let proof := `Peanlib.ScopeListSum.scopeExact_insertidx_d9aa37f7ddc32747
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
#print axioms Peanlib.ScopeListSum.scopeExact_insertidx_d9aa37f7ddc32747

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.get_insertIdx_add_succ
  let proof := `Peanlib.ScopeListSum.scopeExact_insertidx_461f8dead24a5137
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
#print axioms Peanlib.ScopeListSum.scopeExact_insertidx_461f8dead24a5137

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.insertIdx_injective
  let proof := `Peanlib.ScopeListSum.scopeExact_insertidx_0605d03d4dfd5ff5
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
#print axioms Peanlib.ScopeListSum.scopeExact_insertidx_0605d03d4dfd5ff5

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.take_insertIdx_eq_take_of_le
  let proof := `Peanlib.ScopeListSum.scopeExact_insertidx_23276de4bd27dbc6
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
#print axioms Peanlib.ScopeListSum.scopeExact_insertidx_23276de4bd27dbc6

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.take_eraseIdx_eq_take_of_le
  let proof := `Peanlib.ScopeListSum.scopeExact_insertidx_5b766a905c61019a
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
#print axioms Peanlib.ScopeListSum.scopeExact_insertidx_5b766a905c61019a
