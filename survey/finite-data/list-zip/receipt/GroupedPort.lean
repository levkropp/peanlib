import Lean.Util.CollectAxioms
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Zip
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
theorem splitFuel (m : Nat) (hm : 0<m) (fuel n : Nat) (hn : n<fuel) :
    m * Nat.div.go m hm fuel n hn + Nat.modCore.go m hm fuel n hn = n := by
  induction fuel generalizing n with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ k ih =>
    rw [Nat.div.go,Nat.modCore.go]
    by_cases h : m≤n
    · rw [dif_pos h,dif_pos h,Nat.mul_succ,Nat.add_comm (_ * _),Nat.add_assoc]
      exact (congrArg (fun r => m+r) (ih _ (Nat.div_rec_fuel_lemma hm h hn))).trans (addSub h)
    · rw [dif_neg h,dif_neg h]; exact Nat.zero_add _

theorem splitCore {m : Nat} (hm : 0<m) (n : Nat) : m*(n/m)+Nat.modCore n m=n := by
  change m*Nat.div n m+Nat.modCore n m=n
  unfold Nat.div Nat.modCore
  rw [dif_pos hm,dif_pos hm]
  exact splitFuel m hm _ n _

theorem remSmall {m n : Nat} (h : n<m) : Nat.modCore n m=n := by
  have hm : 0<m := Nat.lt_of_le_of_lt (Nat.zero_le n) h
  unfold Nat.modCore
  rw [dif_pos hm,Nat.modCore.go,dif_neg (Nat.not_le_of_lt h)]

theorem splitNat {m : Nat} (hm : 0<m) (n : Nat) : m*(n/m)+n%m=n := by
  have e : n%m=Nat.modCore n m := by
    cases n with
    | zero => exact (remSmall hm).symm
    | succ n =>
      change (if m≤n.succ then Nat.modCore n.succ m else n.succ)=_
      by_cases h : m≤n.succ
      · exact if_pos h
      · exact (if_neg h).trans (remSmall (Nat.lt_of_not_ge h)).symm
  exact (congrArg (fun r => m*(n/m)+r) e).trans (splitCore hm n)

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

namespace Peanlib.ScopeListSum
universe u v w z t
-- Pinned zipWith3 and singleton-specialized Forall use sparse constructor
-- matches. Clone the exact recursor structure with the clean bit guard.
abbrev zipNoConsBit {α:Type u} (l:List α) : Prop := cleanLand 1 (Nat.shiftRight 2 l.ctorIdx)≠1
abbrev zipNoNilBit {α:Type u} (l:List α) : Prop := cleanLand 1 (Nat.shiftRight 1 l.ctorIdx)≠1
theorem zipNoConsNil {α:Type u} : zipNoConsBit ([]:List α) := by
  change cleanLand 1 2≠1
  decide
theorem zipNoNilCons {α:Type u} (a:α) (l:List α) : zipNoNilBit (a::l) := by
  change (0:Nat)≠1
  exact fun h=>Nat.noConfusion h
def zipSparseConsCF {α:Type u} {motive:List α → Sort v} (l:List α) (yes:∀ a tail,motive (a::tail)) (no:zipNoConsBit l → motive l) : motive l :=
  List.rec (motive:=fun t=>(zipNoConsBit t → motive t) → motive t) (fun h=>h zipNoConsNil) (fun a tail _ _=>yes a tail) l no
def zipSparseNilCF {α:Type u} {motive:List α → Sort v} (l:List α) (yes:motive []) (no:zipNoNilBit l → motive l) : motive l :=
  List.rec (motive:=fun t=>(zipNoNilBit t → motive t) → motive t) (fun _=>yes) (fun a tail _ h=>h (zipNoNilCons a tail)) l no
def zip3MatchCF {α:Type u} {β:Type v} {γ:Type w} (motive:List α → List β → List γ → Sort z) (l:List α) (r:List β) (s:List γ)
    (yes:∀ a l b r c s,motive (a::l) (b::r) (c::s)) (no:∀ l r s,motive l r s) : motive l r s :=
  zipSparseConsCF (motive:=fun l=>motive l r s) l
    (fun a l=>zipSparseConsCF (motive:=fun r=>motive (a::l) r s) r (fun b r=>
      zipSparseConsCF (motive:=fun s=>motive (a::l) (b::r) s) s (fun c s=>yes a l b r c s) (fun _=>no (a::l) (b::r) s))
      (fun _=>no (a::l) r s))
    (fun _=>no l r s)
abbrev zip3Below {α:Type u} (β:Type v) (γ:Type w) (δ:Type z) (l:List α) := List.below (motive:=fun _ : List α=>List β → List γ → List δ) l
def zip3Body {α:Type u} {β:Type v} {γ:Type w} {δ:Type z} (f:α → β → γ → δ) (l:List α) (b:zip3Below β γ δ l) (r:List β) (s:List γ) : List δ :=
  (zip3MatchCF (fun l _r _s=>zip3Below β γ δ l → List δ) l r s
    (fun a _l b r c s rec=>f a b c::rec.1 r s)
    (fun _ _ _ _=>[])) b
def zip3CF {α:Type u} {β:Type v} {γ:Type w} {δ:Type z} (f:α → β → γ → δ) (l:List α) (r:List β) (s:List γ) : List δ :=
  List.brecOn (motive:=fun _ :List α=>List β → List γ → List δ) l (zip3Body f) r s
def zipForallMatchCF {α:Type u} (motive:List α → Sort v) (l:List α)
    (nil:Unit → motive []) (single:∀ a,motive [a]) (cons:∀ a l,motive (a::l)) : motive l :=
  List.casesOn l (nil ()) (fun a tail=>zipSparseNilCF (motive:=fun tail=>motive (a::tail)) tail (single a) (fun _=>cons a tail))
abbrev zipForallBelow {α:Type u} (l:List α) := List.below (motive:=fun _ :List α=>Prop) l
def zipForallBodyCF {α:Type u} (p:α → Prop) (l:List α) (b:zipForallBelow l) : Prop :=
  (zipForallMatchCF (fun l=>zipForallBelow l → Prop) l (fun _ _=>True) (fun x _=>p x) (fun x _ b=>p x∧b.1)) b
def zipForallCF {α:Type u} (p:α → Prop) (l:List α) : Prop :=
  List.brecOn (motive:=fun _ :List α=>Prop) l (zipForallBodyCF p)
theorem zipForallConsCF {α:Type u} (p:α → Prop) (a:α) (l:List α) : zipForallCF p (a::l)↔p a∧zipForallCF p l := by
  cases l with
  | nil=>exact ⟨fun h=>⟨h,True.intro⟩,fun h=>h.1⟩
  | cons b l=>exact Iff.rfl
theorem zipUnzipBoundPA {α:Type u} {β:Type v} (unshift:VecUnshift) (n:Nat) :
    ∀ l:List (α×β),l.length<n → List.zip l.unzip.1 l.unzip.2=l := by
  induction n with
  | zero=>intro l h;exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih=>
    intro l h
    cases l with
    | nil=>rfl
    | cons a l=>
      obtain ⟨a,b⟩:=a
      have hl:l.length<n:=(nLtIff _ _).mp (unshift n l.length ((nLtIff _ _).mpr h))
      exact congrArg (List.cons (a,b)) (ih l hl)
theorem zipUnzipPA {α:Type u} {β:Type v} (unshift:VecUnshift) (l:List (α×β)) :
    List.zip l.unzip.1 l.unzip.2=l := zipUnzipBoundPA unshift (l.length+1) l (Nat.lt_succ_self _)
theorem zipSwapBoundPA {α:Type u} {β:Type v} (unshift:VecUnshift) (n:Nat) :
    ∀ (l:List α) (r:List β),l.length<n → (l.zip r).map Prod.swap=r.zip l := by
  induction n with
  | zero=>intro l r h;exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih=>
    intro l r h
    cases l with
    | nil=>cases r <;> rfl
    | cons a l=>
      cases r with
      | nil=>rfl
      | cons b r=>exact congrArg (List.cons (b,a)) (ih l r ((nLtIff _ _).mp (unshift n l.length ((nLtIff _ _).mpr h))))
theorem zipSwapPA {α:Type u} {β:Type v} (unshift:VecUnshift) (l:List α) (r:List β) :
    (l.zip r).map Prod.swap=r.zip l := zipSwapBoundPA unshift (l.length+1) l r (Nat.lt_succ_self _)
theorem unzipSwapBoundPA {α:Type u} {β:Type v} (unshift:VecUnshift) (n:Nat) :
    ∀ l:List (α×β),l.length<n → (l.map Prod.swap).unzip=l.unzip.swap := by
  induction n with
  | zero=>intro l h;exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih=>
    intro l h
    cases l with
    | nil=>rfl
    | cons a l=>
      obtain ⟨a,b⟩:=a
      have hl:l.length<n:=(nLtIff _ _).mp (unshift n l.length ((nLtIff _ _).mpr h))
      exact congrArg (fun r:List β×List α=>(b::r.1,a::r.2)) (ih l hl)
theorem unzipSwapPA {α:Type u} {β:Type v} (unshift:VecUnshift) (l:List (α×β)) :
    (l.map Prod.swap).unzip=l.unzip.swap := unzipSwapBoundPA unshift (l.length+1) l (Nat.lt_succ_self _)
theorem zipForallBoundPA {α:Type u} {β:Type v} {γ:Type w} (unshift:VecUnshift) (n:Nat) (f:α → β → γ) (p:γ → Prop) :
    ∀ (l:List α) (r:List β),l.length<n → l.length=r.length → (zipForallCF p (List.zipWith f l r)↔List.Forall₂ (fun a b=>p (f a b)) l r) := by
  induction n with
  | zero=>intro l r h e;exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih=>
    intro l r h e
    cases l with
    | nil=>
      cases r with
      | nil=>exact ⟨fun _=>List.Forall₂.nil,fun _=>True.intro⟩
      | cons b r=>exact False.elim (Nat.noConfusion e)
    | cons a l=>
      cases r with
      | nil=>exact False.elim (Nat.noConfusion e)
      | cons b r=>
        have hl:l.length<n:=(nLtIff _ _).mp (unshift n l.length ((nLtIff _ _).mpr h))
        have eqr:l.length=r.length:=Nat.succ.inj e
        have h:=ih l r hl eqr
        constructor
        · intro g
          have e:=(zipForallConsCF p (f a b) (List.zipWith f l r)).mp g
          exact List.Forall₂.cons e.1 (h.mp e.2)
        · intro g
          cases g with
          | cons g q=>exact (zipForallConsCF p (f a b) (List.zipWith f l r)).mpr ⟨g,h.mpr q⟩
theorem zipForallPA {α:Type u} {β:Type v} {γ:Type w} (unshift:VecUnshift) (f:α → β → γ) (p:γ → Prop) (l:List α) (r:List β) (e:l.length=r.length) :
    zipForallCF p (List.zipWith f l r)↔List.Forall₂ (fun a b=>p (f a b)) l r := zipForallBoundPA unshift (l.length+1) f p l r (Nat.lt_succ_self _) e
theorem zipCongrBoundPA {α:Type u} {β:Type v} {γ:Type w} (unshift:VecUnshift) (n:Nat) (f g:α → β → γ) :
    ∀ (l:List α) (r:List β),l.length<n → List.Forall₂ (fun a b=>f a b=g a b) l r → List.zipWith f l r=List.zipWith g l r := by
  induction n with
  | zero=>intro l r h g;exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih=>
    intro l r h q
    cases q with
    | nil=>rfl
    | cons e q=>
      have hl:= (nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr h))
      exact congrArg₂ List.cons e (ih _ _ hl q)
theorem zipCongrPA {α:Type u} {β:Type v} {γ:Type w} (unshift:VecUnshift) (f g:α → β → γ) (l:List α) (r:List β)
    (h:List.Forall₂ (fun a b=>f a b=g a b) l r) : List.zipWith f l r=List.zipWith g l r :=
  zipCongrBoundPA unshift (l.length+1) f g l r (Nat.lt_succ_self _) h
theorem zipLeftBoundPA {α:Type u} {β:Type v} {γ:Type w} {δ:Type z} {ε:Type t} (unshift:VecUnshift) (n:Nat) (f:δ → γ → ε) (g:α → β → δ) :
    ∀ (l:List α) (r:List β) (s:List γ),l.length<n → List.zipWith f (List.zipWith g l r) s=zip3CF (fun a b c=>f (g a b) c) l r s := by
  induction n with
  | zero=>intro l r s h;exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih=>
    intro l r s h
    cases l with
    | nil=>rfl
    | cons a l=>cases r with
      | nil=>rfl
      | cons b r=>cases s with
        | nil=>rfl
        | cons c s=>exact congrArg (List.cons (f (g a b) c)) (ih l r s ((nLtIff _ _).mp (unshift n l.length ((nLtIff _ _).mpr h))))
theorem zipRightBoundPA {α:Type u} {β:Type v} {γ:Type w} {δ:Type z} {ε:Type t} (unshift:VecUnshift) (n:Nat) (f:α → δ → ε) (g:β → γ → δ) :
    ∀ (l:List α) (r:List β) (s:List γ),l.length<n → List.zipWith f l (List.zipWith g r s)=zip3CF (fun a b c=>f a (g b c)) l r s := by
  induction n with
  | zero=>intro l r s h;exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih=>
    intro l r s h
    cases l with
    | nil=>rfl
    | cons a l=>cases r with
      | nil=>rfl
      | cons b r=>cases s with
        | nil=>rfl
        | cons c s=>exact congrArg (List.cons (f a (g b c))) (ih l r s ((nLtIff _ _).mp (unshift n l.length ((nLtIff _ _).mpr h))))
theorem zipSameLeftBoundPA {α:Type u} {β:Type v} {γ:Type w} (unshift:VecUnshift) (n:Nat) (f:α → α → β → γ) :
    ∀ (l:List α) (r:List β),l.length<n → zip3CF f l l r=List.zipWith (fun a b=>f a a b) l r := by
  induction n with
  | zero=>intro l r h;exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih=>
    intro l r h
    cases l with
    | nil=>rfl
    | cons a l=>cases r with
      | nil=>rfl
      | cons b r=>exact congrArg (List.cons (f a a b)) (ih l r ((nLtIff _ _).mp (unshift n l.length ((nLtIff _ _).mpr h))))
theorem zipSameMidBoundPA {α:Type u} {β:Type v} {γ:Type w} (unshift:VecUnshift) (n:Nat) (f:α → β → α → γ) :
    ∀ (l:List α) (r:List β),l.length<n → zip3CF f l r l=List.zipWith (fun a b=>f a b a) l r := by
  induction n with
  | zero=>intro l r h;exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih=>
    intro l r h
    cases l with
    | nil=>rfl
    | cons a l=>cases r with
      | nil=>rfl
      | cons b r=>exact congrArg (List.cons (f a b a)) (ih l r ((nLtIff _ _).mp (unshift n l.length ((nLtIff _ _).mpr h))))
theorem zipSameRightBoundPA {α:Type u} {β:Type v} {γ:Type w} (unshift:VecUnshift) (n:Nat) (f:α → β → β → γ) :
    ∀ (l:List α) (r:List β),l.length<n → zip3CF f l r r=List.zipWith (fun a b=>f a b b) l r := by
  induction n with
  | zero=>intro l r h;exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih=>
    intro l r h
    cases l with
    | nil=>rfl
    | cons a l=>cases r with
      | nil=>rfl
      | cons b r=>exact congrArg (List.cons (f a b b)) (ih l r ((nLtIff _ _).mp (unshift n l.length ((nLtIff _ _).mpr h))))
theorem zipSymmBoundPA {α:Type u} {β:Type v} (unshift:VecUnshift) (n:Nat) (f:α → α → β) [IsSymmOp f] :
    ∀ (l r:List α),l.length<n → List.zipWith f l r=List.zipWith f r l := by
  induction n with
  | zero=>intro l r h;exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih=>
    intro l r h
    cases l with
    | nil=>cases r <;> rfl
    | cons a l=>cases r with
      | nil=>rfl
      | cons b r=>exact congrArg₂ List.cons (IsSymmOp.symm_op (op:=f) a b) (ih l r ((nLtIff _ _).mp (unshift n l.length ((nLtIff _ _).mpr h))))
end Peanlib.ScopeListSum

universe u v w z t

namespace Peanlib.ScopeListSum
theorem scopeExact_zip_7d5dd94eeb58d9d5 : ∀ {α:Type u} {β:Type v},Function.RightInverse (List.unzip : List (α×β)→List α×List β) (Function.uncurry List.zip) := by
  intro α β l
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
  exact zipUnzipPA unshift l

theorem scopeExact_zip_5302efa796fdae3a : ∀ {α:Type u} {β:Type v} (l:List α) (r:List β),(l.zip r).map Prod.swap=r.zip l := by
  intro α β l r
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
  exact zipSwapPA unshift l r

theorem scopeExact_zip_9f16fe84036ce737 : ∀ {α:Type u} {β:Type v} {γ:Type w} {f:α→β→γ} {p:γ→Prop} {l:List α} {r:List β},l.length=r.length→(zipForallCF p (List.zipWith f l r)↔List.Forall₂ (fun a b=>p (f a b)) l r) := by
  intro α β γ f p l r h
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
  exact zipForallPA unshift f p l r h

theorem scopeExact_zip_3ca2960cc86f1d07 : ∀ {α:Type u} {β:Type v} (l:List (α×β)),(l.map Prod.swap).unzip=l.unzip.swap := by
  intro α β l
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
  exact unzipSwapPA unshift l

theorem scopeExact_zip_9a517025532ad21d : ∀ {α:Type u} {β:Type v} {γ:Type w} (f g:α→β→γ) (l:List α) (r:List β),List.Forall₂ (fun a b=>f a b=g a b) l r→List.zipWith f l r=List.zipWith g l r := by
  intro α β γ f g l r h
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
  exact zipCongrPA unshift f g l r h

theorem scopeExact_zip_a84539c2cd36e252 : ∀ {α:Type u} {β:Type v} {γ:Type w} {δ:Type z} {ε:Type t} (f:δ→γ→ε) (g:α→β→δ) (l:List α) (r:List β) (s:List γ),List.zipWith f (List.zipWith g l r) s=zip3CF (fun a b c=>f (g a b) c) l r s := by
  intro α β γ δ ε f g l r s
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
  exact zipLeftBoundPA unshift (l.length+1) f g l r s (Nat.lt_succ_self _)

theorem scopeExact_zip_739e85992363bf7e : ∀ {α:Type u} {β:Type v} {γ:Type w} {δ:Type z} {ε:Type t} (f:α→δ→ε) (g:β→γ→δ) (l:List α) (r:List β) (s:List γ),List.zipWith f l (List.zipWith g r s)=zip3CF (fun a b c=>f a (g b c)) l r s := by
  intro α β γ δ ε f g l r s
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
  exact zipRightBoundPA unshift (l.length+1) f g l r s (Nat.lt_succ_self _)

theorem scopeExact_zip_10371df205be8cae : ∀ {α:Type u} {β:Type v} {γ:Type w} (f:α→α→β→γ) (l:List α) (r:List β),zip3CF f l l r=List.zipWith (fun a b=>f a a b) l r := by
  intro α β γ f l r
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
  exact zipSameLeftBoundPA unshift (l.length+1) f l r (Nat.lt_succ_self _)

theorem scopeExact_zip_a8731783be1b5fd9 : ∀ {α:Type u} {β:Type v} {γ:Type w} (f:α→β→α→γ) (l:List α) (r:List β),zip3CF f l r l=List.zipWith (fun a b=>f a b a) l r := by
  intro α β γ f l r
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
  exact zipSameMidBoundPA unshift (l.length+1) f l r (Nat.lt_succ_self _)

theorem scopeExact_zip_71a659f5775ec791 : ∀ {α:Type u} {β:Type v} {γ:Type w} (f:α→β→β→γ) (l:List α) (r:List β),zip3CF f l r r=List.zipWith (fun a b=>f a b b) l r := by
  intro α β γ f l r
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
  exact zipSameRightBoundPA unshift (l.length+1) f l r (Nat.lt_succ_self _)

theorem scopeExact_zip_7b53cf7c9d67df99 : ∀ {α:Type u} {β:Type v} (f:α→α→β) [IsSymmOp f],IsSymmOp (List.zipWith f) := by
  intro α β f inst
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
  exact ⟨fun l r=>zipSymmBoundPA unshift (l.length+1) f l r (Nat.lt_succ_self _)⟩

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_zip_7d5dd94eeb58d9d5
#print axioms Peanlib.ScopeListSum.scopeExact_zip_5302efa796fdae3a
#print axioms Peanlib.ScopeListSum.scopeExact_zip_9f16fe84036ce737
#print axioms Peanlib.ScopeListSum.scopeExact_zip_3ca2960cc86f1d07
#print axioms Peanlib.ScopeListSum.scopeExact_zip_9a517025532ad21d
#print axioms Peanlib.ScopeListSum.scopeExact_zip_a84539c2cd36e252
#print axioms Peanlib.ScopeListSum.scopeExact_zip_739e85992363bf7e
#print axioms Peanlib.ScopeListSum.scopeExact_zip_10371df205be8cae
#print axioms Peanlib.ScopeListSum.scopeExact_zip_a8731783be1b5fd9
#print axioms Peanlib.ScopeListSum.scopeExact_zip_71a659f5775ec791
#print axioms Peanlib.ScopeListSum.scopeExact_zip_7b53cf7c9d67df99

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.rightInverse_unzip_zip
  let proof := `Peanlib.ScopeListSum.scopeExact_zip_7d5dd94eeb58d9d5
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
#print axioms Peanlib.ScopeListSum.scopeExact_zip_7d5dd94eeb58d9d5

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.zip_swap
  let proof := `Peanlib.ScopeListSum.scopeExact_zip_5302efa796fdae3a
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
#print axioms Peanlib.ScopeListSum.scopeExact_zip_5302efa796fdae3a

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.forall_zipWith
  let proof := `Peanlib.ScopeListSum.scopeExact_zip_9f16fe84036ce737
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
#print axioms Peanlib.ScopeListSum.scopeExact_zip_9f16fe84036ce737

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.unzip_swap
  let proof := `Peanlib.ScopeListSum.scopeExact_zip_3ca2960cc86f1d07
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
#print axioms Peanlib.ScopeListSum.scopeExact_zip_3ca2960cc86f1d07

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.zipWith_congr
  let proof := `Peanlib.ScopeListSum.scopeExact_zip_9a517025532ad21d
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
#print axioms Peanlib.ScopeListSum.scopeExact_zip_9a517025532ad21d

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.zipWith_zipWith_left
  let proof := `Peanlib.ScopeListSum.scopeExact_zip_a84539c2cd36e252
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
#print axioms Peanlib.ScopeListSum.scopeExact_zip_a84539c2cd36e252

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.zipWith_zipWith_right
  let proof := `Peanlib.ScopeListSum.scopeExact_zip_739e85992363bf7e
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
#print axioms Peanlib.ScopeListSum.scopeExact_zip_739e85992363bf7e

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.zipWith3_same_left
  let proof := `Peanlib.ScopeListSum.scopeExact_zip_10371df205be8cae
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
#print axioms Peanlib.ScopeListSum.scopeExact_zip_10371df205be8cae

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.zipWith3_same_mid
  let proof := `Peanlib.ScopeListSum.scopeExact_zip_a8731783be1b5fd9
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
#print axioms Peanlib.ScopeListSum.scopeExact_zip_a8731783be1b5fd9

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.zipWith3_same_right
  let proof := `Peanlib.ScopeListSum.scopeExact_zip_71a659f5775ec791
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
#print axioms Peanlib.ScopeListSum.scopeExact_zip_71a659f5775ec791

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.instIsSymmOpZipWith
  let proof := `Peanlib.ScopeListSum.scopeExact_zip_7b53cf7c9d67df99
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
#print axioms Peanlib.ScopeListSum.scopeExact_zip_7b53cf7c9d67df99
