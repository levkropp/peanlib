import Lean.Util.CollectAxioms
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.SplitBy
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Map2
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
universe u v
theorem flattenSubAppendCF {α:Type u} {l t r s:List α} (p:l.Sublist r) (q:t.Sublist s) : (l++t).Sublist (r++s) := by
  induction p with
  | slnil=>exact q
  | cons a p ih=>exact List.Sublist.cons a ih
  | cons_cons a p ih=>exact List.Sublist.cons_cons a ih
theorem flattenSubCF {α:Type u} {l r:List (List α)} (h:l.Sublist r) : l.flatten.Sublist r.flatten := by
  induction h with
  | slnil=>exact List.Sublist.slnil
  | cons a h ih=>exact flattenSubAppendCF (basicNilSubCF a) ih
  | cons_cons a h ih=>exact flattenSubAppendCF (List.Sublist.refl a) ih
theorem flattenSubPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {l r:List (List α)} (h:l.Sublist r) : l.flatten.Sublist r.flatten :=
  basicEmbedToSubPA shift unshift zero _ _ (basicSubToEmbedPA shift unshift zero (flattenSubCF h))
theorem flattenMapCF {α:Type u} {β:Type v} (f:α → List β) (l:List α) : (l.map f).flatten=l.flatMap f := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (fun t=>f a++t) ih
theorem flattenSubMapCF {α:Type u} {β:Type v} (f:α → β) {l r:List α} (h:l.Sublist r) : (l.map f).Sublist (r.map f) := by
  induction h with
  | slnil=>exact List.Sublist.slnil
  | cons a h ih=>exact List.Sublist.cons (f a) ih
  | cons_cons a h ih=>exact List.Sublist.cons_cons (f a) ih
theorem flattenFlatMapSubPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α → List β) {l r:List α} (h:l.Sublist r) :
    (l.flatMap f).Sublist (r.flatMap f) := by
  have e:=flattenSubPA shift unshift zero (flattenSubMapCF f h)
  rw [flattenMapCF,flattenMapCF] at e
  exact e
theorem flattenFlatMapRightPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (f g:α → List β)
    (h:∀ a∈l,(f a).Sublist (g a)) : (l.flatMap f).Sublist (l.flatMap g) := by
  induction l with
  | nil=>exact List.Sublist.slnil
  | cons a l ih=>
    exact flattenSubAppendCF (h a ((basicConsMemPA shift unshift zero a a l).mpr (Or.inl rfl))) (ih (fun b hb=>h b ((basicConsMemPA shift unshift zero b a l).mpr (Or.inr hb))))
theorem flattenDropTakePA {α:Type u} (unshift:VecUnshift) (l:List α) (i:Nat) (h:i<l.length) : (l.take (i+1)).drop i=[l.get ⟨i,h⟩] := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>
    cases i with
    | zero=>rfl
    | succ i=>exact ih i ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr h)))
theorem flattenAppendMapPA {α:Type u} (shift:VecShift) (zero:VecZero) (L:List (List α)) (x:List α) :
    x++(L.map (fun y=>y++x)).flatten=(L.map (fun y=>x++y)).flatten++x := by
  induction L with
  | nil=>exact basicAppendNilRightPA shift zero x
  | cons a L ih=>
    change x++((a++x)++(L.map (fun y=>y++x)).flatten)=((x++a)++(L.map (fun y=>x++y)).flatten)++x
    calc
      x++((a++x)++(L.map (fun y=>y++x)).flatten) = (x++a)++(x++(L.map (fun y=>y++x)).flatten) := by
        rw [basicAppendAssocPA shift zero a x,←basicAppendAssocPA shift zero x a]
      _ = (x++a)++((L.map (fun y=>x++y)).flatten++x) := congrArg (List.append (x++a)) ih
      _ = ((x++a)++(L.map (fun y=>x++y)).flatten)++x := (basicAppendAssocPA shift zero _ _ _).symm
theorem flattenOuterNeCF {α:Type u} (l:List (List α)) (h:l.flatten≠[]) : l≠[] :=
  fun eq=>h (congrArg List.flatten eq)
theorem flattenHeadNECF {α:Type u} (l:List (List α)) (hl:l≠[]) (h:(l.head hl)≠[]) : l.flatten≠[] := by
  cases l with
  | nil=>exact False.elim (hl rfl)
  | cons a l=>exact splitAppendLeftNeCF a l.flatten h
theorem flattenLastNECF {α:Type u} (l:List (List α)) (hl:l≠[]) (h:(l.getLast hl)≠[]) : l.flatten≠[] := by
  induction l with
  | nil=>exact False.elim (hl rfl)
  | cons a l ih=>
    cases l with
    | nil=>exact splitAppendLeftNeCF a [] h
    | cons b l=>exact splitAppendNeCF a (b::l).flatten (ih (fun e=>nomatch e) h)
theorem flattenHeadPA {α:Type u} (_shift:VecShift) (_unshift:VecUnshift) (zero:VecZero) (l:List (List α)) (hl:l≠[]) (h:(l.head hl)≠[]) :
    (l.head hl).head h=l.flatten.head (flattenHeadNECF l hl h) := by
  cases l with
  | nil=>exact False.elim (hl rfl)
  | cons a l=>
    cases a with
    | nil=>exact False.elim (h rfl)
    | cons b a=>
      have he:(b::a++l.flatten).head (flattenHeadNECF ((b::a)::l) hl h)=(b::a++l.flatten).get ⟨0,(nLtIff _ _).mp (zero _)⟩:=basicHeadReadPA zero _ _
      exact he.symm
theorem flattenLastPA {α:Type u} (shift:VecShift) (_unshift:VecUnshift) (zero:VecZero) (l:List (List α)) (hl:l≠[]) (h:(l.getLast hl)≠[]) :
    (l.getLast hl).getLast h=l.flatten.getLast (flattenLastNECF l hl h) := by
  induction l with
  | nil=>exact False.elim (hl rfl)
  | cons a l ih=>
    cases l with
    | nil=>
      change a.getLast h=(a++[]).getLast _
      have e:a=a++[]:=(basicAppendNilRightPA shift zero a).symm
      have eh:∀ (x y:List α),x=y → ∀ hx:x≠[],∀ hy:y≠[],x.getLast hx=y.getLast hy:=by intro x y e;cases e;intro _ _;rfl
      exact eh _ _ e _ _
    | cons b l=>
      exact (ih (fun e=>nomatch e) h).trans (splitLastAppendCF a (b::l).flatten (flattenLastNECF (b::l) (fun e=>nomatch e) h)).symm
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

namespace Peanlib.ScopeListSum
open Peanlib.ListPermRecClean
universe u
-- Constructive distinguished-occurrence cancellation, following Init/Data/List/Perm.lean
-- (Apache-2.0), replacing its proposition rewrites and subset inference by indexed PA witnesses.
theorem permInvPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) {a:α} {l1 l2 r1 r2:List α} :
    (l1++a::r1).Perm (l2++a::r2)  →  (l1++r1).Perm (l2++r2) := by
  suffices ∀ s1 s2 (_:s1.Perm s2) {l1 l2 r1 r2:List α}, l1++a::r1=s1  →  l2++a::r2=s2  →  (l1++r1).Perm (l2++r2) from (this _ _ · rfl rfl)
  intro s1 s2 p
  induction p using List.Perm.recOnSwap' with intro l1 l2 r1 r2 e1 e2
  | nil=>cases l1 <;> cases e1
  | cons x p IH=>
    cases l1 <;> cases l2 <;> dsimp at e1 e2 <;> injections <;> subst_vars
    · exact p
    · exact p.trans List.perm_middle
    · exact List.perm_middle.symm.trans p
    · exact (IH rfl rfl).cons _
  | swap' x y p IH=>
    obtain _ | ⟨y,_ | ⟨z,l1⟩⟩:=l1
    <;> obtain _ | ⟨u,_ | ⟨v,l2⟩⟩:=l2
    <;> dsimp at e1 e2 <;> injections <;> subst_vars
    <;> try exact p.cons _
    · exact (p.trans List.perm_middle).cons u
    · exact ((p.trans List.perm_middle).cons _).trans (List.Perm.swap _ _ _)
    · exact (List.perm_middle.symm.trans p).cons y
    · exact (List.Perm.swap _ _ _).trans ((List.perm_middle.symm.trans p).cons u)
    · exact (IH rfl rfl).swap' _ _
  | trans p1 p2 IH1 IH2=>
    subst e1 e2
    have ha:a∈l1++a::r1:=(basicAppendMemPA shift unshift zero outside l1 (a::r1) a).mpr (Or.inr (List.Mem.head _))
    obtain ⟨l2,r2,rfl⟩:=List.append_of_mem (permMemPA shift unshift zero p1 a ha)
    exact (IH1 rfl rfl).trans (IH2 rfl rfl)
theorem permConsInvPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) {a:α} {l r:List α} (p:(a::l).Perm (a::r)) : l.Perm r :=
  permInvPA shift unshift zero outside (l1:=[]) (l2:=[]) p
theorem permLengthCF {α:Type u} {l r:List α} (p:l.Perm r) : l.length=r.length := by
  induction p with
  | nil=>rfl
  | cons a p ih=>exact congrArg Nat.succ ih
  | swap=>rfl
  | trans p1 p2 ih1 ih2=>exact ih1.trans ih2
theorem permNilEqCF {α:Type u} {l:List α} (p:l.Perm []) : l=[] := by
  have e:=permLengthCF p
  cases l with
  | nil=>rfl
  | cons a l=>nomatch e
theorem permMemberFromAuxCF {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (is l:List α)
    (H:l.Perm ([]++is) → (∃ ts':List α,ts'.Perm [] ∧ l=ts'++is) ∨ l∈permAuxCF is []) (p:l.Perm is) : l∈permCF is := by
  cases H p with
  | inl h=>
    obtain ⟨ts,h,e⟩:=h
    have ht:=permNilEqCF h
    subst ts
    exact (basicConsMemPA shift unshift zero l is _).mpr (Or.inl e)
  | inr h=>exact (basicConsMemPA shift unshift zero l is _).mpr (Or.inr h)
-- Induction over the efficient enumeration recursor, guided by the actual PA-indexed insertion membership.
theorem permAuxCompletePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (ts is:List α) :
    ∀ l,l.Perm (is++ts)  →  (∃ is':List α,is'.Perm is ∧ l=is'++ts) ∨ l∈permAuxCF ts is := by
  apply recCF (C:=fun ts is=>∀ l,l.Perm (is++ts)  →  (∃ is':List α,is'.Perm is ∧ l=is'++ts) ∨ l∈permAuxCF ts is)
  · intro is l p
    rw [rotAppendNil is] at p
    exact Or.inl ⟨l,p,(rotAppendNil l).symm⟩
  · intro t ts is IH1 IH2 l p
    cases IH1 l (p.trans List.perm_middle) with
    | inl h=>
      obtain ⟨is',p',e⟩:=h
      subst l
      have hm:t∈is':=permMemPA shift unshift zero p'.symm t (List.Mem.head _)
      obtain ⟨l1,l2,e⟩:=List.append_of_mem hm
      subst is'
      have p0:(l1++l2).Perm is:=permConsInvPA shift unshift zero outside (List.perm_middle.symm.trans p')
      cases l2 with
      | nil=>
        apply Or.inl
        have pp:l1.Perm is := (rotAppendNil l1) ▸ p0
        exact ⟨l1,pp,rotAppendAssoc l1 [t] ts⟩
      | cons a l2=>
        apply Or.inr
        rw [auxCons]
        apply (permAuxFoldMemPA shift unshift zero outside t ts _ _ _).mpr
        apply Or.inr
        exact ⟨l1,a::l2,permMemberFromAuxCF shift unshift zero is _ (IH2 _) p0,(fun h=>nomatch h),rfl⟩
    | inr h=>
      apply Or.inr
      rw [auxCons]
      exact (permAuxFoldMemPA shift unshift zero outside t ts _ _ l).mpr (Or.inl h)
theorem permCompletePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (q l:List α) (p:q.Perm l) : q∈permCF l :=
  permMemberFromAuxCF shift unshift zero l q (permAuxCompletePA shift unshift zero outside l [] q) p
theorem permMemIffPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (q l:List α) :
    q∈permCF l ↔ q.Perm l := ⟨permSoundPA shift unshift zero outside l q,permCompletePA shift unshift zero outside q l⟩
theorem permPairListCF {α:Type u} (a b:α) : permCF [a,b]=[[a,b],[b,a]] := by
  unfold permCF
  rw [auxCons]
  have en:permCF ([]:List α)=[[]]:=congrArg (List.cons []) (auxNil [])
  rw [en]
  change [a,b]::permAuxCF [b] [a]=_
  rw [auxCons,auxNil]
  have eo:permCF [a]=[[a]]:=by
    unfold permCF
    rw [auxCons,auxNil,en]
    rfl
  rw [eo]
  rfl
theorem permPairPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (a b:α) (l:List α) :
    l.Perm [a,b] ↔ l=[a,b] ∨ l=[b,a] := by
  apply (permMemIffPA shift unshift zero outside l [a,b]).symm.trans
  rw [permPairListCF]
  constructor
  · intro h
    cases (basicConsMemPA shift unshift zero l [a,b] _).mp h with
    | inl h=>exact Or.inl h
    | inr h=>exact Or.inr ((basicSingletonMemPA shift unshift zero l [b,a]).mp h)
  · intro h
    apply (basicConsMemPA shift unshift zero l [a,b] _).mpr
    cases h with
    | inl h=>exact Or.inl h
    | inr h=>exact Or.inr ((basicSingletonMemPA shift unshift zero l [b,a]).mpr h)
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u v
theorem permRelLenCF {α:Type u} {β:Type v} {R:α → β → Prop} {l:List α} {r:List β} (h:List.Forall₂ R l r) : l.length=r.length := by
  induction h with | nil=>rfl | cons _ _ ih=>exact congrArg Nat.succ ih
theorem permRelReadPA {α:Type u} {β:Type v} (unshift:VecUnshift) {R:α → β → Prop} {l:List α} {r:List β} (h:List.Forall₂ R l r) (i:Nat) (hi:i<l.length) (hj:i<r.length) : R (l.get ⟨i,hi⟩) (r.get ⟨i,hj⟩) := by
  induction h generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons hr h ih=>
    cases i with
    | zero=>exact hr
    | succ i=>exact ih i ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hi))) ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hj)))
theorem permRelBuildPA {α:Type u} {β:Type v} (shift:VecShift) (zero:VecZero) (R:α → β → Prop) (l:List α) (r:List β) (e:l.length=r.length)
    (h:∀ (i:Nat) (hi:i<l.length) (hj:i<r.length),R (l.get ⟨i,hi⟩) (r.get ⟨i,hj⟩)) : List.Forall₂ R l r := by
  induction l generalizing r with
  | nil=>cases r with | nil=>exact List.Forall₂.nil | cons b r=>nomatch e
  | cons a l ih=>
    cases r with
    | nil=>nomatch e
    | cons b r=>
      apply List.Forall₂.cons
      · exact h 0 ((nLtIff _ _).mp (zero _)) ((nLtIff _ _).mp (zero _))
      · apply ih r (Nat.succ.inj e)
        intro i hi hj
        exact h (i+1) ((nLtIff _ _).mp (shift _ _ ((nLtIff _ _).mpr hi))) ((nLtIff _ _).mp (shift _ _ ((nLtIff _ _).mpr hj)))
theorem permRelConsPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {R:α → β → Prop} {a:α} {b:β} {l:List α} {r:List β}
    (h:R a b) (ht:List.Forall₂ R l r) : List.Forall₂ R (a::l) (b::r) := by
  apply permRelBuildPA shift zero R (a::l) (b::r) (congrArg Nat.succ (permRelLenCF ht))
  intro i hi hj
  cases i with
  | zero=>exact h
  | succ i=>exact permRelReadPA unshift ht i ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hi))) ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hj)))
theorem permRelTransportPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {R:α → β → Prop} {l u:List α} {v:List β}
    (p:l.Perm u) (h:List.Forall₂ R u v) : ∃ w:List β,List.Forall₂ R l w ∧ w.Perm v := by
  induction p generalizing v with
  | nil=>cases h;exact ⟨[],List.Forall₂.nil,List.Perm.nil⟩
  | cons a p ih=>
    cases h with
    | cons hab hu=>
      obtain ⟨w,hw,hp⟩:=ih hu
      exact ⟨_,permRelConsPA shift unshift zero hab hw,hp.cons _⟩
  | swap a b l=>
    cases h with
    | cons h1 h2=>
      cases h2 with
      | cons h2 h3=>exact ⟨_,permRelConsPA shift unshift zero h2 (permRelConsPA shift unshift zero h1 h3),List.Perm.swap _ _ _⟩
  | trans p1 p2 ih1 ih2=>
    obtain ⟨r,hr,hp⟩:=ih2 h
    obtain ⟨w,hw,hp2⟩:=ih1 hr
    exact ⟨w,hw,hp2.trans hp⟩
theorem permRelUniquePA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (R:α → β → Prop)
    (ur:∀ a b c,R a b → R a c → b=c) {l:List α} {r t:List β} (hr:List.Forall₂ R l r) (ht:List.Forall₂ R l t) : r=t := by
  apply basicExtGetPA shift zero r t ((permRelLenCF hr).symm.trans (permRelLenCF ht))
  intro i hi hj
  have hl:i<l.length:=(permRelLenCF hr).symm ▸ hi
  exact ur _ _ _ (permRelReadPA unshift hr i hl hi) (permRelReadPA unshift ht i hl hj)
theorem permRelImpPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (R:α → β → Prop)
    (ur:∀ a b c,R a b → R a c → b=c) {l t:List α} {r s:List β} (hr:List.Forall₂ R l r) (hs:List.Forall₂ R t s) (p:l.Perm t) : r.Perm s := by
  obtain ⟨w,hw,hp⟩:=permRelTransportPA shift unshift zero p hs
  exact (permRelUniquePA shift unshift zero R ur hr hw).symm ▸ hp
theorem permRelFlipPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {R:α → β → Prop} {l:List α} {r:List β} (h:List.Forall₂ R l r) : List.Forall₂ (fun b a=>R a b) r l := by
  apply permRelBuildPA shift zero _ _ _ (permRelLenCF h).symm
  intro i hi hj
  exact permRelReadPA unshift h i hj hi
theorem permRelMapPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α → β) (l:List α) :
    List.Forall₂ (fun a b=>f a=b) l (l.map f) := by
  apply permRelBuildPA shift zero _ _ _ (basicMapLengthCF f l).symm
  intro i hi hj
  exact basicMapReadPA unshift f l i hi hj
theorem permMapIffPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l r:List α) (f:α → β) (hf:Function.Injective f) :
    (l.map f).Perm (r.map f) ↔ l.Perm r := by
  constructor
  · intro p
    exact permRelImpPA shift unshift zero (fun b a=>f a=b) (fun _ a b ha hb=>hf (ha.trans hb.symm))
      (permRelFlipPA shift unshift zero (permRelMapPA shift unshift zero f l))
      (permRelFlipPA shift unshift zero (permRelMapPA shift unshift zero f r)) p
  · intro p
    exact permRelImpPA shift unshift zero (fun a b=>f a=b) (fun _ a b ha hb=>ha.symm.trans hb)
      (permRelMapPA shift unshift zero f l)
      (permRelMapPA shift unshift zero f r) p
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u v
-- The unused elements are a finite remainder; index-derived Sublist witnesses
-- and occurrence cancellation transport them without assuming decidable equality.
theorem subpermRemainderPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {l r:List α} :
    l.Subperm r ↔ ∃ t,(l++t).Perm r := by
  constructor
  · intro h
    obtain ⟨s,p,q⟩:=h
    obtain ⟨t,pt⟩:= (basicEmbedToSubPA shift unshift zero s r (basicSubToEmbedPA shift unshift zero q)).exists_perm_append
    exact ⟨t,((p.symm).append_right t).trans pt.symm⟩
  · intro h
    obtain ⟨t,p⟩:=h
    have q:l.Sublist (l++t):=(List.prefix_append _ _).sublist
    exact (basicEmbedToSubPA shift unshift zero l _ (basicSubToEmbedPA shift unshift zero q)).subperm.trans p.subperm
theorem subpermSwapPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l r:List α) :
    l.Subperm r ↔ ∃ s,s.Perm r ∧ l.Sublist s := by
  constructor
  · intro h
    obtain ⟨t,p⟩:=(subpermRemainderPA shift unshift zero).mp h
    exact ⟨_,p,(List.prefix_append _ _).sublist⟩
  · intro h
    obtain ⟨s,p,q⟩:=h
    have ht := (basicEmbedToSubPA shift unshift zero l s (basicSubToEmbedPA shift unshift zero q)).exists_perm_append
    obtain ⟨t,pt⟩:=ht
    exact (subpermRemainderPA shift unshift zero).mpr ⟨t,pt.symm.trans p⟩
theorem subpermSingletonPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (leShift:BasicLEShift) (a:α) (l:List α) :
    l.Subperm [a]↔l=[] ∨ l=[a] := by
  constructor
  · intro h
    obtain ⟨t,p,q⟩:=(subpermSwapPA shift unshift zero l [a]).mp h
    have ht:t=[a]:=by
      cases t with
      | nil=>exact False.elim (Nat.noConfusion (permLengthCF p))
      | cons b t=>
        have e:t.length+1=1:=permLengthCF p
        have h0:t=[]:=by
          cases t with
          | nil=>rfl
          | cons x t=>
            exact False.elim (Nat.noConfusion (Nat.succ.inj e))
        subst t
        have hb:=permMemPA shift unshift zero p b (List.Mem.head _)
        have eba: b=a:=(basicSingletonMemPA shift unshift zero b a).mp hb
        subst b
        rfl
    subst t
    exact (basicSubSingletonPA shift unshift zero leShift a l).mp q
  · intro h
    cases h with
    | inl e=>subst l;exact (basicNilSubCF [a]).subperm
    | inr e=>subst l;exact (List.Perm.refl [a]).subperm
theorem subpermConsInvPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (a:α) {l r:List α}
    (h:(a::l).Subperm (a::r)) : l.Subperm r := by
  obtain ⟨t,p⟩:=(subpermRemainderPA shift unshift zero).mp h
  exact (subpermRemainderPA shift unshift zero).mpr ⟨t,permConsInvPA shift unshift zero outside p⟩
theorem subpermConsPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (a:α) {l r:List α}
    (h:l.Subperm r) : (a::l).Subperm (a::r) := by
  obtain ⟨s,p,q⟩:=h
  exact ⟨a::s,p.cons a,basicEmbedToSubPA shift unshift zero _ _ (basicEmbeddingKeepPA shift unshift zero a s r (basicSubToEmbedPA shift unshift zero q))⟩
theorem subpermAppendPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {l r t w:List α}
    (h:l.Subperm r) (g:t.Subperm w) : (l++t).Subperm (r++w) := by
  obtain ⟨s,p,q⟩:=h
  obtain ⟨x,px,qx⟩:=g
  exact ⟨s++x,p.append px,flattenSubAppendCF (basicEmbedToSubPA shift unshift zero _ _ (basicSubToEmbedPA shift unshift zero q)) qx⟩
theorem subpermMapInversePA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α → β) (r:List α) :
    ∀ w:List β,w.Sublist (r.map f) → ∃ x:List α,x.Sublist r ∧ w=x.map f := by
  induction r with
  | nil=>
    intro w h
    cases h
    exact ⟨[],List.Sublist.slnil,rfl⟩
  | cons a r ih=>
    intro w h
    cases w with
    | nil=>exact ⟨[],basicNilSubCF _,rfl⟩
    | cons b w=>
      change (b::w).Sublist (f a::r.map f) at h
      cases (basicConsSublistIffPA shift unshift zero b (f a) w _).mp h with
      | inl q=>
        obtain ⟨x,hx,e⟩:=ih _ q
        exact ⟨x,List.Sublist.cons a hx,e⟩
      | inr q=>
        obtain ⟨e,q⟩:=q
        obtain ⟨x,hx,ex⟩:=ih _ q
        exact ⟨a::x,List.Sublist.cons_cons a hx,by cases e;cases ex;rfl⟩
theorem subpermMapPermCF {α:Type u} {β:Type v} (f:α → β) {l r:List α} (h:l.Perm r) : (l.map f).Perm (r.map f) := by
  induction h with
  | nil=>exact List.Perm.nil
  | cons a h ih=>exact List.Perm.cons (f a) ih
  | swap a b l=>exact List.Perm.swap (f a) (f b) _
  | trans p q ih ig=>exact ih.trans ig
theorem subpermMapPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α → β) {l r:List α}
    (h:l.Subperm r) : (l.map f).Subperm (r.map f) := by
  obtain ⟨s,p,q⟩:=h
  exact ⟨s.map f,subpermMapPermCF f p,flattenSubMapCF f (basicEmbedToSubPA shift unshift zero _ _ (basicSubToEmbedPA shift unshift zero q))⟩
theorem subpermMapIffPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α → β) (hf:Function.Injective f) (l r:List α) :
    (l.map f).Subperm (r.map f) ↔ l.Subperm r := by
  constructor
  · intro h
    obtain ⟨w,p,q⟩:=h
    obtain ⟨x,hx,e⟩:=subpermMapInversePA shift unshift zero f r w q
    subst w
    exact ⟨x,(permMapIffPA shift unshift zero x l f hf).mp p,hx⟩
  · exact subpermMapPA shift unshift zero f
theorem subpermNodupPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside)
    (l r:List α) (h:l.Nodup) (g:l⊆r) : l.Subperm r := by
  induction l generalizing r with
  | nil=>exact (basicNilSubCF _).subperm
  | cons a l ih=>
    cases h with
    | cons hn ht=>
      obtain ⟨pre,post,e⟩:=List.append_of_mem (g (List.Mem.head _))
      subst r
      have sub:l⊆pre++post:=by
        intro x hx
        cases (basicAppendMemPA shift unshift zero outside pre (a::post) x).mp (g (List.Mem.tail a hx)) with
        | inl hl=>exact (basicAppendMemPA shift unshift zero outside pre post x).mpr (Or.inl hl)
        | inr hr=>
          cases (basicConsMemPA shift unshift zero x a post).mp hr with
          | inl eq=>subst x;exact False.elim (hn a hx rfl)
          | inr hpost=>exact (basicAppendMemPA shift unshift zero outside pre post x).mpr (Or.inr hpost)
      obtain ⟨t,p⟩:=(subpermRemainderPA shift unshift zero).mp (ih _ ht sub)
      exact (subpermRemainderPA shift unshift zero).mpr ⟨t,(p.cons a).trans List.perm_middle.symm⟩
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u v
def ofFnZeroIdx (n:Nat) : Fin (n+1) := ⟨0,Nat.succ_pos n⟩
theorem ofFnLoopSuccCF {α:Type u} {n:Nat} (f:Fin (n+1) → α → α) (i:Nat) (hi:i+1≤n+1) (x:α) :
    Fin.foldr.loop (n+1) f (i+1) hi x=f (ofFnZeroIdx n) (Fin.foldr.loop n (fun j=>f j.succ) i (Nat.le_of_succ_le_succ hi) x) := by
  induction i generalizing x with
  | zero=>rfl
  | succ i ih=>exact ih (Nat.le_of_lt hi) (f ⟨i+1,hi⟩ x)
theorem ofFnSuccCF {α:Type u} {n:Nat} (f:Fin (n+1) → α) :
    List.ofFn f=f (ofFnZeroIdx n)::List.ofFn (fun i:Fin n=>f i.succ) :=
  ofFnLoopSuccCF (fun i x=>f i::x) n (Nat.le_refl _) []
theorem ofFnLenCF {α:Type u} (n:Nat) (f:Fin n → α) : (List.ofFn f).length=n := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [ofFnSuccCF];exact congrArg Nat.succ (ih _)
theorem ofFnOptPA {α:Type u} (unshift:VecUnshift) (n:Nat) (f:Fin n → α) (i:Nat) (hi:i<n) :
    (List.ofFn f).rotGetOpt i=some (f ⟨i,hi⟩) := by
  induction n generalizing i with
  | zero=>exact False.elim (Nat.not_lt_zero _ hi)
  | succ n ih=>
    rw [ofFnSuccCF]
    cases i with
    | zero=>rfl
    | succ i=>exact ih (fun j=>f j.succ) i ((nLtIff _ _).mp (unshift n i ((nLtIff _ _).mpr hi)))
theorem ofFnGetPA {α:Type u} (unshift:VecUnshift) (n:Nat) (f:Fin n → α) (i:Nat) (hi:i<(List.ofFn f).length) (hj:i<n) :
    (List.ofFn f).get ⟨i,hi⟩=f ⟨i,hj⟩ := Option.some.inj ((rotGetSome _ i hi).symm.trans (ofFnOptPA unshift n f i hj))
theorem ofFnPointwisePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (n:Nat) (f g:Fin n → α) (h:∀ i,f i=g i) :
    List.ofFn f=List.ofFn g := by
  apply basicExtGetPA shift zero _ _ ((ofFnLenCF n f).trans (ofFnLenCF n g).symm)
  intro i hi hj
  have hn:i<n:=ofFnLenCF n f ▸ hi
  exact (ofFnGetPA unshift n f i hi hn).trans ((h ⟨i,hn⟩).trans (ofFnGetPA unshift n g i hj hn).symm)
theorem ofFnMapPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (n:Nat) (f:Fin n → α) (g:α → β) :
    List.ofFn (fun i=>g (f i))=(List.ofFn f).map g := by
  have el:((List.ofFn f).map g).length=n:=(basicMapLengthCF g _).trans (ofFnLenCF n f)
  apply basicExtGetPA shift zero _ _ ((ofFnLenCF n _).trans el.symm)
  intro i hi hj
  have hn:i<n:=el ▸ hj
  have hf:i<(List.ofFn f).length:=(ofFnLenCF n f).symm ▸ hn
  exact (ofFnGetPA unshift n _ i hi hn).trans ((congrArg g (ofFnGetPA unshift n f i hf hn).symm).trans (basicMapReadPA unshift g _ i hf hj))
theorem ofFnInversePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) :
    List.ofFn l.get=l := by
  apply basicExtGetPA shift zero _ _ (ofFnLenCF l.length l.get)
  intro i hi hj
  exact ofFnGetPA unshift l.length l.get i hi hj
theorem ofFnMemPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (n:Nat) (f:Fin n → α) (a:α) :
    a∈List.ofFn f ↔ ∃ i:Fin n,f i=a := by
  constructor
  · intro h
    obtain ⟨i,e⟩:=basicMemGetPA shift zero h
    have hi:i.val<n:=Eq.mp (congrArg (fun z=>i.val<z) (ofFnLenCF n f)) i.isLt
    exact ⟨⟨i.val,hi⟩,(ofFnGetPA unshift n f i.val i.isLt hi).symm.trans e⟩
  · rintro ⟨i,e⟩
    have hi:i.val<(List.ofFn f).length:=(ofFnLenCF n f).symm ▸ i.isLt
    exact ((ofFnGetPA unshift n f i.val hi i.isLt).trans e) ▸ basicGetMemPA unshift _ ⟨i.val,hi⟩
theorem ofFnRepReadPA {α:Type u} (unshift:VecUnshift) (a:α) (n i:Nat) (h:i<(List.replicate n a).length) :
    (List.replicate n a).get ⟨i,h⟩=a := by
  induction n generalizing i with
  | zero=>exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih=>
    cases i with
    | zero=>rfl
    | succ i=>exact ih i ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr h)))
theorem ofFnConstPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (n:Nat) (a:α) :
    List.ofFn (fun _:Fin n=>a)=List.replicate n a := by
  have el: (List.replicate n a).length=n:=by induction n with | zero=>rfl | succ n ih=>exact congrArg Nat.succ ih
  apply basicExtGetPA shift zero _ _ ((ofFnLenCF n _).trans el.symm)
  intro i hi hj
  have e:=ofFnGetPA unshift n (fun _=>a) i hi (el ▸ hj)
  have er:=ofFnRepReadPA unshift a n i hj
  exact e.trans er.symm
theorem ofFnPairwisePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (n:Nat) (f:Fin n → α) (R:α → α → Prop) :
    (List.ofFn f).Pairwise R ↔ ∀ i j:Fin n,i<j → R (f i) (f j) := by
  constructor
  · intro h i j hij
    have hi:i.val<(List.ofFn f).length:=(ofFnLenCF n f).symm ▸ i.isLt
    have hj:j.val<(List.ofFn f).length:=(ofFnLenCF n f).symm ▸ j.isLt
    exact (ofFnGetPA unshift n f i.val hi i.isLt) ▸ (ofFnGetPA unshift n f j.val hj j.isLt) ▸ ((sortPairIndexPA shift unshift zero R _).mp h ⟨i.val,hi⟩ ⟨j.val,hj⟩ hij)
  · intro h
    apply (sortPairIndexPA shift unshift zero R _).mpr
    intro i j hij
    have hi:i.val<n:=Eq.mp (congrArg (fun z=>i.val<z) (ofFnLenCF n f)) i.isLt
    have hj:j.val<n:=Eq.mp (congrArg (fun z=>j.val<z) (ofFnLenCF n f)) j.isLt
    exact (ofFnGetPA unshift n f i.val i.isLt hi).symm ▸ (ofFnGetPA unshift n f j.val j.isLt hj).symm ▸ h ⟨i.val,hi⟩ ⟨j.val,hj⟩ hij
theorem ofFnLastNonemptyCF {α:Type u} {n:Nat} (f:Fin (n+1) → α) : List.ofFn f≠[] := by
  rw [ofFnSuccCF];intro h;nomatch h
theorem ofFnLastPA {α:Type u} (unshift:VecUnshift) (_zero:VecZero) (n:Nat) (f:Fin (n+1) → α) :
    (List.ofFn f).getLast (ofFnLastNonemptyCF f)=f (Fin.last n) := by
  have hf:n<(List.ofFn f).length:=(ofFnLenCF (n+1) f).symm ▸ Nat.lt_succ_self n
  have g: (List.ofFn f).length-1=n:=congrArg (fun z=>z-1) (ofFnLenCF (n+1) f)
  have hlast:(List.ofFn f).length-1<(List.ofFn f).length:=g.symm ▸ hf
  have hn:(List.ofFn f).length-1<n+1:=Eq.mp (congrArg (fun z=>(List.ofFn f).length-1<z) (ofFnLenCF (n+1) f)) hlast
  exact (basicLastReadPA unshift (List.ofFn f) hlast).symm.trans ((ofFnGetPA unshift (n+1) f _ hlast hn).trans (congrArg f (Fin.eq_of_val_eq g)))
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u v
theorem sortRangeLoopLen (n:Nat) (acc:List Nat) : (List.range.loop n acc).length=n+acc.length := by
  induction n generalizing acc with
  | zero=>exact (Nat.zero_add _).symm
  | succ n ih=>exact (ih (n::acc)).trans ((Nat.add_succ n acc.length).trans (Nat.succ_add n acc.length).symm)
theorem sortRangeLoopTail (n:Nat) (acc:List Nat) (j:Nat) : (List.range.loop n acc).rotGetOpt (n+j)=acc.rotGetOpt j := by
  induction n generalizing acc j with
  | zero=>exact congrArg acc.rotGetOpt (Nat.zero_add j)
  | succ n ih=>
    change (List.range.loop n (n::acc)).rotGetOpt (n+1+j)=acc.rotGetOpt j
    exact (congrArg (List.range.loop n (n::acc)).rotGetOpt ((Nat.succ_add n j).trans (Nat.add_succ n j).symm)).trans (ih (n::acc) (j+1))
theorem sortRangeLoopOpt (n:Nat) (acc:List Nat) (i:Nat) (hi:i<n) : (List.range.loop n acc).rotGetOpt i=some i := by
  induction n generalizing acc i with
  | zero=>exact False.elim (Nat.not_lt_zero _ hi)
  | succ n ih=>
    change (List.range.loop n (n::acc)).rotGetOpt i=some i
    by_cases h:i<n
    · exact ih (n::acc) i h
    · have e:i=n:=Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.le_of_not_gt h)
      subst i
      exact sortRangeLoopTail n (n::acc) 0
theorem sortRangeGet (n:Nat) (i:Fin (List.range n).length) : (List.range n).get i=i.val := by
  have hlen:(List.range n).length=n:=(sortRangeLoopLen n []).trans (Nat.add_zero n)
  have hi:i.val<n:=Eq.mp (congrArg (fun z=>i.val<z) hlen) i.isLt
  exact Option.some.inj ((rotGetSome _ i.val i.isLt).symm.trans (sortRangeLoopOpt n [] i.val hi))

theorem finRangeMemberBoundPA (shift:VecShift) (zero:VecZero) (n a:Nat) (hm:a∈List.range n) : a<n := by
  obtain ⟨i,e⟩:=basicMemGetPA shift zero hm
  have he:a=i.val:=e.symm.trans (sortRangeGet n i)
  have hl:(List.range n).length=n:=(sortRangeLoopLen n []).trans (Nat.add_zero n)
  exact he.symm ▸ Eq.mp (congrArg (fun k=>i.val<k) hl) i.isLt
theorem finRangeMemberBoundCF (n a:Nat) (hm:a∈List.range n) : a<n := by
  obtain ⟨i,hi,e⟩:=rotMemGet hm
  have he:a=i:=e.symm.trans (sortRangeGet n ⟨i,hi⟩)
  have hl:(List.range n).length=n:=(sortRangeLoopLen n []).trans (Nat.add_zero n)
  exact he.symm ▸ (hl ▸ hi)
theorem finRangePmapLenCF {α:Type u} {β:Type v} {p:α → Prop} (f:∀ a,p a → β) (l:List α) (h:∀ a∈l,p a) :
    (l.pmap f h).length=l.length := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg Nat.succ (ih (fun x hx=>h x (List.Mem.tail a hx)))
theorem finRangePmapReadPA {α:Type u} {β:Type v} {p:α → Prop} (unshift:VecUnshift) (f:∀ a,p a → β) (l:List α) (h:∀ a∈l,p a) (i:Nat) (hi:i<l.length) :
    (l.pmap f h).rotGetOpt i=some (f (l.get ⟨i,hi⟩) (h _ (basicGetMemPA unshift l ⟨i,hi⟩))) := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>
    cases i with
    | zero=>rfl
    | succ i=>exact ih (fun x hx=>h x (List.Mem.tail a hx)) i ((nLtIff _ _).mp (unshift l.length i ((nLtIff _ _).mpr hi)))
theorem finRangeOfFnPmapPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (n:Nat) (f:Fin n → α) (h:∀ a∈List.range n,a<n) :
    List.ofFn f=(List.range n).pmap (fun i hi=>f ⟨i,hi⟩) h := by
  have hl:(List.range n).length=n:=(sortRangeLoopLen n []).trans (Nat.add_zero n)
  have hr:((List.range n).pmap (fun i hi=>f ⟨i,hi⟩) h).length=n:=(finRangePmapLenCF _ _ h).trans hl
  apply basicExtGetPA shift zero _ _ ((ofFnLenCF n f).trans hr.symm)
  intro i hi hj
  have hn:i<n:=hr ▸ hj
  have hidx:i<(List.range n).length:=hl.symm ▸ hn
  have he:(⟨(List.range n).get ⟨i,hidx⟩,h _ (basicGetMemPA unshift _ ⟨i,hidx⟩)⟩:Fin n)=⟨i,hn⟩:=
    Fin.eq_of_val_eq (sortRangeGet n ⟨i,hidx⟩)
  have er:((List.range n).pmap (fun i hi=>f ⟨i,hi⟩) h).get ⟨i,hj⟩=f ⟨i,hn⟩:=
    Option.some.inj ((rotGetSome _ i hj).symm.trans ((finRangePmapReadPA unshift (fun i hi=>f ⟨i,hi⟩) _ h i hidx).trans (congrArg (fun i=>some (f i)) he)))
  exact (ofFnGetPA unshift n f i hi hn).trans er.symm
theorem finRangeOfFnIdPA (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (n:Nat) : List.ofFn (id:Fin n → Fin n)=List.finRange n :=
  ofFnPointwisePA shift unshift zero n _ _ (fun _=>rfl)
theorem finRangeOfFnMapPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (n:Nat) (f:Fin n → α) :
    List.ofFn f=(List.finRange n).map f := ofFnMapPA shift unshift zero n id f
theorem finRangeOfFnNodupPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (n:Nat) (f:Fin n → α) :
    (List.ofFn f).Nodup↔Function.Injective f := by
  have hl:=ofFnLenCF n f
  have H:=sortPairIndexPA shift unshift zero (fun a b:α=>a≠b) (List.ofFn f)
  constructor
  · intro h i j e
    have hi:i.val<(List.ofFn f).length:=hl.symm ▸ i.isLt
    have hj:j.val<(List.ofFn f).length:=hl.symm ▸ j.isLt
    have ei:=ofFnGetPA unshift n f i.val hi i.isLt
    have ej:=ofFnGetPA unshift n f j.val hj j.isLt
    have eq:(List.ofFn f).get ⟨i.val,hi⟩=(List.ofFn f).get ⟨j.val,hj⟩:=ei.trans (e.trans ej.symm)
    have hlo:¬i.val<j.val:=fun hlt=>H.mp h ⟨i.val,hi⟩ ⟨j.val,hj⟩ hlt eq
    have hhi:¬j.val<i.val:=fun hlt=>H.mp h ⟨j.val,hj⟩ ⟨i.val,hi⟩ hlt eq.symm
    exact Fin.eq_of_val_eq (Nat.le_antisymm (Nat.le_of_not_gt hhi) (Nat.le_of_not_gt hlo))
  · intro hf
    apply H.mpr
    intro i j hij e
    have hi:i.val<n:=Eq.mp (congrArg (fun k=>i.val<k) hl) i.isLt
    have hj:j.val<n:=Eq.mp (congrArg (fun k=>j.val<k) hl) j.isLt
    have eij:f ⟨i.val,hi⟩=f ⟨j.val,hj⟩:=(ofFnGetPA unshift n f i.val i.isLt hi).symm.trans (e.trans (ofFnGetPA unshift n f j.val j.isLt hj))
    exact (Nat.ne_of_lt hij) (congrArg (fun x:Fin n=>x.val) (hf eij))
theorem finRangeEquivPermPA (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (leShift:BasicLEShift) (n:Nat) (σ:Equiv.Perm (Fin n)) :
    ((List.finRange n).map σ.toFun).Perm (List.finRange n) := by
  have hinj:Function.Injective σ.toFun:=fun _ _ e=>(σ.left_inv _).symm.trans ((congrArg σ.invFun e).trans (σ.left_inv _))
  have hn:(List.ofFn σ.toFun).Nodup:=(finRangeOfFnNodupPA shift unshift zero n σ.toFun).mpr hinj
  have em:=finRangeOfFnMapPA shift unshift zero n σ.toFun
  have hnodup:((List.finRange n).map σ.toFun).Nodup:=em ▸ hn
  have hsub:((List.finRange n).map σ.toFun)⊆List.finRange n:=fun {a} _=>(ofFnMemPA shift unshift zero n id a).mpr ⟨a,rfl⟩
  have hs:=subpermNodupPA shift unshift zero outside _ _ hnodup hsub
  obtain ⟨s,p,q⟩:=hs
  have hlen:s.length=(List.finRange n).length:=(permLengthCF p).trans (basicMapLengthCF σ.toFun _)
  have e:=basicSubEqLenPA leShift q hlen
  exact e ▸ p.symm
theorem finRangeEquivOfFnPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (leShift:BasicLEShift) (n:Nat) (σ:Equiv.Perm (Fin n)) (f:Fin n → α) :
    (List.ofFn (f∘σ.toFun)).Perm (List.ofFn f) := by
  rw [finRangeOfFnMapPA shift unshift zero n (f∘σ.toFun),finRangeOfFnMapPA shift unshift zero n f,basicMapComposePA shift unshift zero f σ.toFun]
  exact subpermMapPermCF f (finRangeEquivPermPA shift unshift zero outside leShift n σ)
end Peanlib.ScopeListSum


namespace Peanlib.ScopeListSum
universe u v w
theorem m2LenCF {α:Type u} {β:Type v} {γ:Type w} (f:α → Option β → γ) (l:List α) (r:List β) :
    (List.map₂Left f l r).length=l.length := by
  induction l generalizing r with
  | nil=>rfl
  | cons a l ih=>cases r with
    | nil=>exact basicMapLengthCF (fun a=>f a none) (a::l)
    | cons b r=>exact congrArg Nat.succ (ih r)
theorem m2PrimLenCF {α:Type u} {β:Type v} {γ:Type w} (f:α → Option β → γ) (l:List α) (r:List β) :
    (List.map₂Left' f l r).1.length=l.length := by
  induction l generalizing r with
  | nil=>rfl
  | cons a l ih=>cases r with
    | nil=>exact basicMapLengthCF (fun a=>f a none) (a::l)
    | cons b r=>exact congrArg Nat.succ (ih r)
theorem m2MapOptPA {α:Type u} {γ:Type w} (unshift:VecUnshift) (f:α → γ) (l:List α) (i:Nat) (h:i<l.length) :
    (l.map f).rotGetOpt i=some (f (l.get ⟨i,h⟩)) := by
  have hi:i<(l.map f).length:=(basicMapLengthCF f l).symm ▸ h
  exact (rotGetSome _ i hi).trans (congrArg some (basicMapReadPA unshift f l i h hi).symm)
theorem m2ReadPA {α:Type u} {β:Type v} {γ:Type w} (unshift:VecUnshift) (f:α → Option β → γ) (l:List α) (r:List β) (i:Nat) (h:i<l.length) :
    (List.map₂Left f l r).rotGetOpt i=some (f (l.get ⟨i,h⟩) (r.rotGetOpt i)) := by
  induction l generalizing r i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>cases r with
    | nil=>exact m2MapOptPA unshift (fun a=>f a none) (a::l) i h
    | cons b r=>cases i with
      | zero=>rfl
      | succ i=>exact ih r i ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr h)))
theorem m2PrimReadPA {α:Type u} {β:Type v} {γ:Type w} (unshift:VecUnshift) (f:α → Option β → γ) (l:List α) (r:List β) (i:Nat) (h:i<l.length) :
    (List.map₂Left' f l r).1.rotGetOpt i=some (f (l.get ⟨i,h⟩) (r.rotGetOpt i)) := by
  induction l generalizing r i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>cases r with
    | nil=>exact m2MapOptPA unshift (fun a=>f a none) (a::l) i h
    | cons b r=>cases i with
      | zero=>rfl
      | succ i=>exact ih r i ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr h)))
theorem m2PrimSndCF {α:Type u} {β:Type v} {γ:Type w} (f:α → Option β → γ) (l:List α) (r:List β) :
    (List.map₂Left' f l r).2=r.drop l.length := by
  induction l generalizing r with
  | nil=>rfl
  | cons a l ih=>cases r with
    | nil=>rfl
    | cons b r=>exact ih r
theorem m2PrimEqPA {α:Type u} {β:Type v} {γ:Type w} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α → Option β → γ) (l:List α) (r:List β) :
    List.map₂Left f l r=(List.map₂Left' f l r).1 := by
  apply basicExtGetPA shift zero _ _ ((m2LenCF f l r).trans (m2PrimLenCF f l r).symm)
  intro i hi hj
  have hl:i<l.length:=m2LenCF f l r ▸ hi
  exact Option.some.inj ((rotGetSome _ i hi).symm.trans ((m2ReadPA unshift f l r i hl).trans ((m2PrimReadPA unshift f l r i hl).symm.trans (rotGetSome _ i hj))))
theorem m2LeftNilPA {α:Type u} {β:Type v} {γ:Type w} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α → Option β → γ) (l:List α) :
    List.map₂Left f l ([]:List β)=l.map (fun a=>f a none) := by
  apply basicExtGetPA shift zero _ _ ((m2LenCF f l []).trans (basicMapLengthCF _ l).symm)
  intro i hi hj
  have hl:i<l.length:=m2LenCF f l [] ▸ hi
  exact Option.some.inj ((rotGetSome _ i hi).symm.trans ((m2ReadPA unshift f l [] i hl).trans ((m2MapOptPA unshift _ l i hl).symm.trans (rotGetSome _ i hj))))
theorem m2EmptyPA {α:Type u} (shift:VecShift) (zero:VecZero) (l:List α) (h:l.length=0) : l=[] := by
  apply basicExtGetPA shift zero _ _ h
  intro i hi hj
  exact False.elim (Nat.not_lt_zero _ hj)
theorem m2LeftEmptyPA {α:Type u} {β:Type v} {γ:Type w} (shift:VecShift) (zero:VecZero) (f:α → Option β → γ) (r:List β) :
    List.map₂Left f [] r=[] := m2EmptyPA shift zero _ (m2LenCF f [] r)
theorem m2LeftConsPA {α:Type u} {β:Type v} {γ:Type w} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α → Option β → γ) (a:α) (b:β) (l:List α) (r:List β) :
    List.map₂Left f (a::l) (b::r)=f a (some b)::List.map₂Left f l r := by
  have he: (List.map₂Left f (a::l) (b::r)).length=(f a (some b)::List.map₂Left f l r).length:=
    (m2LenCF f (a::l) (b::r)).trans (congrArg Nat.succ (m2LenCF f l r).symm)
  apply basicExtGetPA shift zero _ _ he
  intro i hi hj
  have h:i<(a::l).length:=m2LenCF f (a::l) (b::r) ▸ hi
  cases i with
  | zero=>exact Option.some.inj ((rotGetSome _ 0 hi).symm.trans (m2ReadPA unshift f (a::l) (b::r) 0 h))
  | succ i=>
    have hl:i<l.length:=(nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr h))
    have htail:i<(List.map₂Left f l r).length:=(m2LenCF f l r).symm ▸ hl
    exact Option.some.inj ((rotGetSome _ (i+1) hi).symm.trans ((m2ReadPA unshift f (a::l) (b::r) (i+1) h).trans ((m2ReadPA unshift f l r i hl).symm.trans (rotGetSome _ i htail))))
theorem m2PrimNilPA {α:Type u} {β:Type v} {γ:Type w} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α → Option β → γ) (l:List α) :
    List.map₂Left' f l ([]:List β)=(l.map (fun a=>f a none),[]) := by
  apply Prod.ext
  · exact (m2PrimEqPA shift unshift zero f l []).symm.trans (m2LeftNilPA shift unshift zero f l)
  · rw [m2PrimSndCF]
    cases l <;> rfl
theorem m2PrimEmptyPA {α:Type u} {β:Type v} {γ:Type w} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α → Option β → γ) (r:List β) :
    List.map₂Left' f [] r=([],r) := by
  apply Prod.ext
  · exact (m2PrimEqPA shift unshift zero f [] r).symm.trans (m2LeftEmptyPA shift zero f r)
  · exact m2PrimSndCF f [] r
theorem m2PrimConsPA {α:Type u} {β:Type v} {γ:Type w} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α → Option β → γ) (a:α) (b:β) (l:List α) (r:List β) :
    List.map₂Left' f (a::l) (b::r)=(f a (some b)::(List.map₂Left' f l r).1,(List.map₂Left' f l r).2) := by
  apply Prod.ext
  · exact (m2PrimEqPA shift unshift zero f (a::l) (b::r)).symm.trans ((m2LeftConsPA shift unshift zero f a b l r).trans (congrArg (List.cons _) (m2PrimEqPA shift unshift zero f l r)))
  · exact (m2PrimSndCF f (a::l) (b::r)).trans (m2PrimSndCF f l r).symm
theorem m2ZipBoundL {α:Type u} {β:Type v} {γ:Type w} (f:α → β → γ) (l:List α) (r:List β) : (List.zipWith f l r).length≤l.length := by
  induction l generalizing r with
  | nil=>cases r <;> exact Nat.le_refl _
  | cons a l ih=>cases r with
    | nil=>exact Nat.zero_le _
    | cons b r=>exact Nat.succ_le_succ (ih r)
theorem m2ZipBoundR {α:Type u} {β:Type v} {γ:Type w} (f:α → β → γ) (l:List α) (r:List β) : (List.zipWith f l r).length≤r.length := by
  induction l generalizing r with
  | nil=>cases r <;> exact Nat.zero_le _
  | cons a l ih=>cases r with
    | nil=>exact Nat.le_refl _
    | cons b r=>exact Nat.succ_le_succ (ih r)
theorem m2ZipReadPA {α:Type u} {β:Type v} {γ:Type w} (unshift:VecUnshift) (f:α → β → γ) (l:List α) (r:List β) (i:Nat) (hl:i<l.length) (hr:i<r.length) :
    (List.zipWith f l r).rotGetOpt i=some (f (l.get ⟨i,hl⟩) (r.get ⟨i,hr⟩)) := by
  induction l generalizing r i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hl)
  | cons a l ih=>cases r with
    | nil=>exact False.elim (Nat.not_lt_zero _ hr)
    | cons b r=>cases i with
      | zero=>rfl
      | succ i=>exact ih r i ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hl))) ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hr)))
theorem m2ZipFlipLenCF {α:Type u} {β:Type v} {γ:Type w} (f:α → β → γ) (l:List α) (r:List β) :
    (List.zipWith (flip f) r l).length=(List.zipWith f l r).length := by
  induction l generalizing r with
  | nil=>cases r <;> rfl
  | cons a l ih=>cases r with
    | nil=>rfl
    | cons b r=>exact congrArg Nat.succ (ih r)
theorem m2ZipFlipPA {α:Type u} {β:Type v} {γ:Type w} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α → β → γ) (l:List α) (r:List β) :
    List.zipWith (flip f) r l=List.zipWith f l r := by
  apply basicExtGetPA shift zero _ _ (m2ZipFlipLenCF f l r)
  intro i hi hj
  have hl:i<l.length:=Nat.lt_of_lt_of_le hj (m2ZipBoundL f l r)
  have hr:i<r.length:=Nat.lt_of_lt_of_le hj (m2ZipBoundR f l r)
  exact Option.some.inj ((rotGetSome _ i hi).symm.trans ((m2ZipReadPA unshift (flip f) r l i hr hl).trans ((m2ZipReadPA unshift f l r i hl hr).symm.trans (rotGetSome _ i hj))))
theorem m2ZipNilLeftPA {α:Type u} {β:Type v} {γ:Type w} (shift:VecShift) (zero:VecZero) (f:α → β → γ) (r:List β) :
    List.zipWith f [] r=[] := m2EmptyPA shift zero _ (Nat.le_zero.mp (m2ZipBoundL f [] r))
theorem m2ZipNilRightPA {α:Type u} {β:Type v} {γ:Type w} (shift:VecShift) (zero:VecZero) (f:α → β → γ) (l:List α) :
    List.zipWith f l []=[] := m2EmptyPA shift zero _ (Nat.le_zero.mp (m2ZipBoundR f l []))
end Peanlib.ScopeListSum

universe u v w z

namespace Peanlib.ScopeListSum
theorem scopeExact_map2_graph_4f42693b81abb517 : ∀ {α:Type u} {β:Type v} {γ:Type w} (f:α  →  Option β  →  γ) (as:List α),List.map₂Left' f as []=(as.map (fun a=>f a none),[]) := by
  intro α β γ f as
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
  exact m2PrimNilPA shift unshift zero f as

theorem scopeExact_map2_graph_a8b342ffd9821896 : ∀ {α:Type u} {β:Type v} {γ:Type w} (f:Option α  →  β  →  γ) (bs:List β),List.map₂Right' f [] bs=(bs.map (f none),[]) := by
  intro α β γ f bs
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
  exact m2PrimNilPA shift unshift zero (flip f) bs

theorem scopeExact_map2_graph_16eed53a6e95d30a : ∀ {α:Type u} {β:Type v} {γ:Type w} (f:Option α  →  β  →  γ) (as:List α),List.map₂Right' f as []=([],as) := by
  intro α β γ f as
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
  exact m2PrimEmptyPA shift unshift zero (flip f) as

theorem scopeExact_map2_graph_83b206ceae956022 : ∀ {α:Type u} {β:Type v} {γ:Type w} (f:Option α  →  β  →  γ) (b:β) (bs:List β),List.map₂Right' f [] (b::bs)=(f none b::bs.map (f none),[]) := by
  intro α β γ f b bs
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
  exact m2PrimNilPA shift unshift zero (flip f) (b::bs)

theorem scopeExact_map2_graph_b9bd21de78867d48 : ∀ {α:Type u} {β:Type v} {γ:Type w} (f:Option α  →  β  →  γ) (a:α) (as:List α) (b:β) (bs:List β),List.map₂Right' f (a::as) (b::bs)=(f (some a) b::(List.map₂Right' f as bs).1,(List.map₂Right' f as bs).2) := by
  intro α β γ f a as b bs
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
  exact m2PrimConsPA shift unshift zero (flip f) b a bs as

theorem scopeExact_map2_graph_aa8a6c85a1b3f975 : ∀ {α:Type u} {β:Type v} {γ:Type w} (f:α  →  β  →  γ) (l:List β),List.zipWith f [] l=[] := by
  intro α β γ f l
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
  exact m2ZipNilLeftPA shift zero f l

theorem scopeExact_map2_graph_f7c86ab94a242f44 : ∀ {α:Type u} {β:Type v} {γ:Type w} (f:α  →  β  →  γ) (l:List α),List.zipWith f l []=[] := by
  intro α β γ f l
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
  exact m2ZipNilRightPA shift zero f l

theorem scopeExact_map2_graph_28a9db0897d93a95 : ∀ {α:Type u} {β:Type v} {γ:Type w} (f:α  →  β  →  γ) (as:List α) (bs:List β),List.zipWith (flip f) bs as=List.zipWith f as bs := by
  intro α β γ f as bs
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
  exact m2ZipFlipPA shift unshift zero f as bs

theorem scopeExact_map2_graph_b146be9bcb88ac65 : ∀ {α:Type u} {β:Type v} (as:List α),List.map₂Left' (fun a:α=>fun b:Option β=>(a,b)) as ([]:List β)=(as.map (fun a=>(a,none)),[]) := by
  intro α β as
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
  exact m2PrimNilPA shift unshift zero (fun a:α=>fun b:Option β=>(a,b)) as

theorem scopeExact_map2_graph_37626d95b6e6f95d : ∀ {α:Type u} {β:Type v} (bs:List β),List.map₂Left' (fun a:α=>fun b:Option β=>(a,b)) ([]:List α) bs=([],bs) := by
  intro α β bs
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
  exact m2PrimEmptyPA shift unshift zero (fun a:α=>fun b:Option β=>(a,b)) bs

theorem scopeExact_map2_graph_cae1db0150aa3e0f : ∀ {α:Type u} {β:Type v} (a:α) (as:List α),List.map₂Left' (fun a:α=>fun b:Option β=>(a,b)) (a::as) ([]:List β)=((a,none)::as.map (fun a=>(a,none)),[]) := by
  intro α β a as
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
  exact m2PrimNilPA shift unshift zero (fun a:α=>fun b:Option β=>(a,b)) (a::as)

theorem scopeExact_map2_graph_34e9a3f9d47a126b : ∀ {α:Type u} {β:Type v} (a:α) (as:List α) (b:β) (bs:List β),List.map₂Left' (fun a:α=>fun b:Option β=>(a,b)) (a::as) (b::bs)=((a,some b)::(List.map₂Left' (fun a:α=>fun b:Option β=>(a,b)) as bs).1,(List.map₂Left' (fun a:α=>fun b:Option β=>(a,b)) as bs).2) := by
  intro α β a as b bs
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
  exact m2PrimConsPA shift unshift zero (fun a:α=>fun b:Option β=>(a,b)) a b as bs

theorem scopeExact_map2_graph_8dad20b29ee4eb4c : ∀ {α:Type u} {β:Type v} (bs:List β),List.map₂Right' (fun a:Option α=>fun b:β=>(a,b)) ([]:List α) bs=(bs.map (fun b=>(none,b)),[]) := by
  intro α β bs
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
  exact m2PrimNilPA shift unshift zero (fun b:β=>fun a:Option α=>(a,b)) bs

theorem scopeExact_map2_graph_d02ec422dd8e33c8 : ∀ {α:Type u} {β:Type v} (as:List α),List.map₂Right' (fun a:Option α=>fun b:β=>(a,b)) as ([]:List β)=([],as) := by
  intro α β as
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
  exact m2PrimEmptyPA shift unshift zero (fun b:β=>fun a:Option α=>(a,b)) as

theorem scopeExact_map2_graph_eec43164604fb4fe : ∀ {α:Type u} {β:Type v} (b:β) (bs:List β),List.map₂Right' (fun a:Option α=>fun b:β=>(a,b)) ([]:List α) (b::bs)=((none,b)::bs.map (fun b=>(none,b)),[]) := by
  intro α β b bs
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
  exact m2PrimNilPA shift unshift zero (fun b:β=>fun a:Option α=>(a,b)) (b::bs)

theorem scopeExact_map2_graph_3fef713ef6183b9c : ∀ {α:Type u} {β:Type v} (a:α) (as:List α) (b:β) (bs:List β),List.map₂Right' (fun a:Option α=>fun b:β=>(a,b)) (a::as) (b::bs)=((some a,b)::(List.map₂Right' (fun a:Option α=>fun b:β=>(a,b)) as bs).1,(List.map₂Right' (fun a:Option α=>fun b:β=>(a,b)) as bs).2) := by
  intro α β a as b bs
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
  exact m2PrimConsPA shift unshift zero (fun b:β=>fun a:Option α=>(a,b)) b a bs as

theorem scopeExact_map2_graph_00721f89889e9e62 : ∀ {α:Type u} {β:Type v} {γ:Type w} (f:α  →  Option β  →  γ) (as:List α),List.map₂Left f as []=as.map (fun a=>f a none) := by
  intro α β γ f as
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
  exact m2LeftNilPA shift unshift zero f as

theorem scopeExact_map2_graph_ae36516ac3882f4e : ∀ {α:Type u} {β:Type v} {γ:Type w} (f:α  →  Option β  →  γ) (as:List α) (bs:List β),List.map₂Left f as bs=(List.map₂Left' f as bs).fst := by
  intro α β γ f as bs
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
  exact m2PrimEqPA shift unshift zero f as bs

theorem scopeExact_map2_graph_2a005a324c3c2d23 : ∀ {α:Type u} {β:Type v} {γ:Type w} (f:Option α  →  β  →  γ) (bs:List β),List.map₂Right f [] bs=bs.map (f none) := by
  intro α β γ f bs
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
  exact m2LeftNilPA shift unshift zero (flip f) bs

theorem scopeExact_map2_graph_eb7001d62753be11 : ∀ {α:Type u} {β:Type v} {γ:Type w} (f:Option α  →  β  →  γ) (as:List α),List.map₂Right f as []=[] := by
  intro α β γ f as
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
  exact m2LeftEmptyPA shift zero (flip f) as

theorem scopeExact_map2_graph_3197b6d73d9b471c : ∀ {α:Type u} {β:Type v} {γ:Type w} (f:Option α  →  β  →  γ) (b:β) (bs:List β),List.map₂Right f [] (b::bs)=f none b::bs.map (f none) := by
  intro α β γ f b bs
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
  exact m2LeftNilPA shift unshift zero (flip f) (b::bs)

theorem scopeExact_map2_graph_c748092f54e38b50 : ∀ {α:Type u} {β:Type v} {γ:Type w} (f:Option α  →  β  →  γ) (a:α) (as:List α) (b:β) (bs:List β),List.map₂Right f (a::as) (b::bs)=f (some a) b::List.map₂Right f as bs := by
  intro α β γ f a as b bs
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
  exact m2LeftConsPA shift unshift zero (flip f) b a bs as

theorem scopeExact_map2_graph_52af763f66b65207 : ∀ {α:Type u} {β:Type v} {γ:Type w} (f:Option α  →  β  →  γ) (as:List α) (bs:List β),List.map₂Right f as bs=(List.map₂Right' f as bs).fst := by
  intro α β γ f as bs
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
  exact m2PrimEqPA shift unshift zero (flip f) bs as

theorem scopeExact_map2_graph_8274ab5ae9f565ea : ∀ {α:Type u} {β:Type v} (as:List α),List.map₂Left (fun a:α=>fun b:Option β=>(a,b)) as ([]:List β)=as.map (fun a=>(a,none)) := by
  intro α β as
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
  exact m2LeftNilPA shift unshift zero (fun a:α=>fun b:Option β=>(a,b)) as

theorem scopeExact_map2_graph_02c8717d6ec0ccce : ∀ {α:Type u} {β:Type v} (bs:List β),List.map₂Left (fun a:α=>fun b:Option β=>(a,b)) ([]:List α) bs=[] := by
  intro α β bs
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
  exact m2LeftEmptyPA shift zero (fun a:α=>fun b:Option β=>(a,b)) bs

theorem scopeExact_map2_graph_b4049ebffeabe018 : ∀ {α:Type u} {β:Type v} (a:α) (as:List α),List.map₂Left (fun a:α=>fun b:Option β=>(a,b)) (a::as) ([]:List β)=(a,none)::as.map (fun a=>(a,none)) := by
  intro α β a as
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
  exact m2LeftNilPA shift unshift zero (fun a:α=>fun b:Option β=>(a,b)) (a::as)

theorem scopeExact_map2_graph_937204b145f1ed32 : ∀ {α:Type u} {β:Type v} (a:α) (as:List α) (b:β) (bs:List β),List.map₂Left (fun a:α=>fun b:Option β=>(a,b)) (a::as) (b::bs)=(a,some b)::List.map₂Left (fun a:α=>fun b:Option β=>(a,b)) as bs := by
  intro α β a as b bs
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
  exact m2LeftConsPA shift unshift zero (fun a:α=>fun b:Option β=>(a,b)) a b as bs

theorem scopeExact_map2_graph_917196b3f367b289 : ∀ {α:Type u} {β:Type v} (as:List α) (bs:List β),List.map₂Left (fun a:α=>fun b:Option β=>(a,b)) as bs=(List.map₂Left' (fun a:α=>fun b:Option β=>(a,b)) as bs).fst := by
  intro α β as bs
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
  exact m2PrimEqPA shift unshift zero (fun a:α=>fun b:Option β=>(a,b)) as bs

theorem scopeExact_map2_graph_8e875d66f0127eda : ∀ {α:Type u} {β:Type v} (bs:List β),List.map₂Right (fun a:Option α=>fun b:β=>(a,b)) ([]:List α) bs=bs.map (fun b=>(none,b)) := by
  intro α β bs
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
  exact m2LeftNilPA shift unshift zero (fun b:β=>fun a:Option α=>(a,b)) bs

theorem scopeExact_map2_graph_bd98bf22bade5177 : ∀ {α:Type u} {β:Type v} (as:List α),List.map₂Right (fun a:Option α=>fun b:β=>(a,b)) as ([]:List β)=[] := by
  intro α β as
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
  exact m2LeftEmptyPA shift zero (fun b:β=>fun a:Option α=>(a,b)) as

theorem scopeExact_map2_graph_41d7ebf8634f4e9e : ∀ {α:Type u} {β:Type v} (b:β) (bs:List β),List.map₂Right (fun a:Option α=>fun b:β=>(a,b)) ([]:List α) (b::bs)=(none,b)::bs.map (fun b=>(none,b)) := by
  intro α β b bs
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
  exact m2LeftNilPA shift unshift zero (fun b:β=>fun a:Option α=>(a,b)) (b::bs)

theorem scopeExact_map2_graph_fe3567107a7917eb : ∀ {α:Type u} {β:Type v} (a:α) (as:List α) (b:β) (bs:List β),List.map₂Right (fun a:Option α=>fun b:β=>(a,b)) (a::as) (b::bs)=(some a,b)::List.map₂Right (fun a:Option α=>fun b:β=>(a,b)) as bs := by
  intro α β a as b bs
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
  exact m2LeftConsPA shift unshift zero (fun b:β=>fun a:Option α=>(a,b)) b a bs as

theorem scopeExact_map2_graph_f47ecbfc5bcea1da : ∀ {α:Type u} {β:Type v} (as:List α) (bs:List β),List.map₂Right (fun a:Option α=>fun b:β=>(a,b)) as bs=(List.map₂Right' (fun a:Option α=>fun b:β=>(a,b)) as bs).fst := by
  intro α β as bs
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
  exact m2PrimEqPA shift unshift zero (fun b:β=>fun a:Option α=>(a,b)) bs as

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_4f42693b81abb517
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_a8b342ffd9821896
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_16eed53a6e95d30a
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_83b206ceae956022
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_b9bd21de78867d48
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_aa8a6c85a1b3f975
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_f7c86ab94a242f44
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_28a9db0897d93a95
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_b146be9bcb88ac65
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_37626d95b6e6f95d
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_cae1db0150aa3e0f
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_34e9a3f9d47a126b
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_8dad20b29ee4eb4c
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_d02ec422dd8e33c8
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_eec43164604fb4fe
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_3fef713ef6183b9c
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_00721f89889e9e62
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_ae36516ac3882f4e
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_2a005a324c3c2d23
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_eb7001d62753be11
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_3197b6d73d9b471c
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_c748092f54e38b50
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_52af763f66b65207
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_8274ab5ae9f565ea
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_02c8717d6ec0ccce
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_b4049ebffeabe018
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_937204b145f1ed32
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_917196b3f367b289
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_8e875d66f0127eda
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_bd98bf22bade5177
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_41d7ebf8634f4e9e
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_fe3567107a7917eb
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_f47ecbfc5bcea1da

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.map₂Left'_nil_right
  let proof := `Peanlib.ScopeListSum.scopeExact_map2_graph_4f42693b81abb517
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
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_4f42693b81abb517

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.map₂Right'_nil_left
  let proof := `Peanlib.ScopeListSum.scopeExact_map2_graph_a8b342ffd9821896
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
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_a8b342ffd9821896

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.map₂Right'_nil_right
  let proof := `Peanlib.ScopeListSum.scopeExact_map2_graph_16eed53a6e95d30a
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
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_16eed53a6e95d30a

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.map₂Right'_nil_cons
  let proof := `Peanlib.ScopeListSum.scopeExact_map2_graph_83b206ceae956022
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
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_83b206ceae956022

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.map₂Right'_cons_cons
  let proof := `Peanlib.ScopeListSum.scopeExact_map2_graph_b9bd21de78867d48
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
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_b9bd21de78867d48

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.nil_zipWith
  let proof := `Peanlib.ScopeListSum.scopeExact_map2_graph_aa8a6c85a1b3f975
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
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_aa8a6c85a1b3f975

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.zipWith_nil
  let proof := `Peanlib.ScopeListSum.scopeExact_map2_graph_f7c86ab94a242f44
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
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_f7c86ab94a242f44

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.zipWith_flip
  let proof := `Peanlib.ScopeListSum.scopeExact_map2_graph_28a9db0897d93a95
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
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_28a9db0897d93a95

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.zipLeft'_nil_right
  let proof := `Peanlib.ScopeListSum.scopeExact_map2_graph_b146be9bcb88ac65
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
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_b146be9bcb88ac65

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.zipLeft'_nil_left
  let proof := `Peanlib.ScopeListSum.scopeExact_map2_graph_37626d95b6e6f95d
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
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_37626d95b6e6f95d

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.zipLeft'_cons_nil
  let proof := `Peanlib.ScopeListSum.scopeExact_map2_graph_cae1db0150aa3e0f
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
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_cae1db0150aa3e0f

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.zipLeft'_cons_cons
  let proof := `Peanlib.ScopeListSum.scopeExact_map2_graph_34e9a3f9d47a126b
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
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_34e9a3f9d47a126b

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.zipRight'_nil_left
  let proof := `Peanlib.ScopeListSum.scopeExact_map2_graph_8dad20b29ee4eb4c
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
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_8dad20b29ee4eb4c

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.zipRight'_nil_right
  let proof := `Peanlib.ScopeListSum.scopeExact_map2_graph_d02ec422dd8e33c8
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
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_d02ec422dd8e33c8

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.zipRight'_nil_cons
  let proof := `Peanlib.ScopeListSum.scopeExact_map2_graph_eec43164604fb4fe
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
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_eec43164604fb4fe

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.zipRight'_cons_cons
  let proof := `Peanlib.ScopeListSum.scopeExact_map2_graph_3fef713ef6183b9c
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
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_3fef713ef6183b9c

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.map₂Left_nil_right
  let proof := `Peanlib.ScopeListSum.scopeExact_map2_graph_00721f89889e9e62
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
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_00721f89889e9e62

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.map₂Left_eq_map₂Left'
  let proof := `Peanlib.ScopeListSum.scopeExact_map2_graph_ae36516ac3882f4e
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
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_ae36516ac3882f4e

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.map₂Right_nil_left
  let proof := `Peanlib.ScopeListSum.scopeExact_map2_graph_2a005a324c3c2d23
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
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_2a005a324c3c2d23

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.map₂Right_nil_right
  let proof := `Peanlib.ScopeListSum.scopeExact_map2_graph_eb7001d62753be11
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
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_eb7001d62753be11

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.map₂Right_nil_cons
  let proof := `Peanlib.ScopeListSum.scopeExact_map2_graph_3197b6d73d9b471c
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
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_3197b6d73d9b471c

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.map₂Right_cons_cons
  let proof := `Peanlib.ScopeListSum.scopeExact_map2_graph_c748092f54e38b50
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
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_c748092f54e38b50

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.map₂Right_eq_map₂Right'
  let proof := `Peanlib.ScopeListSum.scopeExact_map2_graph_52af763f66b65207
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
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_52af763f66b65207

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.zipLeft_nil_right
  let proof := `Peanlib.ScopeListSum.scopeExact_map2_graph_8274ab5ae9f565ea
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
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_8274ab5ae9f565ea

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.zipLeft_nil_left
  let proof := `Peanlib.ScopeListSum.scopeExact_map2_graph_02c8717d6ec0ccce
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
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_02c8717d6ec0ccce

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.zipLeft_cons_nil
  let proof := `Peanlib.ScopeListSum.scopeExact_map2_graph_b4049ebffeabe018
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
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_b4049ebffeabe018

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.zipLeft_cons_cons
  let proof := `Peanlib.ScopeListSum.scopeExact_map2_graph_937204b145f1ed32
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
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_937204b145f1ed32

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.zipLeft_eq_zipLeft'
  let proof := `Peanlib.ScopeListSum.scopeExact_map2_graph_917196b3f367b289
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
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_917196b3f367b289

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.zipRight_nil_left
  let proof := `Peanlib.ScopeListSum.scopeExact_map2_graph_8e875d66f0127eda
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
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_8e875d66f0127eda

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.zipRight_nil_right
  let proof := `Peanlib.ScopeListSum.scopeExact_map2_graph_bd98bf22bade5177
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
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_bd98bf22bade5177

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.zipRight_nil_cons
  let proof := `Peanlib.ScopeListSum.scopeExact_map2_graph_41d7ebf8634f4e9e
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
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_41d7ebf8634f4e9e

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.zipRight_cons_cons
  let proof := `Peanlib.ScopeListSum.scopeExact_map2_graph_fe3567107a7917eb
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
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_fe3567107a7917eb

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.zipRight_eq_zipRight'
  let proof := `Peanlib.ScopeListSum.scopeExact_map2_graph_f47ecbfc5bcea1da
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
#print axioms Peanlib.ScopeListSum.scopeExact_map2_graph_f47ecbfc5bcea1da
