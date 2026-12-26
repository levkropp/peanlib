import Lean.Util.CollectAxioms
import Mathlib.Data.Vector3
import Mathlib.Data.List.OfFn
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
abbrev F2Pair (P Q:Prop):Prop := (P → Q → False) → False
abbrev F2Zero := ∀ n:Nat,NLt 0 (n+1)
abbrev F2Shift := ∀ n i:Nat,NLt i n → NLt (i+1) (n+1)
abbrev F2Unshift := ∀ n i:Nat,NLt (i+1) (n+1) → NLt i n
abbrev F2Left := ∀ n i j:Nat,i+j+1=n → (i+1)+j+1=n+1
abbrev F2Right := ∀ n i j:Nat,i+j+1=n → i+(j+1)+1=n+1
abbrev F2Unique := ∀ n i j k:Nat,i+j+1=n → i+k+1=n → j=k
abbrev F2Cert := F2Pair F2Zero (F2Pair F2Shift (F2Pair F2Unshift (F2Pair F2Left (F2Pair F2Right F2Unique))))
theorem f2Zero (c:F2Cert) (n:Nat) : 0<n+1 := (nLtIff _ _).mp (fun no=>c (fun z _=>z n no))
theorem f2Shift (c:F2Cert) {n i:Nat} (h:i<n) : i+1<n+1 :=
  (nLtIff _ _).mp (fun no=>c (fun _ rest=>rest (fun law _=>law n i ((nLtIff _ _).mpr h) no)))
theorem f2Unshift (c:F2Cert) {n i:Nat} (h:i+1<n+1) : i<n :=
  (nLtIff _ _).mp (fun no=>c (fun _ rest=>rest (fun _ rest=>rest (fun law _=>law n i ((nLtIff _ _).mpr h) no))))
theorem f2Left (c:F2Cert) (n i j:Nat) (h:i+j+1=n) : i+1+j+1=n+1 := by
  apply Decidable.byContradiction
  intro no
  exact c (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun law _=>no (law n i j h)))))
theorem f2Right (c:F2Cert) (n i j:Nat) (h:i+j+1=n) : i+(j+1)+1=n+1 := by
  apply Decidable.byContradiction
  intro no
  exact c (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun law _=>no (law n i j h))))))
theorem f2Unique (c:F2Cert) (n i j k:Nat) (h:i+j+1=n) (g:i+k+1=n) : j=k := by
  apply Decidable.byContradiction
  intro no
  exact c (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ law=>no (law n i j k h g))))))
theorem f2BoundPA (c:F2Cert) {n:Nat} (i:Fin2 n) : i.toNat<n := by
  induction i with
  | fz=>exact f2Zero c _
  | fs i ih=>exact f2Shift c ih
-- Clean native recursor instances: no proposition extensionality in finite
-- bound proofs. Kernel checks against the actual raw recursors use proof
-- irrelevance, not a new extensional equivalence of functions.
def f2ZeroCF (n:Nat) : Fin (n+1) := ⟨0,Nat.zero_lt_succ n⟩
def f2SuccCF {n:Nat} (i:Fin n) : Fin (n+1) := ⟨i.val+1,Nat.succ_le_succ i.isLt⟩
def f2ToBody {n:Nat} (i:Fin2 n) (b:Fin2.below (motive:=fun n _=>Fin n) i) : Fin n :=
  match n,i with
  | _,Fin2.fz=>f2ZeroCF _
  | _,Fin2.fs _=>f2SuccCF b.1
noncomputable def f2ToCF {n:Nat} (i:Fin2 n) : Fin n :=
  Fin2.brecOn (motive:=fun n _=>Fin n) i @f2ToBody
def f2OfBody (n:Nat) (b:Nat.below (motive:=fun n=>Fin n → Fin2 n) n) (i:Fin n) : Fin2 n :=
  (match (motive:=(n:Nat) → (_:Fin n) → Nat.below (motive:=fun n=>Fin n → Fin2 n) n → Fin2 n) n,i with
  | 0,i=>fun _=>Fin.elim0 i
  | _+1,⟨0,_⟩=>fun _=>Fin2.fz
  | _+1,⟨i+1,h⟩=>fun b=>Fin2.fs (b.1 ⟨i,Nat.le_of_succ_le_succ h⟩)) b
def f2OfCF {n:Nat} (i:Fin n) : Fin2 n :=
  Nat.brecOn (motive:=fun n=>Fin n → Fin2 n) n f2OfBody i
theorem f2ToValuePA (_c:F2Cert) {n:Nat} (i:Fin2 n) : (f2ToCF i).val=i.toNat := by
  induction i with
  | fz=>rfl
  | fs i ih=>exact congrArg Nat.succ ih
theorem f2OfValuePA (c:F2Cert) {n:Nat} (i:Fin n) : (f2OfCF i).toNat=i.val := by
  induction n with
  | zero=>exact Fin.elim0 i
  | succ n ih=>
    obtain ⟨i,h⟩:=i
    cases i with
    | zero=>rfl
    | succ i=>exact congrArg Nat.succ (ih ⟨i,f2Unshift c h⟩)
theorem f2OfToDirect {n:Nat} (i:Fin2 n) : f2OfCF (f2ToCF i)=i := by
  induction i with
  | fz=>rfl
  | fs i ih=>exact congrArg Fin2.fs ih
theorem f2ValueInjPA (c:F2Cert) {n:Nat} (i j:Fin2 n) (e:i.toNat=j.toNat) : i=j := by
  have eqFin:f2ToCF i=f2ToCF j:=Fin.eq_of_val_eq ((f2ToValuePA c i).trans (e.trans (f2ToValuePA c j).symm))
  exact (f2OfToDirect i).symm.trans ((congrArg f2OfCF eqFin).trans (f2OfToDirect j))
theorem f2CastValueCF {n:Nat} (i:Fin2 n) : i.castSucc.toNat=i.toNat := by
  induction i with
  | fz=>rfl
  | fs i ih=>exact congrArg Nat.succ ih
theorem f2LastValueCF (n:Nat) : (@Fin2.last n).toNat=n := by
  induction n with
  | zero=>rfl
  | succ n ih=>exact congrArg Nat.succ ih
theorem f2ComplementPA (c:F2Cert) {n:Nat} (i:Fin2 n) : i.toNat+i.rev.toNat+1=n := by
  induction i with
  | fz=>
    rename_i n
    change 0+(@Fin2.last n).toNat+1=n+1
    rw [f2LastValueCF,Nat.zero_add]
  | fs i ih=>
    change (i.toNat+1)+i.rev.castSucc.toNat+1=_
    rw [f2CastValueCF]
    exact f2Left c _ _ _ ih
theorem f2RevLastPA (c:F2Cert) (n:Nat) : (@Fin2.last n).rev=Fin2.fz := by
  apply f2ValueInjPA c
  have h:=f2ComplementPA c (@Fin2.last n)
  rw [f2LastValueCF] at h
  exact f2Unique c (n+1) n _ 0 h (by rw [Nat.add_zero])
theorem f2RevCastPA (c:F2Cert) {n:Nat} (i:Fin2 n) : i.castSucc.rev=Fin2.fs i.rev := by
  apply f2ValueInjPA c
  have h:=f2ComplementPA c i.castSucc
  rw [f2CastValueCF] at h
  exact f2Unique c (n+1) i.toNat _ _ h (f2Right c n _ _ (f2ComplementPA c i))
theorem f2RevRevPA (c:F2Cert) {n:Nat} (i:Fin2 n) : i.rev.rev=i := by
  apply f2ValueInjPA c
  have h:=f2ComplementPA c i
  have g:=f2ComplementPA c i.rev
  rw [Nat.add_comm i.toNat i.rev.toNat] at h
  exact f2Unique c n i.rev.toNat _ _ g h
theorem f2ToFS (c:F2Cert) {n:Nat} (i:Fin2 n) : f2ToCF (Fin2.fs i)=f2SuccCF (f2ToCF i) := by
  apply Fin.eq_of_val_eq
  exact (f2ToValuePA c _).trans (congrArg Nat.succ (f2ToValuePA c i)).symm
theorem f2OfZero (c:F2Cert) (n:Nat) : f2OfCF (f2ZeroCF n)=(@Fin2.fz n) :=
  f2ValueInjPA c _ _ (f2OfValuePA c _)
theorem f2OfSucc (c:F2Cert) {n:Nat} (i:Fin n) : f2OfCF (f2SuccCF i)=Fin2.fs (f2OfCF i) := by
  apply f2ValueInjPA c
  exact (f2OfValuePA c _).trans (congrArg Nat.succ (f2OfValuePA c i)).symm
theorem f2ToOf (c:F2Cert) {n:Nat} (i:Fin n) : f2ToCF (f2OfCF i)=i :=
  Fin.eq_of_val_eq ((f2ToValuePA c _).trans (f2OfValuePA c i))
theorem f2OfTo (c:F2Cert) {n:Nat} (i:Fin2 n) : f2OfCF (f2ToCF i)=i :=
  f2ValueInjPA c _ _ ((f2OfValuePA c _).trans (f2ToValuePA c i))
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u v
-- Specialize the dependent Fin2 eliminator to a constant result.
noncomputable def vec3ConsCF {α:Type u} {n:Nat} (a:α) (v:Vector3 α n) : Vector3 α (n+1) :=
  fun i=>Fin2.rec (motive:=fun n _=>match n with | 0=>α | k+1=>Vector3 α k → α)
    (fun {_} _=>a) (fun {_} i _ v=>v i) i v
def vec3HeadCF {α:Type u} {n:Nat} (v:Vector3 α (n+1)) : α := v Fin2.fz
def vec3TailCF {α:Type u} {n:Nat} (v:Vector3 α (n+1)) : Vector3 α n := fun i=>v (Fin2.fs i)
-- Actual Vector3.recOn uses dependent transport. When its motive is
-- independent of the vector, both equality transports are over a reflexive
-- type equality and erase by proof irrelevance.
noncomputable def vec3FoldBody {α:Type u} {C:Nat → Sort v} (h0:C 0) (hs:∀ n:Nat,α → Vector3 α n → C n → C (n+1)) (n:Nat)
    (b:Nat.below (motive:=fun n=>Vector3 α n → C n) n) (x:Vector3 α n) : C n :=
  (match (motive:=(n:Nat) → (_:Vector3 α n) → Nat.below (motive:=fun n=>Vector3 α n → C n) n → C n) n,x with
  | 0,_=>fun _=>h0
  | k+1,x=>fun b=>hs k (vec3HeadCF x) (vec3TailCF x) (b.1 (vec3TailCF x))) b
noncomputable def vec3FoldCF {α:Type u} {C:Nat → Sort v} (h0:C 0) (hs:∀ n:Nat,α → Vector3 α n → C n → C (n+1)) {n:Nat} (v:Vector3 α n) : C n :=
  Nat.brecOn (motive:=fun n=>Vector3 α n → C n) n (vec3FoldBody h0 hs) v
-- A clean computational append for potential later semantic use; no
-- whole native append definitional-equivalence claim is made here.
noncomputable def vec3AppendCF {α:Type u} {m n:Nat} (v:Vector3 α m) (w:Vector3 α n) : Vector3 α (n+m) :=
  vec3FoldCF (C:=fun m=>Vector3 α (n+m)) w (fun _ a _ t=>vec3ConsCF a t) v
noncomputable def vec3AllPCF {α:Type u} {n:Nat} (p:α → Prop) (v:Vector3 α n) : Prop :=
  vec3FoldCF (C:=fun _=>Prop) True (fun _ a v ih=>vec3FoldCF (C:=fun _=>Prop) (p a) (fun _ _ _ _=>p a ∧ ih) v) v
noncomputable def vec3ListCF {α:Type u} {n:Nat} (v:Vector3 α n) : List α := List.ofFn (fun i:Fin n=>v (f2OfCF i))
theorem vec3ListReadPA {α:Type u} (c:F2Cert) {n:Nat} (v:Vector3 α n) (i:Fin2 n) :
    (vec3ListCF v).rotGetOpt i.toNat=some (v i) := by
  have unshift:VecUnshift:=fun n i h=>(nLtIff _ _).mpr (f2Unshift c ((nLtIff _ _).mp h))
  have hi:=f2BoundPA c i
  have ef:f2OfCF (⟨i.toNat,hi⟩:Fin n)=i:=by
    have e:(⟨i.toNat,hi⟩:Fin n)=f2ToCF i:=Fin.eq_of_val_eq (f2ToValuePA c i).symm
    exact (congrArg f2OfCF e).trans (f2OfTo c i)
  exact (ofFnOptPA unshift n (fun i=>v (f2OfCF i)) i.toNat hi).trans (congrArg (fun x=>some (v x)) ef)
theorem vec3ListConsPA {α:Type u} (c:F2Cert) {n:Nat} (a:α) (v:Vector3 α n) : vec3ListCF (vec3ConsCF a v)=a::vec3ListCF v := by
  have shift:VecShift:=fun n i h=>(nLtIff _ _).mpr (f2Shift c ((nLtIff _ _).mp h))
  have unshift:VecUnshift:=fun n i h=>(nLtIff _ _).mpr (f2Unshift c ((nLtIff _ _).mp h))
  have zero:VecZero:=fun n=>(nLtIff _ _).mpr (f2Zero c n)
  change List.ofFn (fun i:Fin (n+1)=>vec3ConsCF a v (f2OfCF i)) = a::List.ofFn (fun i:Fin n=>v (f2OfCF i))
  rw [ofFnSuccCF]
  apply congrArg (List.cons a)
  apply ofFnPointwisePA shift unshift zero
  intro i
  have e:=f2OfSucc c i
  exact congrArg (vec3ConsCF a v) e
theorem vec3ConsZeroPA {α:Type u} (c:F2Cert) {n:Nat} (a:α) (v:Vector3 α n) : vec3ConsCF a v Fin2.fz=a := by
  have h:=vec3ListReadPA c (vec3ConsCF a v) Fin2.fz
  rw [vec3ListConsPA c] at h
  exact Option.some.inj h.symm
theorem vec3ConsSuccPA {α:Type u} (c:F2Cert) {n:Nat} (a:α) (v:Vector3 α n) (i:Fin2 n) : vec3ConsCF a v (Fin2.fs i)=v i := by
  have h:=vec3ListReadPA c (vec3ConsCF a v) (Fin2.fs i)
  rw [vec3ListConsPA c] at h
  exact Option.some.inj (h.symm.trans (vec3ListReadPA c v i))

theorem vec3ListHeadTailPA {α:Type u} (c:F2Cert) {n:Nat} (v:Vector3 α (n+1)) :
    vec3ListCF v=vec3HeadCF v::vec3ListCF (vec3TailCF v) := by
  have shift:VecShift:=fun n i h=>(nLtIff _ _).mpr (f2Shift c ((nLtIff _ _).mp h))
  have unshift:VecUnshift:=fun n i h=>(nLtIff _ _).mpr (f2Unshift c ((nLtIff _ _).mp h))
  have zero:VecZero:=fun n=>(nLtIff _ _).mpr (f2Zero c n)
  change List.ofFn (fun i:Fin (n+1)=>v (f2OfCF i))=vec3HeadCF v::List.ofFn (fun i:Fin n=>vec3TailCF v (f2OfCF i))
  rw [ofFnSuccCF]
  apply congrArg (List.cons (vec3HeadCF v))
  apply ofFnPointwisePA shift unshift zero
  intro i
  exact congrArg v (f2OfSucc c i)
theorem vec3AllPHeadTailCF {α:Type u} {n:Nat} (p:α → Prop) (v:Vector3 α (n+1)) :
    vec3AllPCF p v↔p (vec3HeadCF v) ∧ vec3AllPCF p (vec3TailCF v) := by
  cases n with
  | zero=>
    constructor
    · intro h;exact ⟨h,True.intro⟩
    · intro h;exact h.1
  | succ n=>exact Iff.rfl
theorem vec3AllPListPA {α:Type u} (c:F2Cert) {n:Nat} (p:α → Prop) (v:Vector3 α n) :
    vec3AllPCF p v↔∀ a∈vec3ListCF v,p a := by
  have shift:VecShift:=fun n i h=>(nLtIff _ _).mpr (f2Shift c ((nLtIff _ _).mp h))
  have unshift:VecUnshift:=fun n i h=>(nLtIff _ _).mpr (f2Unshift c ((nLtIff _ _).mp h))
  have zero:VecZero:=fun n=>(nLtIff _ _).mpr (f2Zero c n)
  induction n with
  | zero=>
    constructor
    · intro _ x hx;nomatch hx
    · intro _;exact True.intro
  | succ n ih=>
    rw [vec3ListHeadTailPA c]
    constructor
    · intro h a ha
      have e:=(vec3AllPHeadTailCF p v).mp h
      cases (basicConsMemPA shift unshift zero a (vec3HeadCF v) (vec3ListCF (vec3TailCF v))).mp ha with
      | inl e'=>exact e'.symm ▸ e.1
      | inr hmem=>exact (ih (vec3TailCF v)).mp e.2 a hmem
    · intro h
      exact (vec3AllPHeadTailCF p v).mpr ⟨h _ (List.Mem.head _),(ih _).mpr (fun a ha=>h a (List.Mem.tail _ ha))⟩
theorem vec3AllPPointPA {α:Type u} (c:F2Cert) {n:Nat} (p:α → Prop) (v:Vector3 α n) :
    vec3AllPCF p v↔∀ i:Fin2 n,p (v i) := by
  have shift:VecShift:=fun n i h=>(nLtIff _ _).mpr (f2Shift c ((nLtIff _ _).mp h))
  have unshift:VecUnshift:=fun n i h=>(nLtIff _ _).mpr (f2Unshift c ((nLtIff _ _).mp h))
  have zero:VecZero:=fun n=>(nLtIff _ _).mpr (f2Zero c n)
  have hlen:(vec3ListCF v).length=n:=ofFnLenCF _ _
  constructor
  · intro h i
    have hi:i.toNat<(vec3ListCF v).length:=hlen.symm ▸ f2BoundPA c i
    have e:(vec3ListCF v).get ⟨i.toNat,hi⟩=v i:=Option.some.inj ((rotGetSome _ _ hi).symm.trans (vec3ListReadPA c v i))
    exact e ▸ ((vec3AllPListPA c p v).mp h _ (basicGetMemPA unshift _ ⟨i.toNat,hi⟩))
  · intro h
    apply (vec3AllPListPA c p v).mpr
    intro a ha
    obtain ⟨i,e⟩:=basicMemGetPA shift zero ha
    have hi:i.val<n:=Eq.mp (congrArg (fun k=>i.val<k) hlen) i.isLt
    have ec:(vec3ListCF v).get i=v (f2OfCF ⟨i.val,hi⟩):=ofFnGetPA unshift n (fun i=>v (f2OfCF i)) i.val i.isLt hi
    exact (ec.symm.trans e) ▸ h (f2OfCF ⟨i.val,hi⟩)
theorem vec3AllPConsPA {α:Type u} (c:F2Cert) {n:Nat} (p:α → Prop) (a:α) (v:Vector3 α n) :
    vec3AllPCF p (vec3ConsCF a v)↔p a ∧ vec3AllPCF p v := by
  have h:=(vec3AllPListPA c p (vec3ConsCF a v))
  have g:=(vec3AllPListPA c p v)
  rw [vec3ListConsPA c] at h
  exact ⟨fun h'=>⟨h.mp h' a (List.Mem.head _),g.mpr (fun x hx=>h.mp h' x (List.Mem.tail a hx))⟩,fun hr=>h.mpr (fun x hx=>by cases hx with | head=>exact hr.1 | tail _ hx=>exact g.mp hr.2 x hx)⟩
theorem vec3AllPImpPA {α:Type u} (c:F2Cert) {n:Nat} {p q:α → Prop} (h:∀ x,p x → q x) {v:Vector3 α n} (hp:vec3AllPCF p v) :
    vec3AllPCF q v := (vec3AllPPointPA c q v).mpr (fun i=>h _ ((vec3AllPPointPA c p v).mp hp i))
end Peanlib.ScopeListSum

namespace Peanlib.Fin2Native
universe u
def casesCF {n:Nat} {C:Fin2 (n+1) → Sort u} (H1:C (@Fin2.fz n)) (H2:∀ a:Fin2 n,C (Fin2.fs a)) (x:Fin2 (n+1)) : C x :=
  Fin2.casesOn (motive:=fun k z=>n+1=k → HEq x z → C x) x
    (fun {_k} h=>Eq.ndrec (motive:=fun k=>HEq x (@Fin2.fz k) → C x)
      (fun e=>Eq.ndrec (motive:=C) H1 (eq_of_heq e).symm) (Nat.succ.inj h))
    (fun {_k} a h=>(Eq.ndrec (motive:=fun k=>∀ (a:Fin2 k),HEq x (Fin2.fs a) → C x)
      (fun a e=>Eq.ndrec (motive:=C) (H2 a) (eq_of_heq e).symm) (Nat.succ.inj h)) a)
    rfl (HEq.refl x)
def consCF {A:Type u} {n:Nat} (a:A) (v:Vector3 A n) : Vector3 A (n+1) := fun i=>casesCF (n:=n) (C:=fun _=>A) a v i
end Peanlib.Fin2Native

namespace Peanlib.ScopeListSum
universe u v
noncomputable def vec3NativeAppendCF {A:Type u} {m n:Nat} (v:Vector3 A m) (w:Vector3 A n) : Vector3 A (n+m) :=
  vec3FoldCF (C:=fun m=>Vector3 A (n+m)) w (fun _ a _ t=>Peanlib.Fin2Native.consCF a t) v
theorem vec3ListNativeConsPA {A:Type u} (c:F2Cert) {n:Nat} (a:A) (v:Vector3 A n) :
    vec3ListCF (Peanlib.Fin2Native.consCF a v)=a::vec3ListCF v := by
  have shift:VecShift:=fun n i h=>(nLtIff _ _).mpr (f2Shift c ((nLtIff _ _).mp h))
  have unshift:VecUnshift:=fun n i h=>(nLtIff _ _).mpr (f2Unshift c ((nLtIff _ _).mp h))
  have zero:VecZero:=fun n=>(nLtIff _ _).mpr (f2Zero c n)
  change List.ofFn (fun i:Fin (n+1)=>Peanlib.Fin2Native.consCF a v (f2OfCF i)) = a::List.ofFn (fun i:Fin n=>v (f2OfCF i))
  rw [ofFnSuccCF]
  apply congrArg (List.cons a)
  apply ofFnPointwisePA shift unshift zero
  intro i
  exact congrArg (Peanlib.Fin2Native.consCF a v) (f2OfSucc c i)
theorem f2LeftNatCF {n:Nat} (i:Fin2 n) (k:Nat) : (Fin2.left k i).toNat=i.toNat := by
  induction i with
  | fz=>rfl
  | fs i ih=>exact congrArg Nat.succ ih
theorem f2AddNatCF {n:Nat} (i:Fin2 n) (k:Nat) : (Fin2.add i k).toNat=i.toNat+k := by
  induction k with
  | zero=>rfl
  | succ k ih=>exact congrArg Nat.succ ih
theorem vec3AppendListPA {A:Type u} (c:F2Cert) {m n:Nat} (v:Vector3 A m) (w:Vector3 A n) :
    vec3ListCF (vec3NativeAppendCF v w)=vec3ListCF v++vec3ListCF w := by
  induction m with
  | zero=>rfl
  | succ m ih=>
    calc
      _=vec3HeadCF v::vec3ListCF (vec3NativeAppendCF (vec3TailCF v) w):=
        vec3ListNativeConsPA c (vec3HeadCF v) (vec3NativeAppendCF (vec3TailCF v) w)
      _=vec3HeadCF v::(vec3ListCF (vec3TailCF v)++vec3ListCF w):=
        congrArg (List.cons (vec3HeadCF v)) (ih (vec3TailCF v))
      _=(vec3HeadCF v::vec3ListCF (vec3TailCF v))++vec3ListCF w:=rfl
      _=_:=congrArg (fun l=>l++vec3ListCF w) (vec3ListHeadTailPA c v).symm
theorem vec3AppendLeftPA {A:Type u} (c:F2Cert) {m:Nat} (i:Fin2 m) (v:Vector3 A m) {n:Nat} (w:Vector3 A n) :
    vec3NativeAppendCF v w (Fin2.left n i)=v i := by
  have read:=vec3ListReadPA c (vec3NativeAppendCF v w) (Fin2.left n i)
  rw [vec3AppendListPA c, f2LeftNatCF] at read
  have hi:i.toNat<(vec3ListCF v).length := (ofFnLenCF _ _).symm ▸ f2BoundPA c i
  exact Option.some.inj (read.symm.trans ((rotGetAppendLeft (vec3ListCF v) (vec3ListCF w) _ hi).trans (vec3ListReadPA c v i)))
theorem vec3AppendAddPA {A:Type u} (c:F2Cert) {m:Nat} (v:Vector3 A m) {n:Nat} (w:Vector3 A n) (i:Fin2 n) :
    vec3NativeAppendCF v w (Fin2.add i m)=w i := by
  have read:=vec3ListReadPA c (vec3NativeAppendCF v w) (Fin2.add i m)
  rw [vec3AppendListPA c, f2AddNatCF, Nat.add_comm i.toNat m] at read
  have hlen:(vec3ListCF v).length=m:=ofFnLenCF _ _
  have read':(vec3ListCF v++vec3ListCF w).rotGetOpt ((vec3ListCF v).length+i.toNat)=some (vec3NativeAppendCF v w (Fin2.add i m)) :=
    Eq.mpr (congrArg (fun k=> (vec3ListCF v++vec3ListCF w).rotGetOpt (k+i.toNat)=some (vec3NativeAppendCF v w (Fin2.add i m))) hlen) read
  exact Option.some.inj (read'.symm.trans ((rotGetAppendAt (vec3ListCF v) (vec3ListCF w) i.toNat).trans (vec3ListReadPA c w i)))
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u v
def vec3ConsChecked {A:Type u} (c:F2Cert) {n:Nat} (a:A) (v:Vector3 A n) :
    {w:Vector3 A (n+1)//vec3ListCF w=a::vec3ListCF v} :=
  ⟨Peanlib.Fin2Native.consCF a v,vec3ListNativeConsPA c a v⟩
noncomputable def vec3AppendChecked {A:Type u} (c:F2Cert) {m n:Nat} (v:Vector3 A m) (w:Vector3 A n) :
    {t:Vector3 A (n+m)//vec3ListCF t=vec3ListCF v++vec3ListCF w} :=
  ⟨vec3NativeAppendCF v w,vec3AppendListPA c v w⟩
theorem vec3AppendNilPA {A:Type u} (c:F2Cert) {n:Nat} (w:Vector3 A n) :
    (vec3AppendChecked c (Vector3.nil:Vector3 A 0) w).val=w :=
  Eq.refl (vec3AppendChecked c (Vector3.nil:Vector3 A 0) w).val
theorem vec3AppendConsPA {A:Type u} (c:F2Cert) {m n:Nat} (a:A) (v:Vector3 A m) (w:Vector3 A n) :
    (vec3AppendChecked c (Peanlib.Fin2Native.consCF a v) w).val=Peanlib.Fin2Native.consCF a (vec3AppendChecked c v w).val :=
  Eq.refl (vec3AppendChecked c (Peanlib.Fin2Native.consCF a v) w).val
theorem vec3ConsElimComputePA {A:Type u} (c:F2Cert) {n:Nat}
    {C:Vector3 A (n+1) → Sort v} {H:∀ (a:A) (t:Vector3 A n),C (Peanlib.Fin2Native.consCF a t)}
    {a:A} {t:Vector3 A n} :
    H (vec3HeadCF (vec3ConsChecked c a t).val) (vec3TailCF (vec3ConsChecked c a t).val)=H a t :=
  Eq.refl (H (vec3HeadCF (vec3ConsChecked c a t).val) (vec3TailCF (vec3ConsChecked c a t).val))
noncomputable def vec3AllPChecked {A:Type u} (c:F2Cert) {n:Nat} (p:A → Prop) (v:Vector3 A n) :
    {P:Prop//P↔∀ a∈vec3ListCF v,p a} := ⟨vec3AllPCF p v,vec3AllPListPA c p v⟩
theorem vec3AllPNilPA {A:Type u} (c:F2Cert) (p:A → Prop) :
    (vec3AllPChecked c p (Vector3.nil:Vector3 A 0)).val=True :=
  Eq.refl (vec3AllPChecked c p (Vector3.nil:Vector3 A 0)).val
theorem vec3AllPSinglePA {A:Type u} (c:F2Cert) (p:A → Prop) (a:A) :
    (vec3AllPChecked c p (Peanlib.Fin2Native.consCF a (Vector3.nil:Vector3 A 0))).val=p a :=
  Eq.refl (vec3AllPChecked c p (Peanlib.Fin2Native.consCF a (Vector3.nil:Vector3 A 0))).val
end Peanlib.ScopeListSum

universe u v

namespace Peanlib.ScopeListSum
theorem scopeExact_vector3_a9c1907f866cc578 : ∀ {A:Type u} {n:Nat} (w:Vector3 A n),(vec3AppendChecked Replay.exportedNegative (Vector3.nil:Vector3 A 0) w).val=w := by
  intro A n w
  have cert : F2Cert := Replay.exportedNegative
  exact vec3AppendNilPA cert w

theorem scopeExact_vector3_9105669507b99a8b : ∀ {A:Type u} {m n:Nat} (a:A) (v:Vector3 A m) (w:Vector3 A n),(vec3AppendChecked Replay.exportedNegative (Peanlib.Fin2Native.consCF a v) w).val=Peanlib.Fin2Native.consCF a (vec3AppendChecked Replay.exportedNegative v w).val := by
  intro A m n a v w
  have cert : F2Cert := Replay.exportedNegative
  exact vec3AppendConsPA cert a v w

theorem scopeExact_vector3_2347bfa6f971e35e : ∀ {A:Type u} {n:Nat} {C:Vector3 A (n+1) → Sort v} {H:∀ (a:A) (t:Vector3 A n),C (Peanlib.Fin2Native.consCF a t)} {a:A} {t:Vector3 A n},H (vec3HeadCF (vec3ConsChecked Replay.exportedNegative a t).val) (vec3TailCF (vec3ConsChecked Replay.exportedNegative a t).val)=H a t := by
  intro A n C H a t
  have cert : F2Cert := Replay.exportedNegative
  exact vec3ConsElimComputePA cert

theorem scopeExact_vector3_8882b4ec6ae6e88e : ∀ {A:Type u} (p:A → Prop),(vec3AllPChecked Replay.exportedNegative p (Vector3.nil:Vector3 A 0)).val=True := by
  intro A p
  have cert : F2Cert := Replay.exportedNegative
  exact vec3AllPNilPA cert p

theorem scopeExact_vector3_a5f6c254745c1a05 : ∀ {A:Type u} (p:A → Prop) (a:A),(vec3AllPChecked Replay.exportedNegative p (Peanlib.Fin2Native.consCF a (Vector3.nil:Vector3 A 0))).val=p a := by
  intro A p a
  have cert : F2Cert := Replay.exportedNegative
  exact vec3AllPSinglePA cert p a

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_vector3_a9c1907f866cc578
#print axioms Peanlib.ScopeListSum.scopeExact_vector3_9105669507b99a8b
#print axioms Peanlib.ScopeListSum.scopeExact_vector3_2347bfa6f971e35e
#print axioms Peanlib.ScopeListSum.scopeExact_vector3_8882b4ec6ae6e88e
#print axioms Peanlib.ScopeListSum.scopeExact_vector3_a5f6c254745c1a05

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Vector3.append_nil
  let proof := `Peanlib.ScopeListSum.scopeExact_vector3_a9c1907f866cc578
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
#print axioms Peanlib.ScopeListSum.scopeExact_vector3_a9c1907f866cc578

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Vector3.append_cons
  let proof := `Peanlib.ScopeListSum.scopeExact_vector3_9105669507b99a8b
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
#print axioms Peanlib.ScopeListSum.scopeExact_vector3_9105669507b99a8b

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Vector3.consElim_cons
  let proof := `Peanlib.ScopeListSum.scopeExact_vector3_2347bfa6f971e35e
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
#print axioms Peanlib.ScopeListSum.scopeExact_vector3_2347bfa6f971e35e

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `vectorAllP_nil
  let proof := `Peanlib.ScopeListSum.scopeExact_vector3_8882b4ec6ae6e88e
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
#print axioms Peanlib.ScopeListSum.scopeExact_vector3_8882b4ec6ae6e88e

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `vectorAllP_singleton
  let proof := `Peanlib.ScopeListSum.scopeExact_vector3_a5f6c254745c1a05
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
#print axioms Peanlib.ScopeListSum.scopeExact_vector3_a5f6c254745c1a05
