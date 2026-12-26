import Lean.Util.CollectAxioms
import Mathlib.Data.List.Permutation
import Replay
namespace Peanlib.ScopeListSum
universe u
abbrev NEx (P : Nat → Prop) := (∀ x, P x → False) → False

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

abbrev VecShift := ∀ n i,NLt i n→NLt (i+1) (n+1)

abbrev VecUnshift := ∀ n i,NLt (i+1) (n+1)→NLt i n

abbrev VecZero := ∀ n,NLt 0 (n+1)

abbrev SortStrict := ∀ i j:Nat,NLe i j→(i=j→False)→NLt i j

abbrev SortTrans := ∀ i j k:Nat,NLt i j→NLt j k→NLt i k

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

def _root_.List.rotGetOpt {α:Type u} : List α→Nat→Option α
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


theorem sortPairIndexPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:α→α→Prop) (l:List α) :
    List.Pairwise r l↔∀ (i j:Fin l.length),i.val<j.val→r (l.get i) (l.get j) := by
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
abbrev BasicLEShift := ∀ n m:Nat,NLe n m→NLe (n+1) (m+1)
abbrev BasicLEUnshift := ∀ n m:Nat,NLe (n+1) (m+1)→NLe n m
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
theorem basicExistsGetPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (p:α→Prop) :
    (∃ a,a∈l ∧ p a)↔∃ i:Fin l.length,p (l.get i) := by
  constructor
  · intro h;obtain ⟨a,ha,hp⟩:=h
    obtain ⟨i,e⟩:=basicMemGetPA shift zero ha
    exact ⟨i,e.symm ▸ hp⟩
  · intro h;obtain ⟨i,hp⟩:=h
    exact ⟨l.get i,basicGetMemPA unshift l i,hp⟩
theorem basicForallGetPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (p:α→Prop) :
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
theorem basicMapLengthCF {α:Type u} {β:Type v} (f:α→β) (l:List α) : (l.map f).length=l.length := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg Nat.succ ih
theorem basicMapReadPA {α:Type u} {β:Type v} (unshift:VecUnshift) (f:α→β) (l:List α) (i:Nat) (h:i<l.length) (hm:i<(l.map f).length) : f (l.get ⟨i,h⟩)=(l.map f).get ⟨i,hm⟩ := by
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
    (h:∀ i, i<max l.length t.length→l.rotGetOpt i=t.rotGetOpt i) : l=t := by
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
theorem basicPmapLengthCF {α:Type u} {β:Type v} {P:α→Prop} (f:∀ a,P a→β) (l:List α) (H:∀ a,a∈l→P a) : (l.pmap f H).length=l.length := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg Nat.succ (ih _)
theorem basicAttachLenCF {α:Type u} (l:List α) : l.attach.length=l.length := basicPmapLengthCF (fun a h=>(⟨a,h⟩:{x // x∈l})) l (fun _ h=>h)
theorem basicPmapValReadPA {α:Type u} {P:α→Prop} (unshift:VecUnshift) (l:List α) (H:∀ a,a∈l→P a) (i:Nat)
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

abbrev VecComplement := ∀ n i j,i+j+1=n→NLt j n

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u v
abbrev BasicOutside := ∀ n i:Nat,(NLt i n→False)→NLe n i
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
theorem basicConsExistsPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (p:α→Prop) (a:α) (l:List α) : (∃ x,x∈a::l ∧ p x)↔p a ∨ ∃ x,x∈l ∧ p x := by
  constructor
  · intro h;obtain ⟨x,hx,hp⟩:=h
    cases (basicConsMemPA shift unshift zero x a l).mp hx with
    | inl e=>exact Or.inl (e ▸ hp)
    | inr e=>exact Or.inr ⟨x,e,hp⟩
  · intro h
    cases h with
    | inl h=>exact ⟨a,(basicConsMemPA shift unshift zero a a l).mpr (Or.inl rfl),h⟩
    | inr h=>obtain ⟨x,hx,hp⟩:=h;exact ⟨x,(basicConsMemPA shift unshift zero x a l).mpr (Or.inr hx),hp⟩
theorem basicMapMemPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→β) (l:List α) (b:β) :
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
theorem basicMapMemInjPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→β) (inj:Function.Injective f) (l:List α) (a:α) : f a∈l.map f↔a∈l := by
  constructor
  · intro h;obtain ⟨b,hb,e⟩:=(basicMapMemPA shift unshift zero f l (f a)).mp h
    exact inj e ▸ hb
  · intro h;exact (basicMapMemPA shift unshift zero f l (f a)).mpr ⟨a,h,rfl⟩
theorem basicMapMemInvPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→α) (inv:Function.Involutive f) (l:List α) (a:α) : a∈l.map f↔f a∈l := by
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
theorem basicMapLeftInvPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→β) (g:β→α) (h:Function.LeftInverse f g) : Function.LeftInverse (List.map f) (List.map g) := by
  intro l
  have e:((l.map g).map f).length=l.length:=(basicMapLengthCF f (l.map g)).trans (basicMapLengthCF g l)
  apply basicExtGetPA shift zero _ _ e
  intro i hi hj
  have hg:i<(l.map g).length:=(basicMapLengthCF g l).symm ▸ hj
  exact (basicMapReadPA unshift f (l.map g) i hg hi).symm.trans ((congrArg f (basicMapReadPA unshift g l i hj hg).symm).trans (h (l.get ⟨i,hj⟩)))
theorem basicMapLeftInvIffPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→β) (g:β→α) :
    Function.LeftInverse (List.map f) (List.map g)↔Function.LeftInverse f g := by
  constructor
  · intro h b
    have e:[f (g b)]=[b]:=h [b]
    exact (basicSingletonMemPA shift unshift zero (f (g b)) b).mp (e ▸ List.Mem.head [])
  · exact basicMapLeftInvPA shift unshift zero f g
theorem basicMapInjPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→β) (h:Function.Injective f) : Function.Injective (List.map f) := by
  intro l t e
  have el:l.length=t.length:=(basicMapLengthCF f l).symm.trans ((congrArg List.length e).trans (basicMapLengthCF f t))
  apply basicExtGetPA shift zero l t el
  intro i hi hj
  have hm:i<(l.map f).length:=(basicMapLengthCF f l).symm ▸ hi
  have hn:i<(t.map f).length:=(basicMapLengthCF f t).symm ▸ hj
  apply h
  exact (basicMapReadPA unshift f l i hi hm).trans ((basicGetEqualCF (l.map f) (t.map f) e i hm hn).trans (basicMapReadPA unshift f t i hj hn).symm)
theorem basicMapInjIffPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→β) : Function.Injective (List.map f)↔Function.Injective f := by
  constructor
  · intro h a b e
    have ex:[a]=[b]:=h (congrArg (fun x=>[x]) e)
    exact (basicSingletonMemPA shift unshift zero a b).mp (ex ▸ List.Mem.head [])
  · exact basicMapInjPA shift unshift zero f
theorem basicMapSurjPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→β) (h:Function.Surjective f) : Function.Surjective (List.map f) := by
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
theorem basicMapSurjIffPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→β) : Function.Surjective (List.map f)↔Function.Surjective f := by
  constructor
  · intro h b
    obtain ⟨l,e⟩:=h [b]
    have hm:b∈l.map f:=e.symm ▸ List.Mem.head []
    obtain ⟨a,ha,ea⟩:=(basicMapMemPA shift unshift zero f l b).mp hm
    exact ⟨a,ea⟩
  · exact basicMapSurjPA shift unshift zero f
theorem basicMapCongrPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (f g:α→β) (h:∀ a∈l,f a=g a) : l.map f=l.map g := by
  apply basicExtGetPA shift zero _ _ ((basicMapLengthCF f l).trans (basicMapLengthCF g l).symm)
  intro i hi hj
  have hl:i<l.length:=basicMapLengthCF f l ▸ hi
  exact (basicMapReadPA unshift f l i hl hi).symm.trans ((h _ (basicGetMemPA unshift l ⟨i,hl⟩)).trans (basicMapReadPA unshift g l i hl hj))
theorem basicFilterMapEqLenPA {α:Type u} {β:Type v} (s:BasicLEShift) (f:α→Option β) (l:List α) : (l.filterMap f).length≤l.length := by
  induction l with
  | nil=>exact Nat.le_refl _
  | cons a l ih=>
    change (match f a with | none=>l.filterMap f | some b=>b::l.filterMap f).length≤l.length+1
    cases e:f a with
    | none=>exact Nat.le.step ih
    | some b=>exact (nLeIff _ _).mp (s _ _ ((nLeIff _ _).mpr ih))
theorem basicFilterMapEqMapPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (s:BasicLEShift) (f:α→Option β) (g:α→β) (l:List α) :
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
theorem basicFilterMapCongrPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f g:α→Option β) (l:List α) (h:∀ a∈l,f a=g a) : l.filterMap f=l.filterMap g := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    have ha:=h a ((basicConsMemPA shift unshift zero a a l).mpr (Or.inl rfl))
    have ht:=ih (fun x hx=>h x ((basicConsMemPA shift unshift zero x a l).mpr (Or.inr hx)))
    change (match f a with | none=>l.filterMap f | some b=>b::l.filterMap f)=(match g a with | none=>l.filterMap g | some b=>b::l.filterMap g)
    rw [ha,ht]
theorem basicFlatMapPurePA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→β) (l:List α) : l.flatMap (fun a=>[f a])=l.map f := by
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
theorem basicFilterMapFlatPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→Option β) (l:List α) : l.filterMap f=l.flatMap (fun a=>(f a).toList) := by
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
theorem basicFilterMapMemPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→Option β) (l:List α) (b:β) (h:b∈l.filterMap f) : ∃ a,a∈l ∧ f a=some b := by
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
theorem basicMapComposePA {α:Type u} {β:Type v} {γ:Type w} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (h:β→γ) (g:α→β) (l:List α) : l.map (h∘g)=(l.map g).map h := by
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
universe u v w z
theorem permAuxFirstLenCF {α:Type u} {β:Type v} (t:α) (ts ys:List α) (r:List β) (f:List α→β) :
    (List.permutationsAux2 t ts r ys f).1.length=ys.length+ts.length := by
  induction ys generalizing f with
  | nil=>exact (Nat.zero_add _).symm
  | cons a ys ih=>exact (congrArg Nat.succ (ih _)).trans (Nat.succ_add _ _).symm
theorem permAuxFirstReadPA {α:Type u} {β:Type v} (unshift:VecUnshift) (t:α) (ts ys:List α) (r:List β) (f:List α→β) (i:Nat)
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
theorem permAuxFirstPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (t:α) (ts ys:List α) (r:List β) (f:List α→β) :
    (List.permutationsAux2 t ts r ys f).1=ys++ts := by
  apply basicExtGetPA shift zero _ _ ((permAuxFirstLenCF t ts ys r f).trans (rotAppendLen ys ts).symm)
  exact permAuxFirstReadPA unshift t ts ys r f
theorem permAuxSecondConsPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (t:α) (ts:List α) (r:List β) (y:α) (ys:List α) (f:List α→β) :
    (List.permutationsAux2 t ts r (y::ys) f).2=f (t::y::ys++ts)::(List.permutationsAux2 t ts r ys (fun x=>f (y::x))).2 := by
  change f (t::y::(List.permutationsAux2 t ts r ys (fun x=>f (y::x))).1)::(List.permutationsAux2 t ts r ys (fun x=>f (y::x))).2=_
  rw [permAuxFirstPA shift unshift zero]
  rfl
theorem permAuxSecondLenCF {α:Type u} {β:Type v} (t:α) (ts ys:List α) (r:List β) (f:List α→β) :
    (List.permutationsAux2 t ts r ys f).2.length=ys.length+r.length := by
  induction ys generalizing f with
  | nil=>exact (Nat.zero_add _).symm
  | cons a ys ih=>exact (congrArg Nat.succ (ih _)).trans (Nat.succ_add _ _).symm
theorem permAuxSecondAppendPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (t:α) (ts ys:List α) (r:List β) (f:List α→β) :
    (List.permutationsAux2 t ts [] ys f).2++r=(List.permutationsAux2 t ts r ys f).2 := by
  induction ys generalizing f with
  | nil=>rfl
  | cons a ys ih=>
    rw [permAuxSecondConsPA shift unshift zero,permAuxSecondConsPA shift unshift zero]
    exact congrArg (List.cons (f (t::a::ys++ts))) (ih _)
theorem permAuxSecondCompPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (t:α) (ts ys:List α) (r:List β) (f:List α→β) :
    (List.permutationsAux2 t [] r ys (fun x=>f (x++ts))).2=(List.permutationsAux2 t ts r ys f).2 := by
  induction ys generalizing f with
  | nil=>rfl
  | cons a ys ih=>
    rw [permAuxSecondConsPA shift unshift zero,permAuxSecondConsPA shift unshift zero,rotAppendNil]
    exact congrArg (List.cons (f (t::a::ys++ts))) (ih (fun x=>f (a::x)))
theorem permAuxMapAppendCF {α:Type u} {β:Type v} (g:α→β) (ys ts:List α) : (ys++ts).map g=ys.map g++ts.map g := by
  induction ys with
  | nil=>rfl
  | cons x xs ih=>exact congrArg (List.cons (g x)) ih
theorem permAuxMapPA {α:Type u} {β:Type v} {α':Type w} {β':Type z} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero)
    (g:α→α') (g':β→β') (t:α) (ts ys:List α) (r:List β) (f:List α→β) (f':List α'→β') (H:∀ a,g' (f a)=f' (a.map g)) :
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
theorem permAuxMapIdPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (t:α) (ts ys:List α) (f:List α→β) :
    (List.permutationsAux2 t ts [] ys id).2.map f=(List.permutationsAux2 t ts [] ys f).2 := by
  have e:=permAuxMapPA shift unshift zero id f t ts ys [] id f (fun a=>congrArg f (permMapIdCF a).symm)
  rw [permMapIdCF ts,permMapIdCF ys] at e
  exact e
theorem permAuxSpecPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (t:α) (ts ys:List α) (r:List β) (f:List α→β) :
    (List.permutationsAux2 t ts r ys f).2=((List.permutationsAux2 t [] [] ys id).2.map fun x=>f (x++ts))++r := by
  rw [permAuxMapIdPA shift unshift zero,permAuxSecondCompPA shift unshift zero,permAuxSecondAppendPA shift unshift zero]
theorem permAuxPrimeMapPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→β) (t:α) (ts:List α) :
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
theorem permAuxFirstEqCF {α:Type u} {β:Type v} (t:α) (ts ys:List α) (r:List β) (f g:List α→β) : (List.permutationsAux2 t ts r ys f).1=(List.permutationsAux2 t ts r ys g).1 := by
  induction ys generalizing f g with
  | nil=>rfl
  | cons a ys ih=>exact congrArg (List.cons a) (ih _ _)
theorem permAuxMapCongrCF {α:Type u} {β:Type v} (t:α) (ts ys:List α) (r:List β) (f g:List α→β) (h:∀ x,f x=g x) : (List.permutationsAux2 t ts r ys f).2=(List.permutationsAux2 t ts r ys g).2 := by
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
theorem permFlatMemPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (f:α→List β) (l:List α) (q:β) :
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
def recCF {α:Type u} {C:List α→List α→Sort v} (H0:∀ is,C [] is)
    (H1:∀ t ts is,C ts (t::is)→C is []→C (t::ts) is) : ∀ l₁ l₂,C l₁ l₂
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
theorem recNil {α:Type u} {C:List α→List α→Sort v} (H0:∀ is,C [] is)
    (H1:∀ t ts is,C ts (t::is)→C is []→C (t::ts) is) (l:List α) : recCF H0 H1 [] l=H0 l := by
  delta recCF
  delta recCF._unary
  rw [WellFounded.fix_eq]
theorem recCons {α:Type u} {C:List α→List α→Sort v} (H0:∀ is,C [] is)
    (H1:∀ t ts is,C ts (t::is)→C is []→C (t::ts) is) (t:α) (ts is:List α) :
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
    ∀ q,q∈permAuxCF ts is→q.Perm (ts++is) := by
  apply recCF (C:=fun ts is=>∀ q,q∈permAuxCF ts is→q.Perm (ts++is))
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
theorem permMapFlatMapCF {α:Type u} {β:Type v} {γ:Type w} (g:β→γ) (f:α→List β) (l:List α) :
    (l.flatMap f).map g=l.flatMap (fun x=>(f x).map g) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change (f a++l.flatMap f).map g=(f a).map g++l.flatMap (fun x=>(f x).map g)
    rw [permAuxMapAppendCF,ih]
theorem permFlatMapMapCF {α:Type u} {β:Type v} {γ:Type w} (g:α→β) (f:β→List γ) (l:List α) :
    (l.map g).flatMap f=l.flatMap (fun x=>f (g x)) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg (fun r=>f (g a)++r) ih
theorem permFlatMapCongrCF {α:Type u} {β:Type v} (f g:α→List β) (l:List α) (h:∀ x,f x=g x) :
    l.flatMap f=l.flatMap g := by
  induction l with
  | nil=>rfl
  | cons a l ih=>change f a++l.flatMap f=g a++l.flatMap g;rw [h a,ih]
theorem permPrimeMapPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→β) (ts:List α) :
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
    (l1++a::r1).Perm (l2++a::r2) → (l1++r1).Perm (l2++r2) := by
  suffices ∀ s1 s2 (_:s1.Perm s2) {l1 l2 r1 r2:List α}, l1++a::r1=s1 → l2++a::r2=s2 → (l1++r1).Perm (l2++r2) from (this _ _ · rfl rfl)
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
    (H:l.Perm ([]++is)→(∃ ts':List α,ts'.Perm [] ∧ l=ts'++is) ∨ l∈permAuxCF is []) (p:l.Perm is) : l∈permCF is := by
  cases H p with
  | inl h=>
    obtain ⟨ts,h,e⟩:=h
    have ht:=permNilEqCF h
    subst ts
    exact (basicConsMemPA shift unshift zero l is _).mpr (Or.inl e)
  | inr h=>exact (basicConsMemPA shift unshift zero l is _).mpr (Or.inr h)
-- Induction over the efficient enumeration recursor, guided by the actual PA-indexed insertion membership.
theorem permAuxCompletePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (ts is:List α) :
    ∀ l,l.Perm (is++ts) → (∃ is':List α,is'.Perm is ∧ l=is'++ts) ∨ l∈permAuxCF ts is := by
  apply recCF (C:=fun ts is=>∀ l,l.Perm (is++ts) → (∃ is':List α,is'.Perm is ∧ l=is'++ts) ∨ l∈permAuxCF ts is)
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
universe u
theorem permSubsetLeftPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l r t:List α) (p:l.Perm r) :
    l⊆t↔r⊆t := ⟨fun h _ hm=>h (permMemPA shift unshift zero p.symm _ hm),fun h _ hm=>h (permMemPA shift unshift zero p _ hm)⟩
theorem permSubsetRightPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l r t:List α) (p:l.Perm r) :
    t⊆l↔t⊆r := ⟨fun h _ hm=>permMemPA shift unshift zero p _ (h hm),fun h _ hm=>permMemPA shift unshift zero p.symm _ (h hm)⟩
theorem permSetErasePA {α:Type u} (unshift:VecUnshift) (l:List α) (n:Nat) (h:n<l.length) (a:α) :
    (l.set n a).Perm (a::l.eraseIdx n) := by
  induction l generalizing n with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons b l ih=>
    cases n with
    | zero=>exact List.Perm.refl _
    | succ n=>
      have hn:n<l.length:=(nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr h))
      exact ((ih n hn).cons b).trans (List.Perm.swap a b _)
theorem permReadErasePA {α:Type u} (unshift:VecUnshift) (l:List α) (n:Nat) (h:n<l.length) :
    (l.get ⟨n,h⟩::l.eraseIdx n).Perm l := by
  induction l generalizing n with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>
    cases n with
    | zero=>exact List.Perm.refl _
    | succ n=>
      have hn:n<l.length:=(nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr h))
      exact (List.Perm.swap a (l.get ⟨n,hn⟩) (l.eraseIdx n)).trans ((ih n hn).cons a)
theorem permInsertBoundPA {α:Type u} (u':BasicLEUnshift) (l:List α) (n:Nat) (h:n≤l.length) (a:α) :
    (l.insertIdx n a).Perm (a::l) := by
  induction l generalizing n with
  | nil=>have e:n=0:=Nat.le_antisymm h (Nat.zero_le _);subst n;exact List.Perm.refl _
  | cons b l ih=>
    cases n with
    | zero=>exact List.Perm.refl _
    | succ n=>
      have hn:n≤l.length:=(nLeIff _ _).mp (u' _ _ ((nLeIff _ _).mpr h))
      exact ((ih n hn).cons b).trans (List.Perm.swap a b _)
theorem permInsertOutsidePA {α:Type u} (unshift:VecUnshift) (l:List α) (n:Nat) (h:l.length<n) (a:α) : l.insertIdx n a=l := by
  induction l generalizing n with
  | nil=>cases n with | zero=>nomatch h | succ n=>rfl
  | cons b l ih=>
    cases n with
    | zero=>nomatch h
    | succ n=>exact congrArg (List.cons b) (ih n ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr h))))
theorem permInsertIffBoundPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (u':BasicLEUnshift) (l r:List α) (m n:Nat) (hm:m≤l.length) (hn:n≤r.length) (a:α) :
    (l.insertIdx m a).Perm (r.insertIdx n a) ↔ l.Perm r := by
  have pl:=permInsertBoundPA u' l m hm a
  have pr:=permInsertBoundPA u' r n hn a
  constructor
  · intro p;exact permConsInvPA shift unshift zero outside (pl.symm.trans (p.trans pr))
  · intro p;exact pl.trans ((p.cons a).trans pr.symm)
theorem permInsertIffPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (u':BasicLEUnshift) (l r:List α) (n:Nat) (a:α) :
    (l.insertIdx n a).Perm (r.insertIdx n a) ↔ l.Perm r := by
  by_cases hl:n≤l.length
  · by_cases hr:n≤r.length
    · exact permInsertIffBoundPA shift unshift zero outside u' l r n n hl hr a
    · have er:=permInsertOutsidePA unshift r n (Nat.lt_of_not_ge hr) a
      rw [er]
      constructor
      · intro p
        have h:=permLengthCF ((permInsertBoundPA u' l n hl a).symm.trans p)
        exact False.elim (hr (Nat.le_trans hl (Nat.le.intro (k:=1) h)))
      · intro p;exact False.elim (hr (permLengthCF p ▸ hl))
  · by_cases hr:n≤r.length
    · have el:=permInsertOutsidePA unshift l n (Nat.lt_of_not_ge hl) a
      rw [el]
      constructor
      · intro p
        have h:=permLengthCF (p.trans (permInsertBoundPA u' r n hr a))
        exact False.elim (hl (Nat.le_trans hr (Nat.le.intro (k:=1) h.symm)))
      · intro p;exact False.elim (hl ((permLengthCF p).symm ▸ hr))
    · rw [permInsertOutsidePA unshift l n (Nat.lt_of_not_ge hl) a,permInsertOutsidePA unshift r n (Nat.lt_of_not_ge hr) a]
theorem permGetNonePA {α:Type u} (u':BasicLEUnshift) (l:List α) (n:Nat) (h:l.length≤n) : l.rotGetOpt n=none := by
  induction l generalizing n with
  | nil=>rfl
  | cons a l ih=>
    cases n with
    | zero=>nomatch h
    | succ n=>exact ih n ((nLeIff _ _).mp (u' _ _ ((nLeIff _ _).mpr h)))
theorem permEraseOutsidePA {α:Type u} (u':BasicLEUnshift) (l:List α) (n:Nat) (h:l.length≤n) : l.eraseIdx n=l := by
  induction l generalizing n with
  | nil=>cases n <;> rfl
  | cons a l ih=>
    cases n with
    | zero=>nomatch h
    | succ n=>exact congrArg (List.cons a) (ih n ((nLeIff _ _).mp (u' _ _ ((nLeIff _ _).mpr h))))
theorem permEraseOptIffPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (u':BasicLEUnshift) (l r:List α) (m n:Nat)
    (e:l.rotGetOpt m=r.rotGetOpt n) : (l.eraseIdx m).Perm (r.eraseIdx n)↔l.Perm r := by
  by_cases hl:m<l.length
  · by_cases hr:n<r.length
    · rw [rotGetSome l m hl,rotGetSome r n hr] at e
      have ea:=Option.some.inj e
      have pl:=permReadErasePA unshift l m hl
      have pr:=permReadErasePA unshift r n hr
      rw [←ea] at pr
      constructor
      · intro p;exact pl.symm.trans ((p.cons _).trans pr)
      · intro p;exact permConsInvPA shift unshift zero outside (pl.trans (p.trans pr.symm))
    · rw [rotGetSome l m hl,permGetNonePA u' r n (Nat.le_of_not_gt hr)] at e;nomatch e
  · by_cases hr:n<r.length
    · rw [permGetNonePA u' l m (Nat.le_of_not_gt hl),rotGetSome r n hr] at e;nomatch e
    · rw [permEraseOutsidePA u' l m (Nat.le_of_not_gt hl),permEraseOutsidePA u' r n (Nat.le_of_not_gt hr)]
theorem permOptionIffPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l r:Option α) :
    l.toList.Perm r.toList ↔ l=r := by
  constructor
  · intro h
    cases l with
    | none=>cases r with | none=>rfl | some b=>nomatch permLengthCF h
    | some a=>
      cases r with
      | none=>nomatch permLengthCF h
      | some b=>
        exact congrArg some ((basicSingletonMemPA shift unshift zero a b).mp (permMemPA shift unshift zero h a (List.Mem.head _)))
  · intro e;subst r;exact List.Perm.refl _
end Peanlib.ScopeListSum

universe u v w z

namespace Peanlib.ScopeListSum
theorem scopeExact_permbasic_idx_e8af691cf8547374 : ∀ {α:Type u} {l r t:List α},l.Perm r→(l⊆t↔r⊆t) := by
  intro α l r t p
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
  exact permSubsetLeftPA shift unshift zero l r t p

theorem scopeExact_permbasic_idx_9c79437c9808e250 : ∀ {α:Type u} {l r t:List α},l.Perm r→(t⊆l↔t⊆r) := by
  intro α l r t p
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
  exact permSubsetRightPA shift unshift zero l r t p

theorem scopeExact_permbasic_idx_fcb79a0ced6fd0e6 : ∀ {α:Type u} {l:List α} {n:Nat},n<l.length→∀ a:α,(l.set n a).Perm (a::l.eraseIdx n) := by
  intro α l n h a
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
  exact permSetErasePA unshift l n h a

theorem scopeExact_permbasic_idx_4929edc1763622c6 : ∀ {α:Type u} {l:List α} {n:Nat} (h:n<l.length),(l.get ⟨n,h⟩::l.eraseIdx n).Perm l := by
  intro α l n h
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
  exact permReadErasePA unshift l n h

theorem scopeExact_permbasic_idx_e051446c02685e44 : ∀ {α:Type u} {l r:List α} {m n:Nat},m≤l.length→n≤r.length→∀ a:α,(l.insertIdx m a).Perm (r.insertIdx n a)↔l.Perm r := by
  intro α l r m n hm hn a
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
  exact permInsertIffBoundPA shift unshift zero outside leUnshift l r m n hm hn a

theorem scopeExact_permbasic_idx_2ca53f1f30775258 : ∀ {α:Type u} {l r:List α} {m n:Nat},m≤l.length→n≤r.length→∀ a:α,l.Perm r→(l.insertIdx m a).Perm (r.insertIdx n a) := by
  intro α l r m n hm hn a p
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
  exact (permInsertIffBoundPA shift unshift zero outside leUnshift l r m n hm hn a).mpr p

theorem scopeExact_permbasic_idx_dad16f419fba7465 : ∀ {α:Type u} {l r:List α} {n:Nat} {a:α},(l.insertIdx n a).Perm (r.insertIdx n a)↔l.Perm r := by
  intro α l r n a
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
  exact permInsertIffPA shift unshift zero outside leUnshift l r n a

theorem scopeExact_permbasic_idx_26bfdeec91a8e856 : ∀ {α:Type u} {l r:List α},l.Perm r→∀ (n:Nat) (a:α),(l.insertIdx n a).Perm (r.insertIdx n a) := by
  intro α l r p n a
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
  exact (permInsertIffPA shift unshift zero outside leUnshift l r n a).mpr p

theorem scopeExact_permbasic_idx_d09373d9807d68dc : ∀ {α:Type u} {l r:List α} {m n:Nat},l.rotGetOpt m=r.rotGetOpt n→((l.eraseIdx m).Perm (r.eraseIdx n)↔l.Perm r) := by
  intro α l r m n e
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
  exact permEraseOptIffPA shift unshift zero outside leUnshift l r m n e

theorem scopeExact_permbasic_idx_1007554e678c8b24 : ∀ {α:Type u} {l r:List α} {m n:Nat},l.rotGetOpt m=r.rotGetOpt n→l.Perm r→(l.eraseIdx m).Perm (r.eraseIdx n) := by
  intro α l r m n e p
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
  exact (permEraseOptIffPA shift unshift zero outside leUnshift l r m n e).mpr p

theorem scopeExact_permbasic_idx_feca6eb0b8b59a31 : ∀ {α:Type u} {l r:Option α},l.toList.Perm r.toList↔l=r := by
  intro α l r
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
  exact permOptionIffPA shift unshift zero l r

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_permbasic_idx_e8af691cf8547374
#print axioms Peanlib.ScopeListSum.scopeExact_permbasic_idx_9c79437c9808e250
#print axioms Peanlib.ScopeListSum.scopeExact_permbasic_idx_fcb79a0ced6fd0e6
#print axioms Peanlib.ScopeListSum.scopeExact_permbasic_idx_4929edc1763622c6
#print axioms Peanlib.ScopeListSum.scopeExact_permbasic_idx_e051446c02685e44
#print axioms Peanlib.ScopeListSum.scopeExact_permbasic_idx_2ca53f1f30775258
#print axioms Peanlib.ScopeListSum.scopeExact_permbasic_idx_dad16f419fba7465
#print axioms Peanlib.ScopeListSum.scopeExact_permbasic_idx_26bfdeec91a8e856
#print axioms Peanlib.ScopeListSum.scopeExact_permbasic_idx_d09373d9807d68dc
#print axioms Peanlib.ScopeListSum.scopeExact_permbasic_idx_1007554e678c8b24
#print axioms Peanlib.ScopeListSum.scopeExact_permbasic_idx_feca6eb0b8b59a31

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Perm.subset_congr_left
  let proof := `Peanlib.ScopeListSum.scopeExact_permbasic_idx_e8af691cf8547374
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
#print axioms Peanlib.ScopeListSum.scopeExact_permbasic_idx_e8af691cf8547374

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Perm.subset_congr_right
  let proof := `Peanlib.ScopeListSum.scopeExact_permbasic_idx_9c79437c9808e250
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
#print axioms Peanlib.ScopeListSum.scopeExact_permbasic_idx_9c79437c9808e250

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.set_perm_cons_eraseIdx
  let proof := `Peanlib.ScopeListSum.scopeExact_permbasic_idx_fcb79a0ced6fd0e6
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
#print axioms Peanlib.ScopeListSum.scopeExact_permbasic_idx_fcb79a0ced6fd0e6

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.getElem_cons_eraseIdx_perm
  let proof := `Peanlib.ScopeListSum.scopeExact_permbasic_idx_4929edc1763622c6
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
#print axioms Peanlib.ScopeListSum.scopeExact_permbasic_idx_4929edc1763622c6

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.perm_insertIdx_iff_of_le
  let proof := `Peanlib.ScopeListSum.scopeExact_permbasic_idx_e051446c02685e44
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
#print axioms Peanlib.ScopeListSum.scopeExact_permbasic_idx_e051446c02685e44

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Perm.insertIdx_of_le
  let proof := `Peanlib.ScopeListSum.scopeExact_permbasic_idx_2ca53f1f30775258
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
#print axioms Peanlib.ScopeListSum.scopeExact_permbasic_idx_2ca53f1f30775258

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.perm_insertIdx_iff
  let proof := `Peanlib.ScopeListSum.scopeExact_permbasic_idx_dad16f419fba7465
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
#print axioms Peanlib.ScopeListSum.scopeExact_permbasic_idx_dad16f419fba7465

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Perm.insertIdx
  let proof := `Peanlib.ScopeListSum.scopeExact_permbasic_idx_26bfdeec91a8e856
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
#print axioms Peanlib.ScopeListSum.scopeExact_permbasic_idx_26bfdeec91a8e856

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.perm_eraseIdx_of_getElem?_eq
  let proof := `Peanlib.ScopeListSum.scopeExact_permbasic_idx_d09373d9807d68dc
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
#print axioms Peanlib.ScopeListSum.scopeExact_permbasic_idx_d09373d9807d68dc

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Perm.eraseIdx_of_getElem?_eq
  let proof := `Peanlib.ScopeListSum.scopeExact_permbasic_idx_1007554e678c8b24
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
#print axioms Peanlib.ScopeListSum.scopeExact_permbasic_idx_1007554e678c8b24

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.perm_option_toList
  let proof := `Peanlib.ScopeListSum.scopeExact_permbasic_idx_feca6eb0b8b59a31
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
#print axioms Peanlib.ScopeListSum.scopeExact_permbasic_idx_feca6eb0b8b59a31
