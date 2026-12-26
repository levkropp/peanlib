import Lean.Util.CollectAxioms
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Fold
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
theorem basicReverseReadCF {α:Type u} (l:List α) (i j:Nat) (hi:i<l.reverse.length) (hj:j<l.length) (e:i+j+1=l.length) : l.reverse.get ⟨i,hi⟩=l.get ⟨j,hj⟩ :=
  Option.some.inj ((rotGetSome l.reverse i hi).symm.trans ((rotRevGet l i j e).trans (rotGetSome l j hj)))
theorem basicRevReadPA {α:Type u} (comp:VecComplement) (l:List α) (i:Fin l.reverse.length) (h:l.length-1-i.val<l.length) :
    l.reverse.get i=l.get ⟨l.length-1-i.val,h⟩ := by
  have hi:i.val<l.length:=rotRevLen l ▸ i.isLt
  have e:i.val+(l.length-1-i.val)+1=l.length := by
    cases hlen:l.length with
    | zero=>exact False.elim (Nat.not_lt_zero _ (hlen ▸ hi))
    | succ n=>
      have hh:i.val<n+1:=hlen ▸ hi
      exact congrArg Nat.succ (addSub (Nat.le_of_succ_le_succ hh))
  have hr: l.length-1-i.val<l.length:=(nLtIff _ _).mp (comp l.length i.val _ e)
  exact basicReverseReadCF l i.val _ i.isLt hr e
theorem basicReverseInvPA {α:Type u} (shift:VecShift) (zero:VecZero) (comp:VecComplement) (l:List α) : l.reverse.reverse=l := by
  apply basicExtGetPA shift zero l.reverse.reverse l ((rotRevLen l.reverse).trans (rotRevLen l))
  intro i hi hj
  let j:=l.length-(i+1)
  have e:i+j+1=l.length:=rotCompWitness i l.length hj
  have h' : i+j+1=l.reverse.length:=e.trans (rotRevLen l).symm
  have hcomp:j<l.reverse.length:=(rotRevLen l).symm ▸ ((nLtIff _ _).mp (comp l.length i j e))
  exact (basicReverseReadCF l.reverse i j hi hcomp h').trans (basicReverseReadCF l j i hcomp hj ((congrArg Nat.succ (Nat.add_comm j i)).trans e))
theorem basicReverseConsPA {α:Type u} (shift:VecShift) (zero:VecZero) (strict:SortStrict) (a:α) (l:List α) : (a::l).reverse=l.reverse++[a] := by
  have eLen : (a::l).reverse.length=(l.reverse++[a]).length := (rotRevLen _).trans ((rotAppendLen _ _).trans (congrArg (fun n=>n+1) (rotRevLen l)) |>.symm)
  apply basicExtGetPA shift zero _ _ eLen
  intro i hi hj
  apply Option.some.inj
  rw [←rotGetSome (a::l).reverse i hi,←rotGetSome (l.reverse++[a]) i hj]
  have hi' : i<(a::l).length := rotRevLen (a::l) ▸ hi
  change i<l.length+1 at hi'
  have hle : i≤l.length := Nat.le_of_succ_le_succ hi'
  by_cases he:i=l.length
  · have e:i+0+1=(a::l).length:=congrArg (fun n=>n+1) he
    rw [rotRevGet (a::l) i 0 e,he,←rotRevLen l]
    exact (rotGetAppendAt l.reverse [a] 0).symm
  · have hb:i<l.length:=(nLtIff _ _).mp (strict i l.length ((nLeIff _ _).mpr hle) he)
    let j:=l.length-(i+1)
    have e:i+j+1=l.length:=rotCompWitness i l.length hb
    have e':i+(j+1)+1=(a::l).length:=congrArg Nat.succ e
    rw [rotRevGet (a::l) i (j+1) e',rotGetAppendLeft _ _ i ((rotRevLen l).symm ▸ hb),rotRevGet l i j e]
    rfl
theorem basicConcatCF {α:Type u} (l:List α) (a:α) : l.concat a=l++[a] := by
  induction l with | nil=>rfl | cons b l ih=>exact congrArg (List.cons b) ih
theorem basicConcatRevConsPA {α:Type u} (shift:VecShift) (zero:VecZero) (strict:SortStrict) (comp:VecComplement) (a:α) (l:List α) : l.concat a=(a::l.reverse).reverse := by
  rw [basicConcatCF,basicReverseConsPA shift zero strict,basicReverseInvPA shift zero comp]
theorem basicReverseConcatPA {α:Type u} (shift:VecShift) (zero:VecZero) (strict:SortStrict) (comp:VecComplement) (l:List α) (a:α) : (l++[a]).reverse=a::l.reverse := by
  rw [←basicConcatCF,basicConcatRevConsPA shift zero strict comp,basicReverseInvPA shift zero comp]
theorem basicMapAppendCF {α:Type u} {β:Type v} (f:α→β) (l t:List α) : (l++t).map f=l.map f++t.map f := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons (f a)) ih
theorem basicMapReversePA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (comp:VecComplement) (f:α→β) (l:List α) : l.reverse.map f=(l.map f).reverse := by
  have el:(l.reverse.map f).length=(l.map f).reverse.length := (basicMapLengthCF f l.reverse).trans ((rotRevLen l).trans ((basicMapLengthCF f l).symm.trans (rotRevLen (l.map f)).symm))
  apply basicExtGetPA shift zero _ _ el
  intro i hi hj
  have hir:i<l.reverse.length:=basicMapLengthCF f l.reverse ▸ hi
  have hil:i<l.length:=rotRevLen l ▸ hir
  let j:=l.length-(i+1)
  have e:i+j+1=l.length:=rotCompWitness i l.length hil
  have hcomp:j<l.length:=(nLtIff _ _).mp (comp l.length i j e)
  have hm:j<(l.map f).length:=(basicMapLengthCF f l).symm ▸ hcomp
  have e':i+j+1=(l.map f).length:=e.trans (basicMapLengthCF f l).symm
  exact (basicMapReadPA unshift f l.reverse i hir hi).symm.trans ((congrArg f (basicReverseReadCF l i j hir hcomp e)).trans ((basicMapReadPA unshift f l j hcomp hm).trans (basicReverseReadCF (l.map f) i j hj hm e').symm))
theorem basicMapReverseAuxPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (comp:VecComplement) (f:α→β) (l t:List α) : (l.reverseAux t).map f=(l.map f).reverseAux (t.map f) := by
  have e : l.reverseAux t=l.reverse++t:=rotReverseAux l [] t
  have g : (l.map f).reverseAux (t.map f)=(l.map f).reverse++t.map f:=rotReverseAux (l.map f) [] (t.map f)
  rw [e,g,basicMapAppendCF,basicMapReversePA shift unshift zero comp]
theorem basicAppendSingletonPermCF {α:Type u} (a:α) (l:List α) : (l++[a]).Perm (a::l) := by
  induction l with
  | nil=>exact List.Perm.refl _
  | cons b l ih=>exact (List.Perm.cons b ih).trans (List.Perm.swap a b l)
theorem basicReversePermPA {α:Type u} (shift:VecShift) (zero:VecZero) (strict:SortStrict) (l:List α) : l.reverse.Perm l := by
  induction l with
  | nil=>exact List.Perm.nil
  | cons a l ih=>
    rw [basicReverseConsPA shift zero strict]
    exact (basicAppendSingletonPermCF a l.reverse).trans (List.Perm.cons a ih)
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
universe u v w z
theorem basicTakeStepPA {α:Type u} (unshift:VecUnshift) (l:List α) (i:Nat) (h:i<l.length) : l.take (i+1)=l.take i++[l.get ⟨i,h⟩] := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>cases i with
    | zero=>rfl
    | succ i=>exact congrArg (List.cons a) (ih i ((nLtIff _ _).mp (unshift l.length i ((nLtIff _ _).mpr h))))
theorem basicTakeAllCF {α:Type u} (l:List α) : l.take l.length=l := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih
theorem basicTakeAppendCF {α:Type u} (l t:List α) : (l++t).take l.length=l := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih
theorem basicFoldlAppendCF {α:Type u} {β:Type v} (f:β→α→β) (b:β) (l t:List α) : (l++t).foldl f b=t.foldl f (l.foldl f b) := by
  induction l generalizing b with | nil=>rfl | cons a l ih=>exact ih (f b a)
theorem basicFoldlStepPA {α:Type u} {β:Type v} (unshift:VecUnshift) (f:β→α→β) (b:β) (l:List α) (i:Nat) (h:i<l.length) :
    (l.take (i+1)).foldl f b=f ((l.take i).foldl f b) (l.get ⟨i,h⟩) := by
  rw [basicTakeStepPA unshift l i h,basicFoldlAppendCF];rfl
theorem basicFoldlExtPA {α:Type u} {β:Type v} (unshift:VecUnshift) (f g:β→α→β) (b:β) (l:List α) (H:∀ b:β,∀ a∈l,f b a=g b a) : l.foldl f b=l.foldl g b := by
  have h : ∀ n:Nat,n≤l.length→(l.take n).foldl f b=(l.take n).foldl g b := by
    intro n
    induction n with
    | zero=>intro _;rfl
    | succ i ih=>
      intro hl
      have hi:i<l.length:=hl
      rw [basicFoldlStepPA unshift f b l i hi,basicFoldlStepPA unshift g b l i hi,ih (Nat.le_of_lt hi)]
      exact H _ _ (basicGetMemPA unshift l ⟨i,hi⟩)
  exact (congrArg (fun l=>l.foldl f b) (basicTakeAllCF l).symm).trans ((h l.length (Nat.le_refl _)).trans (congrArg (fun l=>l.foldl g b) (basicTakeAllCF l)))
theorem basicFoldlFixedPA {α:Type u} {β:Type v} (unshift:VecUnshift) (f:β→α→β) (b:β) (hf:∀ a,f b a=b) (l:List α) : l.foldl f b=b := by
  have h:∀ n:Nat,n≤l.length→(l.take n).foldl f b=b := by
    intro n
    induction n with
    | zero=>intro _;rfl
    | succ i ih=>
      intro hl
      have hi:i<l.length:=hl
      rw [basicFoldlStepPA unshift f b l i hi,ih (Nat.le_of_lt hi),hf]
  exact (congrArg (fun l=>l.foldl f b) (basicTakeAllCF l).symm).trans (h l.length (Nat.le_refl _))
theorem basicFoldlHomPA {ι:Type u} {α:Type v} {β:Type w} {γ:Type z} (unshift:VecUnshift) (l:List ι) (f:α→β→γ) (op₁:α→ι→α) (op₂:β→ι→β) (op₃:γ→ι→γ) (a:α) (b:β) (h:∀ a b i,f (op₁ a i) (op₂ b i)=op₃ (f a b) i) :
    l.foldl op₃ (f a b)=f (l.foldl op₁ a) (l.foldl op₂ b) := by
  have hh:∀ n:Nat,n≤l.length→(l.take n).foldl op₃ (f a b)=f ((l.take n).foldl op₁ a) ((l.take n).foldl op₂ b) := by
    intro n
    induction n with
    | zero=>intro _;rfl
    | succ i ih=>
      intro hl
      have hi:i<l.length:=hl
      rw [basicFoldlStepPA unshift op₃ (f a b) l i hi,basicFoldlStepPA unshift op₁ a l i hi,basicFoldlStepPA unshift op₂ b l i hi,ih (Nat.le_of_lt hi)]
      exact (h _ _ _).symm
  have hfull:=hh l.length (Nat.le_refl _)
  rw [basicTakeAllCF] at hfull
  exact hfull
theorem basicFoldlConcatPA {α:Type u} {β:Type v} (unshift:VecUnshift) (f:β→α→β) (b:β) (a:α) (l:List α) :
    (l++[a]).foldl f b=f (l.foldl f b) a := by
  have el:(l++[a]).length=l.length+1:=rotAppendLen l [a]
  have hi:l.length<(l++[a]).length:=el.symm ▸ Nat.lt_succ_self _
  have eFull:(l++[a]).take (l.length+1)=l++[a]:=el ▸ basicTakeAllCF (l++[a])
  have er:(l++[a]).get ⟨l.length,hi⟩=a:=Option.some.inj ((rotGetSome (l++[a]) l.length hi).symm.trans (rotGetAppendAt l [a] 0))
  rw [←eFull,basicFoldlStepPA unshift f b (l++[a]) l.length hi,basicTakeAppendCF,er]
theorem basicReverseFoldlPA {α:Type u} {β:Type v} (shift:VecShift) (zero:VecZero) (strict:SortStrict) (f:α→β→β) (b:β) (l:List α) : l.reverse.foldl (fun acc a=>f a acc) b=l.foldr f b := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    rw [basicReverseConsPA shift zero strict,basicFoldlAppendCF,ih]
    rfl
theorem basicReverseMemPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (comp:VecComplement) (l:List α) (a:α) (h:a∈l.reverse) : a∈l := by
  obtain ⟨i,e⟩:=basicMemGetPA shift zero h
  have hi:i.val<l.length:=rotRevLen l ▸ i.isLt
  let j:=l.length-(i.val+1)
  have he:i.val+j+1=l.length:=rotCompWitness i.val l.length hi
  have hj:j<l.length:=(nLtIff _ _).mp (comp l.length i.val j he)
  exact ((basicReverseReadCF l i.val j i.isLt hj he).symm.trans e) ▸ basicGetMemPA unshift l ⟨j,hj⟩
theorem basicFoldrExtPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (comp:VecComplement) (f g:α→β→β) (b:β) (l:List α) (H:∀ a∈l,∀ b,f a b=g a b) : l.foldr f b=l.foldr g b :=
  (basicReverseFoldlPA shift zero strict f b l).symm.trans ((basicFoldlExtPA unshift (fun b a=>f a b) (fun b a=>g a b) b l.reverse (fun b a ha=>H a (basicReverseMemPA shift unshift zero comp l a ha) b)).trans (basicReverseFoldlPA shift zero strict g b l))
theorem basicFoldrFixedPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (f:α→β→β) (b:β) (hf:∀ a,f a b=b) (l:List α) : l.foldr f b=b :=
  (basicReverseFoldlPA shift zero strict f b l).symm.trans (basicFoldlFixedPA unshift (fun b a=>f a b) b hf l.reverse)
theorem basicFoldrHomPA {ι:Type u} {α:Type v} {β:Type w} {γ:Type z} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (l:List ι) (f:α→β→γ) (op₁:ι→α→α) (op₂:ι→β→β) (op₃:ι→γ→γ) (a:α) (b:β) (h:∀ a b i,f (op₁ i a) (op₂ i b)=op₃ i (f a b)) :
    l.foldr op₃ (f a b)=f (l.foldr op₁ a) (l.foldr op₂ b) := by
  rw [←basicReverseFoldlPA shift zero strict op₃ (f a b) l,←basicReverseFoldlPA shift zero strict op₁ a l,←basicReverseFoldlPA shift zero strict op₂ b l]
  exact basicFoldlHomPA unshift l.reverse f (fun a i=>op₁ i a) (fun b i=>op₂ i b) (fun c i=>op₃ i c) a b h
theorem basicFoldrConcatPA {α:Type u} {β:Type v} (shift:VecShift) (zero:VecZero) (strict:SortStrict) (comp:VecComplement) (f:α→β→β) (b:β) (a:α) (l:List α) : (l++[a]).foldr f b=l.foldr f (f a b) := by
  rw [←basicReverseFoldlPA shift zero strict f b (l++[a]),basicReverseConcatPA shift zero strict comp]
  exact basicReverseFoldlPA shift zero strict f (f a b) l
theorem basicFoldConsReverseCF {α:Type u} (l t:List α) : l.foldl (fun acc a=>a::acc) t=l.reverseAux t := by
  induction l generalizing t with | nil=>rfl | cons a l ih=>exact ih (a::t)
theorem basicReverseFoldConsPA {α:Type u} (shift:VecShift) (zero:VecZero) (comp:VecComplement) (l:List α) : (l.foldl (fun acc a=>a::acc) []).reverse=l := by
  rw [basicFoldConsReverseCF];exact basicReverseInvPA shift zero comp l
theorem basicFoldInjPA {α:Type u} (unshift:VecUnshift) (l:List (α→α)) (f:α→α) (h:∀ g∈l,Function.Injective g) (hf:Function.Injective f) : Function.Injective (l.foldl Function.comp f) := by
  have hh:∀ n:Nat,n≤l.length→Function.Injective ((l.take n).foldl Function.comp f) := by
    intro n
    induction n with
    | zero=>intro _;exact hf
    | succ i ih=>
      intro hl
      have hi:i<l.length:=hl
      rw [basicFoldlStepPA unshift Function.comp f l i hi]
      intro x y e
      exact h _ (basicGetMemPA unshift l ⟨i,hi⟩) (ih (Nat.le_of_lt hi) e)
  have hs:=hh l.length (Nat.le_refl _)
  rw [basicTakeAllCF] at hs
  exact hs
theorem basicFoldlMFromCF {α:Type u} {β:Type v} {m:Type v→Type w} [Monad m] [LawfulMonad m] (f:β→α→m β) (l:List α) (mb:m β) :
    (mb >>= fun b=>l.foldlM f b)=l.foldl (fun mb a=>mb >>= fun b=>f b a) mb := by
  induction l generalizing mb with
  | nil=>exact bind_pure mb
  | cons a l ih=>
    change (mb >>= fun b=>f b a >>= fun b'=>l.foldlM f b')=l.foldl (fun mb a=>mb >>= fun b=>f b a) (mb >>= fun b=>f b a)
    exact (bind_assoc mb (fun b=>f b a) (fun b=>l.foldlM f b)).symm.trans (ih _)
theorem basicFoldrMPA {α:Type u} {β:Type v} {m:Type v→Type w} [Monad m] [LawfulMonad m] (shift:VecShift) (zero:VecZero) (strict:SortStrict) (f:α→β→m β) (b:β) (l:List α) :
    l.foldrM f b=l.foldr (fun a mb=>mb >>= f a) (pure b) := by
  have h:=basicFoldlMFromCF (fun b a=>f a b) l.reverse (pure b)
  rw [pure_bind] at h
  exact h.trans (basicReverseFoldlPA shift zero strict (fun a mb=>mb >>= f a) (pure b) l)
theorem basicFoldlMPA {α:Type u} {β:Type v} {m:Type v→Type w} [Monad m] [LawfulMonad m] (shift:VecShift) (zero:VecZero) (strict:SortStrict) (comp:VecComplement) (f:β→α→m β) (b:β) (l:List α) :
    l.foldlM f b=l.foldl (fun mb a=>mb >>= fun b=>f b a) (pure b) := by
  have h:=basicFoldrMPA shift zero strict (fun a b=>f b a) b l.reverse
  change l.reverse.reverse.foldlM f b=l.reverse.foldr (fun a mb=>mb >>= fun b=>f b a) (pure b) at h
  rw [basicReverseInvPA shift zero comp] at h
  have hf:=basicReverseFoldlPA shift zero strict (fun a mb=>mb >>= fun b=>f b a) (pure b) l.reverse
  rw [basicReverseInvPA shift zero comp] at hf
  exact h.trans hf.symm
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
open Peanlib.ListPermRecClean
universe u v
theorem permMapAuxPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→β) (ts is:List α) :
    (permAuxCF ts is).map (List.map f)=permAuxCF (ts.map f) (is.map f) := by
  apply recCF (C:=fun ts is=>(permAuxCF ts is).map (List.map f)=permAuxCF (ts.map f) (is.map f))
  · intro is;rw [auxNil];change []=permAuxCF [] (is.map f);exact (auxNil _).symm
  · intro t ts is ih1 ih2
    change (permAuxCF (t::ts) is).map (List.map f)=permAuxCF (f t::ts.map f) (is.map f)
    rw [auxCons,auxCons,permAuxFoldPA shift unshift zero,permAuxFoldPA shift unshift zero,permAuxMapAppendCF,permMapFlatMapCF,ih1]
    have e:(permCF is).map (List.map f)=permCF (is.map f):=congrArg (List.cons (is.map f)) ih2
    rw [←e,permFlatMapMapCF]
    apply congrArg (fun l=>l++permAuxCF (ts.map f) ((t::is).map f))
    apply permFlatMapCongrCF
    intro x
    exact permAuxMapPA shift unshift zero f (List.map f) t ts x [] id id (fun _=>rfl)
theorem permMapPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→β) (l:List α) :
    (permCF l).map (List.map f)=permCF (l.map f) := congrArg (List.cons (l.map f)) (permMapAuxPA shift unshift zero f l [])
theorem permAuxSuffixPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (t:α) (s ts ys:List α) :
    (List.permutationsAux2 t s [] ys id).2.map (fun x=>x++ts)=(List.permutationsAux2 t (s++ts) [] ys id).2 := by
  have e:=(permAuxSpecPA shift unshift zero t s ys [] id).trans (rotAppendNil _)
  have e2:=(permAuxSpecPA shift unshift zero t (s++ts) ys [] id).trans (rotAppendNil _)
  rw [e,e2,←basicMapComposePA shift unshift zero]
  apply basicMapCongrPA shift unshift zero
  intro x _
  exact rotAppendAssoc x s ts
theorem permAuxAppendPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (is is' ts:List α) :
    permAuxCF (is++ts) is'=(permAuxCF is is').map (fun x=>x++ts)++permAuxCF ts (is.reverse++is') := by
  induction is generalizing is' with
  | nil=>rw [auxNil];rfl
  | cons t is ih=>
    change permAuxCF (t::(is++ts)) is'=(permAuxCF (t::is) is').map (fun x=>x++ts)++permAuxCF ts ((t::is).reverse++is')
    rw [auxCons,auxCons,permAuxFoldPA shift unshift zero,permAuxFoldPA shift unshift zero,ih,permAuxMapAppendCF,permMapFlatMapCF,rotReverseCons]
    rw [rotAppendAssoc,rotAppendAssoc]
    apply congrArg (fun l=>l++((permAuxCF is (t::is')).map (fun x=>x++ts)++permAuxCF ts (is.reverse++(t::is'))))
    apply permFlatMapCongrCF
    intro x
    exact (permAuxSuffixPA shift unshift zero t is ts x).symm
theorem permAppendPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (is ts:List α) :
    permCF (is++ts)=(permCF is).map (fun x=>x++ts)++permAuxCF ts is.reverse := by
  unfold permCF
  rw [permAuxAppendPA shift unshift zero,rotAppendNil]
  rfl
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
open Peanlib.ListPermRecClean
universe u v w
theorem permMapCF {α:Type u} {β:Type v} (f:α→β) {l r:List α} (p:l.Perm r) : (l.map f).Perm (r.map f) := by
  induction p with
  | nil=>exact List.Perm.nil
  | cons a p ih=>exact ih.cons (f a)
  | swap a b l=>exact List.Perm.swap (f a) (f b) _
  | trans p q ih1 ih2=>exact ih1.trans ih2
theorem permFlatAppendCF {α:Type u} {β:Type v} (f:α→List β) (l r:List α) : (l++r).flatMap f=l.flatMap f++r.flatMap f := by
  induction l with
  | nil=>rfl
  | cons a l ih=>change f a++(l++r).flatMap f=(f a++l.flatMap f)++r.flatMap f; rw [ih,rotAppendAssoc]
theorem permFlatRightCF {α:Type u} {β:Type v} (f:α→List β) {l r:List α} (p:l.Perm r) : (l.flatMap f).Perm (r.flatMap f) := by
  induction p with
  | nil=>exact List.Perm.nil
  | cons a p ih=>exact ih.append_left (f a)
  | swap a b l=>
    change (f b++(f a++l.flatMap f)).Perm (f a++(f b++l.flatMap f))
    rw [←rotAppendAssoc,←rotAppendAssoc]
    exact (permAppendCommCF (f b) (f a)).append_right _
  | trans p q ih1 ih2=>exact ih1.trans ih2
theorem permFlatLeftCF {α:Type u} {β:Type v} (l:List α) (f g:α→List β) (h:∀ a∈l,(f a).Perm (g a)) : (l.flatMap f).Perm (l.flatMap g) := by
  induction l with
  | nil=>exact List.Perm.nil
  | cons a l ih=>exact (h a (List.Mem.head _)).append (ih (fun b hb=>h b (List.Mem.tail _ hb)))
theorem permFlatSplitCF {α:Type u} {β:Type v} (l:List α) (f g:α→List β) :
    (l.flatMap fun x=>f x++g x).Perm (l.flatMap f++l.flatMap g) := by
  induction l with
  | nil=>exact List.Perm.nil
  | cons a l ih=>
    change ((f a++g a)++l.flatMap (fun x=>f x++g x)).Perm ((f a++l.flatMap f)++(g a++l.flatMap g))
    apply ((ih.append_left (f a++g a))).trans
    rw [rotAppendAssoc,rotAppendAssoc]
    apply List.Perm.append_left
    rw [←rotAppendAssoc,←rotAppendAssoc]
    exact (permAppendCommCF (g a) (l.flatMap f)).append_right _
theorem permFlatSingletonCF {α:Type u} {β:Type v} (f:α→β) (l:List α) : l.flatMap (fun x=>[f x])=l.map f := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons (f a)) ih
theorem permFlatAssocCF {α:Type u} {β:Type v} {γ:Type w} (f:α→List β) (g:β→List γ) (l:List α) :
    (l.flatMap f).flatMap g=l.flatMap (fun x=>(f x).flatMap g) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>change (f a++l.flatMap f).flatMap g=(f a).flatMap g++l.flatMap (fun x=>(f x).flatMap g);rw [permFlatAppendCF,ih]
theorem permPrimeSegmentCF {α:Type u} (a b c:α) (l:List α) :
    ((List.permutations'Aux a l).map (List.cons c)).flatMap (List.permutations'Aux b) |>.Perm
       ((List.permutations'Aux a l).map (fun x=>b::c::x)++((List.permutations'Aux a l).flatMap (List.permutations'Aux b)).map (List.cons c)) := by
  rw [permFlatMapMapCF]
  change ((List.permutations'Aux a l).flatMap (fun x=>[b::c::x]++(List.permutations'Aux b x).map (List.cons c))).Perm _
  have h:=permFlatSplitCF (List.permutations'Aux a l) (fun x=>[b::c::x]) (fun x=>(List.permutations'Aux b x).map (List.cons c))
  rw [permFlatSingletonCF,←permMapFlatMapCF] at h
  exact h
theorem permPrimeDoublePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (a b:α) (l:List α) :
    ((List.permutations'Aux a l).flatMap (List.permutations'Aux b)).Perm ((List.permutations'Aux b l).flatMap (List.permutations'Aux a)) := by
  induction l with
  | nil=>exact List.Perm.swap [a,b] [b,a] []
  | cons c l ih=>
    change ((b::a::c::l)::(a::b::c::l)::(((List.permutations'Aux b l).map (List.cons c)).map (List.cons a)++((List.permutations'Aux a l).map (List.cons c)).flatMap (List.permutations'Aux b))).Perm
      ((a::b::c::l)::(b::a::c::l)::(((List.permutations'Aux a l).map (List.cons c)).map (List.cons b)++((List.permutations'Aux b l).map (List.cons c)).flatMap (List.permutations'Aux a)))
    apply List.Perm.swap'
    rw [←basicMapComposePA shift unshift zero,←basicMapComposePA shift unshift zero]
    apply (List.Perm.append_left _ (permPrimeSegmentCF a b c l)).trans
    apply List.Perm.trans _ (List.Perm.append_left _ (permPrimeSegmentCF b a c l)).symm
    rw [←rotAppendAssoc,←rotAppendAssoc]
    exact (permAppendCommCF _ _).append (permMapCF (List.cons c) ih)
theorem permPrimeTransportPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {s t:List α} (p:s.Perm t) :
    s.permutations'.Perm t.permutations' := by
  induction p with
  | nil=>exact List.Perm.refl _
  | cons a p ih=>exact permFlatRightCF (List.permutations'Aux a) ih
  | swap a b l=>
    change ((l.permutations'.flatMap (List.permutations'Aux a)).flatMap (List.permutations'Aux b)).Perm ((l.permutations'.flatMap (List.permutations'Aux b)).flatMap (List.permutations'Aux a))
    rw [permFlatAssocCF,permFlatAssocCF]
    exact permFlatLeftCF _ _ _ (fun x _=>permPrimeDoublePA shift unshift zero a b x)
  | trans p q ih1 ih2=>exact ih1.trans ih2
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
open Peanlib.ListPermRecClean
universe u
theorem permReverseCF {α:Type u} (l:List α) : l.reverse.Perm l := by
  induction l with
  | nil=>exact List.Perm.nil
  | cons a l ih=>
    rw [rotReverseCons]
    have p:(l.reverse++[a]).Perm (l++[a]):=ih.append_right _
    exact p.trans ((permAppendCommCF l [a]))
theorem permSnocCF {α:Type u} (l:List α) : l=[] ∨ ∃ pre a,l=pre++[a] := by
  induction l with
  | nil=>exact Or.inl rfl
  | cons a l ih=>
    cases ih with
    | inl e=>exact Or.inr ⟨[],a,congrArg (List.cons a) e⟩
    | inr h=>obtain ⟨pre,b,e⟩:=h;exact Or.inr ⟨a::pre,b,congrArg (List.cons a) e⟩
theorem permEquivalentBoundPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (n:Nat) (l:List α) (h:l.length<n) :
    (permCF l).Perm l.permutations' := by
  induction n generalizing l with
  | zero=>exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih=>
    cases permSnocCF l with
    | inl e=>
      subst l
      have en:permCF ([]:List α)=[[]]:=congrArg (List.cons []) (auxNil [])
      rw [en]
      exact List.Perm.refl _
    | inr hsnoc=>
      obtain ⟨pre,a,e⟩:=hsnoc
      subst l
      have hl:pre.length+1<n+1:=rotAppendLen pre [a] ▸ h
      have hn:pre.length<n:=(nLtIff _ _).mp (unshift n pre.length ((nLtIff _ _).mpr hl))
      have hr:pre.reverse.length<n:=(rotRevLen pre).symm ▸ hn
      have hp1:=ih pre hn
      have hp2: (permCF pre.reverse).Perm pre.permutations':=(ih pre.reverse hr).trans (permPrimeTransportPA shift unshift zero (permReverseCF pre))
      rw [permAppendPA shift unshift zero,auxCons,auxNil,permAuxFoldPA shift unshift zero,rotAppendNil]
      apply (permAppendCommCF _ _).trans
      apply ((permFlatRightCF (fun x=>(List.permutationsAux2 a [] [] x id).2) hp2).append (permMapCF (fun x=>x++[a]) hp1)).trans
      have hsplit : ((pre.permutations').flatMap (fun x=>(List.permutations'Aux a x))).Perm
          (((pre.permutations').flatMap (fun x=>(List.permutationsAux2 a [] [] x id).2))++(pre.permutations').map (fun x=>x++[a])) := by
        have h0:=permFlatSplitCF pre.permutations' (fun x=>(List.permutationsAux2 a [] [] x id).2) (fun x=>[x++[a]])
        rw [permFlatSingletonCF] at h0
        apply List.Perm.trans (List.Perm.of_eq ?_) h0
        apply permFlatMapCongrCF
        intro x
        rw [permAuxPrimeEqPA shift unshift zero,permAuxSecondAppendPA shift unshift zero]
      apply hsplit.symm.trans
      exact permPrimeTransportPA shift unshift zero (permAppendCommCF [a] pre)
theorem permEquivalentPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) :
    (permCF l).Perm l.permutations' := permEquivalentBoundPA shift unshift zero (l.length+1) l (Nat.lt_succ_self _)
theorem permPrimeMemIffPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (s t:List α) :
    s∈t.permutations' ↔ s.Perm t := by
  constructor
  · intro h
    exact (permMemIffPA shift unshift zero outside s t).mp (permMemPA shift unshift zero (permEquivalentPA shift unshift zero t).symm s h)
  · intro h
    exact permMemPA shift unshift zero (permEquivalentPA shift unshift zero t) s ((permMemIffPA shift unshift zero outside s t).mpr h)
theorem permEffTransportPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {s t:List α} (p:s.Perm t) :
    (permCF s).Perm (permCF t) :=
  (permEquivalentPA shift unshift zero s).trans ((permPrimeTransportPA shift unshift zero p).trans (permEquivalentPA shift unshift zero t).symm)
theorem permEffTransportIffPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (s t:List α) :
    (permCF s).Perm (permCF t) ↔ s.Perm t := by
  constructor
  · intro h
    exact (permMemIffPA shift unshift zero outside s t).mp (permMemPA shift unshift zero h s (List.Mem.head _))
  · exact permEffTransportPA shift unshift zero
theorem permPrimeTransportIffPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (s t:List α) :
    s.permutations'.Perm t.permutations' ↔ s.Perm t := by
  constructor
  · intro h
    exact (permPrimeMemIffPA shift unshift zero outside s t).mp (permMemPA shift unshift zero h s ((permPrimeMemIffPA shift unshift zero outside s s).mpr (List.Perm.refl _)))
  · exact permPrimeTransportPA shift unshift zero
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u v
theorem permRelLenCF {α:Type u} {β:Type v} {R:α→β→Prop} {l:List α} {r:List β} (h:List.Forall₂ R l r) : l.length=r.length := by
  induction h with | nil=>rfl | cons _ _ ih=>exact congrArg Nat.succ ih
theorem permRelReadPA {α:Type u} {β:Type v} (unshift:VecUnshift) {R:α→β→Prop} {l:List α} {r:List β} (h:List.Forall₂ R l r) (i:Nat) (hi:i<l.length) (hj:i<r.length) : R (l.get ⟨i,hi⟩) (r.get ⟨i,hj⟩) := by
  induction h generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons hr h ih=>
    cases i with
    | zero=>exact hr
    | succ i=>exact ih i ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hi))) ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hj)))
theorem permRelBuildPA {α:Type u} {β:Type v} (shift:VecShift) (zero:VecZero) (R:α→β→Prop) (l:List α) (r:List β) (e:l.length=r.length)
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
theorem permRelConsPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {R:α→β→Prop} {a:α} {b:β} {l:List α} {r:List β}
    (h:R a b) (ht:List.Forall₂ R l r) : List.Forall₂ R (a::l) (b::r) := by
  apply permRelBuildPA shift zero R (a::l) (b::r) (congrArg Nat.succ (permRelLenCF ht))
  intro i hi hj
  cases i with
  | zero=>exact h
  | succ i=>exact permRelReadPA unshift ht i ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hi))) ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hj)))
theorem permRelTransportPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {R:α→β→Prop} {l u:List α} {v:List β}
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
theorem permRelUniquePA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (R:α→β→Prop)
    (ur:∀ a b c,R a b→R a c→b=c) {l:List α} {r t:List β} (hr:List.Forall₂ R l r) (ht:List.Forall₂ R l t) : r=t := by
  apply basicExtGetPA shift zero r t ((permRelLenCF hr).symm.trans (permRelLenCF ht))
  intro i hi hj
  have hl:i<l.length:=(permRelLenCF hr).symm ▸ hi
  exact ur _ _ _ (permRelReadPA unshift hr i hl hi) (permRelReadPA unshift ht i hl hj)
theorem permRelImpPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (R:α→β→Prop)
    (ur:∀ a b c,R a b→R a c→b=c) {l t:List α} {r s:List β} (hr:List.Forall₂ R l r) (hs:List.Forall₂ R t s) (p:l.Perm t) : r.Perm s := by
  obtain ⟨w,hw,hp⟩:=permRelTransportPA shift unshift zero p hs
  exact (permRelUniquePA shift unshift zero R ur hr hw).symm ▸ hp
theorem permRelFlipPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {R:α→β→Prop} {l:List α} {r:List β} (h:List.Forall₂ R l r) : List.Forall₂ (fun b a=>R a b) r l := by
  apply permRelBuildPA shift zero _ _ _ (permRelLenCF h).symm
  intro i hi hj
  exact permRelReadPA unshift h i hj hi
theorem permRelMapPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→β) (l:List α) :
    List.Forall₂ (fun a b=>f a=b) l (l.map f) := by
  apply permRelBuildPA shift zero _ _ _ (basicMapLengthCF f l).symm
  intro i hi hj
  exact basicMapReadPA unshift f l i hi hj
theorem permMapIffPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l r:List α) (f:α→β) (hf:Function.Injective f) :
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
open Peanlib.ListPermRecClean
universe u v
theorem permReflexPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (l:List α) : l.Perm l :=
  permSoundPA shift unshift zero outside l l ((basicConsMemPA shift unshift zero l l _).mpr (Or.inl rfl))
theorem permSymmPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) {l r:List α} (p:l.Perm r) : r.Perm l := by
  induction p with
  | nil=>exact permReflexPA shift unshift zero outside []
  | cons a p ih=>exact ih.cons a
  | swap a b l=>exact List.Perm.swap b a l
  | trans p q ih1 ih2=>exact ih2.trans ih1
theorem permFlatLeftPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (f g:α→List β) (h:∀ a∈l,(f a).Perm (g a)) :
    (l.flatMap f).Perm (l.flatMap g) := by
  induction l with
  | nil=>exact List.Perm.nil
  | cons a l ih=>
    exact (h a ((basicConsMemPA shift unshift zero a a l).mpr (Or.inl rfl))).append (ih (fun b hb=>h b ((basicConsMemPA shift unshift zero b a l).mpr (Or.inr hb))))
theorem permFlatRightPA {α:Type u} {β:Type v} (shift:VecShift) (zero:VecZero) (f:α→List β) {l r:List α} (p:l.Perm r) : (l.flatMap f).Perm (r.flatMap f) := by
  induction p with
  | nil=>exact List.Perm.nil
  | cons a p ih=>exact ih.append_left (f a)
  | swap a b l=>
    change (f b++(f a++l.flatMap f)).Perm (f a++(f b++l.flatMap f))
    rw [←basicAppendAssocPA shift zero,←basicAppendAssocPA shift zero]
    exact (permAppendCommCF (f b) (f a)).append_right _
  | trans p q ih1 ih2=>exact ih1.trans ih2
theorem permFlatSplitPA {α:Type u} {β:Type v} (shift:VecShift) (zero:VecZero) (l:List α) (f g:α→List β) :
    (l.flatMap fun x=>f x++g x).Perm (l.flatMap f++l.flatMap g) := by
  induction l with
  | nil=>exact List.Perm.nil
  | cons a l ih=>
    change ((f a++g a)++l.flatMap (fun x=>f x++g x)).Perm ((f a++l.flatMap f)++(g a++l.flatMap g))
    apply ((ih.append_left (f a++g a))).trans
    rw [basicAppendAssocPA shift zero,basicAppendAssocPA shift zero]
    apply List.Perm.append_left
    rw [←basicAppendAssocPA shift zero,←basicAppendAssocPA shift zero]
    exact (permAppendCommCF (g a) (l.flatMap f)).append_right _
theorem permFlatMapAppendPA {α:Type u} {β:Type v} (shift:VecShift) (zero:VecZero) (l:List α) (f:α→β) (g:α→List β) :
    (l.map f++l.flatMap g).Perm (l.flatMap fun x=>f x::g x) := by
  have h:=(permFlatSplitPA shift zero l (fun x=>[f x]) g).symm
  rw [permFlatSingletonCF] at h
  exact h
theorem permProductRightPA {α:Type u} {β:Type v} (shift:VecShift) (zero:VecZero) {l r:List α} (t:List β) (p:l.Perm r) :
    (l.product t).Perm (r.product t) :=
  permFlatRightPA shift zero (fun a=>t.map (fun b=>(a,b))) p
theorem permProductLeftPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) {r t:List β} (p:r.Perm t) :
    (l.product r).Perm (l.product t) :=
  permFlatLeftPA shift unshift zero l _ _ (fun a _=> permRelImpPA shift unshift zero (fun b q=>(a,b)=q) (fun _ _ _ h h'=>h.symm.trans h')
    (permRelMapPA shift unshift zero (fun b=>(a,b)) r) (permRelMapPA shift unshift zero (fun b=>(a,b)) t) p)
theorem permFoldlPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:β→α→β) (comm:∀ b x y,f (f b x) y=f (f b y) x) {l r:List α} (p:l.Perm r) :
    ∀ b,l.foldl f b=r.foldl f b := by
  induction p with
  | nil=>intro b;rfl
  | cons a p ih=>intro b;exact ih (f b a)
  | swap a b l=>
    intro z
    have h:1<([a,b]:List α).length:=(nLtIff _ _).mp (shift 1 0 (zero 0))
    have e1:([a,b]:List α).foldl f z=f (f z a) b:=basicFoldlStepPA unshift f z [a,b] 1 h
    have e2:([b,a]:List α).foldl f z=f (f z b) a:=basicFoldlStepPA unshift f z [b,a] 1 h
    change ([b,a]++l).foldl f z=([a,b]++l).foldl f z
    rw [basicFoldlAppendCF,basicFoldlAppendCF,e2,e1,comm]
  | trans p q ih1 ih2=>intro b;exact (ih1 b).trans (ih2 b)
theorem permFoldrPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (f:α→β→β)
    (comm:∀ x y b,f x (f y b)=f y (f x b)) {l r:List α} (p:l.Perm r) (b:β) : l.foldr f b=r.foldr f b := by
  have pr:l.reverse.Perm r.reverse:=(permReverseCF l).trans (p.trans (permReverseCF r).symm)
  exact (basicReverseFoldlPA shift zero strict f b l).symm.trans ((permFoldlPA shift unshift zero (fun b x=>f x b) (fun b x y=>comm y x b) pr b).trans (basicReverseFoldlPA shift zero strict f b r))
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u v
theorem foldDualReversePA {α:Type u} (shift:VecShift) (zero:VecZero) (comp:VecComplement) (l:List α) :
    l.foldl (flip List.cons) []=l.reverse := by
  have e:=congrArg List.reverse (basicReverseFoldConsPA shift zero comp l)
  rw [basicReverseInvPA shift zero comp] at e
  exact e
theorem foldDualLeftConsPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:β→α→β)
    (hf:∀ b x y,f (f b x) y=f (f b y) x) (l:List α) (a:α) (b:β) :
    (a::l).foldl f b=f (l.foldl f b) a := by
  have p:(a::l).Perm (l++[a]):=permAppendCommCF [a] l
  exact (permFoldlPA shift unshift zero f hf p b).trans (basicFoldlConcatPA unshift f b a l)
theorem foldDualRightConsPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (comp:VecComplement) (f:α→β→β)
    (hf:∀ x y b,f x (f y b)=f y (f x b)) (l:List α) (a:α) (b:β) :
    (a::l).foldr f b=l.foldr f (f a b) := by
  have p:(a::l).Perm (l++[a]):=permAppendCommCF [a] l
  exact (permFoldrPA shift unshift zero strict f hf p b).trans (basicFoldrConcatPA shift zero strict comp f b a l)
theorem foldDualHeadStepPA {α:Type u} {β:Type v} (unshift:VecUnshift) (zero:VecZero) (f:β→α→β) (a:α) (b:β) (l:List α) :
    (a::l).foldl f b=l.foldl f (f b a) := by
  have h:0<([a]:List α).length:=(nLtIff _ _).mp (zero 0)
  have e:([a]:List α).foldl f b=f b a:=basicFoldlStepPA unshift f b [a] 0 h
  exact (basicFoldlAppendCF f b [a] l).trans (congrArg (List.foldl f · l) e)
theorem foldDualAssoc1PA {α:Type u} (unshift:VecUnshift) (zero:VecZero) (f:α→α→α)
    (assoc:∀ a b c,f (f a b) c=f a (f b c)) (l:List α) (a b:α) :
    f (l.foldl f a) b=f a (l.foldr f b) := by
  induction l generalizing a with
  | nil=>rfl
  | cons x l ih=>
    rw [foldDualHeadStepPA unshift zero]
    exact (ih (f a x)).trans (assoc a x (l.foldr f b))
theorem foldDualAssocLeftPA {α:Type u} (unshift:VecUnshift) (zero:VecZero) (f:α→α→α)
    (assoc:∀ a b c,f (f a b) c=f a (f b c)) (l:List α) (a b:α) :
    l.foldl f (f a b)=f a (l.foldl f b) := by
  induction l generalizing b with
  | nil=>rfl
  | cons x l ih=>
    rw [foldDualHeadStepPA unshift zero,foldDualHeadStepPA unshift zero,assoc]
    exact ih (f b x)
theorem foldDualCommutePA {α:Type u} (unshift:VecUnshift) (zero:VecZero) (f:α→α→α)
    (assoc:∀ a b c,f (f a b) c=f a (f b c)) (l:List α) (a:α) (ha:∀ x,f a x=f x a) :
    l.foldl f a=l.foldr f a := by
  induction l with
  | nil=>rfl
  | cons x l ih=>
    rw [foldDualHeadStepPA unshift zero,ha,foldDualAssocLeftPA unshift zero f assoc,ih]
    rfl
theorem foldDualFlipLeftPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (comp:VecComplement)
    (f:α→β→β) (comm:∀ x y b,f x (f y b)=f y (f x b)) (l:List α) (b:β) :
    l.foldl (flip f) b=l.foldr f b := by
  induction l generalizing b with
  | nil=>rfl
  | cons a l ih=>
    rw [foldDualHeadStepPA unshift zero,foldDualRightConsPA shift unshift zero strict comp f comm]
    exact ih (f a b)
theorem foldDualFlipRightPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:β→α→β)
    (comm:∀ b x y,f (f b x) y=f (f b y) x) (l:List α) (b:β) :
    l.foldr (flip f) b=l.foldl f b := by
  induction l generalizing b with
  | nil=>rfl
  | cons a l ih=>
    change f (l.foldr (flip f) b) a = (a::l).foldl f b
    rw [ih,foldDualLeftConsPA shift unshift zero f comm]
end Peanlib.ScopeListSum

universe u v w z

namespace Peanlib.ScopeListSum
theorem scopeExact_fold_dual_efc47a330fbd9ba0 : ∀ {α:Type u} {l:List α},l.foldl (flip List.cons) []=l.reverse := by
  intro α l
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
  have strict : SortStrict := by
    intro n m h ne bad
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
    intro law _
    exact law n m h ne bad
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
  exact foldDualReversePA shift zero comp l

theorem scopeExact_fold_dual_03a3b09d71518c1c : ∀ {α:Type u} {β:Type v} {l:List α} {f:β→α→β} {a:α} {b:β} [_hc:RightCommutative f],(a::l).foldl f b=f (l.foldl f b) a := by
  intro α β l f a b hc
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
  have strict : SortStrict := by
    intro n m h ne bad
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
    intro law _
    exact law n m h ne bad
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
  exact foldDualLeftConsPA shift unshift zero f (fun b x y=>hc.right_comm b x y) l a b

theorem scopeExact_fold_dual_191fd0449b434430 : ∀ {α:Type u} {β:Type v} {l:List α} {f:β→α→β} {a:α} {b:β} [_hc:RightCommutative f],(a::l).foldl f b=f (l.foldl f b) a := by
  intro α β l f a b hc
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
  have strict : SortStrict := by
    intro n m h ne bad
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
    intro law _
    exact law n m h ne bad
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
  exact foldDualLeftConsPA shift unshift zero f (fun b x y=>hc.right_comm b x y) l a b

theorem scopeExact_fold_dual_032aede9d35846c2 : ∀ {α:Type u} {β:Type v} {l:List α} {f:β→α→β} {a:α} {b:β} [_hc:RightCommutative f],(a::l).foldl f b=f (l.foldl f b) a := by
  intro α β l f a b hc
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
  have strict : SortStrict := by
    intro n m h ne bad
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
    intro law _
    exact law n m h ne bad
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
  exact foldDualLeftConsPA shift unshift zero f (fun b x y=>hc.right_comm b x y) l a b

theorem scopeExact_fold_dual_5109166f4dd7db0e : ∀ {α:Type u} {β:Type v} {l:List α} {f:β→α→β} {a:α} {b:β} [_hc:RightCommutative f],(a::l).foldl f b=f (l.foldl f b) a := by
  intro α β l f a b hc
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
  have strict : SortStrict := by
    intro n m h ne bad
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
    intro law _
    exact law n m h ne bad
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
  exact foldDualLeftConsPA shift unshift zero f (fun b x y=>hc.right_comm b x y) l a b

theorem scopeExact_fold_dual_d2b67c4148700c92 : ∀ {α:Type u} {β:Type v} {l:List α} {f:α→β→β} {a:α} {b:β} [_hc:LeftCommutative f],(a::l).foldr f b=l.foldr f (f a b) := by
  intro α β l f a b hc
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
  have strict : SortStrict := by
    intro n m h ne bad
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
    intro law _
    exact law n m h ne bad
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
  exact foldDualRightConsPA shift unshift zero strict comp f (fun x y b=>hc.left_comm x y b) l a b

theorem scopeExact_fold_dual_d4fc5df19337742f : ∀ {α:Type u} {β:Type v} {l:List α} {f:α→β→β} {a:α} {b:β} [_hc:LeftCommutative f],(a::l).foldr f b=l.foldr f (f a b) := by
  intro α β l f a b hc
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
  have strict : SortStrict := by
    intro n m h ne bad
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
    intro law _
    exact law n m h ne bad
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
  exact foldDualRightConsPA shift unshift zero strict comp f (fun x y b=>hc.left_comm x y b) l a b

theorem scopeExact_fold_dual_57dd1ea3d130ffc9 : ∀ {α:Type u} {l:List α} {f:α→α→α} [_ha:Std.Associative f] {a b:α},f (l.foldl f a) b=f a (l.foldr f b) := by
  intro α l f ha a b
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
  have strict : SortStrict := by
    intro n m h ne bad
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
    intro law _
    exact law n m h ne bad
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
  exact foldDualAssoc1PA unshift zero f (fun x y z=>ha.assoc x y z) l a b

theorem scopeExact_fold_dual_4ac12573def44158 : ∀ {α:Type u} {l:List α} {f:α→α→α} [_ha:Std.Associative f] {a b:α},f (l.foldl f a) b=f a (l.foldr f b) := by
  intro α l f ha a b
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
  have strict : SortStrict := by
    intro n m h ne bad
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
    intro law _
    exact law n m h ne bad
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
  exact foldDualAssoc1PA unshift zero f (fun x y z=>ha.assoc x y z) l a b

theorem scopeExact_fold_dual_84ee09ac1292fdae : ∀ {α:Type u} {l:List α} {a:α} {f:α→α→α} [_ha:Std.Associative f],(∀ x,f a x=f x a)→l.foldl f a=l.foldr f a := by
  intro α l a f ha h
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
  have strict : SortStrict := by
    intro n m h ne bad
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
    intro law _
    exact law n m h ne bad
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
  exact foldDualCommutePA unshift zero f (fun x y z=>ha.assoc x y z) l a h

theorem scopeExact_fold_dual_ffa8b832d8f4057b : ∀ {α:Type u} {l:List α} {a:α} {f:α→α→α} [_hc:Std.Commutative f] [_ha:Std.Associative f],l.foldl f a=l.foldr f a := by
  intro α l a f hc ha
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
  have strict : SortStrict := by
    intro n m h ne bad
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
    intro law _
    exact law n m h ne bad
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
  exact foldDualCommutePA unshift zero f (fun x y z=>ha.assoc x y z) l a (fun x=>hc.comm a x)

theorem scopeExact_fold_dual_2043b2a3e09b9781 : ∀ {α:Type u} {β:Type v} {l:List α} {f:α→β→β} {b:β} [_hc:LeftCommutative f],l.foldl (flip f) b=l.foldr f b := by
  intro α β l f b hc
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
  have strict : SortStrict := by
    intro n m h ne bad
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
    intro law _
    exact law n m h ne bad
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
  exact foldDualFlipLeftPA shift unshift zero strict comp f (fun x y b=>hc.left_comm x y b) l b

theorem scopeExact_fold_dual_7e76ef36d74d4ee8 : ∀ {α:Type u} {β:Type v} {l:List α} {f:β→α→β} {b:β} [_hc:RightCommutative f],l.foldr (flip f) b=l.foldl f b := by
  intro α β l f b hc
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
  have strict : SortStrict := by
    intro n m h ne bad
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
    intro law _
    exact law n m h ne bad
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
  exact foldDualFlipRightPA shift unshift zero f (fun b x y=>hc.right_comm b x y) l b

theorem scopeExact_fold_dual_063a9b5f89ece1fb : ∀ {α:Type u} {β:Type v} {l:List α} {f:β→α→β} {b:β} [_hc:RightCommutative f],l.foldr (flip f) b=l.foldl f b := by
  intro α β l f b hc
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
  have strict : SortStrict := by
    intro n m h ne bad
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
    intro law _
    exact law n m h ne bad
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
  exact foldDualFlipRightPA shift unshift zero f (fun b x y=>hc.right_comm b x y) l b

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_fold_dual_efc47a330fbd9ba0
#print axioms Peanlib.ScopeListSum.scopeExact_fold_dual_03a3b09d71518c1c
#print axioms Peanlib.ScopeListSum.scopeExact_fold_dual_191fd0449b434430
#print axioms Peanlib.ScopeListSum.scopeExact_fold_dual_032aede9d35846c2
#print axioms Peanlib.ScopeListSum.scopeExact_fold_dual_5109166f4dd7db0e
#print axioms Peanlib.ScopeListSum.scopeExact_fold_dual_d2b67c4148700c92
#print axioms Peanlib.ScopeListSum.scopeExact_fold_dual_d4fc5df19337742f
#print axioms Peanlib.ScopeListSum.scopeExact_fold_dual_57dd1ea3d130ffc9
#print axioms Peanlib.ScopeListSum.scopeExact_fold_dual_4ac12573def44158
#print axioms Peanlib.ScopeListSum.scopeExact_fold_dual_84ee09ac1292fdae
#print axioms Peanlib.ScopeListSum.scopeExact_fold_dual_ffa8b832d8f4057b
#print axioms Peanlib.ScopeListSum.scopeExact_fold_dual_2043b2a3e09b9781
#print axioms Peanlib.ScopeListSum.scopeExact_fold_dual_7e76ef36d74d4ee8
#print axioms Peanlib.ScopeListSum.scopeExact_fold_dual_063a9b5f89ece1fb

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.foldl_cons_nil
  let proof := `Peanlib.ScopeListSum.scopeExact_fold_dual_efc47a330fbd9ba0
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
#print axioms Peanlib.ScopeListSum.scopeExact_fold_dual_efc47a330fbd9ba0

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.foldl_cons_eq_apply_foldl
  let proof := `Peanlib.ScopeListSum.scopeExact_fold_dual_03a3b09d71518c1c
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
#print axioms Peanlib.ScopeListSum.scopeExact_fold_dual_03a3b09d71518c1c

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.foldl_eq_of_comm'
  let proof := `Peanlib.ScopeListSum.scopeExact_fold_dual_191fd0449b434430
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
#print axioms Peanlib.ScopeListSum.scopeExact_fold_dual_191fd0449b434430

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.foldl_eq_of_comm_of_assoc
  let proof := `Peanlib.ScopeListSum.scopeExact_fold_dual_032aede9d35846c2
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
#print axioms Peanlib.ScopeListSum.scopeExact_fold_dual_032aede9d35846c2

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.foldl_assoc_comm_cons
  let proof := `Peanlib.ScopeListSum.scopeExact_fold_dual_5109166f4dd7db0e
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
#print axioms Peanlib.ScopeListSum.scopeExact_fold_dual_5109166f4dd7db0e

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.foldr_cons_eq_foldr_apply
  let proof := `Peanlib.ScopeListSum.scopeExact_fold_dual_d2b67c4148700c92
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
#print axioms Peanlib.ScopeListSum.scopeExact_fold_dual_d2b67c4148700c92

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.foldr_eq_of_comm'
  let proof := `Peanlib.ScopeListSum.scopeExact_fold_dual_d4fc5df19337742f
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
#print axioms Peanlib.ScopeListSum.scopeExact_fold_dual_d4fc5df19337742f

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.foldl1_eq_foldr1
  let proof := `Peanlib.ScopeListSum.scopeExact_fold_dual_57dd1ea3d130ffc9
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
#print axioms Peanlib.ScopeListSum.scopeExact_fold_dual_57dd1ea3d130ffc9

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.foldl_op_eq_op_foldr_assoc
  let proof := `Peanlib.ScopeListSum.scopeExact_fold_dual_4ac12573def44158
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
#print axioms Peanlib.ScopeListSum.scopeExact_fold_dual_4ac12573def44158

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.foldl_eq_foldr_of_commute
  let proof := `Peanlib.ScopeListSum.scopeExact_fold_dual_84ee09ac1292fdae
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
#print axioms Peanlib.ScopeListSum.scopeExact_fold_dual_84ee09ac1292fdae

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.foldl_eq_foldr
  let proof := `Peanlib.ScopeListSum.scopeExact_fold_dual_ffa8b832d8f4057b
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
#print axioms Peanlib.ScopeListSum.scopeExact_fold_dual_ffa8b832d8f4057b

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.foldl_flip_eq_foldr
  let proof := `Peanlib.ScopeListSum.scopeExact_fold_dual_2043b2a3e09b9781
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
#print axioms Peanlib.ScopeListSum.scopeExact_fold_dual_2043b2a3e09b9781

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.foldr_flip_eq_foldl
  let proof := `Peanlib.ScopeListSum.scopeExact_fold_dual_7e76ef36d74d4ee8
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
#print axioms Peanlib.ScopeListSum.scopeExact_fold_dual_7e76ef36d74d4ee8

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.foldl_eq_foldr'
  let proof := `Peanlib.ScopeListSum.scopeExact_fold_dual_063a9b5f89ece1fb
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
#print axioms Peanlib.ScopeListSum.scopeExact_fold_dual_063a9b5f89ece1fb
