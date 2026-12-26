import Lean.Util.CollectAxioms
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
  · rw [if_neg h];exact Nat.le_refl _
theorem basicMaxLERightCF (n m:Nat) : m≤max n m := by
  rw [Nat.max_def]
  by_cases h:n≤m
  · rw [if_pos h];exact Nat.le_refl _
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
theorem basicElemConsCF {α:Type u} [BEq α] (a b:α) (l:List α) : List.elem a (b::l)=((a==b)||List.elem a l) := by
  change (match a==b with | true=>true | false=>List.elem a l)=_
  cases h:a==b <;> rfl
theorem basicElemIffCF {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l:List α) : List.elem a l=true ↔ a∈l := by
  induction l with
  | nil=>exact ⟨fun h=>Bool.noConfusion h,fun h=>nomatch h⟩
  | cons b l ih=>
    rw [basicElemConsCF]
    cases e:a==b with
    | true=>exact ⟨fun _=>(eq_of_beq e).symm ▸ List.Mem.head l,fun _=>rfl⟩
    | false=>
      constructor
      · intro h;exact List.Mem.tail _ (ih.mp h)
      · intro h
        cases h with
        | head=>exact False.elim (Bool.noConfusion (e.symm.trans (beq_self_eq_true a)))
        | tail _ h=>exact ih.mpr h
theorem basicFindShiftCF {α:Type u} (p:α → Bool) (l:List α) (k:Nat) : List.findIdx.go p l (k+1)=List.findIdx.go p l k+1 := by
  induction l generalizing k with
  | nil=>rfl
  | cons a l ih=>
    change (bif p a then k+1 else List.findIdx.go p l (k+1+1))=(bif p a then k else List.findIdx.go p l (k+1))+1
    cases e:p a with
    | true=>rfl
    | false=>exact ih (k+1)
theorem basicIdxConsCF {α:Type u} [BEq α] (a b:α) (l:List α) : List.idxOf a (b::l)=(bif b==a then 0 else List.idxOf a l+1) := by
  change (bif b==a then 0 else List.findIdx.go (fun x=>x==a) l 1)=(bif b==a then 0 else List.findIdx.go (fun x=>x==a) l 0+1)
  cases e:b==a with
  | true=>rfl
  | false=>exact basicFindShiftCF _ _ 0
theorem basicIdxAtEqCF {α:Type u} (l:List α) (i j:Nat) (hi:i<l.length) (hj:j<l.length) (h:i=j) : l.get ⟨i,hi⟩=l.get ⟨j,hj⟩ := by cases h;rfl
theorem basicIdxReadPA {α:Type u} [BEq α] [LawfulBEq α] (unshift:VecUnshift) (zero:VecZero) (a:α) (l:List α) (h:List.idxOf a l<l.length) : l.get ⟨List.idxOf a l,h⟩=a := by
  induction l with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons b l ih=>
    have eq:=basicIdxConsCF a b l
    cases e:b==a with
    | true=>
      have ez:List.idxOf a (b::l)=0:=eq.trans (by rw [e];rfl)
      exact (basicIdxAtEqCF (b::l) _ 0 h ((nLtIff _ _).mp (zero l.length)) ez).trans (eq_of_beq e)
    | false=>
      have es:List.idxOf a (b::l)=List.idxOf a l+1:=eq.trans (by rw [e];rfl)
      have h': List.idxOf a l+1 < l.length+1:=es ▸ h
      have ht : List.idxOf a l<l.length:=(nLtIff _ _).mp (unshift l.length _ ((nLtIff _ _).mpr h'))
      exact (basicIdxAtEqCF (b::l) _ _ h h' es).trans (ih ht)
theorem basicIdxUpperPA {α:Type u} [BEq α] (s:BasicLEShift) (a:α) (l:List α) : List.idxOf a l≤l.length := by
  induction l with
  | nil=>exact Nat.le_refl _
  | cons b l ih=>
    rw [basicIdxConsCF]
    cases e:b==a with
    | true=>exact Nat.zero_le _
    | false=>exact (nLeIff _ _).mp (s _ _ ((nLeIff _ _).mpr ih))
theorem basicIdxMinimalPA {α:Type u} [BEq α] [LawfulBEq α] (s:BasicLEShift) (unshift:VecUnshift) (a:α) (l:List α) (i:Nat) (hi:i<l.length) (h:l.get ⟨i,hi⟩=a) : List.idxOf a l≤i := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons b l ih=>
    have e:=basicIdxConsCF a b l
    cases i with
    | zero=>
      change b=a at h
      cases h
      rw [e,beq_self_eq_true]
      exact Nat.le_refl _
    | succ i=>
      rw [e]
      cases e:b==a with
      | true=>exact Nat.zero_le _
      | false=>
        have hi':i<l.length:=(nLtIff _ _).mp (unshift l.length i ((nLtIff _ _).mpr hi))
        exact (nLeIff _ _).mp (s _ _ ((nLeIff _ _).mpr (ih i hi' h)))
theorem basicIdxBoundPA {α:Type u} [BEq α] [LawfulBEq α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (s:BasicLEShift) (a:α) (l:List α) (h:a∈l) : List.idxOf a l<l.length := by
  obtain ⟨i,hi⟩:=basicMemGetPA shift zero h
  exact Nat.lt_of_le_of_lt (basicIdxMinimalPA s unshift a l i.val i.isLt hi) i.isLt
abbrev BasicOutside := ∀ n i:Nat,(NLt i n → False) → NLe n i
abbrev BasicLenUnique := ∀ n m:Nat,NLe n m → NLe m n → n=m
theorem basicIdxAbsentPA {α:Type u} [BEq α] [LawfulBEq α] (s:BasicLEShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (unique:BasicLenUnique) (a:α) (l:List α) (h:a∉l) : List.idxOf a l=l.length :=
  unique _ _ ((nLeIff _ _).mpr (basicIdxUpperPA s a l)) (outside _ _ (fun hn=>by
    have hi:List.idxOf a l<l.length:=(nLtIff _ _).mp hn
    exact h ((basicIdxReadPA unshift zero a l hi) ▸ basicGetMemPA unshift l ⟨_,hi⟩)))
theorem basicIdxConsEqPA {α:Type u} [BEq α] [LawfulBEq α] (s:BasicLEShift) (unshift:VecUnshift) (zero:VecZero) (a b:α) (l:List α) (h:b=a) : List.idxOf a (b::l)=0 := by
  have hi:0<(b::l).length:=(nLtIff _ _).mp (zero l.length)
  exact Nat.le_antisymm (basicIdxMinimalPA s unshift a (b::l) 0 hi h) (Nat.zero_le _)
theorem basicIdxConsNePA {α:Type u} [BEq α] [LawfulBEq α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (s:BasicLEShift) (outside:BasicOutside) (unique:BasicLenUnique) (a b:α) (l:List α) (h:b≠a) : List.idxOf a (b::l)=List.idxOf a l+1 := by
  let d : Decidable (a∈l) := @decidable_of_decidable_of_iff (List.elem a l=true) (a∈l) (instDecidableEqBool _ _) (basicElemIffCF a l)
  cases d with
  | isTrue hm=>
    have hi:=basicIdxBoundPA shift unshift zero s a l hm
    have hj:List.idxOf a l+1<(b::l).length:=(nLtIff _ _).mp (shift l.length _ ((nLtIff _ _).mpr hi))
    have hm':a∈b::l:=List.Mem.tail _ hm
    have hk:=basicIdxBoundPA shift unshift zero s a (b::l) hm'
    apply Nat.le_antisymm (basicIdxMinimalPA s unshift a (b::l) _ hj (basicIdxReadPA unshift zero a l hi))
    have hr:=basicIdxReadPA unshift zero a (b::l) hk
    generalize he:List.idxOf a (b::l)=k at hk hr ⊢
    cases k with
    | zero=>exact False.elim (h hr)
    | succ k=>
      have ht:k<l.length:=(nLtIff _ _).mp (unshift l.length k ((nLtIff _ _).mpr hk))
      exact (nLeIff _ _).mp (s _ _ ((nLeIff _ _).mpr (basicIdxMinimalPA s unshift a l k ht hr)))
  | isFalse hm=>
    have hm':a∉b::l:=fun ha=>by cases ha with | head=>exact h rfl | tail _ ha=>exact hm ha
    rw [basicIdxAbsentPA s unshift zero outside unique a (b::l) hm',basicIdxAbsentPA s unshift zero outside unique a l hm]
    rfl
theorem basicIdxZeroIffPA {α:Type u} [BEq α] [LawfulBEq α] (s:BasicLEShift) (unshift:VecUnshift) (zero:VecZero) (a:α) (l:List α) : List.idxOf a l=0↔l=[] ∨ l.head?=some a := by
  cases l with
  | nil=>exact ⟨fun _=>Or.inl rfl,fun _=>rfl⟩
  | cons b l=>
    have h0:0<(b::l).length:=(nLtIff _ _).mp (zero l.length)
    constructor
    · intro e
      have hh:List.idxOf a (b::l)<(b::l).length:=e.symm ▸ h0
      have hr:=basicIdxReadPA unshift zero a (b::l) hh
      exact Or.inr (congrArg some ((basicIdxAtEqCF (b::l) _ _ h0 hh e.symm).trans hr))
    · intro h
      cases h with
      | inl h=>exact nomatch h
      | inr h=>exact basicIdxConsEqPA s unshift zero a b l (Option.some.inj h)
theorem basicIdxHeadIffPA {α:Type u} [BEq α] [LawfulBEq α] (s:BasicLEShift) (unshift:VecUnshift) (zero:VecZero) (a:α) (l:List α) (hne:l≠[]) : List.idxOf a l=0↔l.head hne=a := by
  have h:=basicIdxZeroIffPA s unshift zero a l
  constructor
  · intro e
    cases h.mp e with
    | inl h=>exact False.elim (hne h)
    | inr h=>cases l with | nil=>exact False.elim (hne rfl) | cons b l=>exact Option.some.inj h
  · intro e
    apply h.mpr;apply Or.inr
    cases l with
    | nil=>exact False.elim (hne rfl)
    | cons b l=>exact congrArg some e
theorem basicIdxOptPA {α:Type u} [BEq α] [LawfulBEq α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (s:BasicLEShift) (a:α) (l:List α) (h:a∈l) : l.rotGetOpt (List.idxOf a l)=some a := by
  have hi:=basicIdxBoundPA shift unshift zero s a l h
  exact (rotGetSome l _ hi).trans (congrArg some (basicIdxReadPA unshift zero a l hi))
theorem basicIdxInjPA {α:Type u} [BEq α] [LawfulBEq α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (s:BasicLEShift) (l:List α) (x y:α) (h:x∈l) :
    List.idxOf x l=List.idxOf y l↔x=y := by
  constructor
  · intro e
    have hi:=basicIdxBoundPA shift unshift zero s x l h
    have hj:List.idxOf y l<l.length:=e ▸ hi
    exact (basicIdxReadPA unshift zero x l hi).symm.trans ((basicIdxAtEqCF l _ _ hi hj e).trans (basicIdxReadPA unshift zero y l hj))
  · intro e;cases e;rfl
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
theorem scopeExact_basic_first_0 : ∀ {α:Type u} [BEq α] [LawfulBEq α] {a b:α} (l:List α),b=a→List.idxOf a (b::l)=0 := by
  intro α beq lawful a b l h
  have s : BasicLEShift := by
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
  exact basicIdxConsEqPA s unshift zero a b l h

theorem scopeExact_basic_first_1 : ∀ {α:Type u} [BEq α] [LawfulBEq α] {a b:α} (l:List α),b≠a→List.idxOf a (b::l)=List.idxOf a l+1 := by
  intro α beq lawful a b l h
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
  have s : BasicLEShift := by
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
  have outside : BasicOutside := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro law _
    exact law n i h bad
  have unique : BasicLenUnique := by
    intro n m h g
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro law _
    exact bad (law n m h g)
  exact basicIdxConsNePA shift unshift zero s outside unique a b l h

theorem scopeExact_basic_first_2 : ∀ {α:Type u} [BEq α] [LawfulBEq α] {l:List α},∀ a:α,List.idxOf a l=0↔l=[] ∨ l.head?=some a := by
  intro α beq lawful l a
  have s : BasicLEShift := by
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
  exact basicIdxZeroIffPA s unshift zero a l

theorem scopeExact_basic_first_3 : ∀ {α:Type u} [BEq α] [LawfulBEq α] {l:List α},∀ (hne:l≠[]) {a:α},List.idxOf a l=0↔l.head hne=a := by
  intro α beq lawful l hne a
  have s : BasicLEShift := by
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
  exact basicIdxHeadIffPA s unshift zero a l hne

theorem scopeExact_basic_first_4 : ∀ {α:Type u} [BEq α] [LawfulBEq α] {a:α} {l:List α},∀ h:List.idxOf a l<l.length,l.get ⟨List.idxOf a l,h⟩=a := by
  intro α beq lawful a l h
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
  exact basicIdxReadPA unshift zero a l h

theorem scopeExact_basic_first_5 : ∀ {α:Type u} [BEq α] [LawfulBEq α] {a:α} {l:List α},a∈l→l.rotGetOpt (List.idxOf a l)=some a := by
  intro α beq lawful a l h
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
  have s : BasicLEShift := by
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
  exact basicIdxOptPA shift unshift zero s a l h

theorem scopeExact_basic_first_6 : ∀ {α:Type u} [BEq α] [LawfulBEq α] {l:List α} {x y:α},x∈l→(List.idxOf x l=List.idxOf y l↔x=y) := by
  intro α beq lawful l x y h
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
  have s : BasicLEShift := by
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
  exact basicIdxInjPA shift unshift zero s l x y h

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_basic_first_0
#print axioms Peanlib.ScopeListSum.scopeExact_basic_first_1
#print axioms Peanlib.ScopeListSum.scopeExact_basic_first_2
#print axioms Peanlib.ScopeListSum.scopeExact_basic_first_3
#print axioms Peanlib.ScopeListSum.scopeExact_basic_first_4
#print axioms Peanlib.ScopeListSum.scopeExact_basic_first_5
#print axioms Peanlib.ScopeListSum.scopeExact_basic_first_6

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.idxOf_cons_eq
  let proof := `Peanlib.ScopeListSum.scopeExact_basic_first_0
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
#print axioms Peanlib.ScopeListSum.scopeExact_basic_first_0

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.idxOf_cons_ne
  let proof := `Peanlib.ScopeListSum.scopeExact_basic_first_1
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
#print axioms Peanlib.ScopeListSum.scopeExact_basic_first_1

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.idxOf_eq_zero_iff_eq_nil_or_head_eq
  let proof := `Peanlib.ScopeListSum.scopeExact_basic_first_2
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
#print axioms Peanlib.ScopeListSum.scopeExact_basic_first_2

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.idxOf_eq_zero_iff_head_eq
  let proof := `Peanlib.ScopeListSum.scopeExact_basic_first_3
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
#print axioms Peanlib.ScopeListSum.scopeExact_basic_first_3

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.idxOf_get
  let proof := `Peanlib.ScopeListSum.scopeExact_basic_first_4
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
#print axioms Peanlib.ScopeListSum.scopeExact_basic_first_4

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.getElem?_idxOf
  let proof := `Peanlib.ScopeListSum.scopeExact_basic_first_5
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
#print axioms Peanlib.ScopeListSum.scopeExact_basic_first_5

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.idxOf_inj
  let proof := `Peanlib.ScopeListSum.scopeExact_basic_first_6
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
#print axioms Peanlib.ScopeListSum.scopeExact_basic_first_6
