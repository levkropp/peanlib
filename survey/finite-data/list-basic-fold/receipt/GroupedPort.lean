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
theorem basicMapAppendCF {α:Type u} {β:Type v} (f:α → β) (l t:List α) : (l++t).map f=l.map f++t.map f := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons (f a)) ih
theorem basicMapReversePA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (comp:VecComplement) (f:α → β) (l:List α) : l.reverse.map f=(l.map f).reverse := by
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
theorem basicMapReverseAuxPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (comp:VecComplement) (f:α → β) (l t:List α) : (l.reverseAux t).map f=(l.map f).reverseAux (t.map f) := by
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
theorem basicFoldlAppendCF {α:Type u} {β:Type v} (f:β → α → β) (b:β) (l t:List α) : (l++t).foldl f b=t.foldl f (l.foldl f b) := by
  induction l generalizing b with | nil=>rfl | cons a l ih=>exact ih (f b a)
theorem basicFoldlStepPA {α:Type u} {β:Type v} (unshift:VecUnshift) (f:β → α → β) (b:β) (l:List α) (i:Nat) (h:i<l.length) :
    (l.take (i+1)).foldl f b=f ((l.take i).foldl f b) (l.get ⟨i,h⟩) := by
  rw [basicTakeStepPA unshift l i h,basicFoldlAppendCF];rfl
theorem basicFoldlExtPA {α:Type u} {β:Type v} (unshift:VecUnshift) (f g:β → α → β) (b:β) (l:List α) (H:∀ b:β,∀ a∈l,f b a=g b a) : l.foldl f b=l.foldl g b := by
  have h : ∀ n:Nat,n≤l.length → (l.take n).foldl f b=(l.take n).foldl g b := by
    intro n
    induction n with
    | zero=>intro _;rfl
    | succ i ih=>
      intro hl
      have hi:i<l.length:=hl
      rw [basicFoldlStepPA unshift f b l i hi,basicFoldlStepPA unshift g b l i hi,ih (Nat.le_of_lt hi)]
      exact H _ _ (basicGetMemPA unshift l ⟨i,hi⟩)
  exact (congrArg (fun l=>l.foldl f b) (basicTakeAllCF l).symm).trans ((h l.length (Nat.le_refl _)).trans (congrArg (fun l=>l.foldl g b) (basicTakeAllCF l)))
theorem basicFoldlFixedPA {α:Type u} {β:Type v} (unshift:VecUnshift) (f:β → α → β) (b:β) (hf:∀ a,f b a=b) (l:List α) : l.foldl f b=b := by
  have h:∀ n:Nat,n≤l.length → (l.take n).foldl f b=b := by
    intro n
    induction n with
    | zero=>intro _;rfl
    | succ i ih=>
      intro hl
      have hi:i<l.length:=hl
      rw [basicFoldlStepPA unshift f b l i hi,ih (Nat.le_of_lt hi),hf]
  exact (congrArg (fun l=>l.foldl f b) (basicTakeAllCF l).symm).trans (h l.length (Nat.le_refl _))
theorem basicFoldlHomPA {ι:Type u} {α:Type v} {β:Type w} {γ:Type z} (unshift:VecUnshift) (l:List ι) (f:α → β → γ) (op₁:α → ι → α) (op₂:β → ι → β) (op₃:γ → ι → γ) (a:α) (b:β) (h:∀ a b i,f (op₁ a i) (op₂ b i)=op₃ (f a b) i) :
    l.foldl op₃ (f a b)=f (l.foldl op₁ a) (l.foldl op₂ b) := by
  have hh:∀ n:Nat,n≤l.length → (l.take n).foldl op₃ (f a b)=f ((l.take n).foldl op₁ a) ((l.take n).foldl op₂ b) := by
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
theorem basicFoldlConcatPA {α:Type u} {β:Type v} (unshift:VecUnshift) (f:β → α → β) (b:β) (a:α) (l:List α) :
    (l++[a]).foldl f b=f (l.foldl f b) a := by
  have el:(l++[a]).length=l.length+1:=rotAppendLen l [a]
  have hi:l.length<(l++[a]).length:=el.symm ▸ Nat.lt_succ_self _
  have eFull:(l++[a]).take (l.length+1)=l++[a]:=el ▸ basicTakeAllCF (l++[a])
  have er:(l++[a]).get ⟨l.length,hi⟩=a:=Option.some.inj ((rotGetSome (l++[a]) l.length hi).symm.trans (rotGetAppendAt l [a] 0))
  rw [←eFull,basicFoldlStepPA unshift f b (l++[a]) l.length hi,basicTakeAppendCF,er]
theorem basicReverseFoldlPA {α:Type u} {β:Type v} (shift:VecShift) (zero:VecZero) (strict:SortStrict) (f:α → β → β) (b:β) (l:List α) : l.reverse.foldl (fun acc a=>f a acc) b=l.foldr f b := by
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
theorem basicFoldrExtPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (comp:VecComplement) (f g:α → β → β) (b:β) (l:List α) (H:∀ a∈l,∀ b,f a b=g a b) : l.foldr f b=l.foldr g b :=
  (basicReverseFoldlPA shift zero strict f b l).symm.trans ((basicFoldlExtPA unshift (fun b a=>f a b) (fun b a=>g a b) b l.reverse (fun b a ha=>H a (basicReverseMemPA shift unshift zero comp l a ha) b)).trans (basicReverseFoldlPA shift zero strict g b l))
theorem basicFoldrFixedPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (f:α → β → β) (b:β) (hf:∀ a,f a b=b) (l:List α) : l.foldr f b=b :=
  (basicReverseFoldlPA shift zero strict f b l).symm.trans (basicFoldlFixedPA unshift (fun b a=>f a b) b hf l.reverse)
theorem basicFoldrHomPA {ι:Type u} {α:Type v} {β:Type w} {γ:Type z} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (l:List ι) (f:α → β → γ) (op₁:ι → α → α) (op₂:ι → β → β) (op₃:ι → γ → γ) (a:α) (b:β) (h:∀ a b i,f (op₁ i a) (op₂ i b)=op₃ i (f a b)) :
    l.foldr op₃ (f a b)=f (l.foldr op₁ a) (l.foldr op₂ b) := by
  rw [←basicReverseFoldlPA shift zero strict op₃ (f a b) l,←basicReverseFoldlPA shift zero strict op₁ a l,←basicReverseFoldlPA shift zero strict op₂ b l]
  exact basicFoldlHomPA unshift l.reverse f (fun a i=>op₁ i a) (fun b i=>op₂ i b) (fun c i=>op₃ i c) a b h
theorem basicFoldrConcatPA {α:Type u} {β:Type v} (shift:VecShift) (zero:VecZero) (strict:SortStrict) (comp:VecComplement) (f:α → β → β) (b:β) (a:α) (l:List α) : (l++[a]).foldr f b=l.foldr f (f a b) := by
  rw [←basicReverseFoldlPA shift zero strict f b (l++[a]),basicReverseConcatPA shift zero strict comp]
  exact basicReverseFoldlPA shift zero strict f (f a b) l
theorem basicFoldConsReverseCF {α:Type u} (l t:List α) : l.foldl (fun acc a=>a::acc) t=l.reverseAux t := by
  induction l generalizing t with | nil=>rfl | cons a l ih=>exact ih (a::t)
theorem basicReverseFoldConsPA {α:Type u} (shift:VecShift) (zero:VecZero) (comp:VecComplement) (l:List α) : (l.foldl (fun acc a=>a::acc) []).reverse=l := by
  rw [basicFoldConsReverseCF];exact basicReverseInvPA shift zero comp l
theorem basicFoldInjPA {α:Type u} (unshift:VecUnshift) (l:List (α → α)) (f:α → α) (h:∀ g∈l,Function.Injective g) (hf:Function.Injective f) : Function.Injective (l.foldl Function.comp f) := by
  have hh:∀ n:Nat,n≤l.length → Function.Injective ((l.take n).foldl Function.comp f) := by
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
theorem basicFoldlMFromCF {α:Type u} {β:Type v} {m:Type v → Type w} [Monad m] [LawfulMonad m] (f:β → α → m β) (l:List α) (mb:m β) :
    (mb >>= fun b=>l.foldlM f b)=l.foldl (fun mb a=>mb >>= fun b=>f b a) mb := by
  induction l generalizing mb with
  | nil=>exact bind_pure mb
  | cons a l ih=>
    change (mb >>= fun b=>f b a >>= fun b'=>l.foldlM f b')=l.foldl (fun mb a=>mb >>= fun b=>f b a) (mb >>= fun b=>f b a)
    exact (bind_assoc mb (fun b=>f b a) (fun b=>l.foldlM f b)).symm.trans (ih _)
theorem basicFoldrMPA {α:Type u} {β:Type v} {m:Type v → Type w} [Monad m] [LawfulMonad m] (shift:VecShift) (zero:VecZero) (strict:SortStrict) (f:α → β → m β) (b:β) (l:List α) :
    l.foldrM f b=l.foldr (fun a mb=>mb >>= f a) (pure b) := by
  have h:=basicFoldlMFromCF (fun b a=>f a b) l.reverse (pure b)
  rw [pure_bind] at h
  exact h.trans (basicReverseFoldlPA shift zero strict (fun a mb=>mb >>= f a) (pure b) l)
theorem basicFoldlMPA {α:Type u} {β:Type v} {m:Type v → Type w} [Monad m] [LawfulMonad m] (shift:VecShift) (zero:VecZero) (strict:SortStrict) (comp:VecComplement) (f:β → α → m β) (b:β) (l:List α) :
    l.foldlM f b=l.foldl (fun mb a=>mb >>= fun b=>f b a) (pure b) := by
  have h:=basicFoldrMPA shift zero strict (fun a b=>f b a) b l.reverse
  change l.reverse.reverse.foldlM f b=l.reverse.foldr (fun a mb=>mb >>= fun b=>f b a) (pure b) at h
  rw [basicReverseInvPA shift zero comp] at h
  have hf:=basicReverseFoldlPA shift zero strict (fun a mb=>mb >>= fun b=>f b a) (pure b) l.reverse
  rw [basicReverseInvPA shift zero comp] at hf
  exact h.trans hf.symm
end Peanlib.ScopeListSum

universe u v w z

namespace Peanlib.ScopeListSum
theorem scopeExact_basic_fold_0 : ∀ {α:Type u} {β:Type v} (f g:α→β→α) (a:α) {l:List β},(∀ a:α,∀ b∈l,f a b=g a b)→l.foldl f a=l.foldl g a := by
  intro α β f g a l h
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
  exact basicFoldlExtPA unshift f g a l h

theorem scopeExact_basic_fold_1 : ∀ {α:Type u} {β:Type v} (f g:α→β→β) (b:β) {l:List α},(∀ a∈l,∀ b:β,f a b=g a b)→l.foldr f b=l.foldr g b := by
  intro α β f g b l h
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
  have strict : SortStrict := by
    intro i j h ne bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law i j h ne bad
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
  exact basicFoldrExtPA shift unshift zero strict comp f g b l h

theorem scopeExact_basic_fold_2 : ∀ {α:Type u} {β:Type v} (f:β→α→β) (b:β) (a:α) (l:List α),(l++[a]).foldl f b=f (l.foldl f b) a := by
  intro α β f b a l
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
  exact basicFoldlConcatPA unshift f b a l

theorem scopeExact_basic_fold_3 : ∀ {α:Type u} {β:Type v} (f:α→β→β) (b:β) (a:α) (l:List α),(l++[a]).foldr f b=l.foldr f (f a b) := by
  intro α β f b a l
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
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
  have strict : SortStrict := by
    intro i j h ne bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law i j h ne bad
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
  exact basicFoldrConcatPA shift zero strict comp f b a l

theorem scopeExact_basic_fold_4 : ∀ {α:Type u} {β:Type v} {f:α→β→α} {a:α},(∀ b,f a b=a)→∀ l:List β,l.foldl f a=a := by
  intro α β f a h l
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
  exact basicFoldlFixedPA unshift f a h l

theorem scopeExact_basic_fold_5 : ∀ {α:Type u} {β:Type v} {f:α→β→β} {b:β},(∀ a,f a b=b)→∀ l:List α,l.foldr f b=b := by
  intro α β f b h l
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
  have strict : SortStrict := by
    intro i j h ne bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law i j h ne bad
  exact basicFoldrFixedPA shift unshift zero strict f b h l

theorem scopeExact_basic_fold_6 : ∀ {α:Type u} {β:Type v} {a:α} (l:List β),l.foldl (fun a _=>a) a=a := by
  intro α β a l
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
  exact basicFoldlFixedPA unshift (fun a _=>a) a (fun _=>rfl) l

theorem scopeExact_basic_fold_7 : ∀ {α:Type u} {β:Type v} {b:β} (l:List α),l.foldr (fun _ b=>b) b=b := by
  intro α β b l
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
  have strict : SortStrict := by
    intro i j h ne bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law i j h ne bad
  exact basicFoldrFixedPA shift unshift zero strict (fun _ b=>b) b (fun _=>rfl) l

theorem scopeExact_basic_fold_8 : ∀ {α:Type u} {l:List α},(l.foldl (fun t h=>h::t) []).reverse=l := by
  intro α l
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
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
  exact basicReverseFoldConsPA shift zero comp l

theorem scopeExact_basic_fold_9 : ∀ {ι:Type z} {α:Type u} {β:Type v} {γ:Type w} (l:List ι) (f:α→β→γ) (op1:α→ι→α) (op2:β→ι→β) (op3:γ→ι→γ) (a:α) (b:β),(∀ a b i,f (op1 a i) (op2 b i)=op3 (f a b) i)→l.foldl op3 (f a b)=f (l.foldl op1 a) (l.foldl op2 b) := by
  intro ι α β γ l f op1 op2 op3 a b h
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
  exact basicFoldlHomPA unshift l f op1 op2 op3 a b h

theorem scopeExact_basic_fold_10 : ∀ {ι:Type z} {α:Type u} {β:Type v} {γ:Type w} (l:List ι) (f:α→β→γ) (op1:ι→α→α) (op2:ι→β→β) (op3:ι→γ→γ) (a:α) (b:β),(∀ a b i,f (op1 i a) (op2 i b)=op3 i (f a b))→l.foldr op3 (f a b)=f (l.foldr op1 a) (l.foldr op2 b) := by
  intro ι α β γ l f op1 op2 op3 a b h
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
  have strict : SortStrict := by
    intro i j h ne bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law i j h ne bad
  exact basicFoldrHomPA shift unshift zero strict l f op1 op2 op3 a b h

theorem scopeExact_basic_fold_11 : ∀ {α:Type u} {l:List (α→α)} {f:α→α},(∀ g∈l,Function.Injective g)→Function.Injective f→Function.Injective (l.foldl Function.comp f) := by
  intro α l f h hf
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
  exact basicFoldInjPA unshift l f h hf

theorem scopeExact_basic_fold_12 : ∀ {α:Type u} {β:Type v} {m:Type v→Type w} [Monad m] [LawfulMonad m] (f:α→β→m β) (b:β) (l:List α),l.foldrM f b=l.foldr (fun a mb=>mb >>= f a) (pure b) := by
  intro α β m inst law f b l
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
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
  have strict : SortStrict := by
    intro i j h ne bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law i j h ne bad
  exact basicFoldrMPA shift zero strict f b l

theorem scopeExact_basic_fold_13 : ∀ {α:Type u} {β:Type v} {m:Type v→Type w} [Monad m] [LawfulMonad m] (f:β→α→m β) (b:β) (l:List α),l.foldlM f b=l.foldl (fun mb a=>mb >>= fun b=>f b a) (pure b) := by
  intro α β m inst law f b l
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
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
  have strict : SortStrict := by
    intro i j h ne bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact law i j h ne bad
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
  exact basicFoldlMPA shift zero strict comp f b l

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_basic_fold_0
#print axioms Peanlib.ScopeListSum.scopeExact_basic_fold_1
#print axioms Peanlib.ScopeListSum.scopeExact_basic_fold_2
#print axioms Peanlib.ScopeListSum.scopeExact_basic_fold_3
#print axioms Peanlib.ScopeListSum.scopeExact_basic_fold_4
#print axioms Peanlib.ScopeListSum.scopeExact_basic_fold_5
#print axioms Peanlib.ScopeListSum.scopeExact_basic_fold_6
#print axioms Peanlib.ScopeListSum.scopeExact_basic_fold_7
#print axioms Peanlib.ScopeListSum.scopeExact_basic_fold_8
#print axioms Peanlib.ScopeListSum.scopeExact_basic_fold_9
#print axioms Peanlib.ScopeListSum.scopeExact_basic_fold_10
#print axioms Peanlib.ScopeListSum.scopeExact_basic_fold_11
#print axioms Peanlib.ScopeListSum.scopeExact_basic_fold_12
#print axioms Peanlib.ScopeListSum.scopeExact_basic_fold_13

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.foldl_ext
  let proof := `Peanlib.ScopeListSum.scopeExact_basic_fold_0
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
#print axioms Peanlib.ScopeListSum.scopeExact_basic_fold_0

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.foldr_ext
  let proof := `Peanlib.ScopeListSum.scopeExact_basic_fold_1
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
#print axioms Peanlib.ScopeListSum.scopeExact_basic_fold_1

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.foldl_concat
  let proof := `Peanlib.ScopeListSum.scopeExact_basic_fold_2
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
#print axioms Peanlib.ScopeListSum.scopeExact_basic_fold_2

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.foldr_concat
  let proof := `Peanlib.ScopeListSum.scopeExact_basic_fold_3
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
#print axioms Peanlib.ScopeListSum.scopeExact_basic_fold_3

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.foldl_fixed'
  let proof := `Peanlib.ScopeListSum.scopeExact_basic_fold_4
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
#print axioms Peanlib.ScopeListSum.scopeExact_basic_fold_4

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.foldr_fixed'
  let proof := `Peanlib.ScopeListSum.scopeExact_basic_fold_5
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
#print axioms Peanlib.ScopeListSum.scopeExact_basic_fold_5

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.foldl_fixed
  let proof := `Peanlib.ScopeListSum.scopeExact_basic_fold_6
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
#print axioms Peanlib.ScopeListSum.scopeExact_basic_fold_6

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.foldr_fixed
  let proof := `Peanlib.ScopeListSum.scopeExact_basic_fold_7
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
#print axioms Peanlib.ScopeListSum.scopeExact_basic_fold_7

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.reverse_foldl
  let proof := `Peanlib.ScopeListSum.scopeExact_basic_fold_8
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
#print axioms Peanlib.ScopeListSum.scopeExact_basic_fold_8

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.foldl_hom₂
  let proof := `Peanlib.ScopeListSum.scopeExact_basic_fold_9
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
#print axioms Peanlib.ScopeListSum.scopeExact_basic_fold_9

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.foldr_hom₂
  let proof := `Peanlib.ScopeListSum.scopeExact_basic_fold_10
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
#print axioms Peanlib.ScopeListSum.scopeExact_basic_fold_10

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.injective_foldl_comp
  let proof := `Peanlib.ScopeListSum.scopeExact_basic_fold_11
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
#print axioms Peanlib.ScopeListSum.scopeExact_basic_fold_11

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.foldrM_eq_foldr
  let proof := `Peanlib.ScopeListSum.scopeExact_basic_fold_12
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
#print axioms Peanlib.ScopeListSum.scopeExact_basic_fold_12

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.foldlM_eq_foldl
  let proof := `Peanlib.ScopeListSum.scopeExact_basic_fold_13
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
#print axioms Peanlib.ScopeListSum.scopeExact_basic_fold_13
