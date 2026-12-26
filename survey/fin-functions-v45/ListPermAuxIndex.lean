import FinTupleIndex
import ListNodupCount
import Mathlib.Data.List.Permutation
namespace Peanlib.ListPermAuxIndex
open Peanlib.FinTableBase
open Peanlib.FinTupleIndex
open Peanlib.ListNodupCount
theorem mapLen {α:Type u} {β:Type v} (f:α→β) (l:List α) : (l.map f).length=l.length := by
  induction l with | nil=>rfl | cons b l ih=>exact congrArg Nat.succ ih
theorem getMap {α:Type u} {β:Type v} (f:α→β) (l:List α) (n:Nat) (h:n<l.length) :
    (l.map f).get ⟨n,(mapLen f l).symm ▸ h⟩=f (l.get ⟨n,h⟩) := by
  induction l generalizing n with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons b l ih =>
    cases n with
    | zero=>rfl
    | succ n=>exact ih n (Nat.lt_of_succ_lt_succ h)
theorem auxLen {α:Type u} (l:List α) (x:α) : (List.permutations'Aux x l).length=l.length+1 := by
  induction l with
  | nil=>rfl
  | cons b l ih=>exact congrArg Nat.succ ((mapLen (List.cons b) (List.permutations'Aux x l)).trans ih)
theorem auxGet (c:Cert) {α:Type u} (l:List α) (x:α) (n:Nat) (h:n<(List.permutations'Aux x l).length) :
    (List.permutations'Aux x l).get ⟨n,h⟩=l.insertIdx n x := by
  induction l generalizing n with
  | nil =>
    have e:=lastIndex c 0 n ((nLeIff _ _).mpr (Nat.zero_le _)) ((nLtIff _ _).mpr h)
    subst n; rfl
  | cons b l ih =>
    cases n with
    | zero=>rfl
    | succ n =>
      let L:=List.permutations'Aux x l
      have he:(List.permutations'Aux x (b::l)).length=1+L.length :=
        (congrArg Nat.succ (mapLen (List.cons b) L)).trans (Nat.one_add _).symm
      have h' : n+1<1+L.length := Eq.mp (congrArg (fun z=>n+1<z) he) h
      have hn := (nLtIff _ _).mp (subBound c 1 L.length (n+1) n (Nat.one_add n) ((nLtIff _ _).mpr h'))
      exact (getMap (List.cons b) L n hn).trans (congrArg (List.cons b) (ih n hn))
theorem insertEnd {α:Type u} (l:List α) (x:α) : l.insertIdx l.length x=l++[x] := by
  induction l with | nil=>rfl | cons b l ih=>exact congrArg (List.cons b) ih
theorem getAtEq {α:Type u} {l1 l2:List α} (h:l1=l2) (n:Nat) (h1:n<l1.length) (h2:n<l2.length) :
    l1.get ⟨n,h1⟩=l2.get ⟨n,h2⟩ := by cases h; rfl
theorem appendOneCancel {α:Type u} (x:α) (l1 l2:List α) (hlen:l1.length=l2.length) (h:l1++[x]=l2++[x]) : l1=l2 := by
  induction l1 generalizing l2 with
  | nil=>cases l2 with | nil=>rfl | cons b l2=>exact False.elim (Nat.noConfusion hlen)
  | cons a l1 ih =>
    cases l2 with
    | nil=>exact False.elim (Nat.noConfusion hlen)
    | cons b l2 =>
      have eq:(a::(l1++[x]))=(b::(l2++[x])):=h
      exact (congrArg (fun z=>z::l1) (List.cons.inj eq).1).trans (congrArg (List.cons b) (ih l2 (Nat.succ.inj hlen) (List.cons.inj eq).2))
theorem auxInjective (c:Cert) {α:Type u} (x:α) : Function.Injective (List.permutations'Aux x) := by
  intro l1 l2 h
  have he : l1.length=l2.length := Nat.succ.inj ((auxLen l1 x).symm.trans ((congrArg List.length h).trans (auxLen l2 x)))
  have h1:l1.length<(List.permutations'Aux x l1).length := Eq.mpr (congrArg (fun z=>l1.length<z) (auxLen l1 x)) (Nat.lt_succ_self _)
  have h2:l1.length<(List.permutations'Aux x l2).length := he.symm ▸ Eq.mpr (congrArg (fun z=>l2.length<z) (auxLen l2 x)) (Nat.lt_succ_self _)
  have h' := (auxGet c l1 x l1.length h1).symm.trans ((getAtEq h l1.length h1 h2).trans (auxGet c l2 x l1.length h2))
  exact appendOneCancel x l1 l2 he ((insertEnd l1 x).symm.trans (h'.trans (he.symm ▸ insertEnd l2 x)))
theorem adjacentInsert {α:Type u} (l:List α) (x:α) (i:Fin l.length) (h:l.get i=x) :
    l.insertIdx i.val x=l.insertIdx (i.val+1) x := by
  induction l with
  | nil=>exact False.elim (Nat.not_lt_zero _ i.isLt)
  | cons b l ih =>
    obtain ⟨k,hk⟩:=i
    cases k with
    | zero =>
      have he:b=x:=h
      change x::b::l=b::x::l
      rw [he]
    | succ k =>
      exact congrArg (List.cons b) (ih ⟨k,Nat.lt_of_succ_lt_succ hk⟩ h)
theorem mapOrigin {α:Type u} {β:Type v} (f:α→β) (l:List α) (b:β) (h:b∈l.map f) : ∃ a∈l,f a=b := by
  induction l with
  | nil=>exact False.elim (nomatch h)
  | cons a l ih =>
    change b∈f a::l.map f at h
    cases h with
    | head=>exact ⟨a,List.Mem.head _,rfl⟩
    | tail _ h' => obtain ⟨x,hx,e⟩:=ih h'; exact ⟨x,List.Mem.tail _ hx,e⟩
theorem mapNodup {α:Type u} {β:Type v} (f:α→β) (hf:Function.Injective f) (l:List α) (h:l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil=>exact List.Pairwise.nil
  | cons a l ih =>
    cases h with
    | cons hn hl =>
      apply List.Pairwise.cons
      · intro b hb e
        obtain ⟨k,hk,he⟩:=mapOrigin f l b hb
        exact hn k hk (hf (e.trans he.symm))
      · exact ih hl
theorem auxNodupNo {α:Type u} (l:List α) (x:α) (hx:x∉l) : (List.permutations'Aux x l).Nodup := by
  induction l with
  | nil=>exact List.Pairwise.cons (fun _ h=>nomatch h) List.Pairwise.nil
  | cons y l ih =>
    apply List.Pairwise.cons
    · intro t ht e
      obtain ⟨k,hk,he⟩:=mapOrigin (List.cons y) _ t ht
      exact hx ((List.cons.inj (he.trans e.symm)).1 ▸ List.Mem.head _)
    · exact mapNodup (List.cons y) (fun a b h=>(List.cons.inj h).2) _ (ih (fun h=>hx (List.Mem.tail _ h)))
theorem auxNodupIff (c:Cert) {α:Type u} (l:List α) (x:α) : (List.permutations'Aux x l).Nodup↔x∉l := by
  constructor
  · intro h hm
    obtain ⟨i,hi⟩:=memIndex l x hm
    have h0 : i.val<(List.permutations'Aux x l).length := Eq.mpr (congrArg (fun z=>i.val<z) (auxLen l x)) ((nLtIff _ _).mp (grow c l.length 1 i.val ((nLtIff _ _).mpr i.isLt)))
    have h1 : i.val+1<(List.permutations'Aux x l).length := Eq.mpr (congrArg (fun z=>i.val+1<z) (auxLen l x)) (Nat.succ_lt_succ i.isLt)
    have e := (auxGet c l x i.val h0).trans ((adjacentInsert l x i hi).trans (auxGet c l x (i.val+1) h1).symm)
    exact ltNotEq c i.val (i.val+1) ((nLtIff _ _).mpr (Nat.lt_succ_self _)) (congrArg Fin.val (nodupInjective _ h e))
  · exact auxNodupNo l x
end Peanlib.ListPermAuxIndex
#print axioms Peanlib.ListPermAuxIndex.mapLen
#print axioms Peanlib.ListPermAuxIndex.getMap
#print axioms Peanlib.ListPermAuxIndex.auxLen
#print axioms Peanlib.ListPermAuxIndex.auxGet
#print axioms Peanlib.ListPermAuxIndex.insertEnd
#print axioms Peanlib.ListPermAuxIndex.getAtEq
#print axioms Peanlib.ListPermAuxIndex.appendOneCancel
#print axioms Peanlib.ListPermAuxIndex.auxInjective
#print axioms Peanlib.ListPermAuxIndex.adjacentInsert
#print axioms Peanlib.ListPermAuxIndex.mapOrigin
#print axioms Peanlib.ListPermAuxIndex.mapNodup
#print axioms Peanlib.ListPermAuxIndex.auxNodupNo
#print axioms Peanlib.ListPermAuxIndex.auxNodupIff
