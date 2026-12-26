import ListCountErase
import Mathlib.Data.List.Sigma
namespace Peanlib.ListSigmaLookup
open Peanlib.ListNodupCount
open Peanlib.ListCountErase
abbrev Cert := Peanlib.ListCountErase.Cert
theorem lookupLength {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (l:List (Sigma β)) :
    (List.lookupAll a l).length=l.keys.count a := by
  induction l with
  | nil=>rfl
  | cons p l ih=>
    obtain ⟨k,v⟩:=p
    change (if h:k=a then Eq.recOn h v::List.lookupAll a l else List.lookupAll a l).length=(k::l.keys).count a
    rw [countStep]
    by_cases e:k=a
    · subst k;rw [dif_pos rfl,if_pos (beq_self_eq_true a),Nat.one_add]
      exact congrArg Nat.succ ih
    · have hn:(k==a)≠true:=fun h=>e (eq_of_beq h)
      rw [dif_neg e,if_neg hn,Nat.zero_add]
      exact ih
theorem lookupBound (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (l:List (Sigma β)) (h:l.NodupKeys) :
    (List.lookupAll a l).length≤1 :=
  (lookupLength a l).symm ▸ nodupBound (listCert c) l.keys h a
theorem keyBack {α:Type u} {β:α→Type v} (a:α) (b:β a) (l:List (Sigma β)) (h:Sigma.mk a b∈l) : a∈l.keys := by
  induction h with
  | head=>exact List.Mem.head _
  | tail x h ih=>exact List.Mem.tail _ ih
theorem keyOrigin {α:Type u} {β:α→Type v} (a:α) (l:List (Sigma β)) (h:a∈l.keys) : ∃ b:β a,Sigma.mk a b∈l := by
  induction l with
  | nil=>exact False.elim (nomatch h)
  | cons p l ih=>
    obtain ⟨k,v⟩:=p
    change a∈k::l.keys at h
    cases h with
    | head=>exact ⟨v,List.Mem.head _⟩
    | tail _ hh=>
      obtain ⟨b,hb⟩:=ih hh
      exact ⟨b,List.Mem.tail _ hb⟩
theorem lengthZeroNil {α:Type u} (l:List α) (h:l.length=0) : l=[] := by cases l with | nil=>rfl | cons a l=>exact False.elim (Nat.noConfusion h)
theorem lookupNil (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (l:List (Sigma β)) :
    List.lookupAll a l=[] ↔ ∀ b:β a,Sigma.mk a b∉l := by
  constructor
  · intro e b h
    exact (countZero (listCert c) a l.keys).mp ((lookupLength a l).symm.trans (congrArg List.length e)) (keyBack a b l h)
  · intro h
    have hn:a∉l.keys := by
      intro hm;obtain ⟨b,hb⟩:=keyOrigin a l hm;exact h b hb
    exact lengthZeroNil _ ((lookupLength a l).trans ((countZero (listCert c) a l.keys).mpr hn))
theorem headLookup {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (l:List (Sigma β)) :
    (List.lookupAll a l).head?=List.dlookup a l := by
  induction l with
  | nil=>rfl
  | cons p l ih =>
    obtain ⟨k,v⟩:=p
    change (if h:k=a then Eq.recOn h v::List.lookupAll a l else List.lookupAll a l).head?=(if h:k=a then some (Eq.recOn h v) else List.dlookup a l)
    by_cases e:k=a
    · rw [dif_pos e,dif_pos e];rfl
    · rw [dif_neg e,dif_neg e]; exact ih
theorem shortHead {α:Type u} (l:List α) (h:l.length≤1) : l=l.head?.toList := by
  cases l with
  | nil=>rfl
  | cons a l=>
    cases l with
    | nil=>rfl
    | cons b l=>exact False.elim (Nat.not_succ_le_self 1 (Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) h))
theorem lookupEqD (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (l:List (Sigma β)) (h:l.NodupKeys) :
    List.lookupAll a l=(List.dlookup a l).toList :=
  (shortHead _ (lookupBound c a l h)).trans (congrArg Option.toList (headLookup a l))
theorem shortNodup {α:Type u} (l:List α) (h:l.length≤1) : l.Nodup := by
  cases l with
  | nil=>exact List.Pairwise.nil
  | cons a l=>
    cases l with
    | nil=>exact List.Pairwise.cons (fun _ h=>nomatch h) List.Pairwise.nil
    | cons b l=>exact False.elim (Nat.not_succ_le_self 1 (Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) h))
theorem lookupNodup (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (l:List (Sigma β)) (h:l.NodupKeys) :
    (List.lookupAll a l).Nodup := shortNodup _ (lookupBound c a l h)
theorem lookupMem {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (b:β a) (l:List (Sigma β)) :
    b∈List.lookupAll a l↔Sigma.mk a b∈l := by
  induction l with
  | nil=>exact ⟨(fun h=>nomatch h),(fun h=>nomatch h)⟩
  | cons p l ih=>
    obtain ⟨k,v⟩:=p
    change b∈(if h:k=a then Eq.recOn h v::List.lookupAll a l else List.lookupAll a l)↔Sigma.mk a b∈Sigma.mk k v::l
    by_cases e:k=a
    · subst k
      rw [dif_pos rfl]
      constructor
      · intro h;cases h with
        | head=>exact List.Mem.head _
        | tail _ h'=>exact List.Mem.tail _ (ih.mp h')
      · intro h;cases h with
        | head=>exact List.Mem.head _
        | tail _ h'=>exact List.Mem.tail _ (ih.mpr h')
    · rw [dif_neg e]
      constructor
      · intro h; exact List.Mem.tail _ (ih.mp h)
      · intro h;cases h with
        | head=>exact False.elim (e rfl)
        | tail _ h'=>exact ih.mpr h'
theorem mapPerm {α:Type u} {β:Type v} (f:α→β) {l1 l2:List α} (h:l1.Perm l2) : (l1.map f).Perm (l2.map f) := by
  induction h with
  | nil=>exact List.Perm.nil
  | cons x h ih=>exact List.Perm.cons (f x) ih
  | swap x y l=>exact List.Perm.swap (f x) (f y) _
  | trans _ _ ih1 ih2=>exact List.Perm.trans ih1 ih2
theorem shortExt {α:Type u} (l1 l2:List α) (h1:l1.length≤1) (h2:l2.length≤1) (hm:∀ a,a∈l1↔a∈l2) : l1=l2 := by
  cases l1 with
  | nil=>
    cases l2 with
    | nil=>rfl
    | cons b l2=>exact False.elim (nomatch ((hm b).mpr (List.Mem.head _)))
  | cons a l1=>
    cases l1 with
    | cons b l1=>exact False.elim (Nat.not_succ_le_self 1 (Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) h1))
    | nil=>
      cases l2 with
      | nil=>exact False.elim (nomatch ((hm a).mp (List.Mem.head _)))
      | cons b l2=>
        cases l2 with
        | cons d l2=>exact False.elim (Nat.not_succ_le_self 1 (Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) h2))
        | nil=>
          have h: a∈[b]:=(hm a).mp (List.Mem.head _)
          cases h with
          | head=>rfl
          | tail _ h'=>exact nomatch h'

theorem swapMem {α:Type u} (a x y:α) (l:List α) (h:a∈x::y::l) : a∈y::x::l := by
  cases h with
  | head=>exact List.Mem.tail _ (List.Mem.head _)
  | tail _ h'=>
    cases h' with
    | head=>exact List.Mem.head _
    | tail _ h''=>exact List.Mem.tail _ (List.Mem.tail _ h'')
theorem permMem {α:Type u} {l1 l2:List α} (h:l1.Perm l2) (a:α) : a∈l1↔a∈l2 := by
  induction h with
  | nil=>exact Iff.rfl
  | cons x h ih=>
    constructor
    · intro ha;cases ha with
      | head=>exact List.Mem.head _
      | tail _ ha'=>exact List.Mem.tail _ (ih.mp ha')
    · intro ha;cases ha with
      | head=>exact List.Mem.head _
      | tail _ ha'=>exact List.Mem.tail _ (ih.mpr ha')
  | swap x y l=>exact ⟨swapMem a y x l,swapMem a x y l⟩
  | trans _ _ ih1 ih2=>exact ih1.trans ih2
theorem lookupPerm (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (l1 l2:List (Sigma β)) (h1:l1.NodupKeys) (hp:l1.Perm l2) :
    List.lookupAll a l1=List.lookupAll a l2 := by
  have h2:l2.NodupKeys := boundNodup (listCert c) l2.keys (fun k=>(countPerm k (mapPerm Sigma.fst hp)) ▸ nodupBound (listCert c) l1.keys h1 k)
  apply shortExt _ _ (lookupBound c a l1 h1) (lookupBound c a l2 h2)
  intro b
  exact (lookupMem a b l1).trans ((permMem hp (Sigma.mk a b)).trans (lookupMem a b l2).symm)
end Peanlib.ListSigmaLookup
#print axioms Peanlib.ListSigmaLookup.lookupLength
#print axioms Peanlib.ListSigmaLookup.lookupBound
#print axioms Peanlib.ListSigmaLookup.keyBack
#print axioms Peanlib.ListSigmaLookup.keyOrigin
#print axioms Peanlib.ListSigmaLookup.lengthZeroNil
#print axioms Peanlib.ListSigmaLookup.lookupNil
#print axioms Peanlib.ListSigmaLookup.headLookup
#print axioms Peanlib.ListSigmaLookup.shortHead
#print axioms Peanlib.ListSigmaLookup.lookupEqD
#print axioms Peanlib.ListSigmaLookup.shortNodup
#print axioms Peanlib.ListSigmaLookup.lookupNodup
#print axioms Peanlib.ListSigmaLookup.lookupMem
#print axioms Peanlib.ListSigmaLookup.mapPerm
#print axioms Peanlib.ListSigmaLookup.shortExt
#print axioms Peanlib.ListSigmaLookup.swapMem
#print axioms Peanlib.ListSigmaLookup.permMem
#print axioms Peanlib.ListSigmaLookup.lookupPerm
