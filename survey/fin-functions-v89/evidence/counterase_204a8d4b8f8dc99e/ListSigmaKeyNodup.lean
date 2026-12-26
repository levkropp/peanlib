import ListSigmaLookup
namespace Peanlib.ListSigmaKeyNodup
open Peanlib.ListNodupCount
open Peanlib.ListCountErase
open Peanlib.ListSigmaLookup
abbrev Cert := Peanlib.ListCountErase.Cert
theorem keysErase {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (l:List (Sigma β)) :
    (List.kerase a l).keys=l.keys.erase a := by
  induction l with
  | nil=>rfl
  | cons b l ih=>
    change (bif decide (a=b.1) then l else b::List.kerase a l).keys=(match b.1==a with | true=>l.keys | false=>b.1::l.keys.erase a)
    by_cases e:a=b.1
    · have he:(b.1==a)=true := (congrArg (fun z=>z==a) e).symm ▸ beq_self_eq_true a
      rw [decide_eq_true e,he];rfl
    · have hn:(b.1==a)=false:=by
        cases he:b.1==a with
        | false=>rfl
        | true=>exact False.elim (e (eq_of_beq he).symm)
      rw [decide_eq_false e,hn]
      exact congrArg (List.cons b.1) ih
theorem subLeCF (n k:Nat) : n-k≤n := by
  induction k with
  | zero=>exact Nat.le_refl _
  | succ k ih=>
    rw [Nat.sub_succ]
    exact Nat.le_trans (by cases n-k with | zero=>exact Nat.le_refl _ | succ a=>exact Nat.le_succ _) ih
theorem eraseKeyNodup (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (l:List (Sigma β)) (h:l.NodupKeys) :
    (List.kerase a l).NodupKeys := by
  change (List.kerase a l).keys.Nodup
  apply boundNodup (listCert c)
  intro b
  rw [keysErase,eraseSingle c]
  exact Nat.le_trans (subLeCF _ _) (nodupBound (listCert c) l.keys h b)
theorem subOneZero {n:Nat} (h:n≤1) : n-1=0 := by
  cases n with
  | zero=>rfl
  | succ n =>
    have hn:n≤0:=Nat.le_of_succ_le_succ h
    have he:n=0:=Nat.le_antisymm hn (Nat.zero_le _)
    rw [he]
theorem eraseKeyAbsent (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (l:List (Sigma β)) (h:l.NodupKeys) :
    a∉(List.kerase a l).keys := by
  apply (countZero (listCert c) a _).mp
  rw [keysErase,eraseSingle c,if_pos (beq_self_eq_true a)]
  exact subOneZero (nodupBound (listCert c) l.keys h a)
theorem dlookupErase (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (l:List (Sigma β)) (h:l.NodupKeys) :
    List.dlookup a (List.kerase a l)=none := by
  have he:List.lookupAll a (List.kerase a l)=[] := (lookupNil c a _).mpr (fun b hb=>eraseKeyAbsent c a l h (keyBack a b _ hb))
  exact (headLookup a (List.kerase a l)).symm.trans (congrArg List.head? he)
theorem keyInsertNodup (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (b:β a) (l:List (Sigma β)) (h:l.NodupKeys) :
    (List.kinsert a b l).NodupKeys := by
  change (a::(List.kerase a l).keys).Nodup
  exact List.Pairwise.cons (fun k hk e=>eraseKeyAbsent c a l h (e.symm ▸ hk)) (eraseKeyNodup c a l h)
theorem dedupKeyNodup (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (l:List (Sigma β)) :
    l.dedupKeys.NodupKeys := by
  induction l with
  | nil=>exact List.Pairwise.nil
  | cons p l ih =>
    exact keyInsertNodup c p.1 p.2 l.dedupKeys ih
theorem eraseKeySubset (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a b:α) (l:List (Sigma β)) (h:b∈(List.kerase a l).keys) :
    b∈l.keys := by
  cases memOrNot b l.keys with
  | inl hm=>exact hm
  | inr hn =>
    have hl:=lower (listCert c) b (List.kerase a l).keys h
    rw [keysErase,eraseSingle c,(countZero (listCert c) b l.keys).mpr hn] at hl
    exact False.elim (Nat.not_succ_le_zero _ (Nat.le_trans hl (subLeCF _ _)))
theorem unionKeySubset (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (l1 l2:List (Sigma β)) :
    a∈(List.kunion l1 l2).keys→a∈l1.keys∨a∈l2.keys := by
  induction l1 generalizing l2 with
  | nil=>intro h;exact Or.inr h
  | cons b l1 ih=>
    intro h
    change a∈b.1::(List.kunion l1 (List.kerase b.1 l2)).keys at h
    cases h with
    | head=>exact Or.inl (List.Mem.head _)
    | tail _ h'=>
      cases ih _ h' with
      | inl hl=>exact Or.inl (List.Mem.tail _ hl)
      | inr hl=>exact Or.inr (eraseKeySubset c b.1 a l2 hl)
theorem unionKeyNodup (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (l1 l2:List (Sigma β)) (h1:l1.NodupKeys) (h2:l2.NodupKeys) :
    (List.kunion l1 l2).NodupKeys := by
  induction l1 generalizing l2 with
  | nil=>exact h2
  | cons a l1 ih=>
    change (a.1::l1.keys).Nodup at h1
    cases h1 with
    | cons hn hl=>
      change (a.1::(List.kunion l1 (List.kerase a.1 l2)).keys).Nodup
      apply List.Pairwise.cons
      · intro b hb e
        cases unionKeySubset c b l1 (List.kerase a.1 l2) hb with
        | inl h=>exact hn b h e
        | inr h=>exact eraseKeyAbsent c a.1 l2 h2 (e.symm ▸ h)
      · exact ih _ hl (eraseKeyNodup c a.1 l2 h2)
end Peanlib.ListSigmaKeyNodup
#print axioms Peanlib.ListSigmaKeyNodup.keysErase
#print axioms Peanlib.ListSigmaKeyNodup.subLeCF
#print axioms Peanlib.ListSigmaKeyNodup.eraseKeyNodup
#print axioms Peanlib.ListSigmaKeyNodup.subOneZero
#print axioms Peanlib.ListSigmaKeyNodup.eraseKeyAbsent
#print axioms Peanlib.ListSigmaKeyNodup.dlookupErase
#print axioms Peanlib.ListSigmaKeyNodup.keyInsertNodup
#print axioms Peanlib.ListSigmaKeyNodup.dedupKeyNodup
#print axioms Peanlib.ListSigmaKeyNodup.eraseKeySubset
#print axioms Peanlib.ListSigmaKeyNodup.unionKeySubset
#print axioms Peanlib.ListSigmaKeyNodup.unionKeyNodup

