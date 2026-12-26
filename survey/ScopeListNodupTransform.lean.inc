namespace Peanlib.ScopeListSum
universe u v
theorem nodupPairwiseIrreflPA {α:Type u} {r:α→α→Prop} [Std.Irrefl r] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (h:l.Pairwise r) : l.Nodup := by
  apply (sortPairIndexPA shift unshift zero (fun a b:α=>a≠b) l).mpr
  intro i j hij e
  have hr: r (l.get i) (l.get j):=(sortPairIndexPA shift unshift zero r l).mp h i j hij
  exact irrefl_of r (l.get j) (e ▸ hr)
theorem nodupPairwiseFromPA {α:Type u} {r:α→α→Prop} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (h:l.Nodup)
    (hr:∀ a∈l,∀ b∈l,a≠b→r a b) : l.Pairwise r := by
  apply (sortPairIndexPA shift unshift zero r l).mpr
  intro i j hij
  exact hr _ (rotGetMem l i.val i.isLt) _ (rotGetMem l j.val j.isLt) ((sortPairIndexPA shift unshift zero (fun a b:α=>a≠b) l).mp h i j hij)
theorem nodupTailPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (h:l.Nodup) : l.tail.Nodup := by
  cases l with
  | nil=>exact List.Pairwise.nil
  | cons a l=>exact ((nodupConsPA shift unshift zero a l).mp h).2
theorem nodupConcatEqCF {α:Type u} (l:List α) (a:α) : l.concat a=l++[a] := by
  induction l with
  | nil=>rfl
  | cons b l ih=>exact congrArg (List.cons b) ih
theorem nodupConcatPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (a:α) :
    (l.concat a).Nodup ↔ a∉l ∧ l.Nodup := by
  rw [nodupConcatEqCF]
  constructor
  · intro h
    obtain ⟨hl,_,hd⟩:=(nodupAppendPA shift unshift zero l [a]).mp h
    exact ⟨fun ha=>hd ha (List.Mem.head _),hl⟩
  · intro h
    apply (nodupAppendPA shift unshift zero l [a]).mpr
    refine ⟨h.2,(nodupConsPA shift unshift zero a []).mpr ⟨fun ha=>(nomatch ha),List.Pairwise.nil⟩,?_⟩
    intro x hx hy
    cases hy with
    | head=>exact h.1 hx
    | tail _ ht=>exact nomatch ht
theorem nodupReverseAuxPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l t:List α) :
    (l.reverseAux t).Nodup ↔ (l++t).Nodup := by
  induction l generalizing t with
  | nil=>exact Iff.rfl
  | cons a l ih=>
    change (l.reverseAux (a::t)).Nodup ↔ (a::(l++t)).Nodup
    exact (ih (a::t)).trans (nodupMiddlePA shift unshift zero a l t)
theorem nodupAppendNilCF {α:Type u} (l:List α) : l++[]=l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg (List.cons a) ih
theorem nodupReversePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) : l.reverse.Nodup ↔ l.Nodup := by
  exact (nodupReverseAuxPA shift unshift zero l []).trans (Iff.intro (fun h=>nodupAppendNilCF l ▸ h) (fun h=>(nodupAppendNilCF l).symm ▸ h))
theorem nodupEraseConsCF {α:Type u} [BEq α] (a b:α) (l:List α) :
    (b::l).erase a = bif b==a then l else b::l.erase a := by
  change (match b==a with | true=>l | false=>b::l.erase a)=_
  cases h:b==a <;> rfl
theorem nodupEraseMemCF {α:Type u} [BEq α] (a b:α) (l:List α) (h:b∈l.erase a) : b∈l := by
  induction l with
  | nil=>exact nomatch h
  | cons x l ih=>
    rw [nodupEraseConsCF] at h
    cases e:x==a with
    | true=>rw [e] at h;exact List.Mem.tail _ h
    | false=>
      rw [e] at h
      change b∈x::l.erase a at h
      cases h with
      | head=>exact List.Mem.head _
      | tail _ h=>exact List.Mem.tail _ (ih h)
theorem nodupErasePA {α:Type u} [BEq α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (a:α) (l:List α) (h:l.Nodup) : (l.erase a).Nodup := by
  induction l with
  | nil=>exact List.Pairwise.nil
  | cons b l ih=>
    obtain ⟨na,hn⟩:=(nodupConsPA shift unshift zero b l).mp h
    rw [nodupEraseConsCF]
    cases e:b==a with
    | true=>exact hn
    | false=>exact (nodupConsPA shift unshift zero b (l.erase a)).mpr ⟨fun ha=>na (nodupEraseMemCF a b l ha),ih hn⟩
theorem nodupEraseGetPA {α:Type u} [BEq α] [LawfulBEq α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α)
    (h:l.Nodup) (i:Nat) (hi:i<l.length) : l.erase (l.get ⟨i,hi⟩)=l.eraseIdx i := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>
    obtain ⟨na,hn⟩:=(nodupConsPA shift unshift zero a l).mp h
    cases i with
    | zero=>
      change (a::l).erase a=l
      rw [nodupEraseConsCF,beq_self_eq_true]
      rfl
    | succ i=>
      have hj:i<l.length:=(nLtIff _ _).mp (unshift l.length i ((nLtIff _ _).mpr hi))
      change (a::l).erase (l.get ⟨i,hj⟩)=a::l.eraseIdx i
      rw [nodupEraseConsCF]
      cases e:a==l.get ⟨i,hj⟩ with
      | true=>exact False.elim (na ((eq_of_beq e).symm ▸ rotGetMem l i hj))
      | false=>exact congrArg (List.cons a) (ih hn i hj)
theorem nodupDiffPA {α:Type u} [BEq α] [LawfulBEq α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l t:List α) (h:l.Nodup) : (l.diff t).Nodup := by
  induction t generalizing l with
  | nil=>exact h
  | cons a t ih=>
    change (if l.elem a then (l.erase a).diff t else l.diff t).Nodup
    by_cases e:l.elem a
    · rw [if_pos e];exact ih _ (nodupErasePA shift unshift zero a l h)
    · rw [if_neg e];exact ih _ h

theorem nodupSetMemCF {α:Type u} (l:List α) (n:Nat) (a b:α) (h:b∈l.set n a) : b∈l ∨ b=a := by
  induction l generalizing n with
  | nil=>exact nomatch h
  | cons x l ih=>cases n with
    | zero=>
      change b∈a::l at h
      cases h with
      | head=>exact Or.inr rfl
      | tail _ h=>exact Or.inl (List.Mem.tail _ h)
    | succ n=>
      change b∈x::l.set n a at h
      cases h with
      | head=>exact Or.inl (List.Mem.head _)
      | tail _ h=>cases ih n h with
        | inl h=>exact Or.inl (List.Mem.tail _ h)
        | inr h=>exact Or.inr h
theorem nodupSetPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (n:Nat) (a:α) (h:l.Nodup) (na:a∉l) : (l.set n a).Nodup := by
  induction l generalizing n with
  | nil=>exact List.Pairwise.nil
  | cons b l ih=>
    obtain ⟨nb,hn⟩:=(nodupConsPA shift unshift zero b l).mp h
    have na' : a∉l:=fun e=>na (List.Mem.tail _ e)
    cases n with
    | zero=>exact (nodupConsPA shift unshift zero a l).mpr ⟨na',hn⟩
    | succ n=>
      change (b::l.set n a).Nodup
      apply (nodupConsPA shift unshift zero b (l.set n a)).mpr
      refine ⟨?_,ih n hn na'⟩
      intro hm
      cases nodupSetMemCF l n a b hm with
      | inl h=>exact nb h
      | inr h=>exact na (h ▸ List.Mem.head l)
end Peanlib.ScopeListSum
