namespace Peanlib.ScopeListSum
universe u
theorem nodupElemConsCF {α:Type u} [BEq α] (a b:α) (l:List α) : List.elem a (b::l)=((a==b)||List.elem a l) := by
  change (match a==b with | true=>true | false=>List.elem a l)=_
  cases h:a==b <;> rfl
theorem nodupElemIffCF {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l:List α) : List.elem a l=true ↔ a∈l := by
  induction l with
  | nil=>exact ⟨fun h=>Bool.noConfusion h,fun h=>nomatch h⟩
  | cons b l ih=>
    rw [nodupElemConsCF]
    cases e:a==b with
    | true=>exact ⟨fun _=>(eq_of_beq e).symm ▸ List.Mem.head l,fun _=>rfl⟩
    | false=>
      constructor
      · intro h;exact List.Mem.tail _ (ih.mp h)
      · intro h
        cases h with
        | head=>exact False.elim (Bool.noConfusion (e.symm.trans (beq_self_eq_true a)))
        | tail _ h=>exact ih.mpr h
theorem nodupInsertPA {α:Type u} [BEq α] [LawfulBEq α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (a:α) (l:List α) (h:l.Nodup) : (l.insert a).Nodup := by
  change (if List.elem a l then l else a::l).Nodup
  by_cases e:List.elem a l
  · rw [if_pos e];exact h
  · rw [if_neg e];exact (nodupConsPA shift unshift zero a l).mpr ⟨fun hm=>e ((nodupElemIffCF a l).mpr hm),h⟩
theorem nodupUnionPA {α:Type u} [BEq α] [LawfulBEq α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l t:List α) (h:t.Nodup) : (l.union t).Nodup := by
  induction l with
  | nil=>exact h
  | cons a l ih=>exact nodupInsertPA shift unshift zero a (l.union t) ih
theorem nodupFindIndexPA {α:Type u} [BEq α] [LawfulBEq α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (h:l.Nodup)
    (i:Nat) (hi:i<l.length) (k:Nat) : List.findIdx.go (fun x=>x==l.get ⟨i,hi⟩) l k=k+i := by
  induction l generalizing i k with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>
    obtain ⟨na,hn⟩:=(nodupConsPA shift unshift zero a l).mp h
    cases i with
    | zero=>
      change (bif a==a then k else List.findIdx.go (fun x=>x==a) l (k+1))=k+0
      rw [beq_self_eq_true];rfl
    | succ i=>
      have hj:i<l.length:=(nLtIff _ _).mp (unshift l.length i ((nLtIff _ _).mpr hi))
      change (bif a==l.get ⟨i,hj⟩ then k else List.findIdx.go (fun x=>x==l.get ⟨i,hj⟩) l (k+1))=k+(i+1)
      cases e:a==l.get ⟨i,hj⟩ with
      | true=>exact False.elim (na ((eq_of_beq e).symm ▸ rotGetMem l i hj))
      | false=>exact (ih hn i hj (k+1)).trans ((Nat.add_assoc k 1 i).trans (congrArg (Nat.add k) (Nat.add_comm 1 i)))
theorem nodupIdxOfPA {α:Type u} [BEq α] [LawfulBEq α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (h:l.Nodup) (i:Fin l.length) :
    List.idxOf (l.get i) l=i.val := (nodupFindIndexPA shift unshift zero l h i.val i.isLt 0).trans (Nat.zero_add _)
theorem nodupFilterConsCF {α:Type u} (p:α→Bool) (a:α) (l:List α) : (a::l).filter p = bif p a then a::l.filter p else l.filter p := rfl
theorem nodupFilterConformCF {α:Type u} (p q:α→Bool) (l:List α) (h:∀ a∈l,p a=q a) : l.filter p=l.filter q := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    rw [nodupFilterConsCF,nodupFilterConsCF,h a (List.Mem.head _),ih (fun b hb=>h b (List.Mem.tail _ hb))]
theorem nodupFilterAllCF {α:Type u} (p:α→Bool) (l:List α) (h:∀ a∈l,p a=true) :l.filter p=l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    rw [nodupFilterConsCF,h a (List.Mem.head _)]
    exact congrArg (List.cons a) (ih (fun b hb=>h b (List.Mem.tail _ hb)))
theorem nodupFilterComposeCF {α:Type u} (p q:α→Bool) (l:List α) : (l.filter q).filter p=l.filter (fun a=>q a && p a) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    rw [nodupFilterConsCF,nodupFilterConsCF]
    cases e:q a with
    | false=>exact ih
    | true=>
      change (a::l.filter q).filter p=(bif p a then a::l.filter (fun a=>q a && p a) else l.filter (fun a=>q a && p a))
      rw [nodupFilterConsCF,ih]
theorem nodupEraseAbsentCF {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l:List α) (h:a∉l) : l.erase a=l := by
  induction l with
  | nil=>rfl
  | cons b l ih=>
    rw [nodupEraseConsCF]
    cases e:b==a with
    | true=>exact False.elim (h ((eq_of_beq e) ▸ List.Mem.head l))
    | false=>exact congrArg (List.cons b) (ih (fun ha=>h (List.Mem.tail _ ha)))
theorem nodupEraseFilterPA {α:Type u} [BEq α] [LawfulBEq α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (a:α) (l:List α) (h:l.Nodup) :
    l.erase a=l.filter (fun x=> !(x==a)) := by
  induction l with
  | nil=>rfl
  | cons b l ih=>
    obtain ⟨na,hn⟩:=(nodupConsPA shift unshift zero b l).mp h
    rw [nodupEraseConsCF,nodupFilterConsCF]
    cases e:b==a with
    | false=>exact congrArg (List.cons b) (ih hn)
    | true=>
      symm
      apply nodupFilterAllCF
      intro x hx
      cases ee:x==a with
      | true=>exact False.elim (na ((eq_of_beq e).symm ▸ (eq_of_beq ee ▸ hx)))
      | false=>rfl
theorem nodupDiffConsCF {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l t:List α) : l.diff (a::t)=(l.erase a).diff t := by
  change (if List.elem a l then (l.erase a).diff t else l.diff t)=_
  by_cases e:List.elem a l
  · rw [if_pos e]
  · rw [if_neg e,nodupEraseAbsentCF a l (fun h=>e ((nodupElemIffCF a l).mpr h))]
theorem nodupDiffFilterPA {α:Type u} [BEq α] [LawfulBEq α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l t:List α) (h:l.Nodup) :
    l.diff t=l.filter (fun x=> !(List.elem x t)) := by
  induction t generalizing l with
  | nil=>symm;exact nodupFilterAllCF _ _ (fun a h=>rfl)
  | cons a t ih=>
    rw [nodupDiffConsCF,ih _ (nodupErasePA shift unshift zero a l h),nodupEraseFilterPA shift unshift zero a l h,nodupFilterComposeCF]
    apply nodupFilterConformCF
    intro x hx
    rw [nodupElemConsCF]
    cases e:x==a <;> cases f:List.elem x t <;> rfl
theorem nodupFilterMemFullCF {α:Type u} (p:α→Bool) (l:List α) (a:α) : a∈l.filter p↔a∈l ∧ p a=true := by
  induction l with
  | nil=>exact ⟨fun h=>(nomatch h),fun h=>nomatch h.1⟩
  | cons b l ih=>
    rw [nodupFilterConsCF]
    cases e:p b with
    | false=>
      constructor
      · intro h;exact ⟨List.Mem.tail _ (ih.mp h).1,(ih.mp h).2⟩
      · intro h
        cases h.1 with
        | head=>exact False.elim (Bool.noConfusion (e.symm.trans h.2))
        | tail _ h'=>exact ih.mpr ⟨h',h.2⟩
    | true=>
      constructor
      · intro h
        change a∈b::l.filter p at h
        cases h with
        | head=>exact ⟨List.Mem.head _,e⟩
        | tail _ h=>exact ⟨List.Mem.tail _ (ih.mp h).1,(ih.mp h).2⟩
      · intro h
        change a∈b::l.filter p
        cases h.1 with
        | head=>exact List.Mem.head _
        | tail _ h'=>exact List.Mem.tail _ (ih.mpr ⟨h',h.2⟩)
theorem nodupDiffMemPA {α:Type u} [BEq α] [LawfulBEq α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l t:List α) (a:α) (h:l.Nodup) :
    a∈l.diff t↔a∈l ∧ a∉t := by
  rw [nodupDiffFilterPA shift unshift zero l t h]
  constructor
  · intro h
    obtain ⟨ha,he⟩:=(nodupFilterMemFullCF _ _ _).mp h
    exact ⟨ha,fun ht=>by rw [(nodupElemIffCF a t).mpr ht] at he;exact Bool.noConfusion he⟩
  · intro h
    apply (nodupFilterMemFullCF _ _ _).mpr
    refine ⟨h.1,?_⟩
    cases e:List.elem a t with
    | false=>rfl
    | true=>exact False.elim (h.2 ((nodupElemIffCF a t).mp e))
theorem nodupTakeMemCF {α:Type u} (l:List α) (n:Nat) (a:α) (h:a∈l.take n) : a∈l := by
  induction l generalizing n with
  | nil=>cases n <;> exact nomatch h
  | cons b l ih=>cases n with
    | zero=>exact nomatch h
    | succ n=>
      change a∈b::l.take n at h
      cases h with
      | head=>exact List.Mem.head _
      | tail _ h=>exact List.Mem.tail _ (ih n h)
theorem nodupFilterNoneCF {α:Type u} (l:List α) : l.filter (fun _=>false)=[] := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact ih
theorem nodupTakeFilterPA {α:Type u} [BEq α] [LawfulBEq α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (n:Nat) (h:l.Nodup) :
    l.take n=l.filter (fun a=>List.elem a (l.take n)) := by
  induction l generalizing n with
  | nil=>cases n <;> rfl
  | cons b l ih=>
    cases n with
    | zero=>exact (nodupFilterNoneCF (b::l)).symm
    | succ n=>
      obtain ⟨na,hn⟩:=(nodupConsPA shift unshift zero b l).mp h
      change b::l.take n=(b::l).filter (fun a=>List.elem a (b::l.take n))
      rw [nodupFilterConsCF]
      rw [nodupElemConsCF,beq_self_eq_true]
      change b::l.take n=b::l.filter (fun a=>List.elem a (b::l.take n))
      apply congrArg (List.cons b)
      exact (ih n hn).trans (nodupFilterConformCF _ _ l (fun a ha=>by
        rw [nodupElemConsCF]
        cases e:a==b with
        | true=>exact False.elim (na ((eq_of_beq e) ▸ ha))
        | false=>rfl))
def nodupMemDecCF {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l:List α) : Decidable (a∈l) :=
  @decidable_of_decidable_of_iff (List.elem a l=true) (a∈l) (instDecidableEqBool _ _) (nodupElemIffCF a l)
def nodupNotMemBoolCF {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l:List α) : Bool :=
  @decide (a∉l) (@instDecidableNot (a∈l) (nodupMemDecCF a l))
theorem nodupNotMemBoolValueCF {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l:List α) : nodupNotMemBoolCF a l = !(List.elem a l) := by
  unfold nodupNotMemBoolCF
  cases h:nodupMemDecCF a l with
  | isTrue ha=>
    rw [(nodupElemIffCF a l).mpr ha]
    rfl
  | isFalse ha=>
    cases e:List.elem a l with
    | false=>rfl
    | true=>exact False.elim (ha ((nodupElemIffCF a l).mp e))
theorem nodupDiffFilterExactPA {α:Type u} [BEq α] [LawfulBEq α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l t:List α) (h:l.Nodup) :
    l.diff t=l.filter (fun x=>nodupNotMemBoolCF x t) :=
  (nodupDiffFilterPA shift unshift zero l t h).trans (nodupFilterConformCF _ _ l (fun a _ha=>(nodupNotMemBoolValueCF a t).symm))
end Peanlib.ScopeListSum
