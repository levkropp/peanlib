namespace Peanlib.ScopeListSum
universe u
def sortTally {α:Type u} (p:α→Bool) : List α→Nat
  | []=>0
  | a::l=>(if p a then 1 else 0)+sortTally p l
theorem sortCountGo {α:Type u} (p:α→Bool) (l:List α) (k:Nat) :
    List.countP.go p l k=sortTally p l+k := by
  induction l generalizing k with
  | nil=>exact (Nat.zero_add _).symm
  | cons a l ih=>
    change (bif p a then List.countP.go p l (k+1) else List.countP.go p l k)=((if p a then 1 else 0)+sortTally p l)+k
    cases e:p a
    · change List.countP.go p l k=(0+sortTally p l)+k
      rw [Nat.zero_add]
      exact ih k
    · change List.countP.go p l (k+1)=(1+sortTally p l)+k
      calc
        _=sortTally p l+(k+1):=ih _
        _=(sortTally p l+k)+1:=(Nat.add_assoc _ _ _).symm
        _=1+(sortTally p l+k):=Nat.add_comm _ _
        _=_:=(Nat.add_assoc _ _ _).symm
theorem sortCountPTally {α:Type u} (p:α→Bool) (l:List α) :
    l.countP p=sortTally p l :=
  (sortCountGo p l 0).trans (Nat.add_zero _)
theorem sortCountStep {α:Type u} [BEq α] (a b:α) (l:List α) :
    List.count a (b::l)=(if b==a then 1 else 0)+List.count a l :=
  (sortCountPTally (fun x=>x==a) (b::l)).trans (congrArg (Nat.add (if b==a then 1 else 0)) (sortCountPTally (fun x=>x==a) l).symm)
theorem sortTallyPerm {α:Type u} (p:α→Bool) {l r:List α} (h:List.Perm l r) : sortTally p l=sortTally p r := by
  induction h with
  | nil=>rfl
  | cons a h ih=>exact congrArg (Nat.add (if p a then 1 else 0)) ih
  | swap a b l=>
    change (if p b then 1 else 0)+((if p a then 1 else 0)+sortTally p l)=(if p a then 1 else 0)+((if p b then 1 else 0)+sortTally p l)
    exact Nat.add_left_comm _ _ _
  | trans h₁ h₂ ih₁ ih₂=>exact ih₁.trans ih₂
theorem sortCountPerm {α:Type u} [BEq α] (a:α) {l r:List α} (h:List.Perm l r) : List.count a l=List.count a r :=
  (sortCountPTally (fun x=>x==a) l).trans ((sortTallyPerm _ h).trans (sortCountPTally (fun x=>x==a) r).symm)
theorem sortInsertCountPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α→α→Prop) [DecidableRel r] [DecidableEq α] (l:List α) (a b:α) :
    List.count a (List.orderedInsert r b l)=List.count a l+if b=a then 1 else 0 := by
  calc
    _=List.count a (b::l):=sortCountPerm a (sortInsertPermPA shift zero r b l)
    _=(if b==a then 1 else 0)+List.count a l:=sortCountStep a b l
    _=List.count a l+(if b==a then 1 else 0):=Nat.add_comm _ _
    _=_:=by
      change List.count a l+(if decide (b=a) then 1 else 0)=_
      by_cases h:b=a
      · rw [sortDecideTrue _ h,if_pos h];rfl
      · rw [sortDecideFalse _ h,if_neg h];rfl
theorem sortPairwiseEqPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α→α→Prop) [DecidableRel r] (l:List α) (h:List.Pairwise r l) :
    List.insertionSort r l=l := by
  induction h with
  | nil=>rfl
  | @cons a l hhead htail ih=>exact (sortConsForallPA shift zero r a l hhead).trans (congrArg (List.cons a) ih)
theorem sortInsertPairwisePA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α→α→Prop) [DecidableRel r] [Std.Total r] [IsTrans α r]
    (a:α) (l:List α) (h:List.Pairwise r l) : List.Pairwise r (List.orderedInsert r a l) := by
  induction h with
  | nil=>
    rw [sortInsertNilPA shift zero]
    exact List.Pairwise.cons (fun b hb=>False.elim (nomatch hb)) List.Pairwise.nil
  | @cons b l hhead htail ih=>
    rw [sortInsertConsPA shift zero]
    by_cases hr:r a b
    · rw [if_pos hr]
      exact List.Pairwise.cons (fun x hx=>by
        cases hx with
        | head=>exact hr
        | tail _ hx=>exact trans_of r hr (hhead x hx)) (List.Pairwise.cons hhead htail)
    · rw [if_neg hr]
      apply List.Pairwise.cons _ ih
      intro x hx
      cases (sortInsertMemPA shift zero r x a l).mp hx with
      | inl e=>
        cases e
        cases total_of r a b with
        | inl h=>exact False.elim (hr h)
        | inr h=>exact h
      | inr h=>exact hhead x h
theorem sortPairwisePA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α→α→Prop) [DecidableRel r] [Std.Total r] [IsTrans α r] (l:List α) :
    List.Pairwise r (List.insertionSort r l) := by
  induction l with
  | nil=>exact List.Pairwise.nil
  | cons a l ih=>exact sortInsertPairwisePA shift zero r a (List.insertionSort r l) ih
end Peanlib.ScopeListSum
