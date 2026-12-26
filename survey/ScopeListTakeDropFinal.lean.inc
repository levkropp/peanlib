namespace Peanlib.ScopeListSum
universe u
open Function
theorem tdTailIterLengthCF {α:Type u} (l:List α) (n:Nat) : (List.tail^[n] l).length=l.length-n := by
  induction n generalizing l with
  | zero=>rfl
  | succ n ih=>
    rw [Function.iterate_succ_apply,ih]
    cases l with
    | nil=>exact (Nat.zero_sub n).trans (Nat.zero_sub (n+1)).symm
    | cons a l=>exact (Nat.succ_sub_succ_eq_sub l.length n).symm
theorem tdTailIterReadCF {α:Type u} (l:List α) (n i:Nat) : (List.tail^[n] l).rotGetOpt i=l.rotGetOpt (n+i) := by
  induction n generalizing l with
  | zero=>exact congrArg l.rotGetOpt (Nat.zero_add i).symm
  | succ n ih=>
    rw [Function.iterate_succ_apply,ih]
    cases l with
    | nil=>cases i <;>rfl
    | cons a l=>rw [Nat.succ_add];rfl
theorem tdTailIterPA {α:Type u} (shift:VecShift) (zero:VecZero) (l:List α) (n:Nat) : List.tail^[n] l=l.drop n := by
  apply basicExtGetPA shift zero _ _ ((tdTailIterLengthCF l n).trans List.length_drop.symm)
  intro i hi hj
  apply Option.some.inj
  exact (rotGetSome _ i hi).symm.trans ((tdTailIterReadCF l n i).trans ((periodDropReadCF l n i).symm.trans (rotGetSome _ i hj)))
theorem tdTailTakePA {α:Type u} (shift:VecShift) (zero:VecZero) (l:List α) (n:Nat) : (l.take n).tail=l.tail.take (n-1) := by
  cases n with
  | zero=>rfl
  | succ n=>
    rw [Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
    cases l with
    | nil=>cases n <;>rfl
    | cons a l=>
      apply basicExtGetPA shift zero _ _ rfl
      intro i hi hj;rfl
theorem tdDropSuccTailCF {α:Type u} (l:List α) (n:Nat) : l.drop (n+1)=l.tail.drop n := by
  cases l with
  | nil=>cases n <;>rfl
  | cons a l=>rfl
theorem tdTailDropBoundPA {α:Type u} (unshift:VecUnshift) (fuel:Nat) :
    ∀ (l:List α) (n:Nat),l.length<fuel→(l.drop n).tail=l.tail.drop n := by
  induction fuel with
  | zero=>intro l n h;exact False.elim (Nat.not_lt_zero _ h)
  | succ fuel ih=>
    intro l n h
    cases n with
    | zero=>rfl
    | succ n=>
      cases l with
      | nil=>cases n <;>rfl
      | cons a l=>
        have hl:l.length<fuel:=(nLtIff _ _).mp (unshift fuel l.length ((nLtIff _ _).mpr h))
        exact (ih l n hl).trans (tdDropSuccTailCF l n).symm
theorem tdTailDropPA {α:Type u} (unshift:VecUnshift) (l:List α) (n:Nat) : (l.drop n).tail=l.tail.drop n :=
  tdTailDropBoundPA unshift (l.length+1) l n (Nat.lt_succ_self _)
theorem tdDropLastTakeBoundPA {α:Type u} (unshift:VecUnshift) (fuel:Nat) :
    ∀ (l:List α) (n:Nat),l.length<fuel→(l.take n).dropLast=l.dropLast.take (n-1) := by
  induction fuel with
  | zero=>intro l n h;exact False.elim (Nat.not_lt_zero _ h)
  | succ fuel ih=>
    intro l n h
    cases n with
    | zero=>rfl
    | succ n=>
      rw [Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
      cases l with
      | nil=>cases n <;>rfl
      | cons a l=>
        cases l with
        | nil=>cases n <;>rfl
        | cons b l=>
          cases n with
          | zero=>rfl
          | succ n=>
            have hl:(b::l).length<fuel:=(nLtIff _ _).mp (unshift fuel (b::l).length ((nLtIff _ _).mpr h))
            have e:=ih (b::l) (n+1) hl
            rw [Nat.succ_sub_succ_eq_sub,Nat.sub_zero] at e
            exact congrArg (List.cons a) e
theorem tdDropLastTakePA {α:Type u} (unshift:VecUnshift) (l:List α) (n:Nat) :
    (l.take n).dropLast=l.dropLast.take (n-1) := tdDropLastTakeBoundPA unshift (l.length+1) l n (Nat.lt_succ_self _)
theorem tdDropLastDropBoundPA {α:Type u} (unshift:VecUnshift) (fuel:Nat) :
    ∀ (l:List α) (n:Nat),l.length<fuel→(l.drop n).dropLast=l.dropLast.drop n := by
  induction fuel with
  | zero=>intro l n h;exact False.elim (Nat.not_lt_zero _ h)
  | succ fuel ih=>
    intro l n h
    cases n with
    | zero=>rfl
    | succ n=>
      cases l with
      | nil=>cases n <;>rfl
      | cons a l=>
        cases l with
        | nil=>cases n <;>rfl
        | cons b l=>
          have hl:(b::l).length<fuel:=(nLtIff _ _).mp (unshift fuel (b::l).length ((nLtIff _ _).mpr h))
          exact ih (b::l) n hl
theorem tdDropLastDropPA {α:Type u} (unshift:VecUnshift) (l:List α) (n:Nat) :
    (l.drop n).dropLast=l.dropLast.drop n := tdDropLastDropBoundPA unshift (l.length+1) l n (Nat.lt_succ_self _)
theorem tdSpanBoundPA {α:Type u} (unshift:VecUnshift) (p:α→Bool) (n:Nat) :
    ∀ (l acc:List α),l.length<n→List.span.loop p l acc=(acc.reverse++l.takeWhile p,l.dropWhile p) := by
  induction n with
  | zero=>intro l acc h;exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih=>
    intro l acc h
    cases l with
    | nil=>exact congrArg (fun x=>(x,[])) (rotAppendNil acc.reverse).symm
    | cons a l=>
      have hl:l.length<n:=(nLtIff _ _).mp (unshift n l.length ((nLtIff _ _).mpr h))
      cases hp:p a with
      | false=>
        simp only [List.span.loop,List.takeWhile,List.dropWhile,hp]
        exact congrArg (fun x=>(x,a::l)) (rotAppendNil acc.reverse).symm
      | true=>
        simp only [List.span.loop,List.takeWhile,List.dropWhile,hp]
        rw [ih l (a::acc) hl,rotReverseCons,rotAppendAssoc]
        rfl
theorem tdSpanLoopPA {α:Type u} (unshift:VecUnshift) (p:α→Bool) (l acc:List α) :
    List.span.loop p l acc=(acc.reverse++l.takeWhile p,l.dropWhile p) := tdSpanBoundPA unshift p (l.length+1) l acc (Nat.lt_succ_self _)
theorem tdSpanPA {α:Type u} (unshift:VecUnshift) (p:α→Bool) (l:List α) :
    List.span p l=(l.takeWhile p,l.dropWhile p) := tdSpanLoopPA unshift p l []
end Peanlib.ScopeListSum
