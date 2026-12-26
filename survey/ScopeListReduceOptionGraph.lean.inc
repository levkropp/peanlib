namespace Peanlib.ScopeListSum
universe u v
theorem reduceHeadEqPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (a:α) (l r:List α) (e:l=r) : a::l=a::r := by
  apply basicExtGetPA shift zero (a::l) (a::r) (congrArg (fun t:List α=>t.length+1) e)
  intro i hi hj
  cases i with
  | zero=>rfl
  | succ i=>exact basicGetEqualCF l r e i ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hi))) ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hj)))
theorem reduceAppendPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l r:List (Option α)) :
    (l++r).reduceOption=l.reduceOption++r.reduceOption := by
  induction l with
  | nil=>rfl
  | cons a t ih=>cases a with
    | none=>exact ih
    | some b=>exact reduceHeadEqPA shift unshift zero b _ _ ih
theorem reduceMapPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→β) (l:List (Option α)) :
    (l.map (Option.map f)).reduceOption=l.reduceOption.map f := by
  induction l with
  | nil=>rfl
  | cons a t ih=>cases a with
    | none=>exact ih
    | some b=>exact reduceHeadEqPA shift unshift zero (f b) _ _ ih
theorem reduceSomeFilterPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List (Option α)) :
    l.reduceOption.map Option.some=l.filter Option.isSome := by
  induction l with
  | nil=>rfl
  | cons a t ih=>cases a with
    | none=>exact ih
    | some b=>exact reduceHeadEqPA shift unshift zero (some b) _ _ ih
theorem reduceMapLenCF {α:Type u} {β:Type v} (f:α→β) (l:List α) : (l.map f).length=l.length := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg Nat.succ ih
theorem reduceLenPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List (Option α)) : l.reduceOption.length=(l.filter Option.isSome).length :=
  (reduceMapLenCF Option.some l.reduceOption).symm.trans (congrArg List.length (reduceSomeFilterPA shift unshift zero l))
theorem reduceSinglePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (a:Option α) : [a].reduceOption=a.toList := by
  have e:=basicFilterMapFlatPA shift unshift zero (fun a:Option α=>a) [a]
  change [a].reduceOption=a.toList++[] at e
  cases a with
  | none=>exact e
  | some a=>exact e
theorem reduceConcatPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List (Option α)) (a:Option α) :
    (l.concat a).reduceOption=l.reduceOption++a.toList := by
  rw [basicConcatCF,reduceAppendPA shift unshift zero,reduceSinglePA shift unshift zero]
theorem reduceConsSomePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List (Option α)) (a:α) :
    (some a::l).reduceOption=a::l.reduceOption := by
  exact (reduceAppendPA shift unshift zero [some a] l).trans (congrArg (fun t=>t++l.reduceOption) (reduceSinglePA shift unshift zero (some a)))
theorem reduceConsNonePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List (Option α)) :
    ((none:Option α)::l).reduceOption=l.reduceOption := by
  exact (reduceAppendPA shift unshift zero [none] l).trans (congrArg (fun t=>t++l.reduceOption) (reduceSinglePA shift unshift zero none))
end Peanlib.ScopeListSum
