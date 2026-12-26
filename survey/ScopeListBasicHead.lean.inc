namespace Peanlib.ScopeListSum
universe u
theorem basicHeadOptCF {α:Type u} (l:List α) : l.head?=l.rotGetOpt 0 := by cases l <;> rfl
theorem basicHeadBangValuePA {α:Type u} [Inhabited α] (zero:VecZero) (l:List α) (h:l≠[]) : l.head!=l.get ⟨0,basicNonemptyLenCF l h⟩ := by
  have hi:=basicLengthPosPA zero l h
  cases l with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l=>rfl
theorem basicHeadBangOptPA {α:Type u} [Inhabited α] (zero:VecZero) (l:List α) : l.head!=l.head?.getD default := by
  cases l with
  | nil=>rfl
  | cons a l=>
    have hn:a::l≠[]:=fun h=>nomatch h
    rw [basicHeadBangValuePA zero (a::l) hn,basicHeadOptCF,rotGetSome (a::l) 0 (basicNonemptyLenCF (a::l) hn)]
    rfl
theorem basicHeadAppendPA {α:Type u} (zero:VecZero) (l t:List α) (h:l≠[]) : (l++t).head?=l.head? := by
  rw [basicHeadOptCF,basicHeadOptCF,rotGetAppendLeft l t 0 (basicLengthPosPA zero l h)]
theorem basicHeadBangAppendPA {α:Type u} [Inhabited α] (zero:VecZero) (l t:List α) (h:l≠[]) : (l++t).head!=l.head! := by
  rw [basicHeadBangOptPA zero (l++t),basicHeadBangOptPA zero l,basicHeadAppendPA zero l t h]
theorem basicHeadMemAppendPA {α:Type u} (zero:VecZero) (l t:List α) (a:α) (h:a∈l.head?) : a∈(l++t).head? := by
  have hn:l≠[]:=fun e=>by cases e;exact nomatch h
  exact (basicHeadAppendPA zero l t hn).symm ▸ h
theorem basicEqHeadTailPA {α:Type u} (shift:VecShift) (zero:VecZero) (l:List α) (a:α) (h:a∈l.head?) : l=a::l.tail := by
  have he:l.head?=some a:=h
  have e:l.rotGetOpt 0=some a:=(basicHeadOptCF l).symm.trans he
  obtain ⟨hi,hread⟩:=basicOptSomePA shift zero l 0 a e
  cases l with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons b l=>exact congrArg (fun x=>x::l) hread
theorem basicHeadBangMemPA {α:Type u} [Inhabited α] (zero:VecZero) (l:List α) (h:l≠[]) : l.head!∈l.head? := by
  have hi:=basicLengthPosPA zero l h
  change l.head?=some l.head!
  rw [basicHeadOptCF,rotGetSome l 0 hi,basicHeadBangValuePA zero l h]
theorem basicHeadBangMemSelfPA {α:Type u} [Inhabited α] (unshift:VecUnshift) (zero:VecZero) (l:List α) (h:l≠[]) : l.head!∈l := by
  rw [basicHeadBangValuePA zero l h]
  exact basicGetMemPA unshift l ⟨0,basicNonemptyLenCF l h⟩
theorem basicTailAppendPA {α:Type u} (shift:VecShift) (zero:VecZero) (l:List α) (a:α) (h:l≠[]) : (l++[a]).tail=l.tail++[a] := by
  have hi:=basicLengthPosPA zero l h
  have hm : l.get ⟨0,hi⟩∈l.head? := (basicHeadOptCF l).trans (rotGetSome l 0 hi)
  have e:=basicEqHeadTailPA shift zero l _ hm
  exact congrArg (fun l=>(l++[a]).tail) e
theorem basicLastDecompPA {α:Type u} (unshift:VecUnshift) (l:List α) (h:l≠[]) : ∃ t,l=t++[l.get ⟨l.length-1,basicLastBoundCF l h⟩] := by
  induction l with
  | nil=>exact False.elim (h rfl)
  | cons a l ih=>cases l with
    | nil=>exact ⟨[],rfl⟩
    | cons b l=>
      have hn:b::l≠[]:=fun h=>nomatch h
      obtain ⟨t,e⟩:=ih hn
      have hi:(b::l).length-1<(b::l).length:=(nLtIff _ _).mp (unshift (l.length+1) l.length ((nLtIff _ _).mpr (basicLastBoundCF (a::b::l) h)))
      exact ⟨a::t,congrArg (List.cons a) e⟩
theorem basicEmptyFlattenRepeatCF {α:Type u} (n:Nat) : (List.replicate n ([]:List α)).flatten=[] := by
  induction n with | zero=>rfl | succ n ih=>exact ih
theorem basicHeadRepeatPA {α:Type u} (zero:VecZero) (n:Nat) (h:n≠0) (l:List α) : (List.replicate n l).flatten.head?=l.head? := by
  cases n with
  | zero=>exact False.elim (h rfl)
  | succ n=>cases l with
    | nil=>rw [basicEmptyFlattenRepeatCF]
    | cons a l=>exact basicHeadAppendPA zero (a::l) (List.replicate n (a::l)).flatten (fun h=>nomatch h)
theorem basicAppendRightNonemptyCF {α:Type u} (l t:List α) (h:t≠[]) : l++t≠[] := by
  cases l with | nil=>exact h | cons a l=>exact fun e=>nomatch e
theorem basicLastAppendOptPA {α:Type u} (unshift:VecUnshift) (l t:List α) (h:t≠[]) : (l++t).getLast?=t.getLast? := by
  rw [basicLastOptReadPA unshift (l++t) (basicAppendRightNonemptyCF l t h),basicLastOptReadPA unshift t h]
  cases t with
  | nil=>exact False.elim (h rfl)
  | cons b t=>
    rw [rotAppendLen]
    exact rotGetAppendAt l (b::t) t.length
theorem basicRepeatNonemptyCF {α:Type u} (l:List α) (n:Nat) (h:l≠[]) : (List.replicate (n+1) l).flatten≠[] := by
  cases l with | nil=>exact False.elim (h rfl) | cons a l=>exact fun e=>nomatch e
theorem basicLastRepeatPA {α:Type u} (unshift:VecUnshift) (n:Nat) (h:n≠0) (l:List α) : (List.replicate n l).flatten.getLast?=l.getLast? := by
  induction n with
  | zero=>exact False.elim (h rfl)
  | succ n ih=>cases l with
    | nil=>rw [basicEmptyFlattenRepeatCF]
    | cons a l=>cases n with
      | zero=>change ((a::l)++[]).getLast?=(a::l).getLast?;rw [rotAppendNil]
      | succ n=>
        change ((a::l)++(List.replicate (n+1) (a::l)).flatten).getLast?=(a::l).getLast?
        exact (basicLastAppendOptPA unshift (a::l) _ (basicRepeatNonemptyCF (a::l) n (fun h=>nomatch h))).trans (ih (fun h=>nomatch h))
theorem basicInsertNegPA {α:Type u} [DecidableEq α] (shift:VecShift) (zero:VecZero) (unshift:VecUnshift) (a:α) (l:List α) (h:a∉l) : l.insert a=a::l := by
  change (if List.elem a l then l else a::l)=a::l
  apply if_neg
  intro e
  have hm: a∈l:=(basicElemIffCF a l).mp e
  obtain ⟨i,hi⟩:=basicMemGetPA shift zero hm
  exact h (hi ▸ basicGetMemPA unshift l i)
theorem basicInsertPosPA {α:Type u} [DecidableEq α] (shift:VecShift) (zero:VecZero) (unshift:VecUnshift) (a:α) (l:List α) (h:a∈l) : l.insert a=l := by
  change (if List.elem a l then l else a::l)=l
  obtain ⟨i,hi⟩:=basicMemGetPA shift zero h
  exact if_pos ((basicElemIffCF a l).mpr (hi ▸ basicGetMemPA unshift l i))
end Peanlib.ScopeListSum
