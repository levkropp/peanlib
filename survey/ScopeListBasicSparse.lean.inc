namespace Peanlib.ScopeListSum
universe u v
theorem basicForallMemPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (p:α→Prop) (l:List α) :
    basicForallSparseCF p l↔∀ a∈l,p a := by
  induction l with
  | nil=>exact ⟨fun _ a h=>(nomatch h),fun _=>True.intro⟩
  | cons a l ih=>cases l with
    | nil=>
      change p a↔∀ b∈[a],p b
      exact ⟨fun h b hb=>((basicSingletonMemPA shift unshift zero b a).mp hb).symm ▸ h,fun h=>h a (List.Mem.head _)⟩
    | cons b l=>
      change (p a ∧ basicForallSparseCF p (b::l))↔∀ x∈a::b::l,p x
      constructor
      · intro h x hx
        cases (basicConsMemPA shift unshift zero x a (b::l)).mp hx with
        | inl e=>exact e.symm ▸ h.1
        | inr hx=>exact ih.mp h.2 x hx
      · intro h
        exact ⟨h a ((basicConsMemPA shift unshift zero a a (b::l)).mpr (Or.inl rfl)),ih.mpr (fun x hx=>h x ((basicConsMemPA shift unshift zero x a (b::l)).mpr (Or.inr hx)))⟩
theorem basicForallConsPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (p:α→Prop) (a:α) (l:List α) : basicForallSparseCF p (a::l)↔p a ∧ basicForallSparseCF p l := by
  have h:=basicForallMemPA shift unshift zero p (a::l)
  have g:=basicForallMemPA shift unshift zero p l
  constructor
  · intro hl
    exact ⟨h.mp hl a ((basicConsMemPA shift unshift zero a a l).mpr (Or.inl rfl)),g.mpr (fun b hb=>h.mp hl b ((basicConsMemPA shift unshift zero b a l).mpr (Or.inr hb)))⟩
  · intro hl
    apply h.mpr
    intro b hb
    cases (basicConsMemPA shift unshift zero b a l).mp hb with
    | inl e=>exact e.symm ▸ hl.1
    | inr e=>exact g.mp hl.2 b e
theorem basicForallAppendPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (p:α→Prop) (l t:List α) :
    basicForallSparseCF p (l++t)↔basicForallSparseCF p l ∧ basicForallSparseCF p t := by
  have h:=basicForallMemPA shift unshift zero p (l++t)
  have hl:=basicForallMemPA shift unshift zero p l
  have ht:=basicForallMemPA shift unshift zero p t
  constructor
  · intro hm
    exact ⟨hl.mpr (fun a ha=>h.mp hm a ((basicAppendMemPA shift unshift zero outside l t a).mpr (Or.inl ha))),ht.mpr (fun a ha=>h.mp hm a ((basicAppendMemPA shift unshift zero outside l t a).mpr (Or.inr ha)))⟩
  · intro hm
    apply h.mpr
    intro a ha
    exact ((basicAppendMemPA shift unshift zero outside l t a).mp ha).elim (fun h=>hl.mp hm.1 a h) (fun h=>ht.mp hm.2 a h)
theorem basicForallMapPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (p:β→Prop) (f:α→β) (l:List α) :
    basicForallSparseCF p (l.map f)↔basicForallSparseCF (p∘f) l := by
  constructor
  · intro h
    apply (basicForallMemPA shift unshift zero (p∘f) l).mpr
    intro a ha
    exact (basicForallMemPA shift unshift zero p (l.map f)).mp h _ ((basicMapMemPA shift unshift zero f l (f a)).mpr ⟨a,ha,rfl⟩)
  · intro h
    apply (basicForallMemPA shift unshift zero p (l.map f)).mpr
    intro b hb
    obtain ⟨a,ha,e⟩:=(basicMapMemPA shift unshift zero f l b).mp hb
    exact e ▸ (basicForallMemPA shift unshift zero (p∘f) l).mp h a ha
theorem basicLastIStepCF {α:Type u} [Inhabited α] (a b c:α) (l:List α) : basicLastISparseCF (a::b::c::l)=basicLastISparseCF (c::l) := rfl
theorem basicLastIIndexPA {α:Type u} [Inhabited α] (unshift:VecUnshift) (l:List α) (h:l.length-1<l.length) : basicLastISparseCF l=l.get ⟨l.length-1,h⟩ := by
  cases l with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l=>cases l with
    | nil=>rfl
    | cons b l=>cases l with
      | nil=>rfl
      | cons c l=>
        have h':(c::l).length<(c::l).length+1:=(nLtIff _ _).mp (unshift (l.length+2) (l.length+1) ((nLtIff _ _).mpr h))
        have hi:(c::l).length-1<(c::l).length:=(nLtIff _ _).mp (unshift (l.length+1) l.length ((nLtIff _ _).mpr h'))
        exact (basicLastIStepCF a b c l).trans (basicLastIIndexPA unshift (c::l) hi)
termination_by l.length
decreasing_by subst_vars;exact Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)
theorem basicLastIOptPA {α:Type u} [Inhabited α] (unshift:VecUnshift) (l:List α) : basicLastISparseCF l=l.getLast?.getD default := by
  cases l with
  | nil=>rfl
  | cons a l=>
    have hi:=basicLastBoundCF (a::l) (fun h=>nomatch h)
    exact (basicLastIIndexPA unshift (a::l) hi).trans (basicLastReadPA unshift (a::l) hi)
theorem basicBangReadPA {α:Type u} [Inhabited α] (unshift:VecUnshift) (l:List α) (i:Nat) (h:i<l.length) : basicBangSparseCF l i=l.get ⟨i,h⟩ := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>cases i with
    | zero=>rfl
    | succ i=>exact ih i ((nLtIff _ _).mp (unshift l.length i ((nLtIff _ _).mpr h)))
theorem basicBangExtPA {α:Type u} [Inhabited α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l t:List α) (h:l.length=t.length) (he:∀ i,basicBangSparseCF l i=basicBangSparseCF t i) : l=t := by
  apply basicExtGetPA shift zero l t h
  intro i hi hj
  exact (basicBangReadPA unshift l i hi).symm.trans ((he i).trans (basicBangReadPA unshift t i hj))
end Peanlib.ScopeListSum
