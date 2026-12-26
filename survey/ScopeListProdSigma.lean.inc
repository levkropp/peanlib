namespace Peanlib.ScopeListSum
universe u v
theorem prodSigmaNilPA {α:Type u} {β:Type v} (shift:VecShift) (zero:VecZero) (r:List β) :
    List.product ([]:List α) r=[] := by
  apply basicExtGetPA shift zero _ _ rfl
  intro i hi hj
  exact False.elim (Nat.not_lt_zero _ hj)
theorem prodSigmaConsPA {α:Type u} {β:Type v} (shift:VecShift) (zero:VecZero) (a:α) (l:List α) (r:List β) :
    List.product (a::l) r=r.map (fun b=>(a,b))++List.product l r := by
  apply basicExtGetPA shift zero _ _ rfl
  intro i hi hj;rfl
theorem prodSigmaRightNilBoundPA {α:Type u} {β:Type v} (unshift:VecUnshift) (n:Nat) :
    ∀ l:List α,l.length<n→List.product l ([]:List β)=[] := by
  induction n with
  | zero=>intro l h;exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih=>
    intro l h
    cases l with
    | nil=>rfl
    | cons a l=>
      have hb:l.length<n:=(nLtIff _ _).mp (unshift n l.length ((nLtIff _ _).mpr h))
      exact ih l hb
theorem prodSigmaRightNilPA {α:Type u} {β:Type v} (unshift:VecUnshift) (l:List α) :
    List.product l ([]:List β)=[] := prodSigmaRightNilBoundPA unshift (l.length+1) l (Nat.lt_succ_self _)
theorem prodSigmaMemPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside)
    (l:List α) (r:List β) (a:α) (b:β) :
    (a,b)∈List.product l r↔a∈l ∧ b∈r := by
  induction l with
  | nil=>
    constructor
    · intro h;nomatch h
    · intro h;nomatch h.1
  | cons x l ih=>
    change (a,b)∈r.map (fun y=>(x,y))++List.product l r↔a∈x::l ∧ b∈r
    have hm:=basicAppendMemPA shift unshift zero outside (r.map (fun y=>(x,y))) (List.product l r) (a,b)
    constructor
    · intro h
      cases hm.mp h with
      | inl h=>
        obtain ⟨y,hy,e⟩:=(basicMapMemPA shift unshift zero (fun y=>(x,y)) r (a,b)).mp h
        have ex:x=a:=congrArg Prod.fst e
        have ey:y=b:=congrArg Prod.snd e
        exact ⟨(basicConsMemPA shift unshift zero a x l).mpr (Or.inl ex.symm),ey ▸ hy⟩
      | inr h=>exact ⟨List.Mem.tail _ (ih.mp h).1,(ih.mp h).2⟩
    · intro h
      cases (basicConsMemPA shift unshift zero a x l).mp h.1 with
      | inl e=>
        subst x
        exact hm.mpr (Or.inl ((basicMapMemPA shift unshift zero (fun y=>(a,y)) r (a,b)).mpr ⟨b,h.2,rfl⟩))
      | inr e=>exact hm.mpr (Or.inr (ih.mpr ⟨e,h.2⟩))
theorem sigmaProdNilPA {α:Type u} {σ:α→Type v} (shift:VecShift) (zero:VecZero) (f:∀ a,List (σ a)) :
    ([]:List α).sigma f=[] := by
  apply basicExtGetPA shift zero _ _ rfl
  intro i hi hj;exact False.elim (Nat.not_lt_zero _ hj)
theorem sigmaProdConsPA {α:Type u} {σ:α→Type v} (shift:VecShift) (zero:VecZero) (a:α) (l:List α) (f:∀ a,List (σ a)) :
    (a::l).sigma f=(f a).map (Sigma.mk a)++l.sigma f := by
  apply basicExtGetPA shift zero _ _ rfl
  intro i hi hj;rfl
theorem sigmaProdRightNilBoundPA {α:Type u} {σ:α→Type v} (unshift:VecUnshift) (n:Nat) :
    ∀ l:List α,l.length<n→l.sigma (fun a=> ([]:List (σ a)))=[] := by
  induction n with
  | zero=>intro l h;exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih=>
    intro l h
    cases l with
    | nil=>rfl
    | cons a l=>exact ih l ((nLtIff _ _).mp (unshift n l.length ((nLtIff _ _).mpr h)))
theorem sigmaProdRightNilPA {α:Type u} {σ:α→Type v} (unshift:VecUnshift) (l:List α) :
    l.sigma (fun a=> ([]:List (σ a)))=[] := sigmaProdRightNilBoundPA unshift (l.length+1) l (Nat.lt_succ_self _)
theorem sigmaProdMemPA {α:Type u} {σ:α→Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside)
    (l:List α) (f:∀ a,List (σ a)) (a:α) (b:σ a) :
    Sigma.mk a b∈l.sigma f↔a∈l ∧ b∈f a := by
  induction l with
  | nil=>
    constructor
    · intro h;nomatch h
    · intro h;nomatch h.1
  | cons x l ih=>
    change Sigma.mk a b∈(f x).map (Sigma.mk x)++l.sigma f↔a∈x::l ∧ b∈f a
    have hm:=basicAppendMemPA shift unshift zero outside ((f x).map (Sigma.mk x)) (l.sigma f) (Sigma.mk a b)
    constructor
    · intro h
      cases hm.mp h with
      | inl h=>
        obtain ⟨y,hy,e⟩:=(basicMapMemPA shift unshift zero (Sigma.mk x) (f x) (Sigma.mk a b)).mp h
        have ex:x=a:=congrArg Sigma.fst e
        subst x
        have ey:y=b:=eq_of_heq (Sigma.mk.inj e).2
        exact ⟨List.Mem.head _,ey ▸ hy⟩
      | inr h=>exact ⟨List.Mem.tail _ (ih.mp h).1,(ih.mp h).2⟩
    · intro h
      cases (basicConsMemPA shift unshift zero a x l).mp h.1 with
      | inl e=>
        subst x
        exact hm.mpr (Or.inl ((basicMapMemPA shift unshift zero (Sigma.mk a) (f a) (Sigma.mk a b)).mpr ⟨b,h.2,rfl⟩))
      | inr e=>exact hm.mpr (Or.inr (ih.mpr ⟨e,h.2⟩))
theorem prodSigmaSwapPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (a:α) (b:β) (l:List (α×β)) :
    (b,a)∈l.map Prod.swap↔(a,b)∈l := by
  constructor
  · intro h
    obtain ⟨x,hx,e⟩:=(basicMapMemPA shift unshift zero Prod.swap l (b,a)).mp h
    have ex:x=(a,b):=by cases x with | mk x y=>exact congrArg Prod.swap e
    exact ex ▸ hx
  · intro h
    exact (basicMapMemPA shift unshift zero Prod.swap l (b,a)).mpr ⟨(a,b),h,rfl⟩
end Peanlib.ScopeListSum
