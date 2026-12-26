namespace Peanlib.ScopeListSum
universe u
abbrev listLexCode {α:Type u} (r:α→α→Prop) (l t:List α) : Prop :=
  (l.length<t.length ∧ ∀ (i:Nat) (hi:i<l.length) (hj:i<t.length),l.get ⟨i,hi⟩=t.get ⟨i,hj⟩) ∨
  ∃ (k:Nat) (hl:k<l.length) (ht:k<t.length), r (l.get ⟨k,hl⟩) (t.get ⟨k,ht⟩) ∧
    ∀ (i:Nat),i<k→∀ (hi:i<l.length) (hj:i<t.length),l.get ⟨i,hi⟩=t.get ⟨i,hj⟩
theorem lexCodeFromPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {r:α→α→Prop} {l t:List α} (h:List.Lex r l t) :
    listLexCode r l t := by
  induction h with
  | @nil a l=>exact Or.inl ⟨(nLtIff _ _).mp (zero l.length),fun _ h _=>False.elim (Nat.not_lt_zero _ h)⟩
  | @rel a l b t h=>exact Or.inr ⟨0,(nLtIff _ _).mp (zero l.length),(nLtIff _ _).mp (zero t.length),h,fun i h _ _=>False.elim (Nat.not_lt_zero _ h)⟩
  | @cons a l t h ih=>
    cases ih with
    | inl h=>
      obtain ⟨h,hh⟩:=h
      apply Or.inl
      refine ⟨(nLtIff _ _).mp (shift _ _ ((nLtIff _ _).mpr h)),?_⟩
      intro i hi hj
      cases i with
      | zero=>rfl
      | succ i=>exact hh i ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hi))) ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hj)))
    | inr h=>
      obtain ⟨k,hl,ht,hr,hh⟩:=h
      apply Or.inr
      refine ⟨k+1,(nLtIff _ _).mp (shift _ _ ((nLtIff _ _).mpr hl)),(nLtIff _ _).mp (shift _ _ ((nLtIff _ _).mpr ht)),hr,?_⟩
      intro i hk hi hj
      cases i with
      | zero=>rfl
      | succ i=>exact hh i ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hk))) ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hi))) ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hj)))
theorem lexCodeToPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {r:α→α→Prop} (l t:List α) (h:listLexCode r l t) : List.Lex r l t := by
  induction l generalizing t with
  | nil=>
    cases t with
    | nil=>
      cases h with
      | inl h=>exact False.elim (Nat.not_lt_zero _ h.1)
      | inr h=>obtain ⟨k,hk,_,_,_⟩:=h;exact False.elim (Nat.not_lt_zero _ hk)
    | cons a t=>exact List.Lex.nil
  | cons a l ih=>
    cases t with
    | nil=>
      cases h with
      | inl h=>exact False.elim (Nat.not_lt_zero _ h.1)
      | inr h=>obtain ⟨k,_,hk,_,_⟩:=h;exact False.elim (Nat.not_lt_zero _ hk)
    | cons b t=>
      cases h with
      | inl h=>
        obtain ⟨h,hh⟩:=h
        have e:a=b:=hh 0 ((nLtIff _ _).mp (zero _)) ((nLtIff _ _).mp (zero _))
        subst b
        apply List.Lex.cons
        apply ih t
        refine Or.inl ⟨(nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr h)),?_⟩
        intro i hi hj
        exact hh (i+1) ((nLtIff _ _).mp (shift _ _ ((nLtIff _ _).mpr hi))) ((nLtIff _ _).mp (shift _ _ ((nLtIff _ _).mpr hj)))
      | inr h=>
        obtain ⟨k,hl,ht,hr,hh⟩:=h
        cases k with
        | zero=>exact List.Lex.rel hr
        | succ k=>
          have e:a=b:=hh 0 ((nLtIff _ _).mp (zero k)) ((nLtIff _ _).mp (zero _)) ((nLtIff _ _).mp (zero _))
          subst b
          apply List.Lex.cons
          apply ih t
          refine Or.inr ⟨k,(nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hl)),(nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr ht)),hr,?_⟩
          intro i hk hi hj
          exact hh (i+1) ((nLtIff _ _).mp (shift _ _ ((nLtIff _ _).mpr hk))) ((nLtIff _ _).mp (shift _ _ ((nLtIff _ _).mpr hi))) ((nLtIff _ _).mp (shift _ _ ((nLtIff _ _).mpr hj)))
theorem lexCodeIffPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:α→α→Prop) (l t:List α) :
    List.Lex r l t↔listLexCode r l t := ⟨lexCodeFromPA shift unshift zero,lexCodeToPA shift unshift zero l t⟩
theorem lexConsIffPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {r:α→α→Prop} (ir:∀ a,¬r a a) (a:α) (l t:List α) :
    List.Lex r (a::l) (a::t)↔List.Lex r l t := by
  constructor
  · intro h
    cases h with
    | rel h=>exact False.elim (ir a h)
    | cons h=>exact lexCodeToPA shift unshift zero l t (lexCodeFromPA shift unshift zero h)
  · intro h;exact List.Lex.cons (lexCodeToPA shift unshift zero l t (lexCodeFromPA shift unshift zero h))
theorem lexSingletonPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:α→α→Prop) (a b:α) :
    List.Lex r [a] [b]↔r a b := by
  constructor
  · intro h
    cases lexCodeFromPA shift unshift zero h with
    | inl h=>exact False.elim (Nat.lt_irrefl _ h.1)
    | inr h=>
      obtain ⟨k,hl,ht,hr,hh⟩:=h
      cases k with
      | zero=>exact hr
      | succ k=>exact False.elim (Nat.not_lt_zero _ ((nLtIff _ _).mp (unshift 0 k ((nLtIff _ _).mpr hl))))
  · intro h;exact lexCodeToPA shift unshift zero [a] [b] (Or.inr ⟨0,(nLtIff _ _).mp (zero 0),(nLtIff _ _).mp (zero 0),h,fun k h _ _=>False.elim (Nat.not_lt_zero _ h)⟩)
theorem lexTriPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:α→α→Prop) (tri:∀ a b,¬r a b→¬r b a→a=b) (l t:List α)
    (h:¬List.Lex r l t) (h':¬List.Lex r t l) : l=t := by
  induction l generalizing t with
  | nil=>cases t with | nil=>rfl | cons a t=>exact False.elim (h (lexCodeToPA shift unshift zero [] (a::t) (Or.inl ⟨(nLtIff _ _).mp (zero t.length),fun _ h _=>False.elim (Nat.not_lt_zero _ h)⟩)))
  | cons a l ih=>
    cases t with
    | nil=>exact False.elim (h' (lexCodeToPA shift unshift zero [] (a::l) (Or.inl ⟨(nLtIff _ _).mp (zero l.length),fun _ h _=>False.elim (Nat.not_lt_zero _ h)⟩)))
    | cons b t=>
      have e:a=b:=tri a b (fun p=>h (List.Lex.rel p)) (fun p=>h' (List.Lex.rel p))
      subst b
      exact congrArg (List.cons a) (ih t (fun p=>h (List.Lex.cons p)) (fun p=>h' (List.Lex.cons p)))
theorem lexAsymmPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:α→α→Prop) (asy:∀ a b,r a b→r b a→False) (l t:List α)
    (h:List.Lex r l t) (h':List.Lex r t l) : False := by
  induction h with
  | nil=>cases h'
  | rel h=>
    cases h' with
    | rel hr=>exact asy _ _ h hr
    | cons hr=>exact asy _ _ h h
  | cons h ih=>
    cases h' with
    | rel hr=>exact asy _ _ hr hr
    | cons hr=>exact ih (lexCodeToPA shift unshift zero _ _ (lexCodeFromPA shift unshift zero hr))
theorem lexAppendRightCoreCF {α:Type u} {r:α→α→Prop} {l t:List α} (s:List α) (h:List.Lex r l t) :
    List.Lex r l (t++s) := by
  induction h with
  | nil=>exact List.Lex.nil
  | rel h=>exact List.Lex.rel h
  | cons h ih=>exact List.Lex.cons ih
theorem lexAppendRightPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {r:α→α→Prop} {l t:List α} (s:List α) (h:List.Lex r l t) :
    List.Lex r l (t++s) := lexCodeToPA shift unshift zero l (t++s) (lexCodeFromPA shift unshift zero (lexAppendRightCoreCF s h))
theorem lexAppendLeftPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {r:α→α→Prop} {l t:List α} (s:List α) (h:List.Lex r l t) :
    List.Lex r (s++l) (s++t) := by
  induction s with
  | nil=>exact lexCodeToPA shift unshift zero l t (lexCodeFromPA shift unshift zero h)
  | cons a s ih=>exact List.Lex.cons ih
theorem lexImpPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {r s:α→α→Prop} (H:∀ a b,r a b→s a b) (l t:List α) (h:List.Lex r l t) :
    List.Lex s l t := by
  apply lexCodeToPA shift unshift zero l t
  cases lexCodeFromPA shift unshift zero h with
  | inl h=>exact Or.inl h
  | inr h=>obtain ⟨k,hl,ht,hr,hp⟩:=h;exact Or.inr ⟨k,hl,ht,H _ _ hr,hp⟩
theorem lexToNePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {l t:List α} (h:List.Lex (fun a b=>a≠b) l t) : l≠t := by
  intro e
  subst t
  cases lexCodeFromPA shift unshift zero h with
  | inl h=>exact Nat.lt_irrefl _ h.1
  | inr h=>obtain ⟨_,_,_,h,_⟩:=h;exact h rfl
theorem lexNeIffPA {α:Type u} [DecidableEq α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (u':BasicLEUnshift) (l t:List α) (hn:l.length≤t.length) :
    List.Lex (fun a b=>a≠b) l t↔l≠t := by
  constructor
  · exact lexToNePA shift unshift zero
  · intro h
    induction l generalizing t with
    | nil=>cases t with | nil=>exact False.elim (h rfl) | cons a t=>exact List.Lex.nil
    | cons a l ih=>
      cases t with
      | nil=>nomatch hn
      | cons b t=>
        by_cases e:a=b
        · subst b
          exact List.Lex.cons (ih t ((nLeIff _ _).mp (u' _ _ ((nLeIff _ _).mpr hn))) (fun e=>h (congrArg (List.cons a) e)))
        · exact List.Lex.rel e
theorem lexNilOrEqPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:α→α→Prop) (l:List α) :
    List.Lex r [] l ∨ l=[] := by
  cases l with
  | nil=>exact Or.inr rfl
  | cons a l=>exact Or.inl (lexCodeToPA shift unshift zero [] (a::l) (Or.inl ⟨(nLtIff _ _).mp (zero l.length),fun _ h _=>False.elim (Nat.not_lt_zero _ h)⟩))
theorem lexHeadLePA {α:Type u} [Preorder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (a b:α) (l t:List α) (h:List.Lex (fun a b:α=>a<b) (a::l) (b::t)) :
    a≤b := by
  have hl:0<(a::l).length:=(nLtIff _ _).mp (zero l.length)
  have ht:0<(b::t).length:=(nLtIff _ _).mp (zero t.length)
  cases lexCodeFromPA shift unshift zero h with
  | inl h=>have he:a=b:=h.2 0 hl ht;exact he ▸ le_refl _
  | inr h=>
    obtain ⟨k,hk,htk,hr,hp⟩:=h
    cases k with
    | zero=>exact le_of_lt hr
    | succ k=>have he:a=b:=hp 0 ((nLtIff _ _).mp (zero k)) hl ht;exact he ▸ le_refl _
theorem lexHeadBangLePA {α:Type u} [Preorder α] [Inhabited α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero)
    (l t:List α) (h:List.Lex (fun a b:α=>a<b) t l) (ht:t≠[]) : t.head!≤l.head! := by
  cases t with
  | nil=>exact False.elim (ht rfl)
  | cons a t=>
    cases l with
    | nil=>cases h
    | cons b l=>exact lexHeadLePA shift unshift zero a b t l h
theorem lexConsLePA {α:Type u} (r:α→α→Prop) (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (a:α) (l t:List α)
    (h:t=l∨List.Lex r t l) : a::t=a::l∨List.Lex r (a::t) (a::l) :=
  h.elim (fun e=>Or.inl (congrArg (List.cons a) e)) (fun p=>Or.inr (lexAppendLeftPA shift unshift zero [a] p))
end Peanlib.ScopeListSum
