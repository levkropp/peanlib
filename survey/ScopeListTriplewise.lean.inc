namespace Peanlib.ScopeListSum
universe u v
abbrev TripleIndexOrderLaw := ∀ n i j x y:Nat,i+x+1=n→j+y+1=n→NLt i j→NLt y x
theorem tripleConsIffCF {α:Type u} (p:α→α→α→Prop) (a:α) (l:List α) :
    (a::l).Triplewise p↔l.Pairwise (p a)∧l.Triplewise p :=
  ⟨fun h=>by cases h with | cons h1 h2=>exact ⟨h1,h2⟩,fun h=>List.Triplewise.cons h.1 h.2⟩
theorem tripleIndexPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (p:α→α→α→Prop) (l:List α) :
    l.Triplewise p↔∀ i j k:Fin l.length,i.val<j.val→j.val<k.val→p (l.get i) (l.get j) (l.get k) := by
  constructor
  · intro h
    induction h with
    | nil=>intro i j k hij hjk;exact False.elim (Nat.not_lt_zero _ i.isLt)
    | @cons a l hp ht ih=>
      intro i j k hij hjk
      obtain ⟨i,hi⟩:=i;obtain ⟨j,hj⟩:=j;obtain ⟨k,hk⟩:=k
      cases k with
      | zero=>exact False.elim (Nat.not_lt_zero _ hjk)
      | succ k=>
        have hk':k<l.length:=(nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hk))
        cases j with
        | zero=>exact False.elim (Nat.not_lt_zero _ hij)
        | succ j=>
          have hj':j<l.length:=(nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hj))
          have hjk':j<k:=(nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hjk))
          cases i with
          | zero=>exact (sortPairIndexPA shift unshift zero (p a) l).mp hp ⟨j,hj'⟩ ⟨k,hk'⟩ hjk'
          | succ i=>
            have hi':i<l.length:=(nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hi))
            exact ih ⟨i,hi'⟩ ⟨j,hj'⟩ ⟨k,hk'⟩ ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hij))) hjk'
  · intro h
    induction l with
    | nil=>exact List.Triplewise.nil
    | cons a l ih=>
      apply List.Triplewise.cons
      · apply (sortPairIndexPA shift unshift zero (p a) l).mpr
        intro j k hjk
        exact h ⟨0,(nLtIff _ _).mp (zero _)⟩ ⟨j.val+1,(nLtIff _ _).mp (shift _ _ ((nLtIff _ _).mpr j.isLt))⟩ ⟨k.val+1,(nLtIff _ _).mp (shift _ _ ((nLtIff _ _).mpr k.isLt))⟩ ((nLtIff _ _).mp (zero _)) ((nLtIff _ _).mp (shift _ _ ((nLtIff _ _).mpr hjk)))
      · apply ih
        intro i j k hij hjk
        exact h ⟨i.val+1,(nLtIff _ _).mp (shift _ _ ((nLtIff _ _).mpr i.isLt))⟩ ⟨j.val+1,(nLtIff _ _).mp (shift _ _ ((nLtIff _ _).mpr j.isLt))⟩ ⟨k.val+1,(nLtIff _ _).mp (shift _ _ ((nLtIff _ _).mpr k.isLt))⟩ ((nLtIff _ _).mp (shift _ _ ((nLtIff _ _).mpr hij))) ((nLtIff _ _).mp (shift _ _ ((nLtIff _ _).mpr hjk)))
theorem tripleImpPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (p q:α→α→α→Prop) (l:List α)
    (h:∀ a b c,p a b c→q a b c) (hp:l.Triplewise p) : l.Triplewise q :=
  (tripleIndexPA shift unshift zero q l).mpr (fun i j k hij hjk=>h _ _ _ ((tripleIndexPA shift unshift zero p l).mp hp i j k hij hjk))
theorem tripleMapPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→β) (p:β→β→β→Prop) (l:List α) :
    (l.map f).Triplewise p↔l.Triplewise (fun a b c=>p (f a) (f b) (f c)) := by
  constructor
  · intro h
    apply (tripleIndexPA shift unshift zero _ l).mpr
    intro i j k hij hjk
    have e:=basicMapLengthCF f l
    have hi:i.val<(l.map f).length:=e.symm ▸ i.isLt
    have hj:j.val<(l.map f).length:=e.symm ▸ j.isLt
    have hk:k.val<(l.map f).length:=e.symm ▸ k.isLt
    exact (basicMapReadPA unshift f l i.val i.isLt hi).symm ▸ (basicMapReadPA unshift f l j.val j.isLt hj).symm ▸ (basicMapReadPA unshift f l k.val k.isLt hk).symm ▸ (tripleIndexPA shift unshift zero p _).mp h ⟨i.val,hi⟩ ⟨j.val,hj⟩ ⟨k.val,hk⟩ hij hjk
  · intro h
    apply (tripleIndexPA shift unshift zero p (l.map f)).mpr
    intro i j k hij hjk
    have e:=basicMapLengthCF f l
    have hi:i.val<l.length:=e ▸ i.isLt
    have hj:j.val<l.length:=e ▸ j.isLt
    have hk:k.val<l.length:=e ▸ k.isLt
    exact (basicMapReadPA unshift f l i.val hi i.isLt) ▸ (basicMapReadPA unshift f l j.val hj j.isLt) ▸ (basicMapReadPA unshift f l k.val hk k.isLt) ▸ (tripleIndexPA shift unshift zero _ l).mp h ⟨i.val,hi⟩ ⟨j.val,hj⟩ ⟨k.val,hk⟩ hij hjk
theorem tripleSmallPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (p:α→α→α→Prop) (l:List α) (h:l.length≤2) :
    l.Triplewise p := by
  apply (tripleIndexPA shift unshift zero p l).mpr
  intro i j k hij hjk
  have hi:1≤j.val:=Nat.le_trans (Nat.succ_le_succ (Nat.zero_le i.val)) (Nat.succ_le_of_lt hij)
  have hk:2≤k.val:=Nat.le_trans (Nat.succ_le_succ hi) (Nat.succ_le_of_lt hjk)
  exact False.elim (Nat.not_le_of_gt (Nat.lt_of_lt_of_le k.isLt h) hk)
theorem tripleExactlyPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (p:α→α→α→Prop) (a b c:α) :
    ([a,b,c]:List α).Triplewise p↔p a b c := by
  constructor
  · intro h
    exact (tripleIndexPA shift unshift zero p [a,b,c]).mp h ⟨0,(nLtIff _ _).mp (zero 2)⟩ ⟨1,(nLtIff _ _).mp (shift 2 0 (zero 1))⟩ ⟨2,(nLtIff _ _).mp (shift 2 1 (shift 1 0 (zero 0)))⟩ ((nLtIff _ _).mp (zero 0)) ((nLtIff _ _).mp (shift 1 0 (zero 0)))
  · intro h
    apply (tripleConsIffCF p a [b,c]).mpr
    refine ⟨List.Pairwise.cons ?_ (List.Pairwise.cons (fun _ h=>nomatch h) List.Pairwise.nil),tripleSmallPA shift unshift zero p [b,c] (Nat.le_refl _)⟩
    intro x hx
    exact ((basicSingletonMemPA shift unshift zero x c).mp hx).symm ▸ h
theorem triplePairAppendPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (R:α→α→Prop) (l r:List α) :
    (l++r).Pairwise R ↔ l.Pairwise R ∧ r.Pairwise R ∧ ∀ a∈l,∀ b∈r,R a b := by
  induction l with
  | nil=>
    exact ⟨fun h=>⟨List.Pairwise.nil,h,fun _ h=>(nomatch h)⟩,fun h=>h.2.1⟩
  | cons a l ih=>
    constructor
    · intro h
      cases h with
      | cons h1 h2=>
        obtain ⟨hl,hr,hc⟩:=ih.mp h2
        refine ⟨List.Pairwise.cons (fun b hb=>h1 b ((basicAppendMemPA shift unshift zero outside l r b).mpr (Or.inl hb))) hl,hr,?_⟩
        intro x hx y hy
        cases (basicConsMemPA shift unshift zero x a l).mp hx with
        | inl e=>exact e.symm ▸ h1 y ((basicAppendMemPA shift unshift zero outside l r y).mpr (Or.inr hy))
        | inr hx=>exact hc x hx y hy
    · rintro ⟨hl,hr,hc⟩
      cases hl with
      | cons h1 h2=>
        apply List.Pairwise.cons
        · intro b hb
          cases (basicAppendMemPA shift unshift zero outside l r b).mp hb with
          | inl hb=>exact h1 b hb
          | inr hb=>exact hc a (List.Mem.head _) b hb
        · exact ih.mpr ⟨h2,hr,fun x hx=>hc x (List.Mem.tail _ hx)⟩
theorem tripleAppendPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (p:α→α→α→Prop) (l r:List α) :
    (l++r).Triplewise p↔l.Triplewise p∧r.Triplewise p∧(∀ a∈l,r.Pairwise (p a))∧∀ a∈r,l.Pairwise (fun x y=>p x y a) := by
  induction l with
  | nil=>exact ⟨fun h=>⟨List.Triplewise.nil,h,fun _ h=>(nomatch h),fun _ _=>List.Pairwise.nil⟩,fun h=>h.2.1⟩
  | cons a l ih=>
    constructor
    · intro h
      cases h with
      | cons hp ht=>
        obtain ⟨hlp,hrp,hcross⟩:=(triplePairAppendPA shift unshift zero outside (p a) l r).mp hp
        obtain ⟨hl,hr,h1,h2⟩:=ih.mp ht
        refine ⟨List.Triplewise.cons hlp hl,hr,?_,?_⟩
        · intro x hx
          cases (basicConsMemPA shift unshift zero x a l).mp hx with | inl e=>exact e.symm ▸ hrp | inr hx=>exact h1 x hx
        · intro y hy
          exact List.Pairwise.cons (fun x hx=>hcross x hx y hy) (h2 y hy)
    · rintro ⟨hl,hr,h1,h2⟩
      cases hl with
      | cons hlp hl=>
        apply List.Triplewise.cons
        · apply (triplePairAppendPA shift unshift zero outside (p a) l r).mpr
          refine ⟨hlp,h1 a (List.Mem.head _),?_⟩
          intro x hx y hy
          have e:=h2 y hy
          cases e with | cons h _=>exact h x hx
        · apply ih.mpr
          refine ⟨hl,hr,fun x hx=>h1 x (List.Mem.tail _ hx),?_⟩
          intro y hy
          cases h2 y hy with | cons _ h=>exact h
theorem tripleReverseForwardPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (comp:VecComplement) (order:TripleIndexOrderLaw) (p:α→α→α→Prop) (l:List α) (h:l.Triplewise p) :
    l.reverse.Triplewise (fun a b c=>p c b a) := by
  apply (tripleIndexPA shift unshift zero _ l.reverse).mpr
  intro i j k hij hjk
  have hi:i.val<l.length:=rotRevLen l ▸ i.isLt
  have hj:j.val<l.length:=rotRevLen l ▸ j.isLt
  have hk:k.val<l.length:=rotRevLen l ▸ k.isLt
  let ir:=l.length-(i.val+1)
  let jr:=l.length-(j.val+1)
  let kr:=l.length-(k.val+1)
  have ei:i.val+ir+1=l.length:=rotCompWitness _ _ hi
  have ej:j.val+jr+1=l.length:=rotCompWitness _ _ hj
  have ek:k.val+kr+1=l.length:=rotCompWitness _ _ hk
  have hir:ir<l.length:=(nLtIff _ _).mp (comp _ _ _ ei)
  have hjr:jr<l.length:=(nLtIff _ _).mp (comp _ _ _ ej)
  have hkr:kr<l.length:=(nLtIff _ _).mp (comp _ _ _ ek)
  have h1:kr<jr:=(nLtIff _ _).mp (order _ _ _ _ _ ej ek ((nLtIff _ _).mpr hjk))
  have h2:jr<ir:=(nLtIff _ _).mp (order _ _ _ _ _ ei ej ((nLtIff _ _).mpr hij))
  exact (basicReverseReadCF l i.val ir i.isLt hir ei).symm ▸ (basicReverseReadCF l j.val jr j.isLt hjr ej).symm ▸ (basicReverseReadCF l k.val kr k.isLt hkr ek).symm ▸ (tripleIndexPA shift unshift zero p l).mp h ⟨kr,hkr⟩ ⟨jr,hjr⟩ ⟨ir,hir⟩ h1 h2
theorem tripleReversePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (comp:VecComplement) (order:TripleIndexOrderLaw) (p:α→α→α→Prop) (l:List α) :
    l.reverse.Triplewise p↔l.Triplewise (fun a b c=>p c b a) := by
  constructor
  · intro h
    have e:=tripleReverseForwardPA shift unshift zero comp order p l.reverse h
    exact basicReverseInvPA shift zero comp l ▸ e
  · intro h;exact tripleReverseForwardPA shift unshift zero comp order (fun a b c=>p c b a) l h
end Peanlib.ScopeListSum
