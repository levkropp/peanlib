namespace Peanlib.WalkFind
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkSupport Peanlib.WalkSupportTake Peanlib.WalkDropLists Peanlib.WalkAppendLists Peanlib.WalkDecompose Peanlib.WalkSubwalkBase Peanlib.WalkSubwalkInfix Peanlib.ScopeListSum
universe u
abbrev Cert := type_of% Replay.exportedNegative
theorem walkC (c:Cert) : Peanlib.WalkIndex.Cert := fun h=>c (fun p _=>p h)
theorem prefixC (c:Cert) : PrefixCert := fun h=>c (fun _ p=>p h)
theorem idxShift (c:Cert) : VecShift := by intro n i h bad;exact prefixC c (fun _ r=>r (fun _ r=>r (fun law _=>law n i h bad)))
theorem idxUnshift (c:Cert) : VecUnshift := by intro n i h bad;exact prefixC c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun law _=>law n i h bad))))
def idxCF {α:Type u} [DecidableEq α] (a:α) (l:List α) : Nat := @List.idxOf α instBEqOfDecidableEq a l
theorem idxConsEqCF {α:Type u} [DecidableEq α] (a b:α) (l:List α) (h:b=a) : idxCF a (b::l)=0 := by
  have e:@BEq.beq α instBEqOfDecidableEq b a=true:=decide_eq_true h
  have r:=@basicIdxConsCF α instBEqOfDecidableEq a b l
  rw [e] at r
  exact r
theorem idxConsNeCF {α:Type u} [DecidableEq α] (a b:α) (l:List α) (h:b≠a) : idxCF a (b::l)=idxCF a l+1 := by
  have e:@BEq.beq α instBEqOfDecidableEq b a=false:=decide_eq_false h
  have r:=@basicIdxConsCF α instBEqOfDecidableEq a b l
  rw [e] at r
  exact r
theorem memTailNeCF {α:Type u} {a b:α} {l:List α} (h:a∈b::l) (hne:b≠a) : a∈l := by
  cases h with | head=>exact False.elim (hne rfl) | tail _ h=>exact h
theorem idxBoundPA (c:Cert) {α:Type u} [DecidableEq α] (a:α) (l:List α) (h:a∈l) : idxCF a l<l.length := by
  induction l with
  | nil=>nomatch h
  | cons b l ih=>
    by_cases e:b=a
    · rw [idxConsEqCF a b l e]
      exact Nat.zero_lt_succ _
    · rw [idxConsNeCF a b l e]
      exact (nLtIff _ _).mp (idxShift c _ _ ((nLtIff _ _).mpr (ih (memTailNeCF h e))))
theorem idxReadPA (c:Cert) {α:Type u} [DecidableEq α] (a:α) (l:List α) (h:idxCF a l<l.length) :
    l.get ⟨idxCF a l,h⟩=a := by
  induction l with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons b l ih=>
    by_cases e:b=a
    · exact (listGetIndexEqCF (b::l) _ 0 h (Nat.zero_lt_succ _) (idxConsEqCF a b l e)).trans e
    · have he:=idxConsNeCF a b l e
      have h':idxCF a l+1<(b::l).length:=he ▸ h
      have ht:idxCF a l<l.length:=(nLtIff _ _).mp (idxUnshift c _ _ ((nLtIff _ _).mpr h'))
      exact (listGetIndexEqCF (b::l) _ _ h h' he).trans (ih ht)
theorem idxWalkBoundPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (x:V) (h:x∈p.support) : idxCF x p.support≤p.length :=
  Nat.le_of_lt_succ (Eq.mp (congrArg (fun n=>idxCF x p.support<n) (walkSupportLengthPA (Peanlib.WalkIndex.arithC (walkC c)) p)) (idxBoundPA c x p.support h))
theorem getVertIdxPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (x:V) (h:x∈p.support) :
    p.getVert (idxCF x p.support)=x :=
  (supportGetPA (walkC c) p _ (idxWalkBoundPA c p x h)).trans (idxReadPA c x p.support (idxBoundPA c x p.support h))
theorem nilMemberCF {V:Type u} {x a:V} (h:x∈[a]) : x=a := by
  cases h with | head=>rfl | tail _ h=>nomatch h
def takeUntilCF {V:Type u} [DecidableEq V] {G:SimpleGraph V} {v w:V} : ∀ (p:G.Walk v w) (x:V),x∈p.support→G.Walk v x
  | .nil,x,h=>Eq.mpr (congrArg (fun z=>G.Walk v z) (nilMemberCF h)) Walk.nil
  | .cons r p,x,h=>if hx:v=x then hx ▸ Walk.nil else Walk.cons r (takeUntilCF p x (memTailNeCF h hx))
def dropUntilCF {V:Type u} [DecidableEq V] {G:SimpleGraph V} {v w:V} : ∀ (p:G.Walk v w) (x:V),x∈p.support→G.Walk x w
  | .nil,x,h=>Eq.mpr (congrArg (fun z=>G.Walk z v) (nilMemberCF h)) Walk.nil
  | .cons r p,x,h=>if hx:v=x then by subst x;exact Walk.cons r p else dropUntilCF p x (memTailNeCF h hx)
theorem takeUntilSupportPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {v w:V} (p:G.Walk v w) (x:V) (h:x∈p.support) :
    (takeUntilCF p x h).support=p.support.take (idxCF x p.support+1) := by
  induction p with
  | @nil a=>
    have e:=nilMemberCF h
    subst x
    change [a]=[a].take (idxCF a [a]+1)
    rw [idxConsEqCF _ _ _ rfl]
    rfl
  | @cons a b d adj p ih=>
    by_cases e:a=x
    · subst x
      change (takeUntilCF (Walk.cons adj p) a h).support=(a::p.support).take (idxCF a (a::p.support)+1)
      rw [idxConsEqCF _ _ _ rfl,takeUntilCF,dif_pos rfl]
      rfl
    · rw [takeUntilCF,dif_neg e]
      change a::(takeUntilCF p x (memTailNeCF h e)).support=(a::p.support).take (idxCF x (a::p.support)+1)
      rw [idxConsNeCF x a p.support e]
      exact congrArg (List.cons a) (ih (memTailNeCF h e))
theorem dropUntilSupportPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {v w:V} (p:G.Walk v w) (x:V) (h:x∈p.support) :
    (dropUntilCF p x h).support=p.support.drop (idxCF x p.support) := by
  induction p with
  | @nil a=>
    have e:=nilMemberCF h
    subst x
    change [a]=[a].drop (idxCF a [a])
    rw [idxConsEqCF _ _ _ rfl]
    rfl
  | @cons a b d adj p ih=>
    by_cases e:a=x
    · subst x
      change (dropUntilCF (Walk.cons adj p) a h).support=(a::p.support).drop (idxCF a (a::p.support))
      rw [idxConsEqCF _ _ _ rfl,dropUntilCF,dif_pos rfl]
      rfl
    · rw [dropUntilCF,dif_neg e]
      change (dropUntilCF p x (memTailNeCF h e)).support=(a::p.support).drop (idxCF x (a::p.support))
      rw [idxConsNeCF x a p.support e]
      exact ih (memTailNeCF h e)
theorem takeUntilEqPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (x:V) (h:x∈p.support) :
    takeUntilCF p x h=(p.take (idxCF x p.support)).copy rfl (getVertIdxPA c p x h) := by
  apply walkExtSupportPA (walkC c)
  rw [supportCopyCF,takeUntilSupportPA c p x h,supportTakePA (walkC c)]
theorem dropUntilEqPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (x:V) (h:x∈p.support) :
    dropUntilCF p x h=(p.drop (idxCF x p.support)).copy (getVertIdxPA c p x h) rfl := by
  apply walkExtSupportPA (walkC c)
  rw [supportCopyCF,dropUntilSupportPA c p x h,supportDropPA (walkC c),Peanlib.WalkIndex.minLeftPA (walkC c) (idxWalkBoundPA c p x h)]
theorem takeUntilLenPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (x:V) (h:x∈p.support) :
    (takeUntilCF p x h).length=idxCF x p.support :=
  (congrArg Walk.length (takeUntilEqPA c p x h)).trans ((copyLengthCF _ _ _).trans ((Peanlib.WalkIndex.walkTakeLenPA (walkC c) p _).trans (Peanlib.WalkIndex.minLeftPA (walkC c) (idxWalkBoundPA c p x h))))
theorem dropUntilLenPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (x:V) (h:x∈p.support) :
    (dropUntilCF p x h).length=p.length-idxCF x p.support :=
  (congrArg Walk.length (dropUntilEqPA c p x h)).trans ((copyLengthCF _ _ _).trans (Peanlib.WalkIndex.walkDropLenPA (walkC c) p _))
theorem takeUntilSplitPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (x:V) (h:x∈p.support) :
    (takeUntilCF p x h).append (dropUntilCF p x h)=p := by
  apply walkExtSupportPA (walkC c)
  rw [supportAppendDropLastPA (walkC c),supportDropLastTakePA (walkC c),takeUntilSupportPA c,takeUntilLenPA c,dropUntilSupportPA c]
  rw [nestedTakeLeftCF _ _ _ (Nat.le_succ _)]
  exact listTakeDropCF p.support _
end Peanlib.WalkFind
