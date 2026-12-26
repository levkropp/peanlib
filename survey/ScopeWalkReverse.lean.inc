namespace Peanlib.WalkReverse
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkSupportTake Peanlib.WalkDropLists Peanlib.WalkAppendLists Peanlib.WalkAppendDarts Peanlib.WalkDecompose Peanlib.FunctionIterate Peanlib.ScopeListSum
universe u
abbrev Cert := Peanlib.WalkIndex.Cert
theorem reverseAuxAppendCF {V:Type u} {G:SimpleGraph V} {a b d e:V} (p:G.Walk a b) (q:G.Walk a d) (r:G.Walk d e) :
    (p.reverseAux q).append r=p.reverseAux (q.append r) := by
  induction p with
  | nil=>rfl
  | cons h p ih=>exact ih (Walk.cons h.symm q)
theorem reverseConsCF {V:Type u} {G:SimpleGraph V} {a b d:V} (h:G.Adj a b) (p:G.Walk b d) :
    (Walk.cons h p).reverse=p.reverse.concat h.symm :=
  (reverseAuxAppendCF p Walk.nil (Walk.cons h.symm Walk.nil)).symm
theorem positiveSubPA (c:Cert) (a b:Nat) (h:b<a) : 1≤a-b := by
  cases e:a-b with
  | zero=>
    have ee:=itSubAddPA (subC c) (Nat.le_of_lt h)
    rw [e,addZero (arithC c)] at ee
    exact False.elim ((Nat.ne_of_lt h) ee)
  | succ n=>exact Nat.succ_le_succ (Nat.zero_le _)
theorem reverseVertPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (i:Nat) :
    p.reverse.getVert i=p.getVert (p.length-i) := by
  induction p with
  | nil=>rfl
  | cons adj p ih=>
    rw [reverseConsCF]
    change (p.reverse.append (Walk.cons adj.symm Walk.nil)).getVert i=(Walk.cons adj p).getVert (p.length+1-i)
    rw [leftAppendVertPA c,walkReverseLengthPA (arithC c)]
    by_cases h:i≤p.length
    · rw [if_pos h,ih,subStepRightPA c p.length i h]
      rfl
    · rw [if_neg h,itSubZeroPA (subC c) (Nat.lt_of_not_ge h)]
      exact walkEndpointPA c (Walk.cons adj.symm Walk.nil) _ (positiveSubPA c i p.length (Nat.lt_of_not_ge h))
theorem listReverseReadCF {α:Type u} (l:List α) (i j:Nat) (hi:i<l.reverse.length) (hj:j<l.length) (e:i+j+1=l.length) :
    l.reverse.get ⟨i,hi⟩=l.get ⟨j,hj⟩ :=
  Option.some.inj ((rotGetSome l.reverse i hi).symm.trans ((rotRevGet l i j e).trans (rotGetSome l j hj)))
theorem supportReversePA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) :
    p.reverse.support=p.support.reverse := by
  have len:p.reverse.support.length=p.support.reverse.length:=by
    calc
      _ = p.reverse.length+1 := walkSupportLengthPA (arithC c) _
      _ = p.length+1 := congrArg Nat.succ (walkReverseLengthPA (arithC c) p)
      _ = p.support.length := (walkSupportLengthPA (arithC c) p).symm
      _ = _ := (rotRevLen _).symm
  apply listExtGetCF _ _ len
  intro i hi hj
  have hp':i<p.support.length:=rotRevLen p.support ▸ hj
  have hp:i≤p.length:=Nat.le_of_lt_succ (Eq.mp (congrArg (fun k=>i<k) (walkSupportLengthPA (arithC c) p)) hp')
  let j:=p.length-i
  have e:i+j=p.length:=itSubAddPA (subC c) hp
  have e':j+i=p.length:=(addComm (arithC c) j i).trans e
  have hle:j≤p.length:=e' ▸ leAddBoundCF j i
  have hs:j<p.support.length:=supportBoundPA c p j hle
  have he:i+j+1=p.support.length:=(congrArg Nat.succ e).trans (walkSupportLengthPA (arithC c) p).symm
  calc
    _ = p.reverse.getVert i := supportReverseGetPA c _ _ hi
    _ = p.getVert j := reverseVertPA c p i
    _ = p.support.get ⟨j,hs⟩ := supportGetPA c p j hle
    _ = _ := (listReverseReadCF p.support i j hj hs he).symm
theorem reverseAppendCF {α:Type u} (l r:List α) : (l++r).reverse=r.reverse++l.reverse := by
  induction l with
  | nil=>exact (rotAppendNil _).symm
  | cons a l ih=>
    change (a::(l++r)).reverse=r.reverse++(a::l).reverse
    rw [rotReverseCons,ih,rotReverseCons,appendAssocCF]
theorem reverseTwiceCF {α:Type u} (l:List α) : l.reverse.reverse=l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>rw [rotReverseCons,reverseAppendCF,ih];rfl
theorem walkReverseTwicePA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) : p.reverse.reverse=p := by
  apply walkExtSupportPA c
  rw [supportReversePA c p.reverse,supportReversePA c p,reverseTwiceCF]
theorem reverseTailDroppedPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) :
    p.support.dropLast.reverse=p.support.reverse.tail := by
  have e:p.support.reverse=[b].reverse++p.support.dropLast.reverse:=
    (congrArg List.reverse (supportDropLastConcatPA c p).symm).trans (reverseAppendCF _ _)
  exact (congrArg List.tail e).symm
theorem walkReverseAppendPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} (p:G.Walk a b) (q:G.Walk b d) :
    (p.append q).reverse=q.reverse.append p.reverse := by
  apply walkExtSupportPA c
  rw [supportReversePA c (p.append q),supportAppendDropLastPA c p q,reverseAppendCF,supportAppendPA c q.reverse p.reverse,supportReversePA c q,supportReversePA c p,reverseTailDroppedPA c p]
theorem walkReverseConsPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} (h:G.Adj a b) (p:G.Walk b d) :
    (Walk.cons h p).reverse=p.reverse.concat h.symm := by
  apply walkExtSupportPA c
  change (Walk.cons h p).reverse.support=(p.reverse.append (Walk.cons h.symm Walk.nil)).support
  rw [supportReversePA c (Walk.cons h p),supportAppendPA c p.reverse (Walk.cons h.symm Walk.nil),supportReversePA c p]
  exact rotReverseCons a p.support
end Peanlib.WalkReverse
