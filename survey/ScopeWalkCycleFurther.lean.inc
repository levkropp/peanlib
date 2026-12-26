namespace Peanlib.WalkCycleFurther
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkSupportTake Peanlib.WalkDartIndex Peanlib.WalkDartTake Peanlib.WalkDropLists Peanlib.WalkAppendLists Peanlib.WalkAppendDarts Peanlib.WalkEndDarts Peanlib.WalkNilIndex Peanlib.WalkFind Peanlib.WalkFindConsequences Peanlib.WalkFindLists Peanlib.WalkPathFinite Peanlib.WalkPathDecompose Peanlib.WalkPathIndex Peanlib.WalkCycleIndex Peanlib.WalkSupportRelations Peanlib.FunctionIterate
universe u
abbrev Cert := Peanlib.WalkFind.Cert
theorem countAbsentPA (c:Cert) {α:Type u} [DecidableEq α] (x:α) (l:List α) (h:x∉l) : dCount x l=0 := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    have hne:a≠x:=fun e=>h (e ▸ List.Mem.head l)
    exact (countConsNePA c x a l hne).trans (ih (fun ht=>h (List.Mem.tail a ht)))
theorem nodupCountOnePA (c:Cert) {α:Type u} [DecidableEq α] (x:α) (l:List α) (hn:l.Nodup) (h:x∈l) : dCount x l=1 := by
  induction l with
  | nil=>cases h
  | cons a l ih=>
    cases hn with
    | cons hd ht=>
      by_cases e:a=x
      · have hnone:x∉l:=fun hx=>hd x hx e
        exact (countConsEqCF x a l e).trans (congrArg (Nat.add 1) (countAbsentPA c x l hnone))
      · exact (countConsNePA c x a l e).trans (ih ht (memTailNeCF h e))
theorem cycleEndTailMemPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a:V} {p:G.Walk a a} (h:p.IsCycle) :
    a∈p.support.tail := by
  have e:=walkEndpointPA (walkC c) p.tail p.tail.length (Nat.le_refl _)
  have hm:=getVertMemPA (walkC c) p.tail p.tail.length
  exact Eq.mp (congrArg (fun l=>a∈l) (supportTailPA (walkC c) p (cycleNotNilCF h))) (Eq.mp (congrArg (fun v=>v∈p.tail.support) e) hm)
theorem cycleCountEndpointPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a:V} {p:G.Walk a a} (h:p.IsCycle) : dCount a p.support=2 :=
  (congrArg (dCount a) (supportHeadTailCF p)).trans ((countConsEqCF a a p.support.tail rfl).trans (congrArg (Nat.add 1) (nodupCountOnePA c a p.support.tail h.support_nodup (cycleEndTailMemPA c h))))
theorem cycleCountOtherPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a x:V} {p:G.Walk a a} (h:p.IsCycle) (hx:x∈p.support) (hne:x≠a) :
    dCount x p.support=1 := by
  have ht:x∈p.support.tail:=(supportMemHeadOrTailCF p x hx).resolve_left hne
  exact (congrArg (dCount x) (supportHeadTailCF p)).trans ((countConsNePA c x a p.support.tail (fun e=>hne e.symm)).trans (nodupCountOnePA c x p.support.tail h.support_nodup ht))
theorem cycleDropLastNodupPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a:V} {p:G.Walk a a} (h:p.IsCycle) : p.support.dropLast.Nodup :=
  Eq.mp (congrArg List.Nodup (supportDropLastPA (walkC c) p (cycleNotNilCF h))) (cycleDropLastPathPA c h).support_nodup
theorem cycleAppendLeftPathPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} {q:G.Walk b a}
    (hn:¬q.Nil) (hc:(p.append q).IsCycle) : p.IsPath := by
  refine ⟨((trailAppendPA (walkC c) p q).mp hc.isTrail).1,?_⟩
  apply nodupOfIndexInjCF
  intro i j hi hj e
  have hp:p.length<(p.append q).length:=by
    rw [walkAppendLengthPA (arithC (walkC c)) p q]
    exact Eq.mp (congrArg (fun z=>z<p.length+q.length) (addZero (arithC (walkC c)) p.length)) (Nat.add_lt_add_left (positiveLenCF q hn) p.length)
  have h1:i≤p.length:=Nat.le_of_lt_succ (Eq.mp (congrArg (fun z=>i<z) (walkSupportLengthPA (arithC (walkC c)) p)) hi)
  have h2:j≤p.length:=Nat.le_of_lt_succ (Eq.mp (congrArg (fun z=>j<z) (walkSupportLengthPA (arithC (walkC c)) p)) hj)
  have h3:i≤(p.append q).length-1:=Nat.le_of_lt_succ (Eq.mpr (congrArg (fun z=>i<z) (predAddOnePA (walkC c) (p.append q).length (positiveLenCF _ (cycleNotNilCF hc)))) (Nat.lt_of_le_of_lt h1 hp))
  have h4:j≤(p.append q).length-1:=Nat.le_of_lt_succ (Eq.mpr (congrArg (fun z=>j<z) (predAddOnePA (walkC c) (p.append q).length (positiveLenCF _ (cycleNotNilCF hc)))) (Nat.lt_of_le_of_lt h2 hp))
  exact cycleIndexInjBeforePA c hc i j h3 h4 ((appendVertLeftPA (walkC c) p q i h1).trans
    ((supportGetPA (walkC c) p i h1).trans (e.trans ((supportGetPA (walkC c) p j h2).symm.trans (appendVertLeftPA (walkC c) p q j h2).symm))))
theorem cycleAppendRightPathPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} {q:G.Walk b a}
    (hn:¬p.Nil) (hc:(p.append q).IsCycle) : q.IsPath := by
  refine ⟨((trailAppendPA (walkC c) p q).mp hc.isTrail).2.1,?_⟩
  apply nodupOfIndexInjCF
  intro i j hi hj e
  have h1:i≤q.length:=Nat.le_of_lt_succ (Eq.mp (congrArg (fun z=>i<z) (walkSupportLengthPA (arithC (walkC c)) q)) hi)
  have h2:j≤q.length:=Nat.le_of_lt_succ (Eq.mp (congrArg (fun z=>j<z) (walkSupportLengthPA (arithC (walkC c)) q)) hj)
  have h3:p.length+i≤(p.append q).length:=Eq.mpr (congrArg (fun z=>p.length+i≤z) (walkAppendLengthPA (arithC (walkC c)) p q)) (Nat.add_le_add_left h1 _)
  have h4:p.length+j≤(p.append q).length:=Eq.mpr (congrArg (fun z=>p.length+j≤z) (walkAppendLengthPA (arithC (walkC c)) p q)) (Nat.add_le_add_left h2 _)
  have h5:1≤p.length+i:=Nat.le_trans (positiveLenCF p hn) (leAddBoundCF p.length i)
  have h6:1≤p.length+j:=Nat.le_trans (positiveLenCF p hn) (leAddBoundCF p.length j)
  have e1:(p.append q).getVert (p.length+i)=q.getVert i:=(appendVertRightPA (walkC c) p q _ (leAddBoundCF p.length i)).trans (congrArg q.getVert (subBySumPA (walkC c) _ _ _ rfl))
  have e2:(p.append q).getVert (p.length+j)=q.getVert j:=(appendVertRightPA (walkC c) p q _ (leAddBoundCF p.length j)).trans (congrArg q.getVert (subBySumPA (walkC c) _ _ _ rfl))
  exact addCancelCF (walkC c) p.length i j (cycleIndexInjPA c hc _ _ ⟨h5,h3⟩ ⟨h6,h4⟩
    (e1.trans ((supportGetPA (walkC c) q i h1).trans (e.trans ((supportGetPA (walkC c) q j h2).symm.trans e2.symm)))))
theorem cycleConsIffPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk b a) (h:G.Adj a b) :
    (Walk.cons h p).IsCycle↔p.IsPath∧(s(a,b):Sym2 V)∉p.edges := by
  constructor
  · intro hc
    have hn:¬(Walk.cons h Walk.nil).Nil:=fun hn=>by cases hn
    have hc':((Walk.cons h Walk.nil).append p).IsCycle:=hc
    have hp:=cycleAppendRightPathPA c hn hc' 
    have he:(s(a,b)::p.edges).Nodup:=hc.isTrail.edges_nodup
    cases he with
    | cons hd ht=>exact ⟨hp,fun hm=>hd _ hm rfl⟩
  · intro hp
    have hn:(Walk.cons h p)≠Walk.nil:=fun eq=>by cases eq
    exact ⟨⟨⟨List.Pairwise.cons (fun e he eq=>hp.2 (Eq.mpr (congrArg (fun z:Sym2 V=>z∈p.edges) eq) he)) hp.1.isTrail.edges_nodup⟩,hn⟩,hp.1.support_nodup⟩
def pathNilCF {V:Type u} {G:SimpleGraph V} {a:V} : G.Path a a := ⟨Walk.nil,nilPathCF⟩
theorem pathLoopEqPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a:V} (p:G.Path a a) : p=pathNilCF := by
  cases p with
  | mk p hp=>
    have e:=eqNilCF p (pathClosedNilPA c hp)
    cases e
    rfl
end Peanlib.WalkCycleFurther
