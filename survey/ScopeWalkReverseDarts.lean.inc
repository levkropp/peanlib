namespace Peanlib.WalkReverseDarts
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkSupportTake Peanlib.WalkDartIndex Peanlib.WalkDartTake Peanlib.WalkDropLists Peanlib.WalkAppendLists Peanlib.WalkAppendDarts Peanlib.WalkDecompose Peanlib.WalkReverse Peanlib.WalkEndDarts Peanlib.WalkNilIndex Peanlib.WalkSupportRelations Peanlib.FunctionIterate Peanlib.ScopeListSum
universe u
abbrev Cert := Peanlib.WalkIndex.Cert
theorem dartSymmReadsCF {V:Type u} {G:SimpleGraph V} (d:G.Dart) : d.symm.fst=d.snd∧d.symm.snd=d.fst := ⟨rfl,rfl⟩
theorem dartSymmTwiceCF {V:Type u} {G:SimpleGraph V} (d:G.Dart) : d.symm.symm=d := by
  cases d
  rfl
theorem dartsReverseLengthPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) :
    p.reverse.darts.length=(p.darts.map SimpleGraph.Dart.symm).reverse.length := by
  calc
    _ = p.reverse.length := walkDartsLengthPA (arithC c) _
    _ = p.length := walkReverseLengthPA (arithC c) p
    _ = p.darts.length := (walkDartsLengthPA (arithC c) p).symm
    _ = (p.darts.map SimpleGraph.Dart.symm).length := (listMapLengthPA (arithC c) SimpleGraph.Dart.symm p.darts).symm
    _ = _ := (rotRevLen _).symm
theorem dartsReversePA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) :
    p.reverse.darts=(p.darts.map SimpleGraph.Dart.symm).reverse := by
  apply listExtGetCF _ _ (dartsReverseLengthPA c p)
  intro i hi hr
  have h:i<p.length:=walkReverseLengthPA (arithC c) p ▸ dartsBoundPA c p.reverse i hi
  let j:=p.length-(i+1)
  have e:i+1+j=p.length:=itSubAddPA (subC c) h
  have ee:i+j+1=p.length:=(addLeftStepPA (arithC c) i j).symm.trans e
  have ej:j+1=p.length-i:= (subBySumPA c p.length i (j+1) ((addSucc (arithC c) i j).trans ee)).symm
  have e' : (j+1)+i=p.length:=(addComm (arithC c) (j+1) i).trans ((addSucc (arithC c) i j).trans ee)
  have hj:j<p.length:=Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (e' ▸ leAddBoundCF (j+1) i)
  have hd:j<p.darts.length:=(walkDartsLengthPA (arithC c) p).symm ▸ hj
  have hm:j<(p.darts.map SimpleGraph.Dart.symm).length:=(listMapLengthPA (arithC c) _ _).symm ▸ hd
  have er:i+j+1=(p.darts.map SimpleGraph.Dart.symm).length:=ee.trans ((walkDartsLengthPA (arithC c) p).symm.trans (listMapLengthPA (arithC c) _ _).symm)
  have dl:=dartGetPA c p.reverse i hi
  have dr:=dartGetPA c p j hd
  have qr:=(listReverseReadCF (p.darts.map SimpleGraph.Dart.symm) i j hr hm er).trans (mapGetCF SimpleGraph.Dart.symm p.darts j hm hd)
  have d0:=congrArg (fun d:G.Dart=>d.snd) dr
  have d1:=congrArg (fun d:G.Dart=>d.fst) dr
  have e0: p.reverse.getVert i=p.getVert (j+1):=(reverseVertPA c p i).trans (congrArg p.getVert ej.symm)
  have e1: p.reverse.getVert (i+1)=p.getVert j:=reverseVertPA c p (i+1)
  apply dartEqCF
  · exact (congrArg (fun d:G.Dart=>d.fst) dl).trans (e0.trans (d0.symm.trans ((dartSymmReadsCF _).1.symm.trans (congrArg (fun d:G.Dart=>d.fst) qr).symm)))
  · exact (congrArg (fun d:G.Dart=>d.snd) dl).trans (e1.trans (d1.symm.trans ((dartSymmReadsCF _).2.symm.trans (congrArg (fun d:G.Dart=>d.snd) qr).symm)))
theorem memReverseCF {α:Type u} (l:List α) (a:α) : a∈l.reverse↔a∈l := by
  induction l with
  | nil=>exact Iff.rfl
  | cons b l ih=>
    rw [rotReverseCons]
    constructor
    · intro h
      cases (memAppendCF a l.reverse [b]).mp h with
      | inl h=>exact List.Mem.tail _ (ih.mp h)
      | inr h=>cases h with | head=>exact List.Mem.head _ | tail _ h=>nomatch h
    · intro h
      cases h with
      | head=>exact (memAppendCF a l.reverse [a]).mpr (Or.inr (List.Mem.head _))
      | tail _ h=>exact (memAppendCF a l.reverse [b]).mpr (Or.inl (ih.mpr h))
theorem memSymmMapCF {V:Type u} {G:SimpleGraph V} (l:List G.Dart) (d:G.Dart) :
    d∈l.map SimpleGraph.Dart.symm↔d.symm∈l := by
  induction l with
  | nil=>exact ⟨fun h=>(nomatch h),fun h=>(nomatch h)⟩
  | cons a l ih=>
    constructor
    · intro h
      cases h with
      | head=>exact (dartSymmTwiceCF a).symm ▸ List.Mem.head l
      | tail _ h=>exact List.Mem.tail _ (ih.mp h)
    · intro h
      cases h with
      | head=>
        have e:d=(d.symm).symm:=(dartSymmTwiceCF d).symm
        exact e.symm ▸ List.Mem.head (l.map SimpleGraph.Dart.symm)
      | tail _ h=>exact List.Mem.tail _ (ih.mpr h)
theorem memDartsReversePA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (d:G.Dart) :
    d∈p.reverse.darts↔d.symm∈p.darts := by
  rw [dartsReversePA c p]
  exact (memReverseCF _ d).trans (memSymmMapCF p.darts d)
theorem penultimateReversePA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) :
    p.reverse.penultimate=p.snd := by
  cases p with
  | nil=>rfl
  | cons h p=>
    let q:=Walk.cons h p
    have hq:1≤q.length:=Nat.succ_le_succ (Nat.zero_le _)
    have e:q.length-1+1=q.length:=predAddOnePA c q.length hq
    have he:q.length-(q.length-1)=1:=subBySumPA c _ _ _ e
    have r:=reverseVertPA c q (q.reverse.length-1)
    have hidx:q.length-(q.reverse.length-1)=1:=by rw [walkReverseLengthPA (arithC c) q];exact he
    exact r.trans (congrArg q.getVert hidx)
theorem penultimateConcatPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} (p:G.Walk a b) (h:G.Adj b d) :
    (p.concat h).penultimate=b := by
  change (p.append (Walk.cons h Walk.nil)).getVert ((p.append (Walk.cons h Walk.nil)).length-1)=b
  rw [walkAppendLengthPA (arithC c) p (Walk.cons h Walk.nil)]
  change (p.append (Walk.cons h Walk.nil)).getVert (p.length+1-1)=b
  rw [subSuccPA c p.length 0]
  exact (appendVertLeftPA c p (Walk.cons h Walk.nil) p.length (Nat.le_refl _)).trans (walkEndpointPA c p p.length (Nat.le_refl _))
end Peanlib.WalkReverseDarts
