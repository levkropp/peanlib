namespace Peanlib.WalkAppendDarts
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkSupportTake Peanlib.WalkDartIndex Peanlib.WalkDartTake Peanlib.WalkDropLists Peanlib.WalkAppendLists Peanlib.FunctionIterate
universe u
abbrev Cert := Peanlib.WalkIndex.Cert
theorem appendVertLeftPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} (p:G.Walk a b) (q:G.Walk b d) (i:Nat) (h:i≤p.length) :
    (p.append q).getVert i=p.getVert i :=
  (leftAppendVertPA c p q i).trans (if_pos h)
theorem appendVertRightPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} (p:G.Walk a b) (q:G.Walk b d) (i:Nat) (h:p.length≤i) :
    (p.append q).getVert i=q.getVert (i-p.length) :=
  (walkAppendVertPA c p q i).trans (if_neg (Nat.not_lt_of_ge h))
theorem subStepRightPA (c:Cert) (i l:Nat) (h:l≤i) : i+1-l=(i-l)+1 :=
  subBySumPA c (i+1) l (i-l+1) ((addSucc (arithC c) l (i-l)).trans (congrArg Nat.succ (itSubAddPA (subC c) h)))
theorem dartsAppendLenPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} (p:G.Walk a b) (q:G.Walk b d) :
    (p.append q).darts.length=(p.darts++q.darts).length := by
  calc
    _ = (p.append q).length := walkDartsLengthPA (arithC c) _
    _ = p.length+q.length := walkAppendLengthPA (arithC c) p q
    _ = p.darts.length+q.darts.length := congrArg₂ Nat.add (walkDartsLengthPA (arithC c) p).symm (walkDartsLengthPA (arithC c) q).symm
    _ = _ := (listAppendLengthPA c _ _).symm
theorem edgesAppendLenPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} (p:G.Walk a b) (q:G.Walk b d) :
    (p.append q).edges.length=(p.edges++q.edges).length := by
  calc
    _ = (p.append q).length := walkEdgesLengthPA (arithC c) _
    _ = p.length+q.length := walkAppendLengthPA (arithC c) p q
    _ = p.edges.length+q.edges.length := congrArg₂ Nat.add (walkEdgesLengthPA (arithC c) p).symm (walkEdgesLengthPA (arithC c) q).symm
    _ = _ := (listAppendLengthPA c _ _).symm
theorem dartsAppendPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} (p:G.Walk a b) (q:G.Walk b d) :
    (p.append q).darts=p.darts++q.darts := by
  apply listExtGetCF _ _ (dartsAppendLenPA c p q)
  intro i h h'
  have dl:=dartGetPA c (p.append q) i h
  by_cases hi:i<p.length
  · have hp:i<p.darts.length:=(walkDartsLengthPA (arithC c) p).symm ▸ hi
    have dr:=dartGetPA c p i hp
    have hr:=appendReadLeftCF p.darts q.darts i hp h'
    apply dartEqCF
    · exact (congrArg (fun d:G.Dart=>d.fst) dl).trans ((appendVertLeftPA c p q i (Nat.le_of_lt hi)).trans ((congrArg (fun d:G.Dart=>d.fst) dr).symm.trans (congrArg (fun d:G.Dart=>d.fst) hr).symm))
    · exact (congrArg (fun d:G.Dart=>d.snd) dl).trans ((appendVertLeftPA c p q (i+1) hi).trans ((congrArg (fun d:G.Dart=>d.snd) dr).symm.trans (congrArg (fun d:G.Dart=>d.snd) hr).symm))
  · let k:=i-p.length
    have hle:p.length≤i:=Nat.le_of_not_gt hi
    have e:p.darts.length+k=i:=(congrArg (fun a=>a+k) (walkDartsLengthPA (arithC c) p)).trans (itSubAddPA (subC c) hle)
    have hsum:i<p.darts.length+q.darts.length:=listAppendLengthPA c _ _ ▸ h'
    have hk:k<q.darts.length:=ltCancelPA c p.darts.length k _ (e.symm ▸ hsum)
    have hsum':p.darts.length+k<(p.darts++q.darts).length:=e.symm ▸ h'
    have dr:=dartGetPA c q k hk
    have hr:=(listGetIndexEqCF _ _ _ h' hsum' e.symm).trans (appendReadRightPA c p.darts q.darts k hk hsum')
    have e0:=appendVertRightPA c p q i hle
    have e1:=(appendVertRightPA c p q (i+1) (Nat.le_trans hle (Nat.le_succ _))).trans (congrArg q.getVert (subStepRightPA c i p.length hle))
    apply dartEqCF
    · exact (congrArg (fun d:G.Dart=>d.fst) dl).trans (e0.trans ((congrArg (fun d:G.Dart=>d.fst) dr).symm.trans (congrArg (fun d:G.Dart=>d.fst) hr).symm))
    · exact (congrArg (fun d:G.Dart=>d.snd) dl).trans (e1.trans ((congrArg (fun d:G.Dart=>d.snd) dr).symm.trans (congrArg (fun d:G.Dart=>d.snd) hr).symm))
theorem edgesAppendPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} (p:G.Walk a b) (q:G.Walk b d) :
    (p.append q).edges=p.edges++q.edges := by
  apply listExtGetCF _ _ (edgesAppendLenPA c p q)
  intro i h h'
  have dl:=edgeGetPA c (p.append q) i h
  by_cases hi:i<p.length
  · have hp:i<p.edges.length:=(walkEdgesLengthPA (arithC c) p).symm ▸ hi
    have dr:=edgeGetPA c p i hp
    have hr:=appendReadLeftCF p.edges q.edges i hp h'
    exact dl.trans ((congrArg₂ (fun a b=>s(a,b)) (appendVertLeftPA c p q i (Nat.le_of_lt hi)) (appendVertLeftPA c p q (i+1) hi)).trans (dr.symm.trans hr.symm))
  · let k:=i-p.length
    have hle:p.length≤i:=Nat.le_of_not_gt hi
    have e:p.edges.length+k=i:=(congrArg (fun a=>a+k) (walkEdgesLengthPA (arithC c) p)).trans (itSubAddPA (subC c) hle)
    have hsum:i<p.edges.length+q.edges.length:=listAppendLengthPA c _ _ ▸ h'
    have hk:k<q.edges.length:=ltCancelPA c p.edges.length k _ (e.symm ▸ hsum)
    have hsum':p.edges.length+k<(p.edges++q.edges).length:=e.symm ▸ h'
    have dr:=edgeGetPA c q k hk
    have hr:=(listGetIndexEqCF _ _ _ h' hsum' e.symm).trans (appendReadRightPA c p.edges q.edges k hk hsum')
    have e0:=appendVertRightPA c p q i hle
    have e1:=(appendVertRightPA c p q (i+1) (Nat.le_trans hle (Nat.le_succ _))).trans (congrArg q.getVert (subStepRightPA c i p.length hle))
    exact dl.trans ((congrArg₂ (fun a b=>s(a,b)) e0 e1).trans (dr.symm.trans hr.symm))
theorem concatAppendCF {α:Type u} (l:List α) (a:α) : l++[a]=l.concat a := by
  induction l with | nil=>rfl | cons x l ih=>exact congrArg (List.cons x) ih
end Peanlib.WalkAppendDarts
