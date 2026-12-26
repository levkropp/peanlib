namespace Peanlib.WalkDartTake
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkSupportTake Peanlib.WalkDartIndex
universe u
abbrev Cert := Peanlib.WalkIndex.Cert
theorem dartEqCF {V:Type u} {G:SimpleGraph V} (d e:G.Dart) (h:d.fst=e.fst) (h':d.snd=e.snd) : d=e := by
  cases d with
  | mk ab adj=>
    cases e with
    | mk cd adj'=>
      cases ab
      cases cd
      cases h
      cases h'
      rfl
theorem takeVertBoundPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n i:Nat) (h:i≤(p.take n).length) :
    (p.take n).getVert i=p.getVert i := by
  have hm:i≤min n p.length:=walkTakeLenPA c p n ▸ h
  have hn:i≤n:=Nat.le_trans hm (minLeLeftPA c n p.length)
  exact (walkTakeVertPA c p n i).trans (congrArg p.getVert (minRightPA c hn))
theorem dartsTakeLengthPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) :
    (p.take n).darts.length=(p.darts.take n).length := by
  calc
    _ = (p.take n).length := walkDartsLengthPA (arithC c) _
    _ = min n p.length := walkTakeLenPA c p n
    _ = min n p.darts.length := congrArg (min n) (walkDartsLengthPA (arithC c) p).symm
    _ = _ := (listTakeLenPA c p.darts n).symm
theorem edgesTakeLengthPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) :
    (p.take n).edges.length=(p.edges.take n).length := by
  calc
    _ = (p.take n).length := walkEdgesLengthPA (arithC c) _
    _ = min n p.length := walkTakeLenPA c p n
    _ = min n p.edges.length := congrArg (min n) (walkEdgesLengthPA (arithC c) p).symm
    _ = _ := (listTakeLenPA c p.edges n).symm
theorem walkTakeIdxPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n i:Nat) (h:i<(p.take n).length) :
    i<p.length := by
  have hm:i<min n p.length:=walkTakeLenPA c p n ▸ h
  exact Nat.lt_of_lt_of_le hm (minLeRightPA c n p.length)
theorem dartsTakePA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) :
    (p.take n).darts=p.darts.take n := by
  apply listExtGetCF _ _ (dartsTakeLengthPA c p n)
  intro i h h'
  have hi:=dartsBoundPA c (p.take n) i h
  have hp:i<p.length:=walkTakeIdxPA c p n i hi
  have hd:i<p.darts.length:=(walkDartsLengthPA (arithC c) p).symm ▸ hp
  have e0:=takeVertBoundPA c p n i (Nat.le_of_lt hi)
  have e1:=takeVertBoundPA c p n (i+1) hi
  have ql:=dartGetPA c (p.take n) i h
  have qr:=dartGetPA c p i hd
  have q:=listTakeGetCF p.darts n i h' hd
  apply dartEqCF
  · exact (congrArg (fun d:G.Dart=>d.fst) ql).trans (e0.trans ((congrArg (fun d:G.Dart=>d.fst) qr).symm.trans (congrArg (fun d:G.Dart=>d.fst) q).symm))
  · exact (congrArg (fun d:G.Dart=>d.snd) ql).trans (e1.trans ((congrArg (fun d:G.Dart=>d.snd) qr).symm.trans (congrArg (fun d:G.Dart=>d.snd) q).symm))
theorem edgesTakePA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) :
    (p.take n).edges=p.edges.take n := by
  apply listExtGetCF _ _ (edgesTakeLengthPA c p n)
  intro i h h'
  have hi:=edgesBoundPA c (p.take n) i h
  have hp:i<p.length:=walkTakeIdxPA c p n i hi
  have he:i<p.edges.length:=(walkEdgesLengthPA (arithC c) p).symm ▸ hp
  have e0:=takeVertBoundPA c p n i (Nat.le_of_lt hi)
  have e1:=takeVertBoundPA c p n (i+1) hi
  calc
    _ = s((p.take n).getVert i,(p.take n).getVert (i+1)) := edgeGetPA c (p.take n) i h
    _ = s(p.getVert i,p.getVert (i+1)) := congrArg₂ (fun a b=>s(a,b)) e0 e1
    _ = p.edges.get ⟨i,he⟩ := (edgeGetPA c p i he).symm
    _ = _ := (listTakeGetCF p.edges n i h' he).symm
end Peanlib.WalkDartTake
