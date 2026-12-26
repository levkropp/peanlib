namespace Peanlib.WalkEndDarts
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkDartIndex Peanlib.WalkDartTake Peanlib.WalkNilIndex Peanlib.FunctionIterate
universe u
abbrev Cert := Peanlib.WalkIndex.Cert
theorem predAddOnePA (c:Cert) (n:Nat) (h:1≤n) : n-1+1=n :=
  (addComm (arithC c) (n-1) 1).trans (itSubAddPA (subC c) h)
theorem predLtPA (c:Cert) (n:Nat) (h:1≤n) : n-1<n :=
  Eq.mp (congrArg (fun k=>n-1<k) (predAddOnePA c n h)) (Nat.lt_succ_self _)
theorem adjPenultimatePA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (h:¬p.Nil) :
    G.Adj p.penultimate v := by
  have e:=predAddOnePA c p.length (positiveLenCF p h)
  have r:=getVertAdjPA c p (p.length-1) (predLtPA c p.length (positiveLenCF p h))
  rw [e,walkEndpointPA c p p.length (Nat.le_refl _)] at r
  exact r
def firstDartCF (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (h:¬p.Nil) : G.Dart :=
  ⟨(u,p.snd),Eq.mp (congrArg (fun x=>G.Adj x p.snd) p.getVert_zero) (getVertAdjPA c p 0 (positiveLenCF p h))⟩
def lastDartCF (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (h:¬p.Nil) : G.Dart :=
  ⟨(p.penultimate,v),adjPenultimatePA c p h⟩
theorem firstDartReadPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (h:¬p.Nil) (h0:0<p.darts.length) :
    firstDartCF c p h=p.darts.get ⟨0,h0⟩ := by
  have r:=dartGetPA c p 0 h0
  apply dartEqCF
  · exact p.getVert_zero.symm.trans (congrArg (fun d:G.Dart=>d.fst) r).symm
  · exact (congrArg (fun d:G.Dart=>d.snd) r).symm
theorem lastDartReadPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (h:¬p.Nil) (h0:0<p.darts.length) :
    lastDartCF c p h=p.darts.get ⟨p.darts.length-1,predLtPA c p.darts.length h0⟩ := by
  have e:p.darts.length-1=p.length-1:=congrArg (fun n=>n-1) (walkDartsLengthPA (arithC c) p)
  have r:=dartGetPA c p (p.darts.length-1) (predLtPA c p.darts.length h0)
  apply dartEqCF
  · exact (congrArg p.getVert e).symm.trans (congrArg (fun d:G.Dart=>d.fst) r).symm
  · have he:p.darts.length-1+1=p.length:=(predAddOnePA c p.darts.length h0).trans (walkDartsLengthPA (arithC c) p)
    exact (walkEndpointPA c p p.length (Nat.le_refl _)).symm.trans ((congrArg p.getVert he).symm.trans (congrArg (fun d:G.Dart=>d.snd) r).symm)
theorem dartsPosPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (h:¬p.Nil) : 0<p.darts.length :=
  (walkDartsLengthPA (arithC c) p).symm ▸ positiveLenCF p h
theorem firstDartMemPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (h:¬p.Nil) : firstDartCF c p h∈p.darts :=
  (firstDartReadPA c p h (dartsPosPA c p h)).symm ▸ getMemCF p.darts 0 (dartsPosPA c p h)
theorem lastDartMemPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (h:¬p.Nil) : lastDartCF c p h∈p.darts :=
  (lastDartReadPA c p h (dartsPosPA c p h)).symm ▸ getMemCF p.darts (p.darts.length-1) (predLtPA c p.darts.length (dartsPosPA c p h))
end Peanlib.WalkEndDarts
