namespace Peanlib.WalkDartProjection
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkSupportTake Peanlib.WalkDartIndex Peanlib.WalkDartTake Peanlib.WalkAppendLists Peanlib.WalkAppendDarts Peanlib.WalkDecompose Peanlib.WalkSubwalkInfix Peanlib.WalkDartInfix Peanlib.WalkMapFinite Peanlib.WalkBasicFinite Peanlib.FunctionIterate
universe u v w
abbrev Cert := Peanlib.WalkIndex.Cert
theorem supportTailLenPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) :
    p.support.tail.length=p.length :=
  Nat.succ.inj ((congrArg List.length (supportHeadTailCF p)).symm.trans (walkSupportLengthPA (arithC c) p))
theorem supportTailReadPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (i:Nat) (h:i<p.support.tail.length) :
    p.support.tail.get ⟨i,h⟩=p.getVert (i+1) := by
  have hb:i+1<p.support.length:=Eq.mpr (congrArg (fun n=>i+1<n) (congrArg List.length (supportHeadTailCF p))) (Nat.succ_lt_succ h)
  exact (listTransportReadCF p.support (a::p.support.tail) (supportHeadTailCF p) (i+1) hb (Nat.succ_lt_succ h)).symm.trans (supportReverseGetPA c p (i+1) hb)
theorem fstDartBoundPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (i:Nat) (h:i<p.darts.length) :
    i<p.support.dropLast.length :=
  Eq.mpr (congrArg (fun n=>i<n) (supportDropLastLengthPA c p)) (dartsBoundPA c p i h)
theorem sndDartBoundPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (i:Nat) (h:i<p.darts.length) :
    i<p.support.tail.length :=
  Eq.mpr (congrArg (fun n=>i<n) (supportTailLenPA c p)) (dartsBoundPA c p i h)
theorem fstDartReadPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (i:Nat) (h:i<p.darts.length) :
    (p.darts.get ⟨i,h⟩).fst=p.support.dropLast.get ⟨i,fstDartBoundPA c p i h⟩ :=
  (congrArg (fun d:G.Dart=>d.fst) (dartGetPA c p i h)).trans (supportDropLastReadPA c p i (fstDartBoundPA c p i h)).symm
theorem sndDartReadPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (i:Nat) (h:i<p.darts.length) :
    (p.darts.get ⟨i,h⟩).snd=p.support.tail.get ⟨i,sndDartBoundPA c p i h⟩ :=
  (congrArg (fun d:G.Dart=>d.snd) (dartGetPA c p i h)).trans (supportTailReadPA c p i (sndDartBoundPA c p i h)).symm
theorem mapFstDartsPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) :
    p.darts.map (fun d=>d.fst)=p.support.dropLast := by
  have hlen: (p.darts.map (fun d=>d.fst)).length=p.support.dropLast.length:=
    (listMapLenPA c _ _).trans ((walkDartsLengthPA (arithC c) p).trans (supportDropLastLengthPA c p).symm)
  apply listExtGetCF _ _ hlen
  intro i hi hj
  have hd:i<p.darts.length:=Eq.mp (congrArg (fun n=>i<n) (listMapLenPA c (fun d:G.Dart=>d.fst) p.darts)) hi
  exact (listMapGetCF _ _ i hi hd).trans (fstDartReadPA c p i hd)
theorem mapSndDartsPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) :
    p.darts.map (fun d=>d.snd)=p.support.tail := by
  have hlen: (p.darts.map (fun d=>d.snd)).length=p.support.tail.length:=
    (listMapLenPA c _ _).trans ((walkDartsLengthPA (arithC c) p).trans (supportTailLenPA c p).symm)
  apply listExtGetCF _ _ hlen
  intro i hi hj
  have hd:i<p.darts.length:=Eq.mp (congrArg (fun n=>i<n) (listMapLenPA c (fun d:G.Dart=>d.snd) p.darts)) hi
  exact (listMapGetCF _ _ i hi hd).trans (sndDartReadPA c p i hd)
theorem consMapSndDartsPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) :
    a::p.darts.map (fun d=>d.snd)=p.support :=
  (congrArg (List.cons a) (mapSndDartsPA c p)).trans (supportHeadTailCF p).symm
theorem mapFstAppendPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) :
    p.darts.map (fun d=>d.fst)++[b]=p.support :=
  (congrArg (fun l=>l++[b]) (mapFstDartsPA c p)).trans (supportDropLastConcatPA c p)
theorem dartMemSupportFstPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) {d:G.Dart} (h:d∈p.darts) : d.fst∈p.support := by
  obtain ⟨i,hi,e⟩:=listMemIndexCF h
  exact Eq.mp (congrArg (fun x=>x∈p.support) ((congrArg (fun d:G.Dart=>d.fst) (dartGetPA c p i hi)).symm.trans (congrArg (fun d:G.Dart=>d.fst) e))) (getVertMemPA c p i)
theorem dartMemSupportSndPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) {d:G.Dart} (h:d∈p.darts) : d.snd∈p.support := by
  obtain ⟨i,hi,e⟩:=listMemIndexCF h
  exact Eq.mp (congrArg (fun x=>x∈p.support) ((congrArg (fun d:G.Dart=>d.snd) (dartGetPA c p i hi)).symm.trans (congrArg (fun d:G.Dart=>d.snd) e))) (getVertMemPA c p (i+1))
theorem dartMemInfixPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d e:V} (p:G.Walk a b) (h:G.Adj d e) :
    (⟨(d,e),h⟩:G.Dart)∈p.darts↔[d,e]<:+:p.support :=
  (oneWalkSubwalkPA c p h).symm.trans (subwalkSupportIffPA c h.toWalk p)
theorem dartMemInfixPairPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (d:G.Dart) :
    d∈p.darts↔[d.fst,d.snd]<:+:p.support := by
  cases d with | mk ab h=>cases ab;exact dartMemInfixPA c p h
theorem nodupGetInjCF {α:Type u} (l:List α) (h:l.Nodup) (i j:Nat) (hi:i<l.length) (hj:j<l.length)
    (e:l.get ⟨i,hi⟩=l.get ⟨j,hj⟩) : i=j := by
  induction l generalizing i j with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>
    cases h with
    | cons hh ht=>
      cases i with
      | zero=>
        cases j with
        | zero=>rfl
        | succ j=>exact False.elim (hh _ (getMemCF l j (Nat.lt_of_succ_lt_succ hj)) e)
      | succ i=>
        cases j with
        | zero=>exact False.elim (hh _ (getMemCF l i (Nat.lt_of_succ_lt_succ hi)) e.symm)
        | succ j=>exact congrArg Nat.succ (ih ht i j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) e)
theorem nodupOfIndexInjCF {α:Type u} (l:List α)
    (h:∀ i j,∀ hi:i<l.length,∀ hj:j<l.length,l.get ⟨i,hi⟩=l.get ⟨j,hj⟩→i=j) : l.Nodup := by
  induction l with
  | nil=>exact List.Pairwise.nil
  | cons a l ih=>
    apply List.Pairwise.cons
    · intro b hb e
      obtain ⟨j,hj,eq⟩:=listMemIndexCF hb
      have he:0=j+1:=h 0 (j+1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) (e.trans eq.symm)
      cases he
    · exact ih (fun i j hi hj e=>Nat.succ.inj (h (i+1) (j+1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) e))
theorem dartsNodupPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} (h:p.support.Nodup) : p.darts.Nodup := by
  apply nodupOfIndexInjCF
  intro i j hi hj e
  have h1:i≤p.length:=Nat.le_of_lt (dartsBoundPA c p i hi)
  have h2:j≤p.length:=Nat.le_of_lt (dartsBoundPA c p j hj)
  have e1:p.getVert i=p.getVert j:=(congrArg (fun d:G.Dart=>d.fst) (dartGetPA c p i hi)).symm.trans ((congrArg (fun d:G.Dart=>d.fst) e).trans (congrArg (fun d:G.Dart=>d.fst) (dartGetPA c p j hj)))
  exact nodupGetInjCF _ h i j (supportBoundPA c p i h1) (supportBoundPA c p j h2)
    ((supportGetPA c p i h1).symm.trans (e1.trans (supportGetPA c p j h2)))
theorem zipLenPA (c:Cert) {α:Type u} {β:Type v} {γ:Type w} (f:α→β→γ) (l:List α) (r:List β) :
    (List.zipWith f l r).length=min l.length r.length := by
  induction l generalizing r with
  | nil=>exact (minLeftPA c (Nat.zero_le _)).symm
  | cons a l ih=>
    cases r with
    | nil=>exact (minRightPA c (Nat.zero_le _)).symm
    | cons b r=>exact (congrArg Nat.succ (ih r)).trans (minSuccPA c l.length r.length).symm
theorem zipReadCF {α:Type u} {β:Type v} {γ:Type w} (f:α→β→γ) (l:List α) (r:List β) (i:Nat)
    (h:i<(List.zipWith f l r).length) (hl:i<l.length) (hr:i<r.length) :
    (List.zipWith f l r).get ⟨i,h⟩=f (l.get ⟨i,hl⟩) (r.get ⟨i,hr⟩) := by
  induction l generalizing r i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hl)
  | cons a l ih=>
    cases r with
    | nil=>exact False.elim (Nat.not_lt_zero _ hr)
    | cons b r=>
      cases i with
      | zero=>rfl
      | succ i=>exact ih r i (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ hl) (Nat.lt_of_succ_lt_succ hr)
theorem edgesZipPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) :
    p.edges=List.zipWith (fun x y=>s(x,y)) p.support p.support.tail := by
  have hlen:(List.zipWith (fun x y=>s(x,y)) p.support p.support.tail).length=p.length:=
    (zipLenPA c _ _ _).trans ((congrArg₂ min (walkSupportLengthPA (arithC c) p) (supportTailLenPA c p)).trans (minRightPA c (Nat.le_succ _)))
  apply listExtGetCF _ _ ((walkEdgesLengthPA (arithC c) p).trans hlen.symm)
  intro i hi hj
  have hlt:=edgesBoundPA c p i hi
  have hl:=supportBoundPA c p i (Nat.le_of_lt hlt)
  have hr:i<p.support.tail.length:=Eq.mpr (congrArg (fun n=>i<n) (supportTailLenPA c p)) hlt
  exact (edgeGetPA c p i hi).trans ((congrArg₂ (fun x y=>s(x,y)) (supportReverseGetPA c p i hl).symm (supportTailReadPA c p i hr).symm).trans (zipReadCF _ _ _ i hj hl hr).symm)
end Peanlib.WalkDartProjection
