namespace Peanlib.WalkMapFinite
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkSupportTake Peanlib.WalkDartIndex Peanlib.WalkDartTake Peanlib.WalkDropLists Peanlib.WalkAppendLists Peanlib.WalkDecompose Peanlib.WalkReverse Peanlib.WalkNilIndex Peanlib.FunctionIterate Peanlib.ScopeListSum
universe u v w
abbrev Cert := Peanlib.WalkIndex.Cert
theorem listMapLenPA (c:Cert) {α:Type u} {β:Type v} (f:α→β) (l:List α) : (l.map f).length=l.length := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact (addSucc (arithC c) (l.map f).length 0).symm.trans ((congrArg (fun z=>z+1) ih).trans (addSucc (arithC c) l.length 0))
theorem listMapGetCF {α:Type u} {β:Type v} (f:α→β) (l:List α) (i:Nat) (h:i<(l.map f).length) (h':i<l.length) :
    (l.map f).get ⟨i,h⟩=f (l.get ⟨i,h'⟩) := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h')
  | cons a l ih=>cases i with | zero=>rfl | succ i=>exact ih i (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ h')
theorem walkMapLenPA (c:Cert) {V:Type u} {W:Type v} {G:SimpleGraph V} {H:SimpleGraph W} (f:G→g H) {a b:V} (p:G.Walk a b) :
    (p.map f).length=p.length := by
  induction p with
  | nil=>rfl
  | cons h p ih=>
    exact (addSucc (arithC c) (p.map f).length 0).symm.trans ((congrArg (fun z=>z+1) ih).trans (addSucc (arithC c) p.length 0))
theorem mapVertBoundCF {V:Type u} {W:Type v} {G:SimpleGraph V} {H:SimpleGraph W} (f:G→g H) {a b:V} (p:G.Walk a b) (i:Nat) (h:i≤p.length) :
    (p.map f).getVert i=f (p.getVert i) := by
  induction p generalizing i with
  | nil=>rfl
  | cons h p ih=>
    cases i with
    | zero=>rfl
    | succ i=>exact ih i (Nat.le_of_succ_le_succ h)
theorem mapVertPA (c:Cert) {V:Type u} {W:Type v} {G:SimpleGraph V} {H:SimpleGraph W} (f:G→g H) {a b:V} (p:G.Walk a b) (i:Nat) :
    (p.map f).getVert i=f (p.getVert i) := by
  cases Nat.le_total i p.length with
  | inl h=>exact mapVertBoundCF f p i h
  | inr h=>
    have hm:(p.map f).length≤i:=(walkMapLenPA c f p).symm ▸ h
    exact (walkEndpointPA c (p.map f) i hm).trans (congrArg (fun x=>f x) (walkEndpointPA c p i h)).symm
theorem supportMapPA (c:Cert) {V:Type u} {W:Type v} {G:SimpleGraph V} {H:SimpleGraph W} (f:G→g H) {a b:V} (p:G.Walk a b) :
    (p.map f).support=p.support.map f := by
  have len:(p.map f).support.length=(p.support.map f).length:=
    (walkSupportLengthPA (arithC c) _).trans ((congrArg Nat.succ (walkMapLenPA c f p)).trans ((walkSupportLengthPA (arithC c) p).symm.trans (listMapLenPA c f p.support).symm))
  apply listExtGetCF _ _ len
  intro i hi hm
  have hp:i<p.support.length:=listMapLenPA c f p.support ▸ hm
  calc
    _ = (p.map f).getVert i := supportReverseGetPA c _ _ hi
    _ = f (p.getVert i) := mapVertPA c f p i
    _ = f (p.support.get ⟨i,hp⟩) := congrArg (fun x=>f x) (supportReverseGetPA c p i hp).symm
    _ = _ := (listMapGetCF (fun x=>f x) p.support i hm hp).symm
theorem nilMapPA (c:Cert) {V:Type u} {W:Type v} {G:SimpleGraph V} {H:SimpleGraph W} (f:G→g H) {a b:V} (p:G.Walk a b) :
    (p.map f).Nil↔p.Nil := by
  have he:(p.map f).length=0↔p.length=0:=⟨fun h=>(walkMapLenPA c f p).symm.trans h,fun h=>(walkMapLenPA c f p).trans h⟩
  exact (lenNilCF (p.map f)).symm.trans (he.trans (lenNilCF p))
theorem mapAppendCF {α:Type u} {β:Type v} (f:α→β) (l r:List α) : (l++r).map f=l.map f++r.map f := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons (f a)) ih
theorem mapTailCF {α:Type u} {β:Type v} (f:α→β) (l:List α) : (l.map f).tail=l.tail.map f := by cases l <;> rfl
theorem mapIdCF {α:Type u} (l:List α) : l.map id=l := by induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih
theorem mapCompCF {α:Type u} {β:Type v} {γ:Type w} (f:α→β) (g:β→γ) (l:List α) :
    (l.map f).map g=l.map (fun a=>g (f a)) := by induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons (g (f a))) ih
theorem mapReverseCF {α:Type u} {β:Type v} (f:α→β) (l:List α) : l.reverse.map f=(l.map f).reverse := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    rw [rotReverseCons,mapAppendCF,ih]
    exact (rotReverseCons (f a) (l.map f)).symm
theorem walkMapAppendPA (c:Cert) {V:Type u} {W:Type v} {G:SimpleGraph V} {H:SimpleGraph W} (f:G→g H) {a b d:V} (p:G.Walk a b) (q:G.Walk b d) :
    (p.append q).map f=(p.map f).append (q.map f) := by
  apply walkExtSupportPA c
  rw [supportMapPA c f (p.append q),supportAppendPA c p q,supportAppendPA c (p.map f) (q.map f),supportMapPA c f p,supportMapPA c f q,mapAppendCF,mapTailCF]
theorem walkMapReversePA (c:Cert) {V:Type u} {W:Type v} {G:SimpleGraph V} {H:SimpleGraph W} (f:G→g H) {a b:V} (p:G.Walk a b) :
    (p.map f).reverse=p.reverse.map f := by
  apply walkExtSupportPA c
  rw [supportReversePA c (p.map f),supportMapPA c f p,supportMapPA c f p.reverse,supportReversePA c p]
  exact (mapReverseCF f p.support).symm
theorem walkMapIdPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) :
    p.map Hom.id=p := by
  apply walkExtSupportPA c
  rw [supportMapPA c Hom.id p]
  exact mapIdCF p.support
theorem walkMapCompPA (c:Cert) {V:Type u} {W:Type v} {X:Type w} {G:SimpleGraph V} {H:SimpleGraph W} {J:SimpleGraph X}
    (f:G→g H) (g:H→g J) {a b:V} (p:G.Walk a b) :
    (p.map f).map g=p.map (g.comp f) := by
  apply walkExtSupportPA c
  exact (supportMapPA c g (p.map f)).trans ((congrArg (List.map g) (supportMapPA c f p)).trans ((mapCompCF f g p.support).trans (supportMapPA c (g.comp f) p).symm))
theorem listMapInjectiveCF {α:Type u} {β:Type v} (f:α→β) (hf:Function.Injective f) (l r:List α) (h:l.map f=r.map f) :
    l=r := by
  induction l generalizing r with
  | nil=>cases r with | nil=>rfl | cons a r=>nomatch h
  | cons a l ih=>
    cases r with
    | nil=>nomatch h
    | cons b r=>exact congrArg₂ List.cons (hf (List.cons.inj h).1) (ih r (List.cons.inj h).2)
theorem walkMapInjectivePA (c:Cert) {V:Type u} {W:Type v} {G:SimpleGraph V} {H:SimpleGraph W} (f:G→g H) (hf:Function.Injective f) {a b:V}
    (p q:G.Walk a b) (h:p.map f=q.map f) : p=q := by
  have hs:=congrArg Walk.support h
  rw [supportMapPA c f p,supportMapPA c f q] at hs
  exact walkExtSupportPA c p q (listMapInjectiveCF f hf _ _ hs)
theorem dartsMapPA (c:Cert) {V:Type u} {W:Type v} {G:SimpleGraph V} {H:SimpleGraph W} (f:G→g H) {a b:V} (p:G.Walk a b) :
    (p.map f).darts=p.darts.map f.mapDart := by
  have len:(p.map f).darts.length=(p.darts.map f.mapDart).length:=
    (walkDartsLengthPA (arithC c) _).trans ((walkMapLenPA c f p).trans ((walkDartsLengthPA (arithC c) p).symm.trans (listMapLenPA c f.mapDart p.darts).symm))
  apply listExtGetCF _ _ len
  intro i hl hr
  have hd:i<p.darts.length:=listMapLenPA c f.mapDart p.darts ▸ hr
  have e:=dartGetPA c (p.map f) i hl
  have r:=dartGetPA c p i hd
  have q:=listMapGetCF f.mapDart p.darts i hr hd
  apply dartEqCF
  · exact (congrArg (fun d:H.Dart=>d.fst) e).trans ((mapVertPA c f p i).trans ((congrArg (fun d:G.Dart=>f d.fst) r).symm.trans (congrArg (fun d:H.Dart=>d.fst) q).symm))
  · exact (congrArg (fun d:H.Dart=>d.snd) e).trans ((mapVertPA c f p (i+1)).trans ((congrArg (fun d:G.Dart=>f d.snd) r).symm.trans (congrArg (fun d:H.Dart=>d.snd) q).symm))
end Peanlib.WalkMapFinite
