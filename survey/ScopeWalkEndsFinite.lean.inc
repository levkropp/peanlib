namespace Peanlib.WalkEndsFinite
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkDartIndex Peanlib.WalkDartTake Peanlib.WalkEndDarts Peanlib.WalkNilIndex Peanlib.WalkBasicFinite Peanlib.ScopeListSum
universe u
abbrev Cert := Peanlib.WalkIndex.Cert
def cleanWalkGetD {α:Type u} (l:List α) (n:Nat) (a:α) : α := (l.rotGetOpt n).getD a
theorem optNoneCF {α:Type u} (l:List α) (n:Nat) (h:l.length≤n) : l.rotGetOpt n=none := by
  induction l generalizing n with
  | nil=>rfl
  | cons a l ih=>
    cases n with
    | zero=>exact False.elim (Nat.not_succ_le_zero _ h)
    | succ n=>exact ih n (Nat.le_of_succ_le_succ h)
theorem walkGetDPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (n:Nat) :
    p.getVert n=cleanWalkGetD p.support n b := by
  by_cases h:n≤p.length
  · have hb:=supportBoundPA c p n h
    exact (supportGetPA c p n h).trans (congrArg (fun o=>o.getD b) (rotGetSome p.support n hb)).symm
  · have hb:p.support.length≤n:=Eq.mpr (congrArg (fun k=>k≤n) (walkSupportLengthPA (arithC c) p)) (Nat.lt_of_not_ge h)
    exact (walkEndpointPA c p n (Nat.le_of_lt (Nat.lt_of_not_ge h))).trans (congrArg (fun o=>o.getD b) (optNoneCF p.support n hb)).symm
theorem listNonNilPosCF {α:Type u} (l:List α) (h:l≠[]) : 0<l.length := by
  cases l with
  | nil=>exact False.elim (h rfl)
  | cons a l=>exact Nat.zero_lt_succ _
theorem listHeadReadCF {α:Type u} (l:List α) (h:l≠[]) (hp:0<l.length) : l.head h=l.get ⟨0,hp⟩ := by
  cases l with | nil=>exact False.elim (h rfl) | cons a l=>rfl
theorem listLastReadCF {α:Type u} (l:List α) (h:l≠[]) (hp:l.length-1<l.length) : l.getLast h=l.get ⟨l.length-1,hp⟩ := by
  induction l with
  | nil=>exact False.elim (h rfl)
  | cons a l ih=>
    cases l with
    | nil=>rfl
    | cons b l=>exact ih (List.cons_ne_nil b l) (Nat.lt_of_succ_lt_succ hp)
theorem walkHeadSupportPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) :
    p.support.head (walkSupportNonNilPA c p)=a :=
  (listHeadReadCF _ _ (supportBoundPA c p 0 (Nat.zero_le _))).trans ((supportGetPA c p 0 (Nat.zero_le _)).symm.trans p.getVert_zero)
theorem walkLastSupportPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) :
    p.support.getLast (walkSupportNonNilPA c p)=b := by
  have hn:0<p.support.length:=supportBoundPA c p 0 (Nat.zero_le _)
  have he:p.support.length-1=p.length:=(congrArg (fun n=>n-1) (walkSupportLengthPA (arithC c) p)).trans (subSuccPA c p.length 0)
  exact (listLastReadCF _ _ (predLtPA c p.support.length hn)).trans ((supportReverseGetPA c p _ _).trans ((congrArg p.getVert he).trans (walkEndpointPA c p p.length (Nat.le_refl _))))
theorem dartsNonNilToWalkPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} (h:p.darts≠[]) : ¬p.Nil :=
  fun hn=>h ((walkDartsEmptyPA c).mpr hn)
theorem walkToDartsNonNilPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} (h:¬p.Nil) : p.darts≠[] :=
  fun hn=>h ((walkDartsEmptyPA c).mp hn)
theorem edgesNonNilToWalkPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} (h:p.edges≠[]) : ¬p.Nil :=
  fun hn=>h ((walkEdgesEmptyPA c).mpr hn)
theorem walkToEdgesNonNilPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} (h:¬p.Nil) : p.edges≠[] :=
  fun hn=>h ((walkEdgesEmptyPA c).mp hn)
theorem walkHeadDartPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (h:p.darts≠[]) :
    p.darts.head h=firstDartCF c p (dartsNonNilToWalkPA c h) :=
  (listHeadReadCF _ _ (listNonNilPosCF p.darts h)).trans (firstDartReadPA c p (dartsNonNilToWalkPA c h) (listNonNilPosCF p.darts h)).symm
theorem walkLastDartPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (h:p.darts≠[]) :
    p.darts.getLast h=lastDartCF c p (dartsNonNilToWalkPA c h) :=
  (listLastReadCF _ _ (predLtPA c p.darts.length (listNonNilPosCF p.darts h))).trans (lastDartReadPA c p (dartsNonNilToWalkPA c h) (listNonNilPosCF p.darts h)).symm
theorem walkFirstEdgeReadPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (h:0<p.edges.length) :
    p.edges.get ⟨0,h⟩=s(a,p.snd) :=
  (edgeGetPA c p 0 h).trans (congrArg (fun v=>s(v,p.snd)) p.getVert_zero)
theorem walkLastEdgeReadPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (h:0<p.edges.length) :
    p.edges.get ⟨p.edges.length-1,predLtPA c p.edges.length h⟩=s(p.penultimate,b) := by
  have e:p.edges.length-1=p.length-1:=congrArg (fun n=>n-1) (walkEdgesLengthPA (arithC c) p)
  have e':p.edges.length-1+1=p.length:=(predAddOnePA c p.edges.length h).trans (walkEdgesLengthPA (arithC c) p)
  exact (edgeGetPA c p _ (predLtPA c p.edges.length h)).trans
    ((congrArg (fun v=>s(v,p.getVert (p.edges.length-1+1))) (congrArg p.getVert e)).trans
      (congrArg (fun v=>s(p.penultimate,v)) ((congrArg p.getVert e').trans (walkEndpointPA c p p.length (Nat.le_refl _)))))
theorem walkHeadEdgePA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (h:p.edges≠[]) :
    p.edges.head h=s(a,p.snd) :=
  (listHeadReadCF _ _ (listNonNilPosCF p.edges h)).trans (walkFirstEdgeReadPA c p (listNonNilPosCF p.edges h))
theorem walkLastEdgePA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (h:p.edges≠[]) :
    p.edges.getLast h=s(p.penultimate,b) :=
  (listLastReadCF _ _ (predLtPA c p.edges.length (listNonNilPosCF p.edges h))).trans (walkLastEdgeReadPA c p (listNonNilPosCF p.edges h))
theorem walkFirstEdgeMemPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (h:¬p.Nil) :
    s(a,p.snd)∈p.edges := by
  have hp:0<p.edges.length:=listNonNilPosCF _ (walkToEdgesNonNilPA c h)
  exact Eq.mp (congrArg (fun e=>e∈p.edges) (walkFirstEdgeReadPA c p hp)) (getMemCF p.edges 0 hp)
theorem walkLastEdgeMemPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (h:¬p.Nil) :
    s(p.penultimate,b)∈p.edges := by
  have hp:0<p.edges.length:=listNonNilPosCF _ (walkToEdgesNonNilPA c h)
  exact Eq.mp (congrArg (fun e=>e∈p.edges) (walkLastEdgeReadPA c p hp)) (getMemCF p.edges _ (predLtPA c p.edges.length hp))
end Peanlib.WalkEndsFinite
