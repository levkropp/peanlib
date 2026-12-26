namespace Peanlib.WalkDartIndex
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.FunctionIterate
universe u
abbrev Cert := Peanlib.WalkIndex.Cert
theorem dartsBoundPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) (h:n<p.darts.length) : n<p.length :=
  walkDartsLengthPA (arithC c) p ▸ h
theorem edgesBoundPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) (h:n<p.edges.length) : n<p.length :=
  walkEdgesLengthPA (arithC c) p ▸ h
theorem dartGetPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) (h:n<p.darts.length) :
    p.darts.get ⟨n,h⟩=⟨(p.getVert n,p.getVert (n+1)),getVertAdjPA c p n (dartsBoundPA c p n h)⟩ := by
  induction p generalizing n with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons adj p ih=>
    cases n with
    | zero=>cases p <;> rfl
    | succ n=>
      have hp:n<p.length:=Nat.lt_of_succ_lt_succ (dartsBoundPA c (Walk.cons adj p) (n+1) h)
      exact ih n ((walkDartsLengthPA (arithC c) p).symm ▸ hp)
theorem mapGetCF {α β:Type u} (f:α→β) (l:List α) (n:Nat) (h:n<(l.map f).length) (h':n<l.length) :
    (l.map f).get ⟨n,h⟩=f (l.get ⟨n,h'⟩) := by
  induction l generalizing n with
  | nil=>exact False.elim (Nat.not_lt_zero _ h')
  | cons a l ih=>
    cases n with
    | zero=>rfl
    | succ n=>exact ih n (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ h')
theorem edgeGetPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) (h:n<p.edges.length) :
    p.edges.get ⟨n,h⟩=s(p.getVert n,p.getVert (n+1)) := by
  have hd:n<p.darts.length:=(walkDartsLengthPA (arithC c) p).symm ▸ edgesBoundPA c p n h
  exact (mapGetCF SimpleGraph.Dart.edge p.darts n h hd).trans (congrArg SimpleGraph.Dart.edge (dartGetPA c p n hd))
theorem edgeDartReadPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) (h:n<p.edges.length) (h':n<p.darts.length) :
    p.edges.get ⟨n,h⟩=(p.darts.get ⟨n,h'⟩).edge :=
  (edgeGetPA c p n h).trans (congrArg SimpleGraph.Dart.edge (dartGetPA c p n h')).symm
theorem listMemIndexCF {α:Type u} {l:List α} {a:α} (h:a∈l) : ∃ n,∃ e:n<l.length,l.get ⟨n,e⟩=a := by
  induction h with
  | head l=>exact ⟨0,Nat.zero_lt_succ _,rfl⟩
  | tail b h ih=>obtain ⟨n,e,he⟩:=ih;exact ⟨n+1,Nat.succ_lt_succ e,he⟩
theorem memEdgeIndexPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v x y:V} (p:G.Walk u v) :
    s(x,y)∈p.edges↔∃ n,n<p.length∧s(p.getVert n,p.getVert (n+1))=s(x,y) := by
  constructor
  · intro h
    obtain ⟨i,hi,e⟩:=listMemIndexCF h
    exact ⟨i,edgesBoundPA c p i hi,(edgeGetPA c p i hi).symm.trans e⟩
  · intro h
    obtain ⟨i,hi,e⟩:=h
    have he:i<p.edges.length:=(walkEdgesLengthPA (arithC c) p).symm ▸ hi
    exact ((edgeGetPA c p i he).trans e) ▸ getMemCF p.edges i he
end Peanlib.WalkDartIndex
