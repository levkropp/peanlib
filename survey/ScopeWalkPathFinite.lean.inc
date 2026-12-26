namespace Peanlib.WalkPathFinite
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkSupportTake Peanlib.WalkDartTake Peanlib.WalkDropLists Peanlib.WalkAppendLists Peanlib.WalkAppendDarts Peanlib.WalkDecompose Peanlib.WalkSupportRelations Peanlib.WalkSubwalkBase Peanlib.WalkSubwalkInfix Peanlib.FunctionIterate
universe u
abbrev Cert := Peanlib.WalkIndex.Cert
theorem nodupAppendCF {α:Type u} (l r:List α) :
    (l++r).Nodup↔l.Nodup∧r.Nodup∧l.Disjoint r := by
  induction l with
  | nil=>exact ⟨fun h=>⟨List.Pairwise.nil,h,fun _ h _=>nomatch h⟩,fun h=>h.2.1⟩
  | cons a l ih=>
    constructor
    · intro h
      cases h with
      | cons hh ht=>
        obtain ⟨hl,hr,d⟩:=ih.mp ht
        refine ⟨List.Pairwise.cons (fun b hb=>hh b ((memAppendCF b l r).mpr (Or.inl hb))) hl,hr,?_⟩
        intro b hb hr'
        cases hb with
        | head=>exact hh a ((memAppendCF a l r).mpr (Or.inr hr')) rfl
        | tail _ hb=>exact d hb hr'
    · intro h
      have d:List.Disjoint l r:=fun _ hl hr=>h.2.2 (List.Mem.tail a hl) hr
      cases h.1 with
      | cons hh hl=>
        apply List.Pairwise.cons _ (ih.mpr ⟨hl,h.2.1,d⟩)
        intro b hb eq
        cases (memAppendCF b l r).mp hb with
        | inl hb=>exact hh b hb eq
        | inr hb=>cases eq;exact h.2.2 (List.Mem.head _) hb
theorem nodupTakeCF {α:Type u} (l:List α) (n:Nat) (h:l.Nodup) : (l.take n).Nodup :=
  ((nodupAppendCF _ _).mp (listTakeDropCF l n ▸ h)).1
theorem nodupDropCF {α:Type u} (l:List α) (n:Nat) (h:l.Nodup) : (l.drop n).Nodup :=
  ((nodupAppendCF _ _).mp (listTakeDropCF l n ▸ h)).2.1
theorem nodupInfixCF {α:Type u} {l r:List α} (h:l<:+:r) (hn:r.Nodup) : l.Nodup := by
  obtain ⟨a,b,e⟩:=h
  have ht:(a++l++b).Nodup:=e ▸ hn
  exact ((nodupAppendCF a l).mp ((nodupAppendCF (a++l) b).mp ht).1).2.1
theorem trailAppendPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} (p:G.Walk a b) (q:G.Walk b d) :
    (p.append q).IsTrail↔p.IsTrail∧q.IsTrail∧p.edges.Disjoint q.edges := by
  have H:=nodupAppendCF p.edges q.edges
  constructor
  · intro h
    obtain ⟨hp,hq,hd⟩:=H.mp (Eq.mp (congrArg List.Nodup (edgesAppendPA c p q)) h.edges_nodup)
    exact ⟨⟨hp⟩,⟨hq⟩,hd⟩
  · intro h
    exact ⟨Eq.mpr (congrArg List.Nodup (edgesAppendPA c p q)) (H.mpr ⟨h.1.edges_nodup,h.2.1.edges_nodup,h.2.2⟩)⟩
theorem pathAppendLeftPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} (p:G.Walk a b) (q:G.Walk b d) (h:(p.append q).IsPath) : p.IsPath :=
  ⟨(trailAppendPA c p q).mp h.isTrail |>.1,
    ((nodupAppendCF _ _).mp (Eq.mp (congrArg List.Nodup (supportAppendPA c p q)) h.support_nodup)).1⟩
theorem pathAppendRightPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} (p:G.Walk a b) (q:G.Walk b d) (h:(p.append q).IsPath) : q.IsPath :=
  ⟨(trailAppendPA c p q).mp h.isTrail |>.2.1,
    ((nodupAppendCF _ _).mp (Eq.mp (congrArg List.Nodup (supportAppendDropLastPA c p q)) h.support_nodup)).2.1⟩
theorem trailSubwalkPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d e:V} {p:G.Walk a b} {q:G.Walk d e}
    (h:p.IsSubwalk q) (hq:q.IsTrail) : p.IsTrail :=
  ⟨nodupInfixCF (edgesInfixOfSubwalkPA c h) hq.edges_nodup⟩
theorem pathSubwalkPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d e:V} {p:G.Walk a b} {q:G.Walk d e}
    (h:p.IsSubwalk q) (hq:q.IsPath) : p.IsPath :=
  ⟨trailSubwalkPA c h hq.isTrail,nodupInfixCF (supportInfixOfSubwalkPA c h) hq.support_nodup⟩
theorem pathTakePA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} (h:p.IsPath) (n:Nat) : (p.take n).IsPath :=
  pathSubwalkPA c (subwalkTakePA c p n) h
theorem pathDropPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} (h:p.IsPath) (n:Nat) : (p.drop n).IsPath :=
  pathSubwalkPA c (subwalkDropPA c p n) h
theorem pathNestedTakePA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} {n k:Nat} (h:(p.take k).IsPath) (hle:n≤k) : (p.take n).IsPath := by
  have he:((p.take k).take n).edges=(p.take n).edges:=
    (edgesTakePA c _ _).trans ((congrArg (fun l=>l.take n) (edgesTakePA c p k)).trans ((nestedTakeLeftCF p.edges k n hle).trans (edgesTakePA c p n).symm))
  have hs:((p.take k).take n).support=(p.take n).support:=
    (supportTakePA c _ _).trans ((congrArg (fun l=>l.take (n+1)) (supportTakePA c p k)).trans ((nestedTakeLeftCF p.support (k+1) (n+1) (Nat.succ_le_succ hle)).trans (supportTakePA c p n).symm))
  have H:=pathTakePA c h n
  exact ⟨⟨Eq.mp (congrArg List.Nodup he) H.isTrail.edges_nodup⟩,Eq.mp (congrArg List.Nodup hs) H.support_nodup⟩
end Peanlib.WalkPathFinite
