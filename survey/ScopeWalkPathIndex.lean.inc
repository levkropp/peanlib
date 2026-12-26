namespace Peanlib.WalkPathIndex
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkSupportTake Peanlib.WalkNilIndex Peanlib.WalkFind Peanlib.WalkFindConsequences Peanlib.WalkMapFinite
universe u v
abbrev Cert := Peanlib.WalkFind.Cert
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
theorem pathIndexInjPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} (hp:p.IsPath)
    (i j:Nat) (hi:i≤p.length) (hj:j≤p.length) (e:p.getVert i=p.getVert j) : i=j :=
  nodupGetInjCF p.support hp.support_nodup i j (supportBoundPA (walkC c) p i hi) (supportBoundPA (walkC c) p j hj)
    ((supportGetPA (walkC c) p i hi).symm.trans (e.trans (supportGetPA (walkC c) p j hj)))
theorem pathStartPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} (hp:p.IsPath)
    (i:Nat) (hi:i≤p.length) : p.getVert i=a↔i=0 :=
  ⟨fun e=>pathIndexInjPA c hp i 0 hi (Nat.zero_le _) (e.trans p.getVert_zero.symm),
    fun e=>e.symm ▸ p.getVert_zero⟩
theorem pathEndPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} (hp:p.IsPath)
    (i:Nat) (hi:i≤p.length) : p.getVert i=b↔i=p.length :=
  ⟨fun e=>pathIndexInjPA c hp i p.length hi (Nat.le_refl _) (e.trans (walkEndpointPA (walkC c) p p.length (Nat.le_refl _)).symm),
    fun e=>e.symm ▸ walkEndpointPA (walkC c) p p.length (Nat.le_refl _)⟩
theorem nilPathCF {V:Type u} {G:SimpleGraph V} {a:V} : (Walk.nil:G.Walk a a).IsPath :=
  ⟨⟨List.Pairwise.nil⟩,List.Pairwise.cons (fun _ h=>nomatch h) List.Pairwise.nil⟩
theorem pathClosedNilPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a:V} {p:G.Walk a a} (hp:p.IsPath) : p.Nil :=
  (lenNilCF p).mp ((pathStartPA c hp p.length (Nat.le_refl _)).mp (walkEndpointPA (walkC c) p p.length (Nat.le_refl _)))
theorem pathNilIffPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} (hp:p.IsPath) : p.Nil↔a=b :=
  ⟨fun h=>by cases h;rfl,fun e=>by cases e;exact pathClosedNilPA c hp⟩
theorem pathStartNonNilPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} (hp:p.IsPath) (hn:¬p.Nil) (i:Nat) :
    p.getVert i=a↔i=0 := by
  cases Nat.le_total i p.length with
  | inl hi=>exact pathStartPA c hp i hi
  | inr hi=>
    constructor
    · intro e
      exact False.elim (hn ((pathNilIffPA c hp).mpr (e.symm.trans (walkEndpointPA (walkC c) p i hi))))
    · intro e;exact e.symm ▸ p.getVert_zero
theorem pathEndNotTakePA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b x:V} {p:G.Walk a b}
    (hp:p.IsPath) (h:x∈p.support) (hne:b≠x) : b∉(takeUntilCF p x h).support := by
  intro hb
  obtain ⟨i,e,hi⟩:=(memSupportGetVertWitnessPA c (takeUntilCF p x h)).mp hb
  have hh:p.getVert i=b:=(takeVertPA c p x h i hi).symm.trans e
  have hlt:(takeUntilCF p x h).length<p.length:=takeLenLtPA c p x h (fun eq=>hne eq.symm)
  have he: i=p.length:=(pathEndPA c hp i (Nat.le_trans hi (Nat.le_of_lt hlt))).mp hh
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Eq.mp (congrArg (fun n=>n≤(takeUntilCF p x h).length) he) hi) hlt)
theorem pathMapSupportInjPA (c:Cert) {V:Type u} {W:Type v} {G:SimpleGraph V} {H:SimpleGraph W} {a b:V}
    {p:G.Walk a b} {f:G→g H} (hp:(p.map f).IsPath) :
    Set.InjOn f {w|w∈p.support} := by
  intro x hx y hy e
  obtain ⟨i,ei,hi⟩:=(memSupportGetVertWitnessPA c p).mp hx
  obtain ⟨j,ej,hj⟩:=(memSupportGetVertWitnessPA c p).mp hy
  have ei':(p.map f).getVert i=f x:=(mapVertPA (walkC c) f p i).trans (congrArg f ei)
  have ej':(p.map f).getVert j=f y:=(mapVertPA (walkC c) f p j).trans (congrArg f ej)
  have hh:=pathIndexInjPA c hp i j (Eq.mpr (congrArg (fun n=>i≤n) (walkMapLenPA (walkC c) f p)) hi)
    (Eq.mpr (congrArg (fun n=>j≤n) (walkMapLenPA (walkC c) f p)) hj) (ei'.trans (e.trans ej'.symm))
  exact ei.symm.trans ((congrArg p.getVert hh).trans ej)
end Peanlib.WalkPathIndex
