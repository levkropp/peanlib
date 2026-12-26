namespace Peanlib.WalkBypass
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkSupportTake Peanlib.WalkAppendLists Peanlib.WalkAppendDarts Peanlib.WalkDropLists Peanlib.WalkFind Peanlib.WalkFindConsequences Peanlib.WalkFindLists Peanlib.WalkDecompose Peanlib.WalkSupportRelations Peanlib.ScopeListSum
open List
abbrev Cert := Peanlib.WalkFind.Cert

theorem elemMemCF {α:Type u} [DecidableEq α] (a:α) (l:List α) :
    @List.elem α instBEqOfDecidableEq a l=true↔a∈l := by
  induction l with
  | nil=>constructor <;> intro h <;> nomatch h
  | cons b l ih=>
    change (match decide (a=b) with | true=>true | false=>@List.elem α instBEqOfDecidableEq a l)=true ↔ a∈b::l
    by_cases h:a=b
    · rw [decide_eq_true h]
      constructor
      · intro _
        exact h.symm ▸ List.Mem.head l
      · intro _
        rfl
    · rw [decide_eq_false h]
      constructor
      · intro h'
        exact List.Mem.tail b (ih.mp h')
      · intro h'
        exact ih.mpr (memTailNeCF h' (fun e=>h e.symm))

def decMemCF {α:Type u} [DecidableEq α] (a:α) (l:List α) : Decidable (a∈l) :=
  decidable_of_decidable_of_iff (elemMemCF a l)

def bypassCF {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V} : G.Walk a b→G.Walk a b
  | .nil=>.nil
  | @Walk.cons _ _ a _ _ e p=>
    let q:=bypassCF p
    letI : Decidable (a∈q.support):=decMemCF a q.support
    if h:a∈q.support then dropUntilCF q a h else Walk.cons e q

def cycleBypassCF {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a:V} : G.Walk a a→G.Walk a a
  | .nil=>.nil
  | .cons e p=>.cons e (bypassCF p)

theorem suffixSublistCF {α:Type u} {l r:List α} (h:l<:+r) : l<+r := by
  obtain ⟨p,e⟩:=h
  subst r
  induction p with
  | nil=>exact List.Sublist.refl _
  | cons a p ih=>exact List.Sublist.cons a ih

theorem bypassSupportPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V} (p:G.Walk a b) :
    (bypassCF p).support<+p.support := by
  induction p with
  | nil=>exact List.Sublist.refl _
  | @cons a d b e p ih=>
    rw [bypassCF]
    letI : Decidable (a∈(bypassCF p).support):=decMemCF a (bypassCF p).support
    by_cases h:a∈(bypassCF p).support
    · rw [dif_pos h]
      exact List.Sublist.cons a ((suffixSublistCF (supportDropSuffixPA c (bypassCF p) a h)).trans ih)
    · rw [dif_neg h]
      exact List.Sublist.cons_cons a ih

theorem bypassDartsPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V} (p:G.Walk a b) :
    (bypassCF p).darts<+p.darts := by
  induction p with
  | nil=>exact List.Sublist.refl _
  | @cons a d b e p ih=>
    rw [bypassCF]
    letI : Decidable (a∈(bypassCF p).support):=decMemCF a (bypassCF p).support
    by_cases h:a∈(bypassCF p).support
    · rw [dif_pos h]
      exact List.Sublist.cons _ ((suffixSublistCF (dartsDropSuffixPA c (bypassCF p) a h)).trans ih)
    · rw [dif_neg h]
      exact List.Sublist.cons_cons _ ih

theorem bypassEdgesPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V} (p:G.Walk a b) :
    (bypassCF p).edges<+p.edges := by
  induction p with
  | nil=>exact List.Sublist.refl _
  | @cons a d b e p ih=>
    rw [bypassCF]
    letI : Decidable (a∈(bypassCF p).support):=decMemCF a (bypassCF p).support
    by_cases h:a∈(bypassCF p).support
    · rw [dif_pos h]
      exact List.Sublist.cons _ ((suffixSublistCF (edgesDropSuffixPA c (bypassCF p) a h)).trans ih)
    · rw [dif_neg h]
      exact List.Sublist.cons_cons _ ih

theorem bypassLenPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V} (p:G.Walk a b) :
    (bypassCF p).length≤p.length := by
  have hb:=(bypassDartsPA c p).length_le
  rwa [walkDartsLengthPA (arithC (walkC c)),walkDartsLengthPA (arithC (walkC c))] at hb

theorem bypassEqLenPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V} (p:G.Walk a b)
    (h:p.length≤(bypassCF p).length) : bypassCF p=p := by
  apply walkExtSupportPA (walkC c)
  apply (bypassSupportPA c p).eq_of_length_le
  rw [walkSupportLengthPA (arithC (walkC c)),walkSupportLengthPA (arithC (walkC c))]
  exact Nat.succ_le_succ h

theorem bypassNoDeleteLenPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V} (p:G.Walk a b)
    (h:p.support.Nodup) : (bypassCF p).length=p.length := by
  induction p with
  | nil=>rfl
  | @cons a d b e p ih=>
    have h':a∉p.support∧p.support.Nodup:=by
      cases h with | cons hd ht=>exact ⟨fun hm=>hd _ hm rfl,ht⟩
    have hm:a∉(bypassCF p).support:=fun hm=>h'.1 ((bypassSupportPA c p).subset hm)
    rw [bypassCF,dif_neg hm]
    exact congrArg Nat.succ (ih h'.2)

theorem bypassFixedPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V} {p:G.Walk a b}
    (h:p.IsPath) : bypassCF p=p :=
  bypassEqLenPA c p (Nat.le_of_eq (bypassNoDeleteLenPA c p h.support_nodup).symm)

theorem cycleSupportPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a:V} (p:G.Walk a a) :
    (cycleBypassCF p).support<+p.support := by
  cases p with
  | nil=>exact List.Sublist.refl _
  | cons e p=>exact List.Sublist.cons_cons _ (bypassSupportPA c p)

theorem cycleDartsPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a:V} (p:G.Walk a a) :
    (cycleBypassCF p).darts<+p.darts := by
  cases p with
  | nil=>exact List.Sublist.refl _
  | cons e p=>exact List.Sublist.cons_cons _ (bypassDartsPA c p)

theorem cycleEdgesPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a:V} (p:G.Walk a a) :
    (cycleBypassCF p).edges<+p.edges := by
  cases p with
  | nil=>exact List.Sublist.refl _
  | cons e p=>exact List.Sublist.cons_cons _ (bypassEdgesPA c p)

theorem cycleLenPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a:V} (p:G.Walk a a) :
    (cycleBypassCF p).length≤p.length := by
  have hb:=(cycleDartsPA c p).length_le
  rwa [walkDartsLengthPA (arithC (walkC c)),walkDartsLengthPA (arithC (walkC c))] at hb
end Peanlib.WalkBypass
