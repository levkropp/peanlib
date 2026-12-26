namespace Peanlib.WalkSupport
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.FunctionIterate
universe u
abbrev Cert := Peanlib.WalkIndex.Cert
theorem supportBoundPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) (h:n≤p.length) :
    n<p.support.length := by
  rw [walkSupportLengthPA (arithC c) p]
  exact Nat.succ_le_succ h
theorem supportGetPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) (h:n≤p.length) :
    p.getVert n=p.support.get ⟨n,supportBoundPA c p n h⟩ := by
  induction p generalizing n with
  | nil=>
    cases n with
    | zero=>rfl
    | succ n=>exact False.elim (Nat.not_succ_le_zero n h)
  | cons adj p ih=>
    cases n with
    | zero=>rfl
    | succ n=>exact ih n (Nat.le_of_succ_le_succ h)
theorem supportReverseGetPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) (h:n<p.support.length) :
    p.support.get ⟨n,h⟩=p.getVert n := by
  rw [walkSupportLengthPA (arithC c) p] at h
  exact (supportGetPA c p n (Nat.le_of_lt_succ h)).symm
theorem getMemCF {α:Type u} (l:List α) (n:Nat) (h:n<l.length) : l.get ⟨n,h⟩∈l := by
  induction l generalizing n with
  | nil=>exact False.elim (Nat.not_lt_zero n h)
  | cons a l ih=>
    cases n with
    | zero=>exact List.Mem.head _
    | succ n=>exact List.Mem.tail _ (ih n (Nat.lt_of_succ_lt_succ h))
theorem getVertMemPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) :
    p.getVert n∈p.support := by
  cases Nat.le_total n p.length with
  | inl h=>
    rw [supportGetPA c p n h]
    exact getMemCF p.support n (supportBoundPA c p n h)
  | inr h=>
    have e:=walkEndpointPA c p n h
    have e':p.getVert p.length=v:=walkEndpointPA c p p.length (Nat.le_refl _)
    have hm:p.getVert p.length∈p.support:=(supportGetPA c p p.length (Nat.le_refl _)).symm ▸ getMemCF p.support p.length (supportBoundPA c p p.length (Nat.le_refl _))
    exact Eq.mpr (congrArg (fun x=>x∈p.support) (e.trans e'.symm)) hm
theorem getVertConsPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v w:V} (p:G.Walk v w) (h:G.Adj u v) (n:Nat) (hn:n≠0) :
    (Walk.cons h p).getVert n=p.getVert (n-1) := by
  cases n with
  | zero=>exact False.elim (hn rfl)
  | succ n=>exact congrArg p.getVert ((subSuccPA c n 0).trans (Nat.sub_zero n)).symm
theorem firstAdjCF {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (h:p.length≠0) :
    G.Adj (p.getVert 0) (p.getVert 1) := by
  cases p with
  | nil=>exact False.elim (h rfl)
  | cons e p=>cases p <;> exact e
theorem getVertAdjPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (i:Nat) (h:i<p.length) :
    G.Adj (p.getVert i) (p.getVert (i+1)) := by
  let q:=p.drop i
  have hn:q.length≠0:=by
    intro eq
    have uz:p.length-i=0:=(walkDropLenPA c p i).symm.trans eq
    have e:=itSubAddPA (subC c) (Nat.le_of_lt h)
    rw [uz,addZero (arithC c)] at e
    exact (Nat.ne_of_lt h) e
  have he:=firstAdjCF q hn
  have h0:=walkDropVertPA c p i 0
  have h1:=walkDropVertPA c p i 1
  rw [addZero (arithC c) i] at h0
  exact h0 ▸ h1 ▸ he
theorem leftAppendVertPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v w:V} (p:G.Walk u v) (q:G.Walk v w) (i:Nat) :
    (p.append q).getVert i=if i≤p.length then p.getVert i else q.getVert (i-p.length) := by
  rw [walkAppendVertPA c p q i]
  by_cases h:i<p.length
  · rw [if_pos h,if_pos (Nat.le_of_lt h)]
  · rw [if_neg h]
    by_cases h':i≤p.length
    · rw [if_pos h']
      have he:=Nat.le_antisymm h' (Nat.le_of_not_gt h)
      subst i
      rw [itSubZeroPA (subC c) (Nat.le_refl _)]
      exact (q.getVert_zero).trans (walkEndpointPA c p p.length (Nat.le_refl _)).symm
    · rw [if_neg h']
end Peanlib.WalkSupport
