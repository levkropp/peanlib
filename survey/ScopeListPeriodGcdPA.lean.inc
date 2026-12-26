namespace Peanlib.ScopeListSum
universe u
-- Floyd–Warshall reachability on arithmetic indices, not on the list carrier.
-- The intermediate vertices of reach k are all strictly below k.
abbrev periodEdge (p q i j:Nat) : Prop := i=j ∨ i+p=j ∨ j+p=i ∨ i+q=j ∨ j+q=i
def periodReach (p q:Nat) : Nat → Nat → Nat → Prop
  | 0,i,j=>periodEdge p q i j
  | k+1,i,j=>periodReach p q k i j ∨ (periodReach p q k i k ∧ periodReach p q k k j)
def periodReachDec (p q:Nat) : (k i j:Nat) → Decidable (periodReach p q k i j)
  | 0,i,j=>inferInstanceAs (Decidable (periodEdge p q i j))
  | k+1,i,j=>@instDecidableOr _ _ (periodReachDec p q k i j)
      (@instDecidableAnd _ _ (periodReachDec p q k i k) (periodReachDec p q k k j))
theorem periodReachBase (p q k i j:Nat) (h:periodEdge p q i j) : periodReach p q k i j := by
  induction k with
  | zero=>exact h
  | succ k ih=>exact Or.inl ih
theorem periodReachSym (p q k i j:Nat) (h:periodReach p q k i j) : periodReach p q k j i := by
  induction k generalizing i j with
  | zero=>
    change periodEdge p q i j at h
    change periodEdge p q j i
    cases h with
    | inl e=>exact Or.inl e.symm
    | inr h=>cases h with
      | inl e=>exact Or.inr (Or.inr (Or.inl e))
      | inr h=>cases h with
        | inl e=>exact Or.inr (Or.inl e)
        | inr h=>cases h with
          | inl e=>exact Or.inr (Or.inr (Or.inr (Or.inr e)))
          | inr e=>exact Or.inr (Or.inr (Or.inr (Or.inl e)))
  | succ k ih=>
    cases h with
    | inl h=>exact Or.inl (ih i j h)
    | inr h=>exact Or.inr ⟨ih k j h.2,ih i k h.1⟩
-- A vertex already admitted to the Floyd–Warshall table may join paths.
theorem periodReachTrans (p q k i j x:Nat) (hx:x<k) (h:periodReach p q k i x) (g:periodReach p q k x j) :
    periodReach p q k i j := by
  induction k generalizing i j x with
  | zero=>exact False.elim (Nat.not_lt_zero _ hx)
  | succ k ih=>
    by_cases e:x=k
    · subst x
      have h':periodReach p q k i k:=h.elim id (fun h=>h.1)
      have g':periodReach p q k k j:=g.elim id (fun h=>h.2)
      exact Or.inr ⟨h',g'⟩
    · have hx':x<k:=Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hx) e
      cases h with
      | inl h=>cases g with
        | inl g=>exact Or.inl (ih i j x hx' h g)
        | inr g=>exact Or.inr ⟨ih i k x hx' h g.1,g.2⟩
      | inr h=>cases g with
        | inl g=>exact Or.inr ⟨h.1,ih k j x hx' h.2 g⟩
        | inr g=>exact Or.inr ⟨h.1,g.2⟩
def periodMark (p q n start i:Nat) : Nat :=
  @ite Nat (periodReach p q n start i) (periodReachDec p q n start i) 1 0
theorem periodMarkStart (p q n i:Nat) : periodMark p q n i i=1 :=
  @if_pos (periodReach p q n i i) (periodReachDec p q n i i) (periodReachBase p q n i i (Or.inl rfl)) Nat 1 0
theorem periodMarkEdge (p q n start i j:Nat) (hi:i<n) (hj:j<n) (edge:periodEdge p q i j) :
    periodMark p q n start i=periodMark p q n start j := by
  have h:=periodReachBase p q n i j edge
  have hrev:=periodReachSym p q n i j h
  letI : Decidable (periodReach p q n start i):=periodReachDec p q n start i
  letI : Decidable (periodReach p q n start j):=periodReachDec p q n start j
  by_cases hi':periodReach p q n start i
  · have hj':periodReach p q n start j:=periodReachTrans p q n start j i hi hi' h
    unfold periodMark
    exact (@if_pos _ (periodReachDec p q n start i) hi' Nat 1 0).trans (@if_pos _ (periodReachDec p q n start j) hj' Nat 1 0).symm
  · have hj':¬periodReach p q n start j:=fun h'=>hi' (periodReachTrans p q n start i j hj h' hrev)
    unfold periodMark
    exact (@if_neg _ (periodReachDec p q n start i) hi' Nat 1 0).trans (@if_neg _ (periodReachDec p q n start j) hj' Nat 1 0).symm
theorem periodMarkTrue (p q n start i:Nat) (h:periodMark p q n start i=1) : periodReach p q n start i := by
  letI : Decidable (periodReach p q n start i):=periodReachDec p q n start i
  by_cases e:periodReach p q n start i
  · exact e
  · have hz:=@if_neg _ (periodReachDec p q n start i) e Nat 1 0
    exact False.elim (Nat.noConfusion (hz.symm.trans h))

-- The exact negative PA formula supplied by scope_list_period_gcd_full.
abbrev PeriodCellEq (a b i j:Nat) : Prop := ∀ x:Nat,NPair (Cell a b i x→Cell a b j x) (Cell a b j x→Cell a b i x)
abbrev PeriodCellWindow (a b o n p:Nat) : Prop := ∀ i:Nat,NLt ((o+i)+p) n→PeriodCellEq a b (o+i) ((o+i)+p)
abbrev PeriodDvd (p q:Nat) : Prop := NEx (fun k=>p*k=q)
abbrev PeriodGcd (p q g:Nat) : Prop := NPair (PeriodDvd g p) (NPair (PeriodDvd g q) (∀ d:Nat,PeriodDvd d p→PeriodDvd d q→PeriodDvd d g))
abbrev PeriodFullLaw := ∀ a b o n p q g:Nat,PeriodGcd p q g→NLe ((o+p)+q) (n+g)→PeriodCellWindow a b o n p→PeriodCellWindow a b o n q→PeriodCellWindow a b o n g
theorem periodCellForward {a b i j x:Nat} (h:PeriodCellEq a b i j) (ha:Cell a b i x) : Cell a b j x := by
  intro no
  exact h x (fun f _=>f ha no)
theorem periodMarkWindow (a b n p q start s:Nat) (mark:Table a b n (periodMark p q n start)) (hs:s=p ∨ s=q) :
    PeriodCellWindow a b 0 n s := by
  intro i hi x no
  have hj:i+s<n:=by
    have ht:=(nLtIff _ _).mp hi
    rw [Nat.zero_add] at ht
    exact ht
  have hi':i<n:=Nat.lt_of_le_of_lt (Nat.le_add_right i s) hj
  have he:periodEdge p q (0+i) ((0+i)+s):=by
    cases hs with
    | inl e=>subst s;exact Or.inr (Or.inl rfl)
    | inr e=>subst s;exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have hi0:NLt (0+i) n:=by rw [Nat.zero_add];exact (nLtIff _ _).mpr hi'
  have hm:=periodMarkEdge p q n start (0+i) ((0+i)+s) ((nLtIff _ _).mp hi0) ((nLtIff _ _).mp hi) he
  apply no
  · intro h
    exact ((cellUnique h (mark (0+i) hi0)).trans hm).symm ▸ mark ((0+i)+s) hi
  · intro h
    exact ((cellUnique h (mark ((0+i)+s) hi)).trans hm.symm).symm ▸ mark (0+i) hi0
theorem periodGcdMarkPA (app:AppendLaw) (law:PeriodFullLaw) (p q n i:Nat) (hi:i+p.gcd q<n) (hlen:p+q-p.gcd q≤n) :
    periodReach p q n i (i+p.gcd q) := by
  letI : Decidable (periodReach p q n i (i+p.gcd q)):=periodReachDec p q n i (i+p.gcd q)
  apply Decidable.byContradiction
  intro no
  have hbound:p+q≤n+p.gcd q:=by
    by_cases h:p.gcd q≤p+q
    · have he:p.gcd q+(p+q-p.gcd q)=p+q:=addSub h
      exact Nat.le_trans (Nat.le_of_eq he.symm) (Nat.le_trans (Nat.add_le_add_left hlen _) (Nat.le_of_eq (Nat.add_comm _ _)))
    · exact Nat.le_trans (Nat.le_of_lt (Nat.lt_of_not_ge h)) (Nat.le_add_left _ _)
  have pg:PeriodGcd p q (p.gcd q):=(Peanlib.Compare.nGcdIff p q (p.gcd q)).mpr rfl
  apply tableExists app (periodMark p q n i) n
  intro a ha
  apply ha
  intro b mark
  have hb:NLt ((0+i)+p.gcd q) n:=by rw [Nat.zero_add];exact (nLtIff _ _).mpr hi
  have hfirst:NLt (0+i) n:=by rw [Nat.zero_add];exact (nLtIff _ _).mpr (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hi)
  have per:=law a b 0 n p q (p.gcd q) pg ((nLeIff _ _).mpr (by rw [Nat.zero_add];exact hbound)) (periodMarkWindow a b n p q i p mark (Or.inl rfl)) (periodMarkWindow a b n p q i q mark (Or.inr rfl))
  have hmark:Cell a b (0+i) 1:=by rw [Nat.zero_add];exact periodMarkStart p q n i ▸ mark i ((nLtIff _ _).mpr (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hi))
  have hf:=periodCellForward (per i hb) hmark
  have he:periodMark p q n i (i+p.gcd q)=1:=by
    rw [Nat.zero_add] at hf
    exact cellUnique (mark (i+p.gcd q) ((nLtIff _ _).mpr hi)) hf
  exact no (periodMarkTrue p q n i _ he)
-- Native arbitrary α equality follows positively from the finite arithmetic
-- relation, rather than from stability/double-negation elimination on α.
theorem periodReachReads {α:Type u} (w:List α) (p q k:Nat) (hk:k≤w.length)
    (hp:∀ i:Nat,i+p<w.length→w.rotGetOpt i=w.rotGetOpt (i+p)) (hq:∀ i:Nat,i+q<w.length→w.rotGetOpt i=w.rotGetOpt (i+q))
    (i j:Nat) (hi:i<w.length) (hj:j<w.length) (h:periodReach p q k i j) : w.rotGetOpt i=w.rotGetOpt j := by
  induction k generalizing i j with
  | zero=>
    change periodEdge p q i j at h
    cases h with
    | inl e=>exact congrArg w.rotGetOpt e
    | inr h=>cases h with
      | inl e=>exact (hp i (e.symm ▸ hj)).trans (congrArg w.rotGetOpt e)
      | inr h=>cases h with
        | inl e=>exact ((hp j (e.symm ▸ hi)).trans (congrArg w.rotGetOpt e)).symm
        | inr h=>cases h with
          | inl e=>exact (hq i (e.symm ▸ hj)).trans (congrArg w.rotGetOpt e)
          | inr e=>exact ((hq j (e.symm ▸ hi)).trans (congrArg w.rotGetOpt e)).symm
  | succ k ih=>
    have hk':k<w.length:=Nat.lt_of_succ_le hk
    have hkl:k≤w.length:=Nat.le_of_lt hk'
    cases h with
    | inl h=>exact ih hkl i j hi hj h
    | inr h=>exact (ih hkl i k hi hk' h.1).trans (ih hkl k j hk' hj h.2)
theorem periodGcdFromPA {α:Type u} (app:AppendLaw) (law:PeriodFullLaw) (p q:Nat) (w:List α) (hp:w.HasPeriod p) (hq:w.HasPeriod q) (hlen:p+q-p.gcd q≤w.length) : w.HasPeriod (p.gcd q) := by
  have shift:VecShift:=fun n i h=>(nLtIff _ _).mpr (Nat.succ_le_succ ((nLtIff _ _).mp h))
  have unshift:VecUnshift:=fun n i h=>(nLtIff _ _).mpr (Nat.le_of_succ_le_succ ((nLtIff _ _).mp h))
  have zero:VecZero:=fun n=>(nLtIff _ _).mpr (Nat.zero_lt_succ n)
  apply (periodIndexPA shift unshift zero w (p.gcd q)).mpr
  intro i hi
  have reach:=periodGcdMarkPA app law p q w.length i hi hlen
  exact periodReachReads w p q w.length (Nat.le_refl _) ((periodIndexPA shift unshift zero w p).mp hp) ((periodIndexPA shift unshift zero w q).mp hq) i (i+p.gcd q) (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hi) hi reach
end Peanlib.ScopeListSum
