namespace Peanlib.TapeHalfRead
open Turing Peanlib.TapeBlank Peanlib.StreamTake Peanlib.StreamTakeFurther Peanlib.ScopeListSum
universe u
theorem getRepPA (c:Cert) {α:Type u} (a:α) (n i:Nat) (h:i<n) : (List.replicate n a).rotGetOpt i=some a := by
  induction n generalizing i with
  | zero=>exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih=>
    cases i with
    | zero=>rfl
    | succ i=>exact ih i ((nLtIff _ _).mp (Peanlib.SeqPrefix.sUnshift (pc c) n i ((nLtIff _ _).mpr h)))
theorem getRepDefaultPA (c:Cert) {α:Type u} (a:α) (n i:Nat) : cleanGetD (List.replicate n a) i a=a := by
  unfold cleanGetD
  by_cases h:i<n
  · rw [getRepPA c a n i h];rfl
  · have hl:(List.replicate n a).length≤i:=(repLenPA c a n).symm ▸ Nat.le_of_not_gt h
    rw [getDNonePA (Peanlib.SeqPrefix.sLEUnshift (pc c)) _ i hl];rfl
theorem extendReadPA (c:Cert) {α:Type u} [Inhabited α] (l:List α) (n i:Nat) :
    cleanGetI l i=cleanGetI (l++List.replicate n default) i := by
  by_cases h:i<l.length
  · unfold cleanGetI cleanGetD
    rw [rotGetAppendLeft l (List.replicate n default) i h]
  · obtain ⟨k,e⟩:=leAddWitnessCF (Nat.le_of_not_gt h)
    have he:=getDNonePA (Peanlib.SeqPrefix.sLEUnshift (pc c)) l i (Nat.le_of_not_gt h)
    unfold cleanGetI cleanGetD
    rw [he,e,rotGetAppendAt]
    exact (getRepDefaultPA c default n k).symm
theorem relatedReadPA (c:Cert) {α:Type u} [Inhabited α] {l r:List α} (h:BlankRel l r) (i:Nat) : cleanGetI l i=cleanGetI r i := by
  rcases h with ⟨n,e⟩|⟨n,e⟩
  · rw [e];exact extendReadPA c l n i
  · rw [e];exact (extendReadPA c r n i).symm
theorem headReadCF {α:Type u} [Inhabited α] (l:List α) : cleanGetI l 0=l.headI := by cases l <;> rfl
@[instance_reducible] def setoidCF (c:Cert) (α:Type u) [Inhabited α] : Setoid (List α) :=
  ⟨@BlankRel α _,blankEquivPA c α⟩
abbrev BlankCF (c:Cert) (α:Type u) [Inhabited α] := Quotient (setoidCF c α)
def nthCF (c:Cert) {α:Type u} [Inhabited α] (q:BlankCF c α) (i:Nat) : α :=
  Quotient.liftOn q (fun l=>cleanGetI l i) (fun _l _r h=>relatedReadPA c h i)
def headCF (c:Cert) {α:Type u} [Inhabited α] (q:BlankCF c α) : α :=
  Quotient.liftOn q List.headI (fun l r h=>(headReadCF l).symm.trans ((relatedReadPA c h 0).trans (headReadCF r)))
theorem nthZeroPA (c:Cert) {α:Type u} [Inhabited α] (q:BlankCF c α) : nthCF c q 0=headCF c q := by
  induction q using Quotient.inductionOn with
  | _ l=>exact headReadCF l
end Peanlib.TapeHalfRead
