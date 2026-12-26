namespace Peanlib.ScopeListSum
universe u
def _root_.List.rotGetOpt {α:Type u} : List α→Nat→Option α
  | [], _=>none
  | a::_,0=>some a
  | _::l,i+1=>List.rotGetOpt l i

theorem sortRangeLoopLen (n:Nat) (acc:List Nat) : (List.range.loop n acc).length=n+acc.length := by
  induction n generalizing acc with
  | zero=>exact (Nat.zero_add _).symm
  | succ n ih=>exact (ih (n::acc)).trans ((Nat.add_succ n acc.length).trans (Nat.succ_add n acc.length).symm)
theorem sortRangeLoopTail (n:Nat) (acc:List Nat) (j:Nat) : (List.range.loop n acc).rotGetOpt (n+j)=acc.rotGetOpt j := by
  induction n generalizing acc j with
  | zero=>exact congrArg acc.rotGetOpt (Nat.zero_add j)
  | succ n ih=>
    change (List.range.loop n (n::acc)).rotGetOpt (n+1+j)=acc.rotGetOpt j
    exact (congrArg (List.range.loop n (n::acc)).rotGetOpt ((Nat.succ_add n j).trans (Nat.add_succ n j).symm)).trans (ih (n::acc) (j+1))
theorem sortRangeLoopOpt (n:Nat) (acc:List Nat) (i:Nat) (hi:i<n) : (List.range.loop n acc).rotGetOpt i=some i := by
  induction n generalizing acc i with
  | zero=>exact False.elim (Nat.not_lt_zero _ hi)
  | succ n ih=>
    change (List.range.loop n (n::acc)).rotGetOpt i=some i
    by_cases h:i<n
    · exact ih (n::acc) i h
    · have e:i=n:=Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.le_of_not_gt h)
      subst i
      exact sortRangeLoopTail n (n::acc) 0
theorem rotOptNone {α:Type u} (l:List α) (i:Nat) (hi:l.length≤i) : l.rotGetOpt i=none := by
  induction l generalizing i with
  | nil=>cases i <;> rfl
  | cons a l ih=>
    cases i with
    | zero=>exact False.elim (Nat.not_succ_le_zero _ hi)
    | succ i=>exact ih i (Nat.le_of_succ_le_succ hi)


open Peanlib.PartrecEval

theorem evalIndexPA (cert:Combined) (k:Nat) (a:Nat.Partrec.Code) (n:Nat) :
    ((List.range k).rotGetOpt n).bind (fun u=>evalCF k a u)=evalCF k a n := by
  by_cases h:n<k
  · change ((List.range.loop k []).rotGetOpt n).bind (fun u=>evalCF k a u)=evalCF k a n
    rw [sortRangeLoopOpt k [] n h]
    rfl
  · have hi:k≤n:=Nat.le_of_not_gt h
    have hil:(List.range k).length≤n:=((sortRangeLoopLen k []).trans (Nat.add_zero k)).symm ▸ hi
    rw [rotOptNone _ _ hil]
    cases e:evalCF k a n with
    | none=>rfl
    | some x=>exact False.elim (h (boundPA cert e))
end Peanlib.ScopeListSum