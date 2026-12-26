
namespace Peanlib.ScopeListSum
universe u
theorem rotGoTake {α:Type u} (orig xs acc:List α) (n:Nat) (h:acc.reverse++xs=orig) :
    (List.splitAt.go orig xs n acc).1=acc.reverse++xs.take n := by
  induction xs generalizing acc n with
  | nil=>cases n <;> exact h.symm
  | cons a xs ih=>
    cases n with
    | zero=>exact (rotAppendNil _).symm
    | succ n=>
      have h' : (a::acc).reverse++xs=orig := by rw [rotReverseCons,rotAppendAssoc];exact h
      change (List.splitAt.go orig xs n (a::acc)).1=acc.reverse++a::xs.take n
      rw [ih (a::acc) n h',rotReverseCons,rotAppendAssoc]
      rfl
theorem rotGoDrop {α:Type u} (orig xs acc:List α) (n:Nat) : (List.splitAt.go orig xs n acc).2=xs.drop n := by
  induction xs generalizing n acc with
  | nil=>cases n <;> rfl
  | cons a xs ih=>cases n with | zero=>rfl | succ n=>exact ih (a::acc) n


theorem splitLengthsConsCF {α:Type u} (l:List α) (n:Nat) (sz:List Nat) :
    (n::sz).splitLengths l=l.take n::sz.splitLengths (l.drop n) := by
  change (List.splitAt.go l l n []).1::sz.splitLengths (List.splitAt.go l l n []).2=_
  rw [rotGoTake l l [] n rfl,rotGoDrop]
  rfl
def splitLengthsTrace {α:Type u} : List Nat→List α→List (List α)
  | [],_=>[]
  | n::sz,l=>l.take n::splitLengthsTrace sz (l.drop n)
theorem splitLengthsLenCF {α:Type u} (sz:List Nat) (l:List α) :
    (sz.splitLengths l).length=sz.length := by
  induction sz generalizing l with
  | nil=>rfl
  | cons n sz ih=>rw [splitLengthsConsCF];exact congrArg Nat.succ (ih _)
theorem splitTraceLenCF {α:Type u} (sz:List Nat) (l:List α) :
    (splitLengthsTrace sz l).length=sz.length := by
  induction sz generalizing l with
  | nil=>rfl
  | cons n sz ih=>exact congrArg Nat.succ (ih (l.drop n))
theorem splitLengthsReadPA {α:Type u} (unshift:VecUnshift) (sz:List Nat) (l:List α) (i:Nat) (hi:i<sz.length) :
    (sz.splitLengths l).rotGetOpt i=(splitLengthsTrace sz l).rotGetOpt i := by
  induction sz generalizing l i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons n sz ih=>
    rw [splitLengthsConsCF]
    cases i with
    | zero=>rfl
    | succ i=>exact ih (l.drop n) i ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hi)))
theorem splitLengthsTracePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (sz:List Nat) (l:List α) :
    sz.splitLengths l=splitLengthsTrace sz l := by
  apply basicExtGetPA shift zero _ _ ((splitLengthsLenCF sz l).trans (splitTraceLenCF sz l).symm)
  intro i hi hj
  exact Option.some.inj ((rotGetSome _ i hi).symm.trans ((splitLengthsReadPA unshift sz l i (splitLengthsLenCF sz l ▸ hi)).trans (rotGetSome _ i hj)))
theorem splitLengthsConsPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (n:Nat) (sz:List Nat) :
    (n::sz).splitLengths l=l.take n::sz.splitLengths (l.drop n) :=
  (splitLengthsTracePA shift unshift zero (n::sz) l).trans (congrArg (List.cons (l.take n)) (splitLengthsTracePA shift unshift zero sz (l.drop n)).symm)
theorem splitLengthsPrefixPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (i:Nat) (sz:List Nat) (l:List α) :
    (sz.splitLengths l).take i=(sz.take i).splitLengths l := by
  induction i generalizing sz l with
  | zero=>rfl
  | succ i ih=>
    cases sz with
    | nil=>rfl
    | cons n sz=>
      rw [splitLengthsConsPA shift unshift zero]
      change l.take n::(sz.splitLengths (l.drop n)).take i=(n::sz.take i).splitLengths l
      rw [splitLengthsConsPA shift unshift zero]
      exact congrArg (List.cons (l.take n)) (ih sz (l.drop n))
end Peanlib.ScopeListSum
