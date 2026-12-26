
namespace Peanlib.ScopeListSum
universe u
theorem iterateTRloopPA {α:Type u} (shift:VecShift) (zero:VecZero) (f:α→α) (a:α) (n:Nat) (l:List α) :
    List.iterateTR.loop f a n l=l.reverse++List.iterate f a n := by
  induction n generalizing a l with
  | zero=>exact (basicAppendNilRightPA shift zero l.reverse).symm
  | succ n ih=>
    change List.iterateTR.loop f (f a) n (a::l)=l.reverse++(a::List.iterate f (f a) n)
    rw [ih,rotReverseCons,basicAppendAssocPA shift zero]
    rfl
end Peanlib.ScopeListSum
