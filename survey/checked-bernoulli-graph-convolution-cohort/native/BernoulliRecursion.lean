import BernoulliMirror
import Lean.Util.CollectAxioms
namespace Peanlib.BernoulliRecursion
open Peanlib.BernoulliMirror Peanlib.RatCoreBridge Peanlib.RatAdditionBridge Peanlib.RatProductBridge Peanlib.RatDivisionBridge
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
def body (n:Nat) (rec:∀ k:Nat,k<n→Rat):Rat :=
  rsub ac rone (cleanFin n fun k=>rmul pc (cleanCoeff n k) (rec k.val k.isLt))
def go (fuel n:Nat) (h:n<fuel):Rat :=
  WellFounded.Nat.fix.go (fun x:Nat=>x) body fuel n h
theorem listMapCong {α β:Type} (f g:α→β) (h:∀ x,f x=g x) (l:List α):l.map f=l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    exact congrArg₂ List.cons (h a) ih
theorem cleanFinCong (n:Nat) (f g:Fin n→Rat) (h:∀ k,f k=g k):cleanFin n f=cleanFin n g :=
  congrArg (fun l:List Rat=> l.foldr (radd ac) rzero) (listMapCong f g h (List.finRange n))
theorem bodyCong (n:Nat) (f g:∀ k:Nat,k<n→Rat) (h:∀ k hk,f k hk=g k hk):body n f=body n g :=
  congrArg (rsub ac rone) (cleanFinCong n _ _ (fun k=>congrArg (rmul pc (cleanCoeff n k)) (h k.val k.isLt)))
theorem goAgree (fuel fuel' n:Nat) (h:n<fuel) (h':n<fuel'):go fuel n h=go fuel' n h' := by
  induction fuel generalizing fuel' n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ fuel ih =>
    cases fuel' with
    | zero => exact False.elim (Nat.not_lt_zero _ h')
    | succ fuel' =>
      change body n (fun y hy=>go fuel y (Nat.lt_of_lt_of_le hy (Nat.le_of_lt_succ h))) =
        body n (fun y hy=>go fuel' y (Nat.lt_of_lt_of_le hy (Nat.le_of_lt_succ h')))
      apply bodyCong
      intro y hy
      exact ih fuel' y _ _
theorem bernGo (n:Nat)(fuel:Nat)(h:n<fuel):cleanBern n=go fuel n h := by
  change go (WellFounded.Nat.eager (n+1)) n _=go fuel n h
  exact goAgree _ _ _ _ _
theorem unfoldBern (n:Nat):cleanBern n = rsub ac rone (cleanFin n fun k=>rmul pc (cleanCoeff n k) (cleanBern k)) := by
  refine (bernGo n n.succ (Nat.lt_succ_self n)).trans ?_
  change body n (fun k hk=>go n k hk) = body n (fun k _=>cleanBern k)
  exact bodyCong n _ _ (fun k hk=>(bernGo k n hk).symm)
end Peanlib.BernoulliRecursion
#print axioms Peanlib.BernoulliRecursion.listMapCong
#print axioms Peanlib.BernoulliRecursion.goAgree
#print axioms Peanlib.BernoulliRecursion.unfoldBern
