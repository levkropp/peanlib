-- DRAFT: full generic permutation composition of adjacent swap tail.
import PermAppendSupport
open Peanlib.ListFormPermNative Peanlib.ScopeListSum Peanlib.MatrixDotFinite Peanlib.FormPermAppendSupport
namespace Peanlib.ListFormPermAppend
universe u
set_option maxHeartbeats 0
variable {A:Type u}[DecidableEq A]
abbrev IC:=Replay.exportedNegative

theorem prependStepCF (x y:A)(l:List A):formCF (x::y::l)=mulPermCF (swapEquivCF x y) (formCF (y::l)) := rfl

theorem appendPairOfFnPA (n:Nat)(f:Fin n→A)(a b:A):
    formCF (List.ofFn f++[a,b])=mulPermCF (formCF (List.ofFn f++[a])) (swapEquivCF a b) := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [ofFnHeadPA n f]
    cases n with
    | zero=>rfl
    | succ n=>
      rw [ofFnHeadPA n (fun i:Fin (n+1)=>f i.succ)]
      let x := f (zeroAt (n+1))
      let y := f (zeroAt n).succ
      let t := List.ofFn (fun i:Fin n=>f i.succ.succ)
      change formCF (x::y::(t++[a,b]))=mulPermCF (formCF (x::y::(t++[a]))) (swapEquivCF a b)
      rw [prependStepCF x y (t++[a,b]),prependStepCF x y (t++[a])]
      have h:=ih (fun i:Fin (n+1)=>f i.succ)
      rw [ofFnHeadPA n (fun i:Fin (n+1)=>f i.succ)] at h
      change formCF (y::(t++[a,b]))=mulPermCF (formCF (y::(t++[a]))) (swapEquivCF a b) at h
      exact congrArg (mulPermCF (swapEquivCF x y)) h

theorem exact_formPerm_append_pair (l:List A)(a b:A):
    formCF (l++[a,b])=mulPermCF (formCF (l++[a])) (swapEquivCF a b) :=
  ofFnInversePA (shiftC IC) (unshiftC IC) (zeroC IC) l ▸ appendPairOfFnPA l.length l.get a b
end Peanlib.ListFormPermAppend
