import IntCastArithmeticPort
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.CharZero
namespace Peanlib.CloudIntCastTransport
open Peanlib.CloudIntCastArithmetic Peanlib.CloudNatCastMapPrime
universe u v w
set_option maxHeartbeats 0
private theorem mapNegClean {A:Type u} {B:Type v} {F:Type w} [a:AddGroup A] [b:AddGroup B]
    [FunLike F A B] [AddMonoidHomClass F A B] (f:F) (x:A) :
    f (a.toSubNegMonoid.toNeg.neg x) = b.toSubNegMonoid.toNeg.neg (f x) := by
  letI : Zero A := a.toSubNegMonoid.toAddMonoid.toAddZeroClass.toZero
  letI : Zero B := b.toSubNegMonoid.toAddMonoid.toAddZeroClass.toZero
  let v := f x
  let w := b.toSubNegMonoid.toNeg.neg v
  let ww := b.toSubNegMonoid.toNeg.neg w
  have e : f (a.toSubNegMonoid.toNeg.neg x)+v=0 := by
    have h := congrArg (fun y:A=>f y) (a.neg_add_cancel x)
    rw [map_add,map_zero] at h
    exact h
  have ewv : w+v=0 := b.neg_add_cancel v
  have eww : ww+w=0 := b.neg_add_cancel w
  have nv : ww=v := by
    calc
      ww = ww+0 := (add_zero ww).symm
      _ = ww+(w+v) := congrArg (fun t=>ww+t) ewv.symm
      _ = (ww+w)+v := (add_assoc _ _ _).symm
      _ = v := by rw [eww,zero_add]
  have evw : v+w=0 := (congrArg (fun t=>t+w) nv.symm).trans eww
  have q := congrArg (fun t:B=>t+w) e
  rw [add_assoc,evw,add_zero,zero_add] at q
  exact q

theorem mapIntCastPrime {F:Type u} {A:Type v} {B:Type w}
    [a:AddGroupWithOne A] [b:AddGroupWithOne B] [FunLike F A B] [AddMonoidHomClass F A B]
    (f:F) (h:f 1=1) : ∀ n:Int, f (n:A)=(n:B) := by
  intro n
  cases n with
  | ofNat n =>rw [ofNatCF,ofNatCF];exact mapNatCastPrime f h n
  | negSucc n =>
    rw [negSuccCF,negSuccCF,mapNegClean,mapNatCastPrime f h]
end Peanlib.CloudIntCastTransport
