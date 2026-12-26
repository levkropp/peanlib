import PellNonsquareSupport
import Lean.Util.CollectAxioms
namespace Peanlib.PellNonsquareIff
open Peanlib.PellNonsquare
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
abbrev Reverse := ∀ d k x y : Nat, NL 1 d → d=k*k → NL 1 y → x*x=d*(y*y)+1 → False
abbrev Full := NC Cert Reverse
theorem natPow2 (n:Nat):n^2=n*n :=
  (Nat.pow_succ n 1).trans (congrArg (fun z=>z*n) ((Nat.pow_succ n 0).trans (Nat.one_mul n)))
theorem intPow2 (a:Int):Int.pow a 2=Int.ofNat (a.natAbs*a.natAbs) := by
  cases a with
  | ofNat n => exact congrArg Int.ofNat (natPow2 n)
  | negSucc n => exact congrArg Int.ofNat (natPow2 n.succ)
theorem intMulSelf (a:Int):a*a=Int.ofNat (a.natAbs*a.natAbs) := by
  cases a <;> rfl
theorem subNatNatOne (a b:Nat) (h:Int.subNatNat a b=1):a=b+1 := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => change (0:Int)=1 at h; cases h
    | succ n => change Int.negSucc n=1 at h; cases h
  | succ a ih =>
    cases b with
    | zero =>
      unfold Int.subNatNat at h
      rw [Nat.zero_sub,Nat.sub_zero] at h
      exact Int.ofNat.inj h
    | succ b =>
      unfold Int.subNatNat at h
      rw [Nat.succ_sub_succ_eq_sub,Nat.succ_sub_succ_eq_sub] at h
      exact congrArg Nat.succ (ih b h)
theorem natSubOne (a b:Nat) (h:Int.ofNat a-Int.ofNat b=1):a=b+1 := by
  cases b with
  | zero => change Int.ofNat a=1 at h; exact Int.ofNat.inj h
  | succ b => exact subNatNatOne a b.succ h
theorem absPos (a:Int) (h:a≠0):0<a.natAbs := by
  cases a with
  | ofNat n => cases n with
    | zero => exact False.elim (h rfl)
    | succ n => exact Nat.succ_pos n
  | negSucc n => exact Nat.succ_pos n
def RawSol (d:Int):Prop := ∃ x y:Int,Int.pow x 2-d*Int.pow y 2=1 ∧ y≠0
theorem reverse (c:Reverse) {d:Int} (hd:Int.lt 0 d) (h:RawSol d) : ¬CleanSquare d := by
  intro hs
  obtain ⟨k,hk⟩:=hs
  obtain ⟨x,y,he,hy⟩:=h
  cases d with
  | negSucc n => change (Int.negSucc n.succ).NonNeg at hd; cases hd
  | ofNat n =>
    have hn:0<n := by
      cases n with
      | zero => change (Int.negSucc 0).NonNeg at hd; cases hd
      | succ n => exact Nat.succ_pos n
    have hnk:n=k.natAbs*k.natAbs:=Int.ofNat.inj (hk.trans (intMulSelf k))
    have hnxy:x.natAbs*x.natAbs=n*(y.natAbs*y.natAbs)+1 := by
      rw [intPow2 x,intPow2 y] at he
      change Int.ofNat (x.natAbs*x.natAbs)-Int.ofNat (n*(y.natAbs*y.natAbs))=1 at he
      exact natSubOne _ _ he
    exact c n k.natAbs x.natAbs y.natAbs (nlOfLe hn) hnk (nlOfLe (absPos y hy)) hnxy
theorem exactIff (c:Full) {d:Int} (hd:Int.lt 0 d):RawSol d ↔ ¬CleanSquare d :=
  ⟨reverse (nright c) hd,exact (nleft c) hd⟩
end Peanlib.PellNonsquareIff
#print axioms Peanlib.PellNonsquareIff.intPow2
#print axioms Peanlib.PellNonsquareIff.intMulSelf
#print axioms Peanlib.PellNonsquareIff.natSubOne
#print axioms Peanlib.PellNonsquareIff.reverse
#print axioms Peanlib.PellNonsquareIff.exactIff
