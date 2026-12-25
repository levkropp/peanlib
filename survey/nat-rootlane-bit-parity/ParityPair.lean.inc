namespace Peanlib.ParityExtra
open Peanlib.Compare Peanlib.BitView Peanlib.ScopeListSum

def cleanBoddDiv2 : Nat → Bool × Nat
  | 0 => (false, 0)
  | Nat.succ n => match cleanBoddDiv2 n with
    | (false,m) => (true,m)
    | (true,m) => (false,m.succ)

theorem pairSplit (n : Nat) : 2*(cleanBoddDiv2 n).2+(cleanBoddDiv2 n).1.toNat=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases h : cleanBoddDiv2 n with
    | mk b q =>
      rw [h] at ih
      cases b with
      | false =>
        change 2*q+0=n at ih
        change 2*(match cleanBoddDiv2 n with | (false,m)=>(true,m) | (true,m)=>(false,m.succ)).2+(match cleanBoddDiv2 n with | (false,m)=>(true,m) | (true,m)=>(false,m.succ)).1.toNat=n.succ
        rw [h]
        change 2*q+1=n.succ
        exact congrArg Nat.succ ih
      | true =>
        change 2*q+1=n at ih
        change 2*(match cleanBoddDiv2 n with | (false,m)=>(true,m) | (true,m)=>(false,m.succ)).2+(match cleanBoddDiv2 n with | (false,m)=>(true,m) | (true,m)=>(false,m.succ)).1.toNat=n.succ
        rw [h]
        change 2*q+2=n.succ
        exact congrArg Nat.succ ih
end Peanlib.ParityExtra
#print axioms Peanlib.ParityExtra.pairSplit
