namespace Peanlib.ScopeListSum

-- The pinned core List.get?Internal elaborates through a sparse matcher. Its
-- `Nat.hasNotBit` constructor guard is computationally a bitwise test but the
-- imported proof closure contains propext. Clone the exact computational
-- recursor with the independently clean Nat.land and an elementary nil guard.
abbrev multiNoBit (l : List Nat) : Prop := cleanLand 1 (Nat.shiftRight 2 l.ctorIdx)≠1

theorem multiNoBitNil : multiNoBit [] := by
  change (0:Nat)≠1
  exact fun h=>Nat.noConfusion h

def multiSparseCases {motive : List Nat→Sort u} (l : List Nat)
    (yes : ∀ a tail,motive (a::tail)) (no : multiNoBit l→motive l) : motive l :=
  List.rec (motive:=fun t : List Nat=>(multiNoBit t→motive t)→motive t)
    (fun h=>h multiNoBitNil) (fun a tail _ _=>yes a tail) l no

abbrev multiBelow (l : List Nat) := List.below (motive:=fun _ : List Nat=>Nat→Option Nat) l

def multiGetBody (l : List Nat) (f : multiBelow l) (i : Nat) : Option Nat :=
  (multiSparseCases (motive:=fun l=>multiBelow l→Option Nat) l
    (fun a tail=>Nat.casesOn (motive:=fun _ : Nat=>multiBelow (a::tail)→Option Nat) i (fun _=>some a) (fun n x=>x.1 n))
    (fun _ _=>none)) f

def multiGetOpt (l : List Nat) (i : Nat) : Option Nat := List.brecOn (motive:=fun _ : List Nat=>Nat→Option Nat) l multiGetBody i
end Peanlib.ScopeListSum
