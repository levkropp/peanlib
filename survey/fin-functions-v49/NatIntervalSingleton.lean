import NatIntervalExact
namespace Peanlib.NatIntervalSingleton
open Peanlib.NatIntervalExact Peanlib.FinTypeCardExact Peanlib.FinIntervalCard

theorem emptyLength {α:Type u} (l:List α) (h:l.length=0) : l=[] := by
  cases l with
  | nil=>rfl
  | cons a l=>exact False.elim (Nat.noConfusion h)

theorem rangeOne (a k:Nat) (h:(List.range' a k).length=1) : List.range' a k=[a] := by
  cases k with
  | zero=>exact False.elim (Nat.noConfusion h)
  | succ k=>
    change ((List.range' (a+1) k).length+1)=1 at h
    change a::List.range' (a+1) k=[a]
    exact congrArg (List.cons a) (emptyLength _ (Nat.succ.inj h))

def interval (b:Nat) := List.range' (b+1) (b+1-b)
theorem singleton (c:Cert) (b:Nat) : interval b=[b+1] := rangeOne _ _ ((len c _ _).trans (undo b 1))
theorem memEq (c:Cert) (a b:Nat) : a∈interval b↔a=b+1 := by
  rw [singleton c b]
  constructor
  · intro h;cases h with | head=>rfl | tail _ h=>exact False.elim (nomatch h)
  · intro e;subst a;exact .head []

def intervalSubtype (b:Nat) := {a:Nat // a∈interval b}
theorem uniqueSubtype (c:Cert) (b:Nat) (a:intervalSubtype b) : a=⟨b+1,(memEq c (b+1) b).mpr rfl⟩ :=
  Subtype.ext ((memEq c a.val b).mp a.property)
end Peanlib.NatIntervalSingleton
#print axioms Peanlib.NatIntervalSingleton.emptyLength
#print axioms Peanlib.NatIntervalSingleton.rangeOne
#print axioms Peanlib.NatIntervalSingleton.interval
#print axioms Peanlib.NatIntervalSingleton.singleton
#print axioms Peanlib.NatIntervalSingleton.memEq
#print axioms Peanlib.NatIntervalSingleton.intervalSubtype
#print axioms Peanlib.NatIntervalSingleton.uniqueSubtype