import LogGoHost
namespace Peanlib.LogGoHost
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.FermatPowerView
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
abbrev GoFn := Nat → Nat → Nat → Nat × Nat
abbrev Fields := Nat → Nat → Nat → Nat → Nat → Nat → Nat → Prop
abbrev Step (go : GoFn) (fields : Fields) := ∀ n b i, fields n (b*b) (go n (b*b) i).1 (go n (b*b) i).2 b (go n b i.succ).1 (go n b i.succ).2

def quotAt (go : GoFn) (n b k i : Nat) : Nat := (go n (rowBase b k i) i).1
def expAt (go : GoFn) (n b k i : Nat) : Nat := (go n (rowBase b k i) i).2

theorem actualTransition (go : GoFn) (fields : Fields) (step : Step go fields) (n b k : Nat)
    {ba bs qa qs ea es : Nat} (bt : Table ba bs k.succ (rowBase b k)) (qt : Table qa qs k.succ (quotAt go n b k)) (et : Table ea es k.succ (expAt go n b k)) :
    Transition fields n k ba bs qa qs ea es := by
  intro i cb cq ce pb pq pe hi child parent
  have live := (nLtIff _ _).mp hi
  obtain ⟨b1,q1,e1⟩ := rowUnique bt qt et (Nat.le_of_lt live) child
  obtain ⟨b2,q2,e2⟩ := rowUnique bt qt et live parent
  subst cb; subst cq; subst ce; subst pb; subst pq; subst pe
  unfold quotAt expAt
  rw [rowSquare b k i live]
  exact step n (rowBase b k i.succ) i

-- Construct all three finite beta tables from the native data.  The actual
-- proved PA append law is used at every table extension, without choice.
theorem withTrace (append : AppendLaw) (go : GoFn) (fields : Fields) (step : Step go fields) (n b k : Nat)
    (body : ∀ ba bs qa qs ea es : Nat, Total k ba bs qa qs ea es → Transition fields n k ba bs qa qs ea es → Row ba bs qa qs ea es k b (go n b k).1 (go n b k).2 → False) : False := by
  apply tableExists append (rowBase b k) k.succ
  intro ba nba; apply nba; intro bs bt
  apply tableExists append (quotAt go n b k) k.succ
  intro qa nqa; apply nqa; intro qs qt
  apply tableExists append (expAt go n b k) k.succ
  intro ea nea; apply nea; intro es et
  have r := rowAt bt qt et k (Nat.le_refl _)
  unfold quotAt expAt at r
  rw [lastBase] at r
  exact body ba bs qa qs ea es (rowTotal bt qt et) (actualTransition go fields step n b k bt qt et) r
end Peanlib.LogGoHost
#print axioms Peanlib.LogGoHost.actualTransition
#print axioms Peanlib.LogGoHost.withTrace
