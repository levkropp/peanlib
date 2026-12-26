import Replay
import SplitView
namespace Peanlib.PrimorialSplitExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.PrimorialView Peanlib.PrimorialSplitView
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
theorem primorialAdd : ∀ m n:Nat, cleanPrimorial (m+n)=cleanPrimorial m*cleanSuffix m n := by
  intro m n
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro app law
  apply withTwoTables app n (fun j=>cleanPrimorial (m+j)) (cleanSuffix m)
  intro a b c d tf tg
  have hg : Cell c d 0 1 := Eq.mp (congrArg (Cell c d 0) (suffixZero m)) (firstCell tg)
  exact deny (law a b c d n (cleanPrimorial (m+n)) (cleanSuffix m n) m (cleanPrimorial m) (firstCell tf) hg (lastCell tf) (lastCell tg) (primStepOffset tf) (suffixStep tg))
theorem primeProdIdentity : ∀ n:Nat, cleanPrimorial n=cleanPrimeProd n := by
  intro n
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro app law
  apply withTwoTables app n cleanPrimorial cleanPrimeProd
  intro a b c d tf tg
  have fstep : OffsetStep a b n 0 := by intro j x y hj hx hy; rw [Nat.zero_add]; exact stepLaw tf j x y hj hx hy
  have gstep : OffsetStep c d n 0 := by intro j x y hj hx hy; rw [Nat.zero_add]; exact stepLaw tg j x y hj hx hy
  have result := law a b c d n (cleanPrimorial n) (cleanPrimeProd n) 0 1 (firstCell tf) (firstCell tg) (lastCell tf) (lastCell tg) fstep gstep
  exact deny (result.trans (Nat.one_mul _))
end Peanlib.PrimorialSplitExact
#print axioms Peanlib.PrimorialSplitExact.primorialAdd
#print axioms Peanlib.PrimorialSplitExact.primeProdIdentity
