import Replay
import FacView
namespace Peanlib.LcmUptoExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.LcmUptoView Peanlib.LcmFacView
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev Laws (n:Nat) := 0<cleanLcmUpto n ∧ cleanLcmUpto n∣facNat n ∧ (∀ j:Nat,0<j→j≤n→j∣cleanLcmUpto n) ∧ (∀ d:Nat,(∀ j:Nat,0<j→j≤n→j∣d)→cleanLcmUpto n∣d)
theorem laws (n:Nat) : Laws n := by
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro app rest; apply rest; intro allD rest; apply rest; intro minD rest; apply rest; intro factD pos
  apply tableExists app cleanLcmUpto (n+1)
  intro a ax; apply ax; intro b tf
  have h0 : Cell a b 0 1 := firstCell tf
  have hN := lastCell tf
  have step := stepsValue tf
  have fw := facWitness app n
  apply deny
  refine ⟨(nLtIff _ _).mp (pos a b n (cleanLcmUpto n) (facNat n) h0 hN step fw),(nDvdIff _ _).mp (factD a b n (cleanLcmUpto n) (facNat n) h0 hN step fw),?_,?_⟩
  · intro j hj hl
    exact (nDvdIff _ _).mp (allD a b n (cleanLcmUpto n) j h0 hN step ((nLtIff _ _).mpr hj) ((nLeIff _ _).mpr hl))
  · intro d hd
    exact (nDvdIff _ _).mp (minD a b n (cleanLcmUpto n) d h0 hN step (fun j hj hl=>(nDvdIff _ _).mpr (hd j ((nLtIff _ _).mp hj) ((nLeIff _ _).mp hl))))
theorem pos (n:Nat) : 0<cleanLcmUpto n := (laws n).1
theorem nonzero (n:Nat) : cleanLcmUpto n≠0 := Nat.ne_of_gt (pos n)
theorem dvdFactorial (n:Nat) : cleanLcmUpto n∣facNat n := (laws n).2.1
end Peanlib.LcmUptoExact
#print axioms Peanlib.LcmUptoExact.pos
#print axioms Peanlib.LcmUptoExact.nonzero
#print axioms Peanlib.LcmUptoExact.dvdFactorial
