import Native
namespace Peanlib.PNatIntervalExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.PNatIntervalView Peanlib.PNatIntervalFintype Peanlib.PNatIntervalFullView
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384

theorem count (a n:Nat) (ha:0<a) : pCount a n=n := by
  apply Stable.take; intro deny; apply Peanlib.PNatIntervalNative.laws
  intro app rest; apply rest; intro c _span
  exact deny (c a ((nLtIff _ _).mpr ha) n (pCount a n) (countWitness app a n))
theorem span (a b:Nat) : Nat.max a b+1-Nat.min a b=((b:Int)-(a:Int)).natAbs+1 := by
  apply Stable.take; intro deny; apply Peanlib.PNatIntervalNative.laws
  intro _app rest; apply rest; intro _count law
  have e := law a b (Nat.min a b) (Nat.max a b) (Nat.max a b+1-Nat.min a b) (a-b) (b-a) ((nminIff _ _ _).mpr rfl) ((nmaxIff _ _ _).mpr rfl) ((nsubIff _ _ _).mpr rfl) ((nsubIff _ _ _).mpr rfl) ((nsubIff _ _ _).mpr rfl)
  exact deny (e.trans (congrArg (·+1) (absDelta a b).symm))
theorem icc (a b:Pos) : pCount a.val (b.val+1-a.val)=b.val+1-a.val := count _ _ a.property
theorem ico (a b:Pos) : pCount a.val (b.val-a.val)=b.val-a.val := count _ _ a.property
theorem ioc (a b:Pos) : pCount (a.val+1) (b.val-a.val)=b.val-a.val := count _ _ (Nat.succ_pos _)
theorem ioo (a b:Pos) : pCount (a.val+1) (b.val-a.val-1)=b.val-a.val-1 := count _ _ (Nat.succ_pos _)
theorem uicc (a b:Pos) : pCount (Nat.min a.val b.val) (Nat.max a.val b.val+1-Nat.min a.val b.val)=((Int.ofNat b.val)-(Int.ofNat a.val)).natAbs+1 := (count _ _ (minPositive a b)).trans (span a.val b.val)
theorem ficc (a b:Pos) : fIcc a b=b.val+1-a.val := (fCountLength _ _ _).trans (icc a b)
theorem fico (a b:Pos) : fIco a b=b.val-a.val := (fCountLength _ _ _).trans (ico a b)
theorem fioc (a b:Pos) : fIoc a b=b.val-a.val := (fCountLength _ _ _).trans (ioc a b)
theorem fioo (a b:Pos) : fIoo a b=b.val-a.val-1 := (fCountLength _ _ _).trans (ioo a b)
theorem fuicc (a b:Pos) : fUIcc a b=((Int.ofNat b.val)-(Int.ofNat a.val)).natAbs+1 := (fCountLength _ _ _).trans (uicc a b)
end Peanlib.PNatIntervalExact
#print axioms Peanlib.PNatIntervalExact.icc
#print axioms Peanlib.PNatIntervalExact.ico
#print axioms Peanlib.PNatIntervalExact.ioc
#print axioms Peanlib.PNatIntervalExact.ioo
#print axioms Peanlib.PNatIntervalExact.uicc
#print axioms Peanlib.PNatIntervalExact.ficc
#print axioms Peanlib.PNatIntervalExact.fico
#print axioms Peanlib.PNatIntervalExact.fioc
#print axioms Peanlib.PNatIntervalExact.fioo
#print axioms Peanlib.PNatIntervalExact.fuicc
