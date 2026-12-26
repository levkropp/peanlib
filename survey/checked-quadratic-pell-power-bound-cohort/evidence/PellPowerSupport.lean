import PellRecurrenceSupport
namespace Peanlib.CheckedPellPower
open Peanlib.CheckedPellRecurrence Peanlib.Compare
abbrev nPower (a n z:Nat) :=
 nEx fun b=>nEx fun c=>nPair (nCell b c 0 1)
  (nPair (∀ i x, nle i.succ n → nCell b c i x → nCell b c i.succ (x*a)) (nCell b c n z))
theorem powerRead {a n z:Nat} (trace:nPower a n z) : z=Nat.pow a n := by
 apply Decidable.byContradiction
 intro bad
 apply trace
 intro b row
 apply row
 intro c row
 apply row
 intro first row
 apply row
 intro next last
 have atIndex (i:Nat) (hi:i≤n) : nCell b c i (Nat.pow a i) := by
  induction i with
  | zero => exact first
  | succ i ih => exact next i _ ((nltIff i n).mpr hi) (ih (Nat.le_of_lt hi))
 exact bad (singleCell last (atIndex n (Nat.le_refl n)))
theorem powerIff (total:∀ a n,nEx (nPower a n)) (a n z:Nat) : nPower a n z ↔ z=Nat.pow a n :=
 ⟨powerRead,fun e no=>total a n fun k h=>
   have eq : k=z := (powerRead h).trans e.symm
   (eq ▸ h : nPower a n z) no⟩
structure PowerCert : Prop where
 pellTotal : ∀ a d n, nEx fun x=>nEx fun y=>nPell a d n x y
 powerTotal : ∀ a n,nEx (nPower a n)
 bound : ∀ a d n p x y, nPower a n p → nPell a d n x y → nle p x

theorem powerBoundCF (C:PowerCert) (a:Nat) (h:1<a) (n:Nat) : Nat.pow a n≤xnClean a h n :=
 (nleIff _ _).mp (C.bound a (a*a-1) n (Nat.pow a n) _ _ ((powerIff C.powerTotal a n (Nat.pow a n)).mpr rfl)
 ((pellIff C.pellTotal a (a*a-1) n _ _).mpr rfl))
end Peanlib.CheckedPellPower
#print axioms Peanlib.CheckedPellPower.powerRead
#print axioms Peanlib.CheckedPellPower.powerIff
#print axioms Peanlib.CheckedPellPower.powerBoundCF
