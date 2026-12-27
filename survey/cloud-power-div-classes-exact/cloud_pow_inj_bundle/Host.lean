import Replay
import PowerTable
import CleanClasses
import Mathlib.Algebra.Group.Nat.Defs
namespace Peanlib.CloudNatPowTorsion
open Peanlib.CloudPowerTable Peanlib.CloudCleanNatClasses
abbrev InjLaw := ∀ a b n x y:Nat,n≠0→PowPA a n x→PowPA b n y→x=y→a=b
abbrev Bundle := NPair AppendLaw InjLaw
theorem bundle : Bundle := Replay.exportedNegative
theorem append : AppendLaw := fun a b n y no=>bundle (fun app _=>app a b n y no)
theorem inj (a b n:Nat) (hn:n≠0) (h:Nat.pow a n=Nat.pow b n) : a=b :=
 Decidable.byContradiction (fun no=>bundle (fun _ inj=>no (inj a b n (Nat.pow a n) (Nat.pow b n) hn (powerWitness append a n) (powerWitness append b n) h)))
theorem exact : @IsMulTorsionFree Nat monoidZero.toMonoid where
 pow_left_injective := by intro n hn a b h; exact inj a b n hn h
#print axioms exact
end Peanlib.CloudNatPowTorsion
