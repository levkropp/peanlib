import RatIntDivGraph
import Replay
import Mathlib.Algebra.Group.Int.Even
namespace Peanlib.IntParityComplements
open Peanlib.SignedEncoding Peanlib.SignedCongr Peanlib.SignedDiv
set_option linter.auxLemma false

theorem dichotomy (x : Int) : x%2=0 ∨ x%2=1 := by
  obtain ⟨r,e,hr,_⟩ := remRep x 2 (Nat.succ_pos 1)
  by_cases h:r=0
  · exact Or.inl (e.trans (congrArg Int.ofNat h))
  · exact Or.inr (e.trans (congrArg Int.ofNat (Replay.exportedNegative r ((negLeIff r.succ 2).mpr hr) h)))

theorem zeroNeOne (h : (0:Int)=1) : False := Nat.noConfusion (Int.ofNat.inj h)

theorem emod_two_ne_one {n : Int} : (¬ n%2=1) ↔ n%2=0 := by
  constructor
  · intro h; cases dichotomy n with
    | inl e => exact e
    | inr e => exact False.elim (h e)
  · intro e h; exact zeroNeOne (e.symm.trans h)

theorem emod_two_ne_zero {n : Int} : (¬ n%2=0) ↔ n%2=1 := by
  constructor
  · intro h; cases dichotomy n with
    | inl e => exact False.elim (h e)
    | inr e => exact e
  · intro e h; exact zeroNeOne (h.symm.trans e)

theorem twoDvdIff {n : Int} : (2:Int)∣n ↔ n%2=0 := by
  constructor
  · exact dvdRemZero 2 n
  · intro h
    exact ⟨n/2,(edivDecompose n 2).trans ((congrArg (fun z : Int => z+2*(n/2)) h).trans (zeroAddCF _))⟩

theorem two_dvd_ne_zero {n : Int} : (¬ (2:Int)∣n) ↔ n%2=1 :=
  (not_congr twoDvdIff).trans emod_two_ne_zero
end Peanlib.IntParityComplements
#print axioms Peanlib.IntParityComplements.emod_two_ne_one
#print axioms Peanlib.IntParityComplements.emod_two_ne_zero
#print axioms Peanlib.IntParityComplements.two_dvd_ne_zero
