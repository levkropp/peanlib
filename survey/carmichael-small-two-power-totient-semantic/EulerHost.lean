import PowerView
import Mathlib.NumberTheory.PowModTotient
import Mathlib.FieldTheory.Finite.Basic
namespace Peanlib.EulerHost
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.FermatPowerView
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
-- Finset.card of a filtered range reduces to this list computation.
-- Work directly with it so theorems depend only on natural arithmetic.
def coprimeTest (n i : Nat) : Bool := decide (Nat.gcd n i = 1)
def phiNat (n : Nat) : Nat := ((List.range n).filter (coprimeTest n)).length

def tally (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i+1 => if p i then (tally p i).succ else tally p i

theorem filteredHead (p : Nat → Bool) (n : Nat) (xs : List Nat) :
    (n :: xs).filter p = if p n then n :: xs.filter p else xs.filter p := by
  have e : (n :: xs).filter p =
      (match p n with | true => n :: xs.filter p | false => xs.filter p) := rfl
  rw [e]
  cases p n <;> rfl

theorem tallyLength (p : Nat → Bool) (n : Nat) (xs : List Nat) :
    ((List.range.loop n xs).filter p).length = tally p n + (xs.filter p).length := by
  induction n generalizing xs with
  | zero => exact (Nat.zero_add _).symm
  | succ n ih =>
    change ((List.range.loop n (n :: xs)).filter p).length = _
    rw [ih, filteredHead, tally]
    by_cases h : p n = true
    · rw [if_pos h,if_pos h,List.length_cons,Nat.succ_add,Nat.add_succ]
    · rw [if_neg h,if_neg h]

theorem phiValue (n : Nat) : phiNat n = tally (coprimeTest n) n :=
  tallyLength (coprimeTest n) n []

abbrev CopPA (n i:Nat) := ∀d:Nat,nDvd d n→nDvd d i→d=1
abbrev CountPA (n k z:Nat) := NEx fun a=>NEx fun b=>NPair (Cell a b 0 0) (NPair (∀ i x, NLt i k→Cell a b i x→NPair (CopPA n i→Cell a b (i+1) (x+1)) ((CopPA n i→False)→Cell a b (i+1) x)) (Cell a b k z))
theorem copSwap (m a:Nat) (h:Nat.gcd a m=1) : CopPA m a := fun d dm da=>((nCoprimeIff a m).mpr h) d da dm
theorem countWitness (app:AppendLaw) (m k:Nat) : CountPA m k (tally (coprimeTest m) k) := by
  intro no;apply tableExists app (tally (coprimeTest m)) (k+1)
  intro a p;apply p;intro b tf
  apply no a;intro nb;apply nb b
  intro first;apply first (firstCell tf)
  intro rest;apply rest
  · intro i x hi hx deny
    have h := (nLtIff _ _).mp hi
    have ex:=cellUnique hx (tf i ((nLtIff _ _).mpr (Nat.lt_succ_of_lt h)))
    apply deny
    · intro yes;rw [ex]
      have he:Nat.gcd m i=1 := (nCoprimeIff _ _).mp yes
      have test:coprimeTest m i=true:=decide_eq_true he
      exact (show tally (coprimeTest m) (i+1) = tally (coprimeTest m) i+1 by rw [tally,if_pos test]) ▸ tf (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ h))
    · intro no;rw [ex]
      have ht:¬coprimeTest m i=true:=fun he=>no ((nCoprimeIff _ _).mpr (of_decide_eq_true he))
      exact (show tally (coprimeTest m) (i+1) = tally (coprimeTest m) i by rw [tally,if_neg ht]) ▸ tf (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ h))
  · exact lastCell tf
theorem totWitness (app:AppendLaw) (m:Nat) : CountPA m m (phiNat m) := (phiValue m).symm ▸ countWitness app m m
theorem smallMod {n i:Nat} (hp:0<n) (hi:i<n) : i%n=i := by
  have E:= (Peanlib.Compare.splitNat hp i).trans (show i=n*0+i by rw [Nat.mul_zero,Nat.zero_add])
  exact (Peanlib.Compare.splitUnique (Nat.mod_lt i hp) hi E).2
end Peanlib.EulerHost
#print axioms Peanlib.EulerHost.phiNat
#print axioms Peanlib.EulerHost.countWitness
#print axioms Peanlib.EulerHost.totWitness
#print axioms Peanlib.EulerHost.copSwap
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let .ok true := Kernel.isDefEq (←getEnv) {} (mkConst `Nat.totient) (mkConst `Peanlib.EulerHost.phiNat) | throwError "phiNat not kernel-defeq"
  logInfo "actual Nat.totient kernel-defeq clean phiNat"
