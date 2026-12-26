import SumTwoSquaresValuationFormal
import ValuationNativeView
import PrimeSetMembershipView
import QuadraticHost
import Mathlib.NumberTheory.SumTwoSquares
import Lean.Util.CollectAxioms
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
namespace Peanlib.SumTwoSquaresValuationExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.QuadraticHost
abbrev cleanPrimeSetMem := Peanlib.PrimeSetView.cleanPrimeSetMem
abbrev padicValNat := Peanlib.SumTwoSquaresValuationView.padicValNat
abbrev NVal := Peanlib.SumTwoSquaresValuationView.nVal
abbrev PowerTotal := ∀ a n:Nat, Peanlib.ValuationCompare.nEx (Peanlib.ValuationCompare.nTrace (fun _ x=>x*a) n)
abbrev EvenValue (n:Nat) := ∃ t:Nat,n=t+t
def SumRep (n : Nat) := ∃ x y : Nat, n=x*x+y*y
theorem selfLeSq (x : Nat) : x≤x*x := by
  cases x with
  | zero => exact Nat.le_refl _
  | succ x => exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
theorem repStable (n : Nat) : (¬¬SumRep n) → SumRep n := by
  intro h
  let inner (x:Nat) := ∃ y, y≤n ∧ n=x*x+y*y
  let outer (x:Nat) := inner x
  let dd : Decidable (∃ x, x≤n ∧ outer x) := boundedDec outer (fun x=>boundedDec (fun y=>n=x*x+y*y) (fun _=>inferInstance) n) n
  have e : ∃ x, x≤n ∧ outer x := by
    apply @Decidable.byContradiction _ dd
    intro no
    apply h
    intro e
    obtain ⟨x,y,r⟩:=e
    have hx : x≤n:=r.symm ▸ Nat.le_trans (selfLeSq x) (Nat.le_add_right (x*x) (y*y))
    have hy : y≤n:=r.symm ▸ Nat.le_trans (selfLeSq y) (Nat.le_add_left (y*y) (x*x))
    exact no ⟨x,hx,y,hy,r⟩
  obtain ⟨x,_,y,_,hr⟩:=e
  exact ⟨x,y,hr⟩
theorem sqEq (x : Nat) : Nat.pow x 2=x*x :=
  congrArg (fun m : Nat=>m*x) (Nat.one_mul x)
theorem powSumEq (x y : Nat) : Nat.pow x 2+Nat.pow y 2=x*x+y*y :=
  (congrArg (fun m=>m+Nat.pow y 2) (sqEq x)).trans (congrArg (fun m=>x*x+m) (sqEq y))
theorem evenStable (n:Nat) : (¬¬EvenValue n)→EvenValue n := by
  intro h
  let d : Decidable (∃ t:Nat,t≤n ∧ n=t+t) := boundedDec (fun t=>n=t+t) (fun _=>inferInstance) n
  have e : ∃ t:Nat,t≤n ∧ n=t+t := by
    apply @Decidable.byContradiction _ d
    intro deny
    apply h
    intro e
    obtain ⟨t,eq⟩:=e
    exact deny ⟨t,eq.symm ▸ Nat.le_add_right t t,eq⟩
  obtain ⟨t,_,e⟩:=e
  exact ⟨t,e⟩
theorem primeMemIff (n p:Nat) : cleanPrimeSetMem n p ↔ factorPrime p ∧ p∣n ∧ n≠0 :=
  Peanlib.PrimeSetView.cleanPrimeSetMemIff n p
theorem valWitness (total:PowerTotal) (p n:Nat) : NVal p n (padicValNat p n) :=
  (Peanlib.SumTwoSquaresValuationView.nValIff total p n _).mpr rfl
theorem valRead (total:PowerTotal) (p n z:Nat) (h:NVal p n z) : z=padicValNat p n :=
  (Peanlib.SumTwoSquaresValuationView.nValIff total p n z).mp h
abbrev SumPA (n:Nat) := NEx fun x=>NEx fun y=>n=x*x+y*y
theorem sumToPA (n:Nat) (h:SumRep n) : SumPA n := by
  obtain ⟨x,y,e⟩:=h
  intro deny
  exact deny x (fun no=>no y e)
theorem exact_core (n:Nat) : SumRep n ↔ ∀ p:Nat, cleanPrimeSetMem n p → p%4=3 → EvenValue (padicValNat p n) := by
  constructor
  · intro h p hp hm
    have H := (primeMemIff n p).mp hp
    apply evenStable
    intro deny
    exact Peanlib.SumTwoSquaresValuationFormal.exportedNegative (fun char power=>
      char n (fun fwd _=>fwd (sumToPA n h) p (padicValNat p n) (primePAFromValue p H.1)
        ((nDvdIff p n).mpr H.2.1) H.2.2 ((nModEqIff 4 p 3).mpr hm) (valWitness power p n) (fun t e=>deny ⟨t,e⟩)))
  · intro H
    apply repStable
    intro deny
    exact Peanlib.SumTwoSquaresValuationFormal.exportedNegative (fun char power=>
      char n (fun _ bwd=>bwd (fun p z hp hd hn hm hv no=>by
        have mem := (primeMemIff n p).mpr ⟨primePAValue p hp,(nDvdIff p n).mp hd,hn⟩
        have e := H p mem ((nModEqIff 4 p 3).mp hm)
        obtain ⟨t,et⟩:=e
        exact no t ((valRead power p n z hv).trans et))
        (fun x hx=>hx (fun y e=>deny ⟨x,y,e⟩))))
theorem exact {n : Nat} : (∃ x y:Nat,n=Nat.pow x 2+Nat.pow y 2) ↔
    ∀ q : Nat, cleanPrimeSetMem n q → q%4=3 → EvenValue (padicValNat q n) := by
  constructor
  · intro h
    obtain ⟨x,y,e⟩:=h
    exact (exact_core n).mp ⟨x,y,e.trans (powSumEq x y)⟩
  · intro H
    obtain ⟨x,y,e⟩:=(exact_core n).mpr H
    exact ⟨x,y,e.trans (powSumEq x y).symm⟩
end Peanlib.SumTwoSquaresValuationExact
#print axioms Peanlib.SumTwoSquaresValuationExact.evenStable
#print axioms Peanlib.SumTwoSquaresValuationExact.valWitness
#print axioms Peanlib.SumTwoSquaresValuationExact.exact_core
#print axioms Peanlib.SumTwoSquaresValuationExact.exact
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Nat.eq_sq_add_sq_iff
  let t ← getConstInfo ``Peanlib.SumTwoSquaresValuationExact.exact
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "type mismatch {s.type} vs {t.type}"
  let ax ← collectAxioms ``Peanlib.SumTwoSquaresValuationExact.exact
  unless ax.isEmpty do throwError "Axioms: {ax}"
  logInfo "exact zero-axiom: Nat.eq_sq_add_sq_iff"
