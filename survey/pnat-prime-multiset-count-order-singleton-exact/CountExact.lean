import CountView
import FactorCountExact
import FactorDvdExact
namespace Peanlib.PNatFactorCountExact
open Peanlib.ScopeListSum Peanlib.PNatFactorsView Peanlib.PNatFactorFactory Peanlib.PNatFactorCountView
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
open Lean Elab Command in
run_cmd liftTermElabM do
  let t ← Elab.Term.elabType (← `(∀ {n p:Nat}, (cleanPrimeFactorsList n).count p = FactorDvdPA.FactorizationView.scalarFactor n p))
  let t ← instantiateMVars t
  addDecl (.thmDecl {name := `Peanlib.PNatFactorCountExact.countUnified,levelParams := [],type := t,value := mkConst `FactorCountPA.ScopeListSum.digits_exact_count_eq})
  let u ← Elab.Term.elabType (← `(∀ {p k n:Nat}, factorPrime p → n≠0 → (Nat.pow p k∣n ↔ k≤FactorDvdPA.FactorizationView.scalarFactor n p)))
  let u ← instantiateMVars u
  addDecl (.thmDecl {name := `Peanlib.PNatFactorCountExact.dvdUnified,levelParams := [],type := u,value := mkConst `FactorDvdPA.StructuralExtra.exact})
theorem countNatBool (a b:Nat) : (a==b)=decide (a=b) := rfl

theorem primeCountBool (p q:CleanPrimes) : decide (p=q)=(q.val==p.val) := by
  rw [countNatBool]
  by_cases h:p.val=q.val
  · rw [decide_eq_true (Subtype.eq h : p=q),decide_eq_true h.symm]
  · rw [decide_eq_false (fun e=>h (congrArg Subtype.val e)),decide_eq_false (fun e=>h e.symm)]

theorem countAux (p:CleanPrimes) : ∀ (l:List Nat) (h:∀ p:Nat,p∈l → factorPrime p) (acc:Nat),
    List.countP.go (fun q:CleanPrimes=>decide (p=q)) (fromNat l h) acc=List.countP.go (fun q:Nat=>q==p.val) l acc
  | [],_,_ => rfl
  | a::l,h,acc => by
    let tailh : ∀ q:Nat,q∈l → factorPrime q := fun q hq=>h q (.tail a hq)
    let q : CleanPrimes := ⟨a,h a (.head l)⟩
    change (bif decide (p=q) then List.countP.go (fun q:CleanPrimes=>decide (p=q)) (fromNat l tailh) (acc+1)
      else List.countP.go (fun q:CleanPrimes=>decide (p=q)) (fromNat l tailh) acc) =
      (bif a==p.val then List.countP.go (fun q:Nat=>q==p.val) l (acc+1) else List.countP.go (fun q:Nat=>q==p.val) l acc)
    rw [primeCountBool]
    change (bif a==p.val then _ else _) = (bif a==p.val then _ else _)
    cases a==p.val
    · exact countAux p l tailh acc
    · exact countAux p l tailh (acc+1)

theorem primeCountEq (p:CleanPrimes) (l:List Nat) (h:∀ p:Nat,p∈l → factorPrime p) : primeCount p (fromNat l h)=l.count p.val :=
  countAux p l h 0

theorem factorCount (m:PNat) (p:CleanPrimes) (k:Nat) : pDvd (pPow (primeToP p) k) m ↔ k≤primeCount p (factorPrimeList m) := by
  have e := @countUnified m.val p.val
  unfold factorPrimeList
  rw [primeCountEq,e]
  exact (pDvdIff (pPow (primeToP p) k) m).symm.trans (@dvdUnified p.val k m.val p.property (Nat.ne_of_gt m.property))
end Peanlib.PNatFactorCountExact
#print axioms Peanlib.PNatFactorCountExact.factorCount
