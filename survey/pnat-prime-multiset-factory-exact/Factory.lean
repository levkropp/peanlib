import Exact
import FactorProdExact
import FactorMemExact
namespace Peanlib.PNatFactorFactory
open Peanlib.ScopeListSum Peanlib.Compare Peanlib.PNatFactorsView Peanlib.PNatFactorsExact
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
open Lean Elab Command in
run_cmd liftTermElabM do
  let t ← Elab.Term.elabType (← `(∀ {n:Nat}, n≠0 → nProd (cleanPrimeFactorsList n)=n))
  let t ← instantiateMVars t
  addDecl (.thmDecl {name := `Peanlib.PNatFactorFactory.productUnified,levelParams := [],type := t,value := mkConst `FactorProdPA.ScopeListSum.digits_exact_product})
  let u ← Elab.Term.elabType (← `(∀ {n p:Nat}, n≠0 → (p∈cleanPrimeFactorsList n ↔ factorPrime p ∧ p∣n)))
  let u ← instantiateMVars u
  addDecl (.thmDecl {name := `Peanlib.PNatFactorFactory.memberUnified,levelParams := [],type := u,value := mkConst `FactorMemPA.ScopeListSum.digits_exact_mem})

theorem factorMembership (n:PNat) (p:Nat) (h:p∈cleanPrimeFactorsList n.val) : factorPrime p :=
  ((memberUnified (Nat.ne_of_gt n.property)).mp h).1

def factorConverted (n:PNat) : List PNat := natConverted (cleanPrimeFactorsList n.val) (factorMembership n)

abbrev pDvd (p n:PNat) : Prop := ∃ d:PNat,n=pMul p d

theorem pDvdIff (p n:PNat) : p.val∣n.val ↔ pDvd p n := by
  constructor
  · rintro ⟨d,e⟩
    have hd:0<d := Nat.zero_lt_of_ne_zero (fun h=>Nat.ne_of_gt n.property (e.trans ((congrArg (Nat.mul p.val) h).trans (Nat.mul_zero _))))
    exact ⟨⟨d,hd⟩,Subtype.eq e⟩
  · rintro ⟨d,e⟩
    exact ⟨d.val,congrArg Subtype.val e⟩

theorem productFactor (n:PNat) : pProd (factorConverted n)=n := by
  apply Subtype.eq
  exact (natProd (cleanPrimeFactorsList n.val) (factorMembership n)).trans (productUnified (Nat.ne_of_gt n.property))

theorem memFactor {p n:PNat} : p∈factorConverted n ↔ factorPrime p.val ∧ pDvd p n := by
  exact (natMem (factorMembership n)).trans ((memberUnified (Nat.ne_of_gt n.property)).trans
    ⟨fun h=>⟨h.1,(pDvdIff p n).mp h.2⟩,fun h=>⟨h.1,(pDvdIff p n).mpr h.2⟩⟩)
end Peanlib.PNatFactorFactory
#print axioms Peanlib.PNatFactorFactory.productFactor
#print axioms Peanlib.PNatFactorFactory.memFactor
