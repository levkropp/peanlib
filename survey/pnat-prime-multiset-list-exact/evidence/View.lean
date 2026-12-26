import FactorView
import Mathlib.Data.PNat.Factors
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
namespace Peanlib.PNatFactorsView
open Peanlib.ScopeListSum
abbrev CleanPrimes := {p:Nat // factorPrime p}
def pOne : PNat := ⟨1,Nat.succ_pos 0⟩
def pMul (a b:PNat) : PNat := ⟨a.val*b.val,Nat.mul_pos a.property b.property⟩
def pProd (l:List PNat) : PNat := l.foldr pMul pOne
def nProd (l:List Nat) : Nat := l.foldr Nat.mul 1
def primeToP (p:CleanPrimes) : PNat := ⟨p.val,Nat.lt_trans (Nat.succ_pos 0) (factorPrimeLower _ p.property)⟩
def fromNat (l:List Nat) (h:∀ p:Nat,p∈l→factorPrime p) : List CleanPrimes := l.pmap (fun p hp=>⟨p,hp⟩) h
def fromPNat (l:List PNat) (h:∀ p:PNat,p∈l→factorPrime p.val) : List CleanPrimes := l.pmap (fun p hp=>⟨p.val,hp⟩) h
def natConverted (l:List Nat) (h:∀ p:Nat,p∈l→factorPrime p) : List PNat := (fromNat l h).map primeToP
def pnatConverted (l:List PNat) (h:∀ p:PNat,p∈l→factorPrime p.val) : List PNat := (fromPNat l h).map primeToP
abbrev NatProdType := ∀ (l:List Nat) (h:∀ p:Nat,p∈l→factorPrime p), (pProd (natConverted l h)).val=nProd l
abbrev PNatProdType := ∀ (l:List PNat) (h:∀ p:PNat,p∈l→factorPrime p.val), pProd (pnatConverted l h)=pProd l
abbrev NatMemType := ∀ {p:PNat} {l:List Nat} (h:∀ p:Nat,p∈l→factorPrime p), p∈natConverted l h ↔ p.val∈l
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  for (src,t) in [(`PrimeMultiset.prod_ofNatList,`Peanlib.PNatFactorsView.NatProdType),(`PrimeMultiset.prod_ofPNatList,`Peanlib.PNatFactorsView.PNatProdType),(`PrimeMultiset.mem_ofNatList,`Peanlib.PNatFactorsView.NatMemType)] do
    let ty := (← getConstInfo src).type
    let res := Kernel.isDefEq env {} ty (mkConst t)
    match res with
    | .ok b => IO.println s!"{src} {b}"
    | .error e => logInfo m!"{src} kernel exception {e.toMessageData (← getOptions)}"
end Peanlib.PNatFactorsView
#print axioms Peanlib.PNatFactorsView.NatProdType
#print axioms Peanlib.PNatFactorsView.PNatProdType
#print axioms Peanlib.PNatFactorsView.NatMemType
