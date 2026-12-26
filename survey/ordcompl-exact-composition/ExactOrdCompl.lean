import NotDvdPAExact
import NoDvdMulPAExact
import PowStripPAExact
import DvdMonoPAExact
import NotPrimePAExact
import Mathlib.Data.Nat.Factorization.Basic
namespace Peanlib.OrdComplExact
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev cleanPrime := NotDvdPA.MathlibView.prime
abbrev cleanCompl (n p:Nat) := n / Nat.pow p (NotDvdPA.FactorizationView.scalarFactor n p)
open Lean Elab Command in
run_cmd liftTermElabM do
  let bindings : List (Name × Name × Syntax) := [
    (`Peanlib.OrdComplExact.noDvdMul, `NoDvdMulPA.StructuralExtra.exact, ← `(∀ {m:Nat} (k:Nat) {p:Nat}, cleanPrime p → (¬p∣m) → cleanCompl (Nat.pow p k*m) p=m)),
    (`Peanlib.OrdComplExact.powStrip, `PowStripPA.StructuralExtra.exact, ← `(∀ (m k:Nat) {p:Nat}, cleanPrime p → cleanCompl (Nat.pow p k*m) p=cleanCompl m p)),
    (`Peanlib.OrdComplExact.divMono, `DvdMonoPA.StructuralExtra.exact, ← `(∀ {a b:Nat}, a∣b → ∀ p:Nat, cleanCompl a p∣cleanCompl b p)),
    (`Peanlib.OrdComplExact.notPrimeCompl, `NotPrimePA.StructuralExtra.exact, ← `(∀ (n p:Nat), (¬cleanPrime p) → cleanCompl n p=n))]
  for (n,v,t) in bindings do
    let ty ← instantiateMVars (← Elab.Term.elabType t)
    addDecl (.thmDecl {name:=n,levelParams:=[],type:=ty,value:=mkConst v})

theorem ordCompl_eq_self_iff_zero_or_not_dvd (n : Nat) {p : Nat} (hp : cleanPrime p) :
    cleanCompl n p=n ↔ n=0 ∨ ¬p∣n := by
  constructor
  · intro h
    by_cases hn:n=0
    · exact Or.inl hn
    · exact Or.inr (fun hd=>NotDvdPA.StructuralExtra.exact hp hn (Eq.mpr (congrArg (fun x=>p∣x) h) hd))
  · intro h
    cases h with
    | inl hn =>
      subst n
      exact ((NotDvdPA.Compare.ndivIff 0 (Nat.pow p (NotDvdPA.FactorizationView.scalarFactor 0 p)) 0).mp
        (fun reject=>reject (fun _=>rfl) (fun hp deny=>deny 0 (fun no=>no hp (Nat.mul_zero (Nat.pow p (NotDvdPA.FactorizationView.scalarFactor 0 p))))))).symm
    | inr hnd =>
      have e:Nat.pow p 0*n=n:=Nat.one_mul n
      exact (congrArg (fun v=>cleanCompl v p) e).symm.trans (noDvdMul 0 hp hnd)

theorem ordCompl_pow_mul_eq_self_iff (k m : Nat) {p : Nat} (hp : cleanPrime p) :
    cleanCompl (Nat.pow p k*m) p=m ↔ m=0 ∨ ¬p∣m := by
  have e:=powStrip m k hp
  have q:=ordCompl_eq_self_iff_zero_or_not_dvd m hp
  exact ⟨fun h=>q.mp (e.symm.trans h),fun h=>e.trans (q.mpr h)⟩

theorem ordCompl_dvd_ordCompl_iff_dvd (a b : Nat) :
    (∀ p : Nat, cleanCompl a p∣cleanCompl b p) ↔ a∣b := by
  constructor
  · intro h
    have np : ¬cleanPrime 0 := fun hp=>Nat.not_lt_zero 1 (NotDvdPA.MathlibView.lower 0 hp)
    have e:=notPrimeCompl a 0 np
    have f:=notPrimeCompl b 0 np
    have h1 : a∣cleanCompl b 0 := Eq.mp (congrArg (fun x=>x∣cleanCompl b 0) e) (h 0)
    exact Eq.mp (congrArg (fun x=>a∣x) f) h1
  · intro h
    exact divMono h
end Peanlib.OrdComplExact
#print axioms Peanlib.OrdComplExact.ordCompl_eq_self_iff_zero_or_not_dvd
#print axioms Peanlib.OrdComplExact.ordCompl_pow_mul_eq_self_iff
#print axioms Peanlib.OrdComplExact.ordCompl_dvd_ordCompl_iff_dvd
