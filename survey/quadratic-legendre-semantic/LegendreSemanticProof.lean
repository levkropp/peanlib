import QuadraticExact
import LegendreGateway
namespace Peanlib.LegendreSemantic
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.ZModBridge Peanlib.ZModExtBridge Peanlib.QuadraticHost Peanlib.QuadraticUnits Peanlib.LegendreGateway
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
private theorem halfPositive (p:Nat) (hp:1<p) : 0<p/2 := by
  apply Nat.pos_of_ne_zero
  intro hz
  have e := Peanlib.Compare.splitNat (m:=2) (Nat.succ_pos 1) p
  rw [hz,Nat.mul_zero,Nat.zero_add] at e
  have lt := Nat.mod_lt p (Nat.succ_pos 1)
  rw [e] at lt
  exact Nat.not_lt_of_ge hp lt
private theorem zeroPow (p:Nat) (hp:0<p) (k:Nat) (hk:0<k) : zpow p k (zzero p)=zzero p := by
  cases k with
  | zero => exact False.elim (Nat.not_lt_zero _ hk)
  | succ k => rw [powSucc p hp];exact mulZero p hp _
private theorem zintZero (p:Nat) : zint p 0=zzero p := by cases p <;> rfl
private theorem zintOne (p:Nat) : zint p 1=zone p := by cases p <;> rfl
private theorem zintNegOne (p:Nat) : zint p (-1)=zneg p (zone p) := by cases p <;> rfl
theorem clean_eq_pow (p:Nat) [hp:Fact (factorPrime p)] (a:Int) : zint p (cleanLegendre p hp.out a)=zpow p (p/2) (zint p a) := by
  let r:=zint p a
  have pos:0<p:=Nat.lt_trans (Nat.zero_lt_succ _) (factorPrimeLower _ hp.out)
  letI : Decidable (r=zzero p) := ZMod.decidableEq p _ _
  letI : Decidable (cleanSquare p r) := squareDecision p pos r
  change zint p (@ite Int (r=zzero p) (ZMod.decidableEq p _ _) 0 (@ite Int (cleanSquare p r) (squareDecision p pos r) 1 (-1)))=zpow p (p/2) r
  by_cases hz:r=zzero p
  · rw [if_pos hz,hz,zintZero,zeroPow p pos _ (halfPositive p (factorPrimeLower _ hp.out))]
  · rw [if_neg hz]
    by_cases hs:cleanSquare p r
    · rw [if_pos hs,zintOne];exact ((Peanlib.QuadraticExact.exact_criterion p hz).mp hs).symm
    · rw [if_neg hs,zintNegOne]
      cases Peanlib.QuadraticExact.exact_dichotomy p hz with
      | inl yes => exact False.elim (hs ((Peanlib.QuadraticExact.exact_criterion p hz).mpr yes))
      | inr no => exact no.symm
theorem semantic_eq_pow (p:Nat) [hp:Fact (factorPrime p)] (a:Int) : (@legendreSym p ⟨hp.out⟩ a:ZMod p)=(a:ZMod p)^(p/2) := by
  letI : Fact (Nat.Prime p) := ⟨hp.out⟩
  change zint p (@legendreSym p ⟨hp.out⟩ a)=zpow p (p/2) (zint p a)
  rw [←semantic_character p a]
  exact clean_eq_pow p a
/-- Full original source statement, transported without changing its prime or signed input domains. -/
def rawTarget : Prop := ∀ (p:Nat) [hp:Fact (factorPrime p)] (a:Int), (@legendreSym p ⟨hp.out⟩ a:ZMod p)=(a:ZMod p)^(p/2)
def codedTarget : Prop := ∀ (p:Nat) [hp:Fact (factorPrime p)] (a:Int), zint p (cleanLegendre p hp.out a)=zpow p (p/2) (zint p a)
theorem closedSemanticEquivalence : rawTarget ↔ codedTarget := by
  constructor
  · intro raw p hp a
    rw [semantic_character p a]
    exact @raw p hp a
  · intro coded p hp a
    change zint p (@legendreSym p ⟨hp.out⟩ a)=zpow p (p/2) (zint p a)
    rw [←semantic_character p a]
    exact @coded p hp a
theorem rawToCoded : rawTarget → codedTarget := closedSemanticEquivalence.mp
theorem codedToRaw : codedTarget → rawTarget := closedSemanticEquivalence.mpr
theorem codedProof : codedTarget := @clean_eq_pow
end Peanlib.LegendreSemantic
#print axioms Peanlib.LegendreSemantic.clean_eq_pow
#print axioms Peanlib.LegendreSemantic.semantic_eq_pow
#print axioms Peanlib.LegendreSemantic.closedSemanticEquivalence
#print axioms Peanlib.LegendreSemantic.rawToCoded
#print axioms Peanlib.LegendreSemantic.codedToRaw
#print axioms Peanlib.LegendreSemantic.codedProof
#print axioms Peanlib.LegendreSemantic.codedTarget
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `legendreSym.eq_pow
  let proof := `Peanlib.LegendreSemantic.semantic_eq_pow
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "semantic source type mismatch"
  let mut queue := #[proof]
  let mut visited : Std.HashSet Name := {}
  let mut exportReached := false
  while queue.size>0 do
    let name:=queue.back!
    queue:=queue.pop
    if visited.contains name then continue
    visited:=visited.insert name
    if name==source then throwError "original source is a transitive dependency"
    if name==`Peanlib.QuadraticLinks.exportedNegative then exportReached:=true
    if let some decl:=env.find? name then
      queue:=queue++decl.type.getUsedConstants
      if let some val:=decl.value? (allowOpaque := true) then queue:=queue++val.getUsedConstants
  unless exportReached do throwError "transitive checked PA export missing"
  logInfo m!"SEMANTIC full original type {source}; source excluded; PA export reached; saved host axioms {←collectAxioms proof}; clean arithmetic axioms {←collectAxioms `Peanlib.LegendreSemantic.clean_eq_pow}"
