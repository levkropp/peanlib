import GatewayCompare
import Mathlib.NumberTheory.Padics.PadicVal.Defs
import Lean.Util.CollectAxioms
namespace Peanlib.PadicMultiplicityBridge
open Peanlib.Compare
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev Pow (p e x : Nat) : Prop := nTrace (fun _ x => x*p) e x
abbrev Val (p n e : Nat) : Prop := Peanlib.ValuationView.nVal p n e
abbrev PowerTotal : Prop := ∀ p e, nEx (Pow p e)
abbrev D (p n e : Nat) : Prop := ∀ x, Pow p e x → nDvd x n
abbrev ND (p n e : Nat) : Prop := ∀ x, Pow p e x → ¬ nDvd x n
abbrev Max (p n e : Nat) : Prop := nPair (D p n e) (ND p n (e+1))
abbrev CodedTarget : Prop := ∀ p n e f : Nat, p ≠ 1 → n ≠ 0 → Max p n e → Val p n f → e=f
abbrev RawTarget : Prop := ∀ {p n : Nat}, p ≠ 1 → n ≠ 0 → padicValNat p n = multiplicity p n

-- The independent stock-only gateway identifies the actual native valuation.
theorem valuationIffClean (total : PowerTotal) (p n e : Nat) :
    Val p n e ↔ e = Peanlib.ValuationView.padicValNat p n :=
  Peanlib.ValuationView.nValIff total p n e
abbrev RawValIffType : Prop := ∀ (total : PowerTotal) (p n e : Nat), Val p n e ↔ e = padicValNat p n
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo th) := env.find? `Peanlib.PadicMultiplicityBridge.valuationIffClean | throwError "clean checked graph interpretation missing"
  let ty := mkConst `Peanlib.PadicMultiplicityBridge.RawValIffType
  let .ok true := Kernel.isDefEq env {} th.type ty | throwError "actual raw valuation kernel defeq failed"
  let .ok _ := Kernel.check env {} (Expr.letE `proof ty (mkConst `Peanlib.PadicMultiplicityBridge.valuationIffClean) (.bvar 0) false) | throwError "raw valuation interpretation typed assignment failed"
  addDecl (.thmDecl {name := `Peanlib.PadicMultiplicityBridge.valuationIff, levelParams := [], type := ty, value := mkConst `Peanlib.PadicMultiplicityBridge.valuationIffClean})

theorem dvdView (total : PowerTotal) (p n e : Nat) : D p n e ↔ p^e ∣ n := by
  constructor
  · intro H
    exact (nDvdIff _ _).mp (H _ ((nPowerIff total _ _ _).mpr rfl))
  · intro H x hx
    have eq := (nPowerIff total _ _ _).mp hx
    exact (nDvdIff _ _).mpr (eq.symm ▸ H)
theorem notDvdView (total : PowerTotal) (p n e : Nat) : ND p n e ↔ ¬ p^e ∣ n := by
  constructor
  · intro H hd
    exact H _ ((nPowerIff total _ _ _).mpr rfl) ((nDvdIff _ _).mpr hd)
  · intro H x hx hd
    have eq := (nPowerIff total _ _ _).mp hx
    exact H (eq ▸ (nDvdIff _ _).mp hd)

theorem maxView (total : PowerTotal) (p n e : Nat) :
    Max p n e ↔ (p^e ∣ n ∧ ¬ p^(e+1) ∣ n) := by
  constructor
  · intro H
    let : Decidable (p^e ∣ n ∧ ¬ p^(e+1) ∣ n) := inferInstance
    apply Decidable.byContradiction
    intro no
    exact H (fun yes notYes => no ⟨(dvdView total p n e).mp yes,(notDvdView total p n (e+1)).mp notYes⟩)
  · intro H no
    exact no ((dvdView total p n e).mpr H.1) ((notDvdView total p n (e+1)).mpr H.2)

-- Generic multiplicity API only: the actual native multiplicity is interpreted
-- via its maximal exponent characterization, not via any p-adic theorem.
theorem multiplicityIff (total : PowerTotal) (p n e : Nat) (hp : p ≠ 1) (hn : n ≠ 0) :
    Max p n e ↔ e = multiplicity p n := by
  have finite : FiniteMultiplicity p n := Nat.finiteMultiplicity_iff.mpr ⟨hp,Nat.pos_of_ne_zero hn⟩
  exact (maxView total p n e).trans ⟨fun h => (finite.multiplicity_eq_iff.mpr h).symm,
      fun h => finite.multiplicity_eq_iff.mp h.symm⟩

theorem rawToCode (total : PowerTotal) : RawTarget → CodedTarget := by
  intro H p n e f hp hn he hf
  have he' := (multiplicityIff total p n e hp hn).mp he
  have hf' := (valuationIff total p n f).mp hf
  exact he'.trans ((H hp hn).symm.trans hf'.symm)

theorem codedToRaw (total : PowerTotal) : CodedTarget → RawTarget := by
  intro H p n hp hn
  have he := (multiplicityIff total p n (multiplicity p n) hp hn).mpr rfl
  have hf := (valuationIff total p n (padicValNat p n)).mpr rfl
  exact (H p n (multiplicity p n) (padicValNat p n) hp hn he hf).symm

theorem fullIff (total : PowerTotal) : RawTarget ↔ CodedTarget :=
  ⟨rawToCode total,codedToRaw total⟩
end Peanlib.PadicMultiplicityBridge
#print axioms Peanlib.PadicMultiplicityBridge.valuationIff
#print axioms Peanlib.PadicMultiplicityBridge.dvdView
#print axioms Peanlib.PadicMultiplicityBridge.notDvdView
#print axioms Peanlib.PadicMultiplicityBridge.maxView
#print axioms Peanlib.PadicMultiplicityBridge.multiplicityIff
#print axioms Peanlib.PadicMultiplicityBridge.fullIff

