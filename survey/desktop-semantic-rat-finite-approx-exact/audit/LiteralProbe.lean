import RatSignedFractionAddSupport
import RatPowerSupport
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Data.Finite.Set
import Lean.Util.CollectAxioms
open Lean Elab Command

#print axioms Finite
#print axioms Finite.intro
#print axioms Equiv
#print axioms Equiv.mk
#print axioms Set.Finite
#print axioms Rat
#print axioms Rat.num
#print axioms Rat.den
#print axioms Rat.blt

set_option pp.all true in
#check Rat.finite_rat_abs_sub_lt_one_div_den_sq
set_option pp.all true in
#synth Max Rat
set_option pp.all true in
#synth SemilatticeSup Rat
set_option pp.all true in
#synth DecidableLE Rat
set_option pp.all true in
#synth HPow Rat Nat Rat

namespace RatFiniteProbe
open Peanlib.RatCoreBridge Peanlib.RatProductBridge Peanlib.RatDivisionBridge Peanlib.RatAdditionBridge Peanlib.RatPowerSupport
def cleanAbs (q : Rat) : Rat :=
  if rle q (rneg q) then rneg q else q
abbrev cleanPred (ac : AddCert) (pc : ProductCert) (pw : PowCert) (a b : Rat) : Prop :=
  rlt (cleanAbs (rsub ac a b)) (rdiv pc rone (rpow pw (rnat b.den) 2))
abbrev cleanGoal (ac : AddCert) (pc : ProductCert) (pw : PowCert) : Prop :=
  ∀ a : Rat, Finite {b : Rat // cleanPred ac pc pw a b}
abbrev cleanFamily : Prop := ∀ ac : AddCert, ∀ pc : ProductCert, ∀ pw : PowCert, cleanGoal ac pc pw
#print axioms cleanAbs
#print axioms cleanPred
#print axioms cleanFamily
theorem finiteTrue (n : Nat) : Finite {i : Fin n // True} :=
  Finite.intro ⟨fun x => x.val, fun i => ⟨i, True.intro⟩, fun x => by cases x; rfl, fun _ => rfl⟩
#print axioms finiteTrue
run_cmd liftTermElabM do
  let env ← getEnv
  let raw ← getConstInfo `Rat.finite_rat_abs_sub_lt_one_div_den_sq
  let ty := Expr.forallE `ac (mkConst `Peanlib.RatAdditionBridge.AddCert)
    (Expr.forallE `pc (mkConst `Peanlib.RatProductBridge.ProductCert)
    (Expr.forallE `pw (mkConst `Peanlib.RatPowerSupport.PowCert) raw.type .default) .default) .default
  match Kernel.isDefEq env {} ty (mkConst `RatFiniteProbe.cleanFamily) with
  | .ok true => IO.println "NATIVE FULL TYPE DEFEQ: true"
  | .ok false => IO.println "NATIVE FULL TYPE DEFEQ: false"
  | .error _ => IO.println "NATIVE FULL TYPE DEFEQ: kernel error"
end RatFiniteProbe


