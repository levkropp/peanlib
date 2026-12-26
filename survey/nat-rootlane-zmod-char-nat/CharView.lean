import Lean.Util.CollectAxioms
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
namespace Peanlib.ModChar
set_option genInjectivity false
def char4 (a : ZMod 4) : Int := match a with
 | ⟨0, _⟩ => 0
 | ⟨1, _⟩ => 1
 | ⟨2, _⟩ => 0
 | ⟨3, _⟩ => -1
 | ⟨n+4, h⟩ => False.elim (Nat.not_lt_of_ge (Nat.le_add_left 4 n) h)
def char8 (a : ZMod 8) : Int := match a with
 | ⟨0, _⟩ => 0
 | ⟨1, _⟩ => 1
 | ⟨2, _⟩ => 0
 | ⟨3, _⟩ => -1
 | ⟨4, _⟩ => 0
 | ⟨5, _⟩ => -1
 | ⟨6, _⟩ => 0
 | ⟨7, _⟩ => 1
 | ⟨n+8, h⟩ => False.elim (Nat.not_lt_of_ge (Nat.le_add_left 8 n) h)
def char8p (a : ZMod 8) : Int := match a with
 | ⟨0, _⟩ => 0
 | ⟨1, _⟩ => 1
 | ⟨2, _⟩ => 0
 | ⟨3, _⟩ => 1
 | ⟨4, _⟩ => 0
 | ⟨5, _⟩ => -1
 | ⟨6, _⟩ => 0
 | ⟨7, _⟩ => -1
 | ⟨n+8, h⟩ => False.elim (Nat.not_lt_of_ge (Nat.le_add_left 8 n) h)
end Peanlib.ModChar
#print axioms Peanlib.ModChar.char4
#print axioms Peanlib.ModChar.char8
#print axioms Peanlib.ModChar.char8p

open Lean Meta Elab Term Command
run_cmd liftTermElabM do
  let env ← getEnv
  let term ← elabTerm (← `(term| fun a : ZMod 4 => ZMod.χ₄ a)) none
  let .ok eq := Kernel.isDefEq env {} (mkConst `Peanlib.ModChar.char4) term | throwError "kernel error"
  IO.println eq
  let term ← elabTerm (← `(term| fun a : ZMod 8 => ZMod.χ₈ a)) none
  let .ok eq := Kernel.isDefEq env {} (mkConst `Peanlib.ModChar.char8) term | throwError "kernel error"
  IO.println eq
  let term ← elabTerm (← `(term| fun a : ZMod 8 => ZMod.χ₈' a)) none
  let .ok eq := Kernel.isDefEq env {} (mkConst `Peanlib.ModChar.char8p) term | throwError "kernel error"
  IO.println eq
