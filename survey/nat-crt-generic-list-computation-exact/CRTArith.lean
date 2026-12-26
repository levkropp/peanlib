import CRTListExact
import CRTArithReplay
import Lean.Elab.Command
namespace CRTArithPA
open CRTListPA.ScopeListSum CRTListPA.Compare CRTListPA.CRTListExact
set_option maxHeartbeats 64000000
abbrev MulLaw := ∀ a b c:Nat, Cop a b → Cop a c → Cop a (b*c)
abbrev OneLaw := ∀ a:Nat, Cop a 1
abbrev SymLaw := ∀ a b:Nat, Cop a b → Cop b a
abbrev EqLaw := ∀ m a b:Nat, Mod m a b → NLt a m → NLt b m → a=b
abbrev Bundle := NPair MulLaw (NPair OneLaw (NPair SymLaw EqLaw))
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `CRTArithReplay.exportedNegative | throwError "proof missing"
  let ty := mkConst `CRTArithPA.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "CRT arithmetic PA graph mismatch"
  addDecl (.thmDecl {name := `CRTArithPA.laws,levelParams := [],type := ty,value := mkConst `CRTArithReplay.exportedNegative})
theorem cpMul {a b c:Nat} (h1:Nat.Coprime a b) (h2:Nat.Coprime a c) : Nat.Coprime a (b*c) := by
  apply Decidable.byContradiction; intro deny; apply laws; intro m _
  exact deny ((nCoprimeIff _ _).mp (m _ _ _ ((nCoprimeIff _ _).mpr h1) ((nCoprimeIff _ _).mpr h2)))
theorem cpOne (a:Nat) : Nat.Coprime a 1 := by
  apply Decidable.byContradiction; intro deny; apply laws; intro _ rest; apply rest; intro o _
  exact deny ((nCoprimeIff _ _).mp (o a))
theorem cpSym {a b:Nat} (h:Nat.Coprime a b) : Nat.Coprime b a := by
  apply Decidable.byContradiction; intro deny; apply laws; intro _ rest; apply rest; intro _ rest; apply rest; intro s _
  exact deny ((nCoprimeIff _ _).mp (s a b ((nCoprimeIff _ _).mpr h)))
theorem eqBound {m a b:Nat} (h:Nat.ModEq m a b) (ha:a<m) (hb:b<m) : a=b := by
  apply Stable.take; intro deny; apply laws; intro _ rest; apply rest; intro _ rest; apply rest; intro _ q
  exact deny (q m a b ((nModEqIff _ _ _).mpr h) ((nLtIff _ _).mpr ha) ((nLtIff _ _).mpr hb))
end CRTArithPA
#print axioms CRTArithPA.cpMul
#print axioms CRTArithPA.cpOne
#print axioms CRTArithPA.cpSym
#print axioms CRTArithPA.eqBound
