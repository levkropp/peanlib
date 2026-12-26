import LLClosedHost
import Lean.Util.CollectAxioms
namespace Peanlib.LLClosedHost
open LLClosedBase.ScopeListSum
def omegaSignRaw (q:Nat) (neg:Bool) : LucasLehmer.X q := (llZCast q 2,if neg then llZNeg q (llZOne q) else llZOne q)
def powerRaw (q:Nat) (neg:Bool) (i:Nat) : LucasLehmer.X q := @npowRec (LucasLehmer.X q) ⟨llXOne q⟩ ⟨llXMul q⟩ i (omegaSignRaw q neg)
abbrev RawType := ∀ {q:Nat} (i:Nat),llXIntCast q (cleanLLPlain i)=llXAdd q (powerRaw q false (Nat.pow 2 i)) (powerRaw q true (Nat.pow 2 i))
open Lean Elab Command
run_cmd liftTermElabM do
 let env ← getEnv
 let some (.thmInfo raw) := env.find? `LucasLehmer.X.closed_form | throwError "missing source"
 let ty:=mkConst `Peanlib.LLClosedHost.RawType
 let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "raw type mismatch"
 let mut deps : Array String := #[]
 for c in raw.type.getUsedConstants do
   for ax in ← collectAxioms c do
     unless deps.contains ax.toString do deps := deps.push ax.toString
 IO.println ("DEF_EQ "++(toJson deps).compress)
end Peanlib.LLClosedHost
