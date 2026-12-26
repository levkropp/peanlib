import Replay
import PNatCoprimeNative
namespace Peanlib.PNatCoprimeExact
open Peanlib.PNatCoprimeNative
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
  let ty := mkConst `Peanlib.PNatCoprimeNative.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "PNat coprime PA bundle mismatch"
  addDecl (.thmDecl {name:=`Peanlib.PNatCoprimeExact.laws,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})




theorem gcd : ∀ k : PNat, ∀ {m n : PNat}, PC m n→pGcd k (pMul m n)=pMul (pGcd k m) (pGcd k n) := fun k {m n} h=>gcdSource laws k h
theorem pow : ∀ {m n : PNat}, ∀ k l : Nat, PC m n→Nat.Coprime (Nat.pow m.val k) (Nat.pow n.val l) := fun k l h=>powSource laws k l h
end Peanlib.PNatCoprimeExact
#print axioms Peanlib.PNatCoprimeExact.gcd
#print axioms Peanlib.PNatCoprimeExact.pow
