import FiniteExact
namespace Peanlib.ScopeListSum

def signedPairList (z : Int) : List (Int×Int) :=
  match z with
  | .ofNat n =>
    (divisorPairList n).map (fun p => (Int.ofNat p.1,Int.ofNat p.2)) ++
    (divisorPairList n).map (fun p => (-Int.ofNat p.1,-Int.ofNat p.2))
  | .negSucc n =>
    (divisorPairList (n+1)).map (fun p => (Int.ofNat p.1,-Int.ofNat p.2)) ++
    (divisorPairList (n+1)).map (fun p => (-Int.ofNat p.1,Int.ofNat p.2))

def signedTarget : Prop := ∀ {xy : Int×Int} {z : Int}, xy∈signedPairList z ↔ xy.1*xy.2=z ∧ z≠0

def signedTargetSplit : Prop := ∀ {xy : Int×Int} {z : Int}, (match z with | .ofNat n => xy∈signedPairList (Int.ofNat n) | .negSucc n => xy∈signedPairList (Int.negSucc n)) ↔ xy.1*xy.2=z ∧ z≠0
end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.signedTarget
#print axioms Peanlib.ScopeListSum.signedTargetSplit
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Int.mem_divisorsAntidiag | throwError "missing source"
  for name in [`Peanlib.ScopeListSum.signedTarget,`Peanlib.ScopeListSum.signedTargetSplit] do
    let some (.defnInfo norm) := env.find? name | throwError "missing normalized target"
    let .ok yes := Kernel.isDefEq env {} raw.type norm.value | throwError "kernel error"
    IO.println s!"{name}: {yes}"
