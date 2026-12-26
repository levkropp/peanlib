import MultiAnti
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 0
set_option maxRecDepth 100000
partial def sourceOccurs (env:Environment) (src:Name) (todo:List Name) (seen:NameSet := {}) : Bool :=
 match todo with
 | [] => false
 | n::rest =>
   if n=src then true
   else if seen.contains n then sourceOccurs env src rest seen
   else
     let next := match env.find? n with
       | none => []
       | some c => c.type.getUsedConstants.toList ++ ((c.value? true).map (fun v=>v.getUsedConstants.toList)).getD []
     sourceOccurs env src (next++rest) (seen.insert n)
run_cmd liftTermElabM do
 let env ← getEnv
 let source := `Multiset.Nat.antidiagonal_succ
 let proof := `Peanlib.MultiAntiExact.exactSucc
 let some (.thmInfo raw) := env.find? source | throwError "source missing"
 let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
 unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
 let lev := raw.levelParams.map Level.param
 let proofExpr := mkConst proof lev
 let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
 let deps := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
 if sourceOccurs env source deps then throwError "original source theorem used transitively as proof"
 unless sourceOccurs env `Replay.arithmetic clean.value.getUsedConstants.toList do throwError "positive PA arithmetic export missing"
 unless sourceOccurs env `Replay.verified clean.value.getUsedConstants.toList do throwError "verified PA receipt not reached"
 let proofDeps ← collectAxioms proof
 unless proofDeps.isEmpty do throwError "saved theorem not axiom-free"
 let mut rawDeps : Array String := #[]
 for c in raw.type.getUsedConstants do
   for ax in ← collectAxioms c do
     unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
 unless rawDeps == #["Quot.sound","propext"] do throwError "raw source dependency mismatch"
 let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel rejected exact type conversion"
 let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
 let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected raw typed assignment"
 IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.MultiAntiExact.exactSucc