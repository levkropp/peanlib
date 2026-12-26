import ActualClosure
import ClosureTrace
open Lean4Lean CompactDependent ClosureMachine ClosureTrace ActualClosure
structure LinkedRow (o:Obs) where
  c : Checked o
  i : CheckedInst o
  proof : Link o c i
def runLinked : Option (Nat×Nat×Nat×Nat) := do
  let o←actualObs
  let cs←cc.mapM fun (id,k,v)=>do return (id,(←boundClosure o k v).val)
  let bs←bc.mapM fun (id,k,v)=>do return (id,(←boundBVar o k v).val)
  let is←ic.mapM fun (id,k)=>do return (id,(←boundInst o k).val)
  let ls : List (LinkedRow o)←links.mapM fun (a,b)=>do
    let c←lookup cs a
    let i←lookup is b
    let h←link o c i
    return ⟨c,i,h⟩
  return (cs.length,bs.length,is.length,ls.length)
#eval runLinked
set_option maxRecDepth 100000 in
set_option maxHeartbeats 500000 in
theorem exactLinked : runLinked=some (25,24,2,2) := by decide +kernel
#print axioms exactLinked