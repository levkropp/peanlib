import EvalBinding
open Lean4Lean CompactDependent NativeEval RawReadback EvalMachine EvalBinding
namespace ActualEval
def tr0 : List RawTerm.Row := [
  ⟨0,2359,true,.constant `Peanis.Derives []⟩,
  ⟨1,5,true,.constant `Peanis.Theory.pa []⟩,
  ⟨2,3239,true,.constant `List.nil [.zero]⟩,
  ⟨3,209,true,.constant `Peanis.Form []⟩,
  ⟨4,3240,true,.app 2 3⟩,
  ⟨5,239,true,.constant `Peanis.Form.allN []⟩,
  ⟨6,231,true,.constant `Peanis.Form.imp []⟩
]
def rawTermRows : List RawTerm.Row := [tr0].flatten
def rawTerms : Array Nat := (rawTermRows.map RawTerm.Row.rawId).toArray
def rawValues : Array Nat := #[9,10,11,12,13,14,15]
def rawSubs : Array Nat := #[0]
def levels : Array (List VLevel) := #[[(.param 0),(.param 1),(.param 2),(.param 3)]]
def vr0 : List Row := [
  ⟨0,true,.constant `Peanis.Derives []⟩,
  ⟨1,true,.constant `Peanis.Theory.pa []⟩,
  ⟨2,true,.constant `List.nil [.zero]⟩,
  ⟨3,true,.constant `Peanis.Form []⟩,
  ⟨4,true,.app 2 1 none [3]⟩,
  ⟨5,true,.constant `Peanis.Form.allN []⟩,
  ⟨6,true,.constant `Peanis.Form.imp []⟩
]
def rows : List Row := [vr0].flatten
def ev0 : List Event := [
  .miss ⟨0,0,0⟩ 0 [],
  .miss ⟨1,0,0⟩ 1 [],
  .miss ⟨2,0,0⟩ 2 [],
  .miss ⟨3,0,0⟩ 3 [],
  .miss ⟨4,0,0⟩ 4 [2, 3],
  .miss ⟨5,0,0⟩ 5 [],
  .hit ⟨5,0,0⟩ 5 5,
  .hit ⟨5,0,0⟩ 5 5,
  .hit ⟨5,0,0⟩ 5 5,
  .hit ⟨5,0,0⟩ 5 5,
  .hit ⟨5,0,0⟩ 5 5,
  .hit ⟨5,0,0⟩ 5 5,
  .miss ⟨6,0,0⟩ 6 [],
  .hit ⟨6,0,0⟩ 6 12,
  .hit ⟨5,0,0⟩ 5 5,
  .hit ⟨6,0,0⟩ 6 12
]
def events : List Event := [ev0].flatten
def re0 : List RawEvent := [
  ⟨2,2359,0,0,9,false,[]⟩,
  ⟨3,5,0,0,10,false,[]⟩,
  ⟨5,3239,0,0,11,false,[]⟩,
  ⟨6,209,0,0,12,false,[]⟩,
  ⟨4,3240,0,0,13,false,[5, 6]⟩,
  ⟨8,239,0,0,14,false,[]⟩,
  ⟨10,239,0,0,14,true,[8]⟩,
  ⟨12,239,0,0,14,true,[8]⟩,
  ⟨14,239,0,0,14,true,[8]⟩,
  ⟨16,239,0,0,14,true,[8]⟩,
  ⟨18,239,0,0,14,true,[8]⟩,
  ⟨20,239,0,0,14,true,[8]⟩,
  ⟨22,231,0,0,15,false,[]⟩,
  ⟨24,231,0,0,15,true,[22]⟩,
  ⟨26,239,0,0,14,true,[8]⟩,
  ⟨28,231,0,0,15,true,[22]⟩
]
def rawEvents : Array RawEvent := [re0].flatten.toArray
def ids : Ids := ⟨rawTerms,rawValues,rawSubs,rawEvents.map RawEvent.id⟩
def uniqueIds : Bool := decide (rawTerms.toList.Nodup ∧ rawValues.toList.Nodup ∧ rawSubs.toList.Nodup ∧ ids.events.toList.Nodup)
def runActual : Option (Nat × Nat × Nat × Nat) := do
  let ts ← RawTermInvariant.run RawTermInvariant.empty rawTermRows
  let vs ← RawReadback.decode rows #[]
  if !uniqueIds || !EvalBinding.checkAll ids ts events.toArray rawEvents then none else
    let obs : Obs := ⟨fun i=>ts.terms[i]?,fun i=>levels[i]?,fun i=>(vs[i]?).map View.expr⟩
    let ps ← EvalMachine.run obs events #[]
    return (ts.terms.size,vs.size,levels.size,ps.size)
#eval runActual
end ActualEval
