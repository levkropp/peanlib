import WholeReceipt
open Lean Elab Command WholeSource WholeReceipt
namespace WholeAdversarial

def reject (label:String) (action:CommandElabM Unit) : CommandElabM Unit := do
 let failed←try
   action
   pure false
 catch _=>pure true
 unless failed do throwError "adversarial test unexpectedly admitted: {label}"
 logInfo m!"rejected {label}"

def priorFor (f:Frame) : WholeReceipt.State :=
 ⟨(WholeData.frames.takeWhile (fun q=>q.id != f.id)).reverse.map (fun q=>(⟨q,[]⟩:Receipt)),[],[],0,0⟩

def typedName (v t:Nat) : Name := .str `WholeReceipt s!"type_{v}_{t}"
def eqName (l r:Nat) : Name := .str `GenuineConversion s!"whole_eq_{l}_{r}"

def recoverState (b:GenuineConversion.Bound) : CommandElabM WholeReceipt.State := do
 let mut st : WholeReceipt.State := {}
 for f in WholeData.frames do
   match f.mode with
   | .T =>
     let q:Typed:=⟨f.left,f.result,typedName f.left f.result⟩
     if !(st.types.any fun p=>p.valueId==q.valueId && p.typeId==q.typeId) then st:={st with types:=q::st.types}
     st:={st with prior:=⟨f,[q.proofName]⟩::st.prior}
   | .A =>
     let q:Typed:=⟨f.left,f.actualType,typedName f.left f.actualType⟩
     let r:Typed:=⟨f.left,f.right,typedName f.left f.right⟩
     for w in [q,r] do
       if !(st.types.any fun p=>p.valueId==w.valueId && p.typeId==w.typeId) then st:={st with types:=w::st.types}
     st:={st with prior:=⟨f,[q.proofName,r.proofName]⟩::st.prior}
   | .E | .C =>
     let name:=eqName f.left f.right
     if !(st.equals.any fun q=>q.leftId==f.left && q.rightId==f.right) then
       let e←getEnv
       let some (.thmInfo h):=e.find? name | throwError "missing actual saved equality witness"
       let .const `Eq [u]:=h.type.getAppFn | throwError "bad stored equality head"
       let #[A,l,r]:=h.type.getAppArgs | throwError "bad stored equality shape"
       let q:Equality:=⟨f.left,f.right,⟨name,A,u,l,r⟩⟩
       validateEquality b q
       st:={st with equals:=q::st.equals}
     st:={st with prior:=⟨f,[name]⟩::st.prior}
 return st

set_option maxHeartbeats 10000000 in
run_cmd do
 let b←GenuineConversion.require readback "whole readback for adversarial suite"
 let full←recoverState b
 let t←GenuineConversion.require (WholeData.frames.find? (fun f=>f.mode==.T)) "T frame"
 let a←GenuineConversion.require (WholeData.frames.find? (fun f=>f.mode==.A && f.actualType != f.right)) "nonidentity A frame"
 let m←GenuineConversion.require (WholeData.frames.find? (fun f=>f.mode==.E && f.marker=="memo")) "memo frame"
 let c←GenuineConversion.require (WholeData.frames.find? (fun f=>f.mode==.C)) "C frame"
 reject "tampered T source branch" (assertShape (priorFor t) {t with marker:="unverified"})
 reject "tampered A inferred type" (assertShape (priorFor a) {a with actualType:=a.right})
 reject "tampered memo source reference" (assertShape (priorFor m) {m with memo:=some 999999})
 reject "tampered C source marker" (assertShape (priorFor c) {c with marker:="external-native"})
 let q←GenuineConversion.require full.types.head? "typed receipt"
 reject "forged typed cache proof name" (validateTyped b {q with proofName:=`GenuineReceipt.directProof})
 let e←GenuineConversion.require full.equals.head? "equality receipt"
 reject "forged equality cache proof name" (validateEquality b {e with edge:={e.edge with n:=`GenuineReceipt.directProof}})

 reject "wrong actual type" (do
   let x←GenuineConversion.readVal b 20
   let A←GenuineConversion.readVal b 12
   let u←GenuineConversion.sortLevel A
   let _←GenuineConversion.ktype (mkAppN (.const `Eq.refl [u]) #[A,x])
   pure ())
 reject "nondefinitional equality" (do
   let x←GenuineConversion.readVal b 20
   let y←GenuineConversion.readVal b 22
   let A←GenuineConversion.ktype x
   let u←GenuineConversion.sortLevel A
   let p:=mkAppN (.const `Eq.refl [u]) #[A,x]
   let ty←GenuineConversion.ktype p
   let expected:=mkAppN (.const `Eq [u]) #[A,x,y]
   let env←getEnv
   let .ok true:=Kernel.isDefEq env {} ty expected | throwError "candidate false Eq witness type rejected")

 reject "missing/reordered source frame inventory" (finish b {full with prior:=full.prior.reverse} WholeData.target)
 reject "wrong structured target" (finish b full {WholeData.target with name:=`GenuineReceipt.wrong})
 reject "mutated original proof ExprID" (finish b full {WholeData.target with valueExpr:=WholeData.target.typeExpr})
 reject "mutated original type ExprID" (finish b full {WholeData.target with typeExpr:=WholeData.target.valueExpr})
 reject "mutated native final value ID" (finish b full {WholeData.target with valueVal:=WholeData.target.typeVal})
 let er←GenuineConversion.require WholeData.envs.head? "raw env row"
 unless (EnvArena.decode ({er with observed:=[some 0]}::WholeData.envs.drop 1) #[]).isNone do
   throwError "corrupted raw env publication accepted"
 logInfo "rejected corrupted original runtime logical environment publication"
 logInfo "14 adversarial source, typed evidence, target and environment checks rejected"
end WholeAdversarial