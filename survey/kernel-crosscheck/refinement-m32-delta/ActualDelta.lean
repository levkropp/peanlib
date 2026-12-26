import TypedPiReadback
import RawSyntax
import EnvArena
import AuxReplay
import DeltaAuthority
open Lean4Lean CompactDependent NativeTyping SourceTrace DeclarationGate
namespace ActualDelta
def tr : List RawSyntax.Row := [
  ⟨0,true,0,.sort (.param 0)⟩,
  ⟨4,false,1,.bvar 0⟩,
  ⟨19,false,1,.lam 4 4⟩,
  ⟨20,true,0,.lam 0 19⟩,
  ⟨58,true,0,.const `Unit []⟩,
  ⟨59,true,0,.const `id [(.succ .zero)]⟩,
  ⟨21,true,0,.sort .zero⟩,
  ⟨60,true,0,.app 59 21⟩,
  ⟨61,true,0,.const `Eq [(.succ .zero)]⟩,
  ⟨62,true,0,.app 61 58⟩,
  ⟨16,false,2,.bvar 1⟩,
  ⟨63,false,2,.app 62 16⟩,
  ⟨64,false,2,.app 63 4⟩,
  ⟨65,false,2,.app 60 64⟩,
  ⟨66,false,1,.pi 58 65⟩,
  ⟨67,true,0,.pi 58 66⟩,
  ⟨17,false,1,.pi 4 16⟩,
  ⟨18,true,0,.pi 0 17⟩,
  ⟨2,true,0,.sort (.param 1)⟩,
  ⟨22,false,2,.pi 16 21⟩,
  ⟨23,false,1,.pi 4 22⟩,
  ⟨24,true,0,.pi 2 23⟩,
  ⟨68,true,0,.const `Eq.refl [(.succ .zero)]⟩,
  ⟨69,true,0,.app 68 58⟩,
  ⟨70,false,2,.app 69 16⟩,
  ⟨71,false,1,.lam 58 70⟩,
  ⟨72,true,0,.lam 58 71⟩,
  ⟨25,true,0,.const `Eq [(.param 1)]⟩,
  ⟨26,false,2,.app 25 16⟩,
  ⟨27,false,2,.app 26 4⟩,
  ⟨28,false,2,.app 27 4⟩,
  ⟨29,false,1,.pi 4 28⟩,
  ⟨30,true,0,.pi 2 29⟩
]
def er : List EnvArena.Row := [
  ⟨0,0,.empty,[]⟩,
  ⟨1,2,.run [some 12,some 11] 0 2,[some 12,some 11]⟩,
  ⟨2,3,.run [some 7] 0 1,[some 7]⟩,
  ⟨3,4,.run [some 9] 0 1,[some 9]⟩,
  ⟨4,5,.run [none,some 9] 0 2,[none,some 9]⟩,
  ⟨5,7,.run [none,some 7] 0 2,[none,some 7]⟩,
  ⟨6,9,.run [none,some 20] 0 2,[none,some 20]⟩,
  ⟨7,10,.run [some 20,some 9] 0 2,[some 20,some 9]⟩,
  ⟨8,12,.run [some 28,some 27] 0 2,[some 28,some 27]⟩,
  ⟨9,13,.run [some 30,some 7] 0 2,[some 30,some 7]⟩
]
def vr : List TypedPiReadback.Row := [
  ⟨5,14,.ordinary (.const `Eq [(.succ .zero)])⟩,
  ⟨5,9,.ordinary (.const `Unit [])⟩,
  ⟨5,27,.ordinary (.fvar)⟩,
  ⟨5,29,.ordinary (.app 14 3 none [9, 27, 27])⟩,
  ⟨5,13,.ordinary (.const `id [(.succ .zero)])⟩,
  ⟨5,7,.ordinary (.sort .zero)⟩,
  ⟨5,28,.ordinary (.fvar)⟩,
  ⟨5,30,.ordinary (.app 14 3 none [9, 27, 28])⟩,
  ⟨5,31,.ordinary (.app 13 2 none [7, 30])⟩,
  ⟨5,34,.ordinary (.const `PUnit [(.succ .zero)])⟩,
  ⟨5,32,.ordinary (.closure ⟨.lam,20,0,1,none⟩)⟩,
  ⟨5,33,.ordinary (.app 32 2 none [7, 30])⟩,
  ⟨0,9,.ordinary (.const `Unit [])⟩,
  ⟨1,9,.ordinary (.const `Unit [])⟩,
  ⟨4,9,.ordinary (.const `Unit [])⟩
]
def ss : List (Nat×List VLevel) := [
  (0,[]),
  (1,[(.succ .zero),(.param 1)]),
  (2,[(.param 0),(.succ .zero)])
]
def cx : List (Nat×List Nat) := [
  (0,[]),
  (1,[11]),
  (2,[11, 12]),
  (3,[20]),
  (4,[27]),
  (5,[27, 28])
]
def lt : List (Nat×Nat) := [
  (11,9),
  (12,9),
  (20,9),
  (27,9),
  (28,9)
]
def cn : List (Nat×ClosureMachine.ClosureNode) := [
  (32,⟨.lam,20,0,1,none⟩)
]
def tg : List (Nat×Tag) := [
  (7,.sort),
  (8,.sort),
  (9,.const),
  (10,.pi),
  (11,.fvar),
  (12,.fvar),
  (13,.const),
  (14,.const),
  (15,.app),
  (16,.app),
  (17,.pi),
  (18,.pi),
  (19,.lam),
  (20,.fvar),
  (21,.const),
  (22,.app),
  (23,.pi),
  (24,.app),
  (25,.other),
  (26,.other),
  (27,.fvar),
  (28,.fvar),
  (29,.app),
  (30,.app),
  (31,.app),
  (32,.lam),
  (33,.app),
  (34,.const)
]
def sp : List (Nat×(Nat×List Nat)) := [
  (15,(14,[9, 11, 12])),
  (16,(13,[7, 15])),
  (22,(21,[9, 20])),
  (24,(14,[9, 20, 20])),
  (29,(14,[9, 27, 27])),
  (30,(14,[9, 27, 28])),
  (31,(13,[7, 30])),
  (33,(32,[7, 30]))
]

def lookup {α:Type} : List (Nat×α)→Nat→Option α
 | [],_=>none
 | (i,v)::xs,k=>if i=k then some v else lookup xs k
def makeContext (vals:List ScopedValue.View) (ids:List Nat) : Option Context := do
  let rec walk : List Nat→List Nat→List VExpr→Option Context
    | pre,[],g=>some ⟨pre.reverse,g⟩
    | pre,v::vs,g=>do
      let ctxId←(cx.find? (fun p=>p.2==pre)).map Prod.fst
      let t←lookup lt v
      let A←ScopedValue.readVal vals ctxId t
      walk (pre++[v]) vs (erase A::g)
  walk [] ids []
structure ProbeObs where
  o : NativeTyping.Obs
  cl : ClosureMachine.Obs
  ordered : o.env.Ordered
  envExact : o.env=DeltaAuthority.env
  universeExact : o.U=0

def actualObs : Option ProbeObs := do
  let ts←RawSyntax.decode tr []
  let es←EnvArena.decode er #[]
  let envIds := er.map EnvArena.Row.rawId
  let envRead:=fun raw=>do let i←envIds.findIdx? (· == raw); es[i]?
  let tab:ScopedValue.Tables := ⟨RawSyntax.lookup ts,lookup ss,envRead,lookup cx⟩
  let vals←TypedPiReadback.decode tab vr []
  let o:NativeTyping.Obs :=
    ⟨DeltaAuthority.env,0,fun i=>do makeContext vals (←lookup cx i),
      fun c v=>(ScopedValue.readVal vals c v).map erase,lookup tg,fun _=>none,fun _ v=>lookup sp v⟩
  let cl:ClosureMachine.Obs := ⟨tab.terms,tab.subs,tab.envs,ScopedValue.readVal vals,lookup cn⟩
  return ⟨o,cl,DeltaAuthority.ordered,rfl,rfl⟩

def probeUnfoldId : TypedLazy.RawUnfold := ⟨31,33,30,`id,1,2⟩
def probeUnfoldUnit : TypedLazy.RawUnfold := ⟨9,34,34,`Unit,1,0⟩
def probeUnit : TypedUnit.RawUnit := ⟨27,28,9,34,9,`PUnit,1,1⟩
-- Actual source frame 29 id unfold, actual 35 Unit unfold, actual 34 singleton.
def checkCases : Option (Bool×Bool×Bool) := do
  let b ← actualObs
  let a := TypedLazy.checkUnfold b.o (b.envExact.symm ▸ DeltaAuthority.deltaAuth) 5 (.sort .zero) probeUnfoldId
  let c := TypedLazy.checkUnfold b.o (b.envExact.symm ▸ DeltaAuthority.deltaAuth) 5 (.sort (.succ .zero)) probeUnfoldUnit
  let u := TypedUnit.checkUnit b.o (b.envExact.symm ▸ DeltaAuthority.unitAuth) (b.envExact.symm ▸ DeltaAuthority.deltaAuth) 5 probeUnit
  return (a.isSome,c.isSome,u.isSome)
#eval checkCases

def EQty : VExpr := (erase ProbeAuthority.eqTy).instL [.succ .zero]
def Uty : VExpr := .const `Unit []

/-- Complete actual C29 subtree, not just successful branch-entry telemetry.
Native 30/31/32 identity, 33 wraps 34, 35 is lazy terminal on reversed
pair. Additional reduction and congruence intermediates are separately proved. -/
def checkTree (b:ProbeObs) : Option (List (Checked b.o)) := do
  let o:=b.o
  let d ← TypedLazy.checkUnfold o (b.envExact.symm ▸ DeltaAuthority.deltaAuth) 5 (.sort .zero) probeUnfoldId
  let u ← TypedLazy.checkUnfold o (b.envExact.symm ▸ DeltaAuthority.deltaAuth) 5 (.sort (.succ .zero)) probeUnfoldUnit
  let c35 ← TypedLazy.reverseCore o #[u] 5 34 9 0 (.sort (.succ .zero))
  let c34 ← TypedUnit.checkUnit o (b.envExact.symm ▸ DeltaAuthority.unitAuth) (b.envExact.symm ▸ DeltaAuthority.deltaAuth) 5 probeUnit
  let e33 ← TypedLazy.fromCore o #[c34] 5 27 28 0 Uty
  let e30 ← TypedLazy.eExact o 5 14 EQty
  let e31 ← TypedLazy.eExact o 5 9 (.sort (.succ .zero))
  let e32 ← TypedLazy.eExact o 5 27 Uty
  let a ← ConversionFrames.cApp o #[e30,e31,e32,e33] 5 29 30 14 14 0 EQty (.sort .zero)
    [⟨9,9,1,none⟩,⟨27,27,2,none⟩,⟨27,28,3,none⟩] none
  let c29 ← TypedLazy.completeRight o #[a,d] 5 29 31 30 0 1 (.sort .zero)
  return [e30,e31,e32,c35,c34,e33,c29]

def exactTree : Option (List Raw) := do
  let b ← actualObs
  return (←checkTree b).map Checked.raw
def targetTree : List Raw :=
  [.E 5 14 14 EQty,.E 5 9 9 (.sort (.succ .zero)),.E 5 27 27 Uty,
   .C 5 34 9 (.sort (.succ .zero)),.C 5 27 28 Uty,.E 5 27 28 Uty,
   .C 5 29 31 (.sort .zero)]
theorem treePassed : exactTree = some targetTree := by decide +kernel
theorem casesPassed : checkCases = some (true,true,true) := by decide +kernel
#eval exactTree.map List.length
#print axioms treePassed
#print axioms casesPassed

/-- Tampered raw endpoint, mismatched head, wrong unit type/head, and
incomplete reduction step count must reject. -/
def negative : Option (List Bool) := do
  let b ← actualObs
  let d:=b.envExact.symm ▸ DeltaAuthority.deltaAuth
  let u:=b.envExact.symm ▸ DeltaAuthority.unitAuth
  return [
    (TypedLazy.checkUnfold b.o d 5 (.sort .zero) {probeUnfoldId with after:=29}).isNone,
    (TypedLazy.checkUnfold b.o d 5 (.sort .zero) {probeUnfoldId with name:=`Unit}).isNone,
    (TypedLazy.checkUnfold b.o d 5 (.sort .zero) {probeUnfoldId with steps2:=1}).isNone,
    (TypedUnit.checkUnit b.o u d 5 {probeUnit with whType:=9}).isNone,
    (TypedUnit.checkUnit b.o u d 5 {probeUnit with name:=`Unit}).isNone]
theorem rejectedTampering : negative=some [true,true,true,true,true] := by decide +kernel
#print axioms rejectedTampering


def expectedContext : Context := ⟨[28,27],[Uty,Uty]⟩
def eqApp (l r:VExpr) : VExpr := .app (.app (.app (.const `Eq [.succ .zero]) Uty) l) r
def rootLeft := eqApp (.bvar 1) (.bvar 1)
def rootRight : VExpr := .app (.app (.const `id [.succ .zero]) (.sort .zero)) (eqApp (.bvar 1) (.bvar 0))

def rootWitness : Option (PLift (DeltaAuthority.env.IsDefEq 0 expectedContext.gamma rootLeft rootRight (.sort .zero))) := do
  let b ← actualObs
  let q ← (←checkTree b).getLast?
  if h:q.sem=.eq expectedContext rootLeft rootRight (.sort .zero) then
    have hp:Valid b.o.env b.o.U (.eq expectedContext rootLeft rootRight (.sort .zero)) := h ▸ q.proof
    return ⟨b.envExact ▸ b.universeExact ▸ hp⟩
  else none
theorem rootExists : rootWitness.isSome=true := by decide +kernel
theorem actual_root_sound : DeltaAuthority.env.IsDefEq 0 expectedContext.gamma rootLeft rootRight (.sort .zero) := by
  obtain ⟨w,_⟩:=Option.isSome_iff_exists.mp rootExists
  exact w.down
#print axioms rootExists
#print axioms actual_root_sound

end ActualDelta
