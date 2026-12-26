import TypedPiReadback
import RawSyntax
import EnvArena
import AuxReplay
import NativeNatIota
open Lean4Lean CompactDependent NativeTyping SourceTrace DeclarationGate
namespace ActualIota
def tr : List RawSyntax.Row := [
  ⟨1,true,0,.const `Nat []⟩,
  ⟨77,true,0,.lam 1 1⟩,
  ⟨3,true,0,.sort (.param 0)⟩,
  ⟨4,true,0,.pi 1 3⟩,
  ⟨5,false,1,.bvar 0⟩,
  ⟨6,true,0,.const `Nat.zero []⟩,
  ⟨7,false,1,.app 5 6⟩,
  ⟨8,false,3,.bvar 2⟩,
  ⟨9,false,3,.app 8 5⟩,
  ⟨10,false,4,.bvar 3⟩,
  ⟨11,true,0,.const `Nat.succ []⟩,
  ⟨12,false,2,.bvar 1⟩,
  ⟨13,false,2,.app 11 12⟩,
  ⟨14,false,4,.app 10 13⟩,
  ⟨15,false,3,.pi 9 14⟩,
  ⟨16,false,2,.pi 1 15⟩,
  ⟨25,false,2,.app 12 5⟩,
  ⟨26,true,0,.const `Nat.rec [(.param 0)]⟩,
  ⟨27,false,4,.app 26 10⟩,
  ⟨28,false,4,.app 27 8⟩,
  ⟨29,false,4,.app 28 12⟩,
  ⟨30,false,4,.app 29 5⟩,
  ⟨31,false,4,.app 25 30⟩,
  ⟨32,false,3,.lam 1 31⟩,
  ⟨33,false,2,.lam 16 32⟩,
  ⟨34,false,1,.lam 7 33⟩,
  ⟨35,true,0,.lam 4 34⟩,
  ⟨22,false,2,.lam 16 12⟩,
  ⟨23,false,1,.lam 7 22⟩,
  ⟨24,true,0,.lam 4 23⟩,
  ⟨2,true,0,.pi 1 1⟩,
  ⟨73,true,0,.pi 1 2⟩
]
def er : List EnvArena.Row := [
  ⟨0,0,.empty,[]⟩
]
def vr : List TypedPiReadback.Row := [
  ⟨7,14,.ordinary (.const `Nat.rec [(.succ .zero)])⟩,
  ⟨7,15,.ordinary (.closure ⟨.lam,77,0,0,none⟩)⟩,
  ⟨7,42,.ordinary (.fvar)⟩,
  ⟨7,43,.ordinary (.fvar)⟩,
  ⟨7,2,.ordinary (.const `Nat.succ [])⟩,
  ⟨7,1,.ordinary (.const `Nat.zero [])⟩,
  ⟨7,16,.ordinary (.app 2 1 none [1])⟩,
  ⟨7,44,.ordinary (.app 14 4 none [15, 42, 43, 16])⟩,
  ⟨7,48,.ordinary (.small 1 0)⟩,
  ⟨7,50,.ordinary (.closure ⟨.lam,35,0,2,none⟩)⟩,
  ⟨7,49,.ordinary (.small 0 0)⟩,
  ⟨7,51,.ordinary (.app 50 4 none [15, 42, 43, 49])⟩,
  ⟨7,52,.ordinary (.app 14 4 none [15, 42, 43, 49])⟩,
  ⟨7,54,.ordinary (.closure ⟨.lam,24,0,2,none⟩)⟩,
  ⟨7,55,.ordinary (.app 54 3 none [15, 42, 43])⟩,
  ⟨7,46,.ordinary (.app 43 2 none [1, 42])⟩,
  ⟨7,53,.ordinary (.app 43 2 none [49, 52])⟩,
  ⟨0,0,.ordinary (.const `Nat [])⟩,
  ⟨6,0,.ordinary (.const `Nat [])⟩,
  ⟨6,11,.ordinary (.closure ⟨.pi,73,0,0,some 0⟩)⟩
]
def ss : List (Nat×List VLevel) := [
  (0,[]),
  (1,[(.param 0),(.succ .zero)]),
  (2,[(.succ .zero),(.param 1)])
]
def cx : List (Nat×List Nat) := [
  (0,[]),
  (1,[10]),
  (2,[10, 12]),
  (3,[10, 12, 26]),
  (4,[33]),
  (5,[33, 34]),
  (6,[42]),
  (7,[42, 43])
]
def lt : List (Nat×Nat) := [
  (10,0),
  (12,11),
  (26,0),
  (33,0),
  (34,11),
  (42,0),
  (43,11)
]
def cn : List (Nat×ClosureMachine.ClosureNode) := [
  (11,⟨.pi,73,0,0,some 0⟩),
  (15,⟨.lam,77,0,0,none⟩),
  (50,⟨.lam,35,0,2,none⟩),
  (54,⟨.lam,24,0,2,none⟩)
]
def sp : List (Nat×(Nat×List Nat)) := [
  (16,(2,[1])),
  (17,(14,[15, 10, 12, 16])),
  (18,(12,[1, 10])),
  (19,(13,[0, 17, 18])),
  (24,(15,[1])),
  (27,(15,[26])),
  (28,(2,[26])),
  (29,(15,[28])),
  (31,(15,[16])),
  (36,(14,[15, 33, 34, 16])),
  (37,(35,[0, 36])),
  (39,(13,[0, 36, 36])),
  (44,(14,[15, 42, 43, 16])),
  (45,(13,[0, 44, 44])),
  (46,(43,[1, 42])),
  (47,(13,[0, 44, 46])),
  (51,(50,[15, 42, 43, 49])),
  (52,(14,[15, 42, 43, 49])),
  (53,(43,[49, 52])),
  (55,(54,[15, 42, 43]))
]
def tg : List (Nat×Tag) := [
  (0,.const),
  (1,.const),
  (2,.const),
  (7,.sort),
  (8,.sort),
  (9,.pi),
  (10,.fvar),
  (11,.pi),
  (12,.fvar),
  (13,.const),
  (14,.const),
  (15,.lam),
  (16,.app),
  (17,.app),
  (18,.app),
  (19,.app),
  (20,.pi),
  (21,.pi),
  (22,.pi),
  (23,.other),
  (24,.app),
  (25,.pi),
  (26,.fvar),
  (27,.app),
  (28,.app),
  (29,.app),
  (30,.pi),
  (31,.app),
  (32,.lam),
  (33,.fvar),
  (34,.fvar),
  (35,.const),
  (36,.app),
  (37,.app),
  (38,.pi),
  (39,.app),
  (40,.other),
  (41,.other),
  (42,.fvar),
  (43,.fvar),
  (44,.app),
  (45,.app),
  (46,.app),
  (47,.app),
  (48,.nat),
  (49,.nat),
  (50,.lam),
  (51,.app),
  (52,.app),
  (53,.app),
  (54,.lam),
  (55,.app)
]
def events : List NativeNatIota.Event := [
  ⟨7,44,16,48,`Nat.rec,`Nat.succ,1,35,50,51,0,1,2,0,1,false,false,false,.succ,[(.succ .zero)],[15, 42, 43, 16],[15, 42, 43, 49]⟩,
  ⟨7,52,49,49,`Nat.rec,`Nat.zero,0,24,54,55,0,1,2,0,0,false,false,false,.zero,[(.succ .zero)],[15, 42, 43, 49],[15, 42, 43]⟩
]
def ruleIds : List (Nat×Nat) := [
  (0,24),
  (1,35)
]

def lookup {α:Type} : List (Nat×α)→Nat→Option α
 | [],_=>none
 | (i,v)::xs,k=>if i=k then some v else lookup xs k
def makeContext (vals:List ScopedValue.View) (ids:List Nat) : Option (List RExpr) := do
  let rec walk : List Nat→List Nat→List RExpr→Option (List RExpr)
    | pre,[],g=>some g
    | pre,v::vs,g=>do
      let ctxId←(cx.find? (fun p=>p.2==pre)).map Prod.fst
      let t←lookup lt v
      let A←ScopedValue.readVal vals ctxId t
      walk (pre++[v]) vs (A::g)
  walk [] ids []

def actualObs : Option NativeNatIota.Obs := do
  let ts←RawSyntax.decode tr []
  let es←EnvArena.decode er #[]
  let envIds := er.map EnvArena.Row.rawId
  let envRead:=fun raw=>do let i←envIds.findIdx? (· == raw); es[i]?
  let tab:ScopedValue.Tables := ⟨RawSyntax.lookup ts,lookup ss,envRead,lookup cx⟩
  let vals←TypedPiReadback.decode tab vr []
  return ⟨fun i=>do makeContext vals (←lookup cx i),ScopedValue.readVal vals,tab.terms,lookup sp,
    fun n i=>if n=`Nat.rec then lookup ruleIds i else none⟩

def checkCases : Option (List Bool) := do
  let o ← actualObs
  return events.map fun e=>(NativeNatIota.check o e NatIotaAuthority.nty).isSome
#eval checkCases

set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
theorem bothPassed : checkCases=some [true,true] := by decide +kernel
def negative : Option (List Bool) := do
  let o ← actualObs
  let e ← events[0]?
  let a:=NatIotaAuthority.nty
  return [
    (NativeNatIota.check o {e with rhsExpr:=24} a).isNone,
    (NativeNatIota.check o {e with ordinal:=0} a).isNone,
    (NativeNatIota.check o {e with assembled:=[15,42,43,48]} a).isNone,
    (NativeNatIota.check o {e with major:=49} a).isNone,
    (NativeNatIota.check o {e with out:=55} a).isNone,
    (NativeNatIota.check o {e with eta:=true} a).isNone,
    (NativeNatIota.check o {e with levels:=[]} a).isNone]
theorem negativePassed : negative=some [true,true,true,true,true,true,true] := by decide +kernel
#print axioms bothPassed
#print axioms negativePassed


def typedObs (o:NativeNatIota.Obs) : NativeTyping.Obs :=
  ⟨NatIotaAuthority.env,0,
    fun c=>do let g ← o.contexts c; let ids ← lookup cx c; return ⟨ids.reverse,g.map erase⟩,
    fun c v=>(o.values c v).map erase,lookup tg,fun _=>none,fun _ v=>o.spines v⟩

def tree (o:NativeNatIota.Obs) : Option (List (NativeTyping.Checked (typedObs o))) := do
  let t:=typedObs o
  let es ← events[0]?
  let ez ← events[1]?
  let ps ← NativeNatIota.post o es NatIotaAuthority.nty 53 6
  let pz ← NativeNatIota.post o ez NatIotaAuthority.nty 42 6
  let s ← NativeNatIota.toFrame o t rfl rfl es NatIotaAuthority.nty 53 ps
  let c82 ← NativeNatIota.toFrame o t rfl rfl ez NatIotaAuthority.nty 42 pz
  let N:=erase NatIotaAuthority.nty
  let F:=VExpr.forallE N (.forallE N N)
  let e78 ← TypedLazy.eExact t 7 43 F
  let c80 ← NativeNatIota.sameRead t 7 49 1 N
  let e79 ← TypedLazy.fromCore t #[c80] 7 49 1 0 N
  let e81 ← TypedLazy.fromCore t #[c82] 7 52 42 0 N
  let ap ← ConversionFrames.cApp t #[e78,e79,e81] 7 53 46 43 43 0 F N
    [⟨49,1,1,none⟩,⟨52,42,2,none⟩] none
  let c77 ← NativeNatIota.completeLeft t #[s,ap] 7 44 46 53 0 1 N
  return [e78,c80,e79,c82,e81,c77]

def treeRaw : Option (List NativeTyping.Raw) := do
  let o ← actualObs
  return (←tree o).map NativeTyping.Checked.raw

def targetTree : List NativeTyping.Raw :=
  let N:=erase NatIotaAuthority.nty
  let F:=VExpr.forallE N (.forallE N N)
  [.E 7 43 43 F,.C 7 49 1 N,.E 7 49 1 N,.C 7 52 42 N,.E 7 52 42 N,.C 7 44 46 N]
#eval treeRaw.map List.length
theorem treePassed : treeRaw=some targetTree := by decide +kernel

def rootCtx : NativeTyping.Context :=
  let N:=erase NatIotaAuthority.nty
  ⟨[43,42],[.forallE N (.forallE N N),N]⟩
def rootL : RExpr := SleanIota.apps (.const `Nat.rec [.succ .zero]) [
  .lam NatIotaAuthority.nty NatIotaAuthority.nty,.bvar 1,.bvar 0,
  NatIotaAuthority.sc NatIotaAuthority.z]
def rootR : RExpr := SleanIota.apps (.bvar 0) [NatIotaAuthority.z,.bvar 1]
def rootWitness : Option (PLift (NatIotaAuthority.env.IsDefEq 0 rootCtx.gamma (erase rootL) (erase rootR) (erase NatIotaAuthority.nty))) := do
  let o ← actualObs
  let t ← tree o
  let q ← t.getLast?
  if h:q.sem=.eq rootCtx (erase rootL) (erase rootR) (erase NatIotaAuthority.nty) then
    have hp : NativeTyping.Valid NatIotaAuthority.env 0 (.eq rootCtx (erase rootL) (erase rootR) (erase NatIotaAuthority.nty)) := h ▸ q.proof
    return ⟨hp⟩
  else none
theorem rootExists : rootWitness.isSome = true := by decide +kernel
theorem root_sound : NatIotaAuthority.env.IsDefEq 0 rootCtx.gamma (erase rootL) (erase rootR) (erase NatIotaAuthority.nty) := by
  obtain ⟨w,_⟩:=Option.isSome_iff_exists.mp rootExists
  exact w.down

#print axioms treePassed
#print axioms rootExists
#print axioms root_sound

end ActualIota
