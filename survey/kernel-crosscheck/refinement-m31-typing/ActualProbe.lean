import TypedPiReadback
import RawSyntax
import EnvArena
import AuxReplay
import ProbeAuthority
open Lean4Lean CompactDependent NativeTyping SourceTrace DeclarationGate
namespace ActualProbe
def tr : List RawSyntax.Row := [
  ⟨3,true,0,.sort .zero⟩,
  ⟨1,false,1,.bvar 0⟩,
  ⟨42,true,0,.const `Eq [.zero]⟩,
  ⟨2,false,2,.bvar 1⟩,
  ⟨43,false,2,.app 42 2⟩,
  ⟨44,false,2,.app 43 1⟩,
  ⟨45,false,2,.app 44 1⟩,
  ⟨46,false,1,.pi 1 45⟩,
  ⟨47,true,0,.pi 3 46⟩,
  ⟨0,true,0,.sort (.param 0)⟩,
  ⟨4,false,2,.pi 2 3⟩,
  ⟨5,false,1,.pi 1 4⟩,
  ⟨6,true,0,.pi 0 5⟩,
  ⟨48,true,0,.const `Eq.refl [.zero]⟩,
  ⟨49,false,2,.app 48 2⟩,
  ⟨50,false,2,.app 49 1⟩,
  ⟨51,false,1,.lam 1 50⟩,
  ⟨52,true,0,.lam 3 51⟩,
  ⟨7,true,0,.const `Eq [(.param 0)]⟩,
  ⟨8,false,2,.app 7 2⟩,
  ⟨9,false,2,.app 8 1⟩,
  ⟨10,false,2,.app 9 1⟩,
  ⟨11,false,1,.pi 1 10⟩,
  ⟨12,true,0,.pi 0 11⟩
]
def er : List EnvArena.Row := [
  ⟨0,0,.empty,[]⟩,
  ⟨1,1,.run [some 10] 0 1,[some 10]⟩,
  ⟨2,2,.run [some 11,some 10] 0 2,[some 11,some 10]⟩,
  ⟨3,3,.run [none,some 10] 0 2,[none,some 10]⟩,
  ⟨4,5,.run [some 16] 0 1,[some 16]⟩,
  ⟨5,6,.run [some 17,some 16] 0 2,[some 17,some 16]⟩,
  ⟨6,7,.run [some 24] 0 1,[some 24]⟩,
  ⟨7,8,.run [some 25,some 24] 0 2,[some 25,some 24]⟩
]
def vr : List TypedPiReadback.Row := [
  ⟨0,7,.ordinary (.sort .zero)⟩,
  ⟨0,9,.ordinary (.closure ⟨.pi,47,0,0,some 7⟩)⟩,
  ⟨0,8,.ordinary (.sort (.succ .zero))⟩,
  ⟨1,10,.ordinary (.fvar)⟩,
  ⟨1,7,.ordinary (.sort .zero)⟩,
  ⟨2,12,.ordinary (.const `Eq [.zero])⟩,
  ⟨2,10,.ordinary (.fvar)⟩,
  ⟨2,11,.ordinary (.fvar)⟩,
  ⟨2,13,.ordinary (.app 12 3 none [10, 11, 11])⟩,
  ⟨2,7,.ordinary (.sort .zero)⟩,
  ⟨2,14,.ordinary (.closure ⟨.pi,6,0,1,some 7⟩)⟩,
  ⟨0,15,.ordinary (.closure ⟨.lam,52,0,0,none⟩)⟩,
  ⟨3,16,.ordinary (.fvar)⟩,
  ⟨4,12,.ordinary (.const `Eq [.zero])⟩,
  ⟨4,16,.ordinary (.fvar)⟩,
  ⟨4,17,.ordinary (.fvar)⟩,
  ⟨4,21,.ordinary (.app 12 3 none [16, 17, 17])⟩,
  ⟨3,22,.piTyped ⟨51,17,21,16,4⟩⟩,
  ⟨0,23,.piTyped ⟨52,16,22,7,3⟩⟩,
  ⟨3,7,.ordinary (.sort .zero)⟩,
  ⟨4,18,.ordinary (.const `Eq.refl [.zero])⟩,
  ⟨4,19,.ordinary (.app 18 2 none [16, 17])⟩,
  ⟨4,7,.ordinary (.sort .zero)⟩,
  ⟨4,20,.ordinary (.closure ⟨.pi,12,0,1,some 7⟩)⟩,
  ⟨6,12,.ordinary (.const `Eq [.zero])⟩,
  ⟨6,24,.ordinary (.fvar)⟩,
  ⟨6,25,.ordinary (.fvar)⟩,
  ⟨6,26,.ordinary (.app 12 3 none [24, 25, 25])⟩,
  ⟨5,24,.ordinary (.fvar)⟩
]
def ss : List (Nat×List VLevel) := [
  (0,[]),
  (1,[.zero])
]
def cx : List (Nat×List Nat) := [
  (0,[]),
  (1,[10]),
  (2,[10, 11]),
  (3,[16]),
  (4,[16, 17]),
  (5,[24]),
  (6,[24, 25])
]
def lt : List (Nat×Nat) := [
  (10,7),
  (11,10),
  (16,7),
  (17,16),
  (24,7),
  (25,24)
]
def cn : List (Nat×ClosureMachine.ClosureNode) := [
  (9,⟨.pi,47,0,0,some 7⟩),
  (14,⟨.pi,6,0,1,some 7⟩),
  (15,⟨.lam,52,0,0,none⟩),
  (20,⟨.pi,12,0,1,some 7⟩)
]
def tg : List (Nat×Tag) := [
  (7,.sort),
  (8,.sort),
  (9,.pi),
  (10,.fvar),
  (11,.fvar),
  (12,.const),
  (13,.app),
  (14,.pi),
  (15,.lam),
  (16,.fvar),
  (17,.fvar),
  (18,.const),
  (19,.app),
  (20,.pi),
  (21,.app),
  (22,.other),
  (23,.other),
  (24,.fvar),
  (25,.fvar),
  (26,.app)
]
def sp : List (Nat×(Nat×List Nat)) := [
  (13,(12,[10, 11, 11])),
  (19,(18,[16, 17])),
  (21,(12,[16, 17, 17])),
  (26,(12,[24, 25, 25]))
]
def auxSpecs : List AuxReplay.AuxSpec := [
  .exactType 2 10 7,
  .exactType 2 11 10,
  .exactType 0 7 8,
  .exactType 4 16 7,
  .type 6 26 (.sort .zero),
  .type 0 7 (.sort (.succ .zero)),
  .type 5 24 (.sort .zero)
]
def plans : List Plan := [
  ⟨⟨2,1,0,.T,7,none,8,none,.tSort,[]⟩,.tSort 0 7 8⟩,
  ⟨⟨3,1,1,.T,10,none,7,none,.tLocal,[]⟩,.tLocal 1 10 7⟩,
  ⟨⟨5,4,2,.T,12,none,14,none,.tConst,[]⟩,.tConst 2 12 14⟩,
  ⟨⟨7,6,2,.T,10,none,7,none,.tCache,[]⟩,.tCache 2 10 7 0⟩,
  ⟨⟨6,4,2,.A,10,some 7,1,some 7,.aIdentity,[7]⟩,.aIdentity 2 10 7 10⟩,
  ⟨⟨9,8,2,.T,11,none,10,none,.tLocal,[]⟩,.tLocal 2 11 10⟩,
  ⟨⟨8,4,2,.A,11,some 10,1,some 10,.aIdentity,[9]⟩,.aIdentity 2 11 10 12⟩,
  ⟨⟨11,10,2,.T,11,none,10,none,.tCache,[]⟩,.tCache 2 11 10 1⟩,
  ⟨⟨10,4,2,.A,11,some 10,1,some 10,.aIdentity,[11]⟩,.aIdentity 2 11 10 14⟩,
  ⟨⟨4,1,2,.T,13,none,7,none,.tApp,[5, 6, 8, 10]⟩,.tApp 2 13 7 12 14 9 [⟨10,7,7,11,none⟩,⟨11,10,10,13,none⟩,⟨11,10,10,15,none⟩]⟩,
  ⟨⟨1,0,0,.T,9,none,7,none,.tPi,[2, 3, 4]⟩,.tPi 0 9 7 [⟨1,10,7,8,7,none⟩,⟨2,11,10,7,8,none⟩] ⟨13,7,16,none⟩⟩,
  ⟨⟨13,12,0,.T,7,none,8,none,.tCache,[]⟩,.tCache 0 7 8 2⟩,
  ⟨⟨14,12,3,.T,16,none,7,none,.tLocal,[]⟩,.tLocal 3 16 7⟩,
  ⟨⟨16,15,4,.T,18,none,20,none,.tConst,[]⟩,.tConst 4 18 20⟩,
  ⟨⟨18,17,4,.T,16,none,7,none,.tCache,[]⟩,.tCache 4 16 7 3⟩,
  ⟨⟨17,15,4,.A,16,some 7,1,some 7,.aIdentity,[18]⟩,.aIdentity 4 16 7 21⟩,
  ⟨⟨20,19,4,.T,17,none,16,none,.tLocal,[]⟩,.tLocal 4 17 16⟩,
  ⟨⟨19,15,4,.A,17,some 16,1,some 16,.aIdentity,[20]⟩,.aIdentity 4 17 16 23⟩,
  ⟨⟨15,12,4,.T,19,none,21,none,.tApp,[16, 17, 19]⟩,.tApp 4 19 21 18 20 20 [⟨16,7,7,22,none⟩,⟨17,16,16,24,none⟩]⟩,
  ⟨⟨12,0,0,.T,15,none,23,none,.tLam,[13, 14, 15]⟩,.tLam 0 15 23 [⟨3,16,7,8,18,none⟩,⟨4,17,16,7,19,none⟩] ⟨19,21,25,none⟩ none⟩,
  ⟨⟨23,22,6,.E,26,some 26,1,none,.eIdentity,[]⟩,.eIdentity 6 26 7 4 (.sort .zero)⟩,
  ⟨⟨22,21,0,.C,23,some 9,1,none,.cBinder,[23]⟩,.cBinder 0 23 9 (.sort (.imax (.succ .zero) (.imax .zero .zero))) [⟨5,24,7,7,(.succ .zero),5,true,0⟩,⟨6,25,24,24,.zero,6,true,0⟩] ⟨26,26,(.sort .zero),27⟩ none⟩,
  ⟨⟨21,0,0,.E,23,some 9,1,none,.eCore,[22]⟩,.eCore 0 23 9 28 (.sort (.imax (.succ .zero) (.imax .zero .zero)))⟩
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
  envExact : o.env=ProbeAuthority.env
  universeExact : o.U=0

def actualObs : Option ProbeObs := do
  let ts←RawSyntax.decode tr []
  let es←EnvArena.decode er #[]
  let envIds := er.map EnvArena.Row.rawId
  let envRead:=fun raw=>do let i←envIds.findIdx? (· == raw); es[i]?
  let tab:ScopedValue.Tables := ⟨RawSyntax.lookup ts,lookup ss,envRead,lookup cx⟩
  let vals←TypedPiReadback.decode tab vr []
  let o:NativeTyping.Obs :=
    ⟨ProbeAuthority.env,0,fun i=>do makeContext vals (←lookup cx i),
      fun c v=>(ScopedValue.readVal vals c v).map erase,lookup tg,fun _=>none,fun _ v=>lookup sp v⟩
  let cl:ClosureMachine.Obs := ⟨tab.terms,tab.subs,tab.envs,ScopedValue.readVal vals,lookup cn⟩
  return ⟨o,cl,ProbeAuthority.ordered,rfl,rfl⟩
def runFrames : Option (Nat×Nat) := do
  let b←actualObs
  let h←AuxReplay.buildAux b.o auxSpecs
  let r←AuxReplay.replay b.o b.ordered h #[] plans
  return (h.size,r.frames.length)
#eval runFrames
end ActualProbe
