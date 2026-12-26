import TypedPiReadback
import RawSyntax
import EnvArena
import AuxReplay
import NativeFormTerm
open Lean4Lean CompactDependent NativeTyping SourceTrace DeclarationGate
namespace ActualTerm
def tr : List RawSyntax.Row := [
  ⟨36,true,0,.const `Peanis.Term []⟩,
  ⟨1,true,0,.const `Nat []⟩,
  ⟨187,true,0,.lam 36 1⟩,
  ⟨3,true,0,.sort (.param 0)⟩,
  ⟨40,true,0,.pi 36 3⟩,
  ⟨12,false,2,.bvar 1⟩,
  ⟨41,true,0,.const `Peanis.Term.var []⟩,
  ⟨5,false,1,.bvar 0⟩,
  ⟨42,false,1,.app 41 5⟩,
  ⟨43,false,2,.app 12 42⟩,
  ⟨44,false,1,.pi 1 43⟩,
  ⟨45,true,0,.const `Peanis.Term.zero []⟩,
  ⟨46,false,2,.app 12 45⟩,
  ⟨10,false,4,.bvar 3⟩,
  ⟨17,false,4,.app 10 5⟩,
  ⟨47,false,5,.bvar 4⟩,
  ⟨48,true,0,.const `Peanis.Term.succ []⟩,
  ⟨49,false,2,.app 48 12⟩,
  ⟨50,false,5,.app 47 49⟩,
  ⟨51,false,4,.pi 17 50⟩,
  ⟨52,false,3,.pi 36 51⟩,
  ⟨53,false,6,.bvar 5⟩,
  ⟨54,false,6,.app 53 12⟩,
  ⟨55,false,7,.bvar 6⟩,
  ⟨56,false,7,.app 55 12⟩,
  ⟨57,false,8,.bvar 7⟩,
  ⟨58,true,0,.const `Peanis.Term.add []⟩,
  ⟨59,false,4,.app 58 10⟩,
  ⟨8,false,3,.bvar 2⟩,
  ⟨60,false,4,.app 59 8⟩,
  ⟨61,false,8,.app 57 60⟩,
  ⟨62,false,7,.pi 56 61⟩,
  ⟨63,false,6,.pi 54 62⟩,
  ⟨64,false,5,.pi 36 63⟩,
  ⟨65,false,4,.pi 36 64⟩,
  ⟨66,false,8,.app 57 12⟩,
  ⟨67,false,9,.bvar 8⟩,
  ⟨68,true,0,.const `Peanis.Term.mul []⟩,
  ⟨69,false,4,.app 68 10⟩,
  ⟨70,false,4,.app 69 8⟩,
  ⟨71,false,9,.app 67 70⟩,
  ⟨72,false,8,.pi 66 71⟩,
  ⟨73,false,7,.pi 56 72⟩,
  ⟨74,false,6,.pi 36 73⟩,
  ⟨75,false,5,.pi 36 74⟩,
  ⟨114,false,4,.app 10 12⟩,
  ⟨115,false,4,.app 114 5⟩,
  ⟨98,true,0,.const `Peanis.Term.rec [(.param 0)]⟩,
  ⟨116,false,8,.app 98 57⟩,
  ⟨117,false,8,.app 116 55⟩,
  ⟨118,false,8,.app 117 53⟩,
  ⟨119,false,8,.app 118 47⟩,
  ⟨120,false,8,.app 119 10⟩,
  ⟨121,false,8,.app 120 8⟩,
  ⟨122,false,8,.app 121 12⟩,
  ⟨123,false,8,.app 115 122⟩,
  ⟨124,false,8,.app 121 5⟩,
  ⟨125,false,8,.app 123 124⟩,
  ⟨126,false,7,.lam 36 125⟩,
  ⟨127,false,6,.lam 36 126⟩,
  ⟨128,false,5,.lam 75 127⟩,
  ⟨129,false,4,.lam 65 128⟩,
  ⟨130,false,3,.lam 52 129⟩,
  ⟨131,false,2,.lam 46 130⟩,
  ⟨132,false,1,.lam 44 131⟩,
  ⟨133,true,0,.lam 40 132⟩,
  ⟨92,false,5,.lam 75 10⟩,
  ⟨93,false,4,.lam 65 92⟩,
  ⟨94,false,3,.lam 52 93⟩,
  ⟨95,false,2,.lam 46 94⟩,
  ⟨96,false,1,.lam 44 95⟩,
  ⟨97,true,0,.lam 40 96⟩,
  ⟨99,false,7,.app 98 55⟩,
  ⟨100,false,7,.app 99 53⟩,
  ⟨101,false,7,.app 100 47⟩,
  ⟨102,false,7,.app 101 10⟩,
  ⟨103,false,7,.app 102 8⟩,
  ⟨104,false,7,.app 103 12⟩,
  ⟨105,false,7,.app 104 5⟩,
  ⟨106,false,7,.app 17 105⟩,
  ⟨107,false,6,.lam 36 106⟩,
  ⟨108,false,5,.lam 75 107⟩,
  ⟨109,false,4,.lam 65 108⟩,
  ⟨110,false,3,.lam 52 109⟩,
  ⟨111,false,2,.lam 46 110⟩,
  ⟨112,false,1,.lam 44 111⟩,
  ⟨113,true,0,.lam 40 112⟩,
  ⟨2,true,0,.pi 1 1⟩,
  ⟨180,true,0,.pi 36 2⟩,
  ⟨181,true,0,.pi 1 2⟩,
  ⟨182,true,0,.pi 36 181⟩,
  ⟨183,true,0,.pi 36 182⟩
]
def er : List EnvArena.Row := [
  ⟨0,0,.empty,[]⟩
]
def vr : List TypedPiReadback.Row := [
  ⟨21,20,.ordinary (.const `Peanis.Term.rec [(.succ .zero)])⟩,
  ⟨21,21,.ordinary (.closure ⟨.lam,187,0,0,none⟩)⟩,
  ⟨21,80,.ordinary (.fvar)⟩,
  ⟨21,81,.ordinary (.fvar)⟩,
  ⟨21,82,.ordinary (.fvar)⟩,
  ⟨21,83,.ordinary (.fvar)⟩,
  ⟨21,84,.ordinary (.fvar)⟩,
  ⟨21,22,.ordinary (.const `Peanis.Term.add [])⟩,
  ⟨21,23,.ordinary (.const `Peanis.Term.zero [])⟩,
  ⟨21,24,.ordinary (.const `Peanis.Term.succ [])⟩,
  ⟨21,25,.ordinary (.app 24 1 none [23])⟩,
  ⟨21,26,.ordinary (.app 22 2 none [23, 25])⟩,
  ⟨21,85,.ordinary (.app 20 7 none [21, 80, 81, 82, 83, 84, 26])⟩,
  ⟨21,90,.ordinary (.closure ⟨.lam,133,0,2,none⟩)⟩,
  ⟨21,91,.ordinary (.app 90 8 none [21, 80, 81, 82, 83, 84, 23, 25])⟩,
  ⟨21,92,.ordinary (.app 20 7 none [21, 80, 81, 82, 83, 84, 23])⟩,
  ⟨21,95,.ordinary (.closure ⟨.lam,97,0,2,none⟩)⟩,
  ⟨21,96,.ordinary (.app 95 6 none [21, 80, 81, 82, 83, 84])⟩,
  ⟨21,93,.ordinary (.app 20 7 none [21, 80, 81, 82, 83, 84, 25])⟩,
  ⟨21,97,.ordinary (.closure ⟨.lam,113,0,2,none⟩)⟩,
  ⟨21,98,.ordinary (.app 97 7 none [21, 80, 81, 82, 83, 84, 23])⟩,
  ⟨21,87,.ordinary (.app 82 2 none [23, 81])⟩,
  ⟨21,99,.ordinary (.app 82 2 none [23, 92])⟩,
  ⟨21,88,.ordinary (.app 83 4 none [23, 25, 81, 87])⟩,
  ⟨21,94,.ordinary (.app 83 4 none [23, 25, 92, 93])⟩,
  ⟨0,0,.ordinary (.const `Nat [])⟩,
  ⟨0,9,.ordinary (.closure ⟨.pi,2,0,0,some 0⟩)⟩,
  ⟨17,0,.ordinary (.const `Nat [])⟩,
  ⟨18,13,.ordinary (.const `Peanis.Term [])⟩,
  ⟨18,14,.ordinary (.closure ⟨.pi,180,0,0,some 13⟩)⟩,
  ⟨19,13,.ordinary (.const `Peanis.Term [])⟩,
  ⟨19,16,.ordinary (.closure ⟨.pi,183,0,0,some 13⟩)⟩,
  ⟨20,13,.ordinary (.const `Peanis.Term [])⟩,
  ⟨20,16,.ordinary (.closure ⟨.pi,183,0,0,some 13⟩)⟩
]
def ss : List (Nat×List VLevel) := [
  (0,[]),
  (1,[(.param 0),(.succ .zero)]),
  (2,[(.succ .zero),(.param 1)])
]
def cx : List (Nat×List Nat) := [
  (0,[]),
  (1,[11]),
  (2,[11, 12]),
  (3,[11, 12, 15]),
  (4,[11, 12, 15, 17]),
  (5,[11, 12, 15, 17, 18]),
  (6,[11, 12, 15, 17, 18, 36]),
  (7,[11, 12, 15, 17, 18, 42]),
  (8,[11, 12, 15, 17, 18, 47]),
  (9,[11, 12, 15, 17, 18, 47, 48]),
  (10,[11, 12, 15, 17, 18, 54]),
  (11,[11, 12, 15, 17, 18, 54, 55]),
  (12,[65]),
  (13,[65, 66]),
  (14,[65, 66, 67]),
  (15,[65, 66, 67, 68]),
  (16,[65, 66, 67, 68, 69]),
  (17,[80]),
  (18,[80, 81]),
  (19,[80, 81, 82]),
  (20,[80, 81, 82, 83]),
  (21,[80, 81, 82, 83, 84])
]
def lt : List (Nat×Nat) := [
  (11,9),
  (12,0),
  (15,14),
  (17,16),
  (18,16),
  (36,0),
  (42,13),
  (47,13),
  (48,13),
  (54,13),
  (55,13),
  (65,9),
  (66,0),
  (67,14),
  (68,16),
  (69,16),
  (80,9),
  (81,0),
  (82,14),
  (83,16),
  (84,16)
]
def cn : List (Nat×ClosureMachine.ClosureNode) := [
  (9,⟨.pi,2,0,0,some 0⟩),
  (14,⟨.pi,180,0,0,some 13⟩),
  (16,⟨.pi,183,0,0,some 13⟩),
  (21,⟨.lam,187,0,0,none⟩),
  (90,⟨.lam,133,0,2,none⟩),
  (95,⟨.lam,97,0,2,none⟩),
  (97,⟨.lam,113,0,2,none⟩)
]
def sp : List (Nat×(Nat×List Nat)) := [
  (25,(24,[23])),
  (26,(22,[23, 25])),
  (27,(20,[21, 11, 12, 15, 17, 18, 26])),
  (28,(15,[23, 12])),
  (29,(17,[23, 25, 12, 28])),
  (30,(19,[0, 27, 29])),
  (38,(37,[36])),
  (39,(21,[38])),
  (40,(21,[23])),
  (43,(21,[42])),
  (44,(24,[42])),
  (45,(21,[44])),
  (49,(21,[47])),
  (50,(21,[48])),
  (51,(22,[47, 48])),
  (52,(21,[51])),
  (56,(21,[54])),
  (57,(21,[55])),
  (59,(58,[54, 55])),
  (60,(21,[59])),
  (63,(21,[26])),
  (71,(20,[21, 65, 66, 67, 68, 69, 26])),
  (72,(70,[0, 71])),
  (74,(19,[0, 71, 71])),
  (85,(20,[21, 80, 81, 82, 83, 84, 26])),
  (86,(19,[0, 85, 85])),
  (87,(82,[23, 81])),
  (88,(83,[23, 25, 81, 87])),
  (89,(19,[0, 85, 88])),
  (91,(90,[21, 80, 81, 82, 83, 84, 23, 25])),
  (92,(20,[21, 80, 81, 82, 83, 84, 23])),
  (93,(20,[21, 80, 81, 82, 83, 84, 25])),
  (94,(83,[23, 25, 92, 93])),
  (96,(95,[21, 80, 81, 82, 83, 84])),
  (98,(97,[21, 80, 81, 82, 83, 84, 23])),
  (99,(82,[23, 92]))
]
def tg : List (Nat×Tag) := [
  (0,.const),
  (7,.sort),
  (8,.sort),
  (9,.pi),
  (10,.pi),
  (11,.fvar),
  (12,.fvar),
  (13,.const),
  (14,.pi),
  (15,.fvar),
  (16,.pi),
  (17,.fvar),
  (18,.fvar),
  (19,.const),
  (20,.const),
  (21,.lam),
  (22,.const),
  (23,.const),
  (24,.const),
  (25,.app),
  (26,.app),
  (27,.app),
  (28,.app),
  (29,.app),
  (30,.app),
  (31,.pi),
  (32,.pi),
  (33,.pi),
  (34,.other),
  (35,.pi),
  (36,.fvar),
  (37,.const),
  (38,.app),
  (39,.app),
  (40,.app),
  (41,.pi),
  (42,.fvar),
  (43,.app),
  (44,.app),
  (45,.app),
  (46,.pi),
  (47,.fvar),
  (48,.fvar),
  (49,.app),
  (50,.app),
  (51,.app),
  (52,.app),
  (53,.pi),
  (54,.fvar),
  (55,.fvar),
  (56,.app),
  (57,.app),
  (58,.const),
  (59,.app),
  (60,.app),
  (61,.pi),
  (62,.pi),
  (63,.app),
  (64,.lam),
  (65,.fvar),
  (66,.fvar),
  (67,.fvar),
  (68,.fvar),
  (69,.fvar),
  (70,.const),
  (71,.app),
  (72,.app),
  (73,.pi),
  (74,.app),
  (75,.other),
  (76,.other),
  (77,.other),
  (78,.other),
  (79,.other),
  (80,.fvar),
  (81,.fvar),
  (82,.fvar),
  (83,.fvar),
  (84,.fvar),
  (85,.app),
  (86,.app),
  (87,.app),
  (88,.app),
  (89,.app),
  (90,.lam),
  (91,.app),
  (92,.app),
  (93,.app),
  (94,.app),
  (95,.lam),
  (96,.app),
  (97,.lam),
  (98,.app),
  (99,.app)
]
def events : List NativeNatIota.Event := [
  ⟨21,85,26,26,`Peanis.Term.rec,`Peanis.Term.add,3,133,90,91,0,1,5,0,2,false,false,false,.ctor,[(.succ .zero)],[21, 80, 81, 82, 83, 84, 26],[21, 80, 81, 82, 83, 84, 23, 25]⟩,
  ⟨21,92,23,23,`Peanis.Term.rec,`Peanis.Term.zero,1,97,95,96,0,1,5,0,0,false,false,false,.ctor,[(.succ .zero)],[21, 80, 81, 82, 83, 84, 23],[21, 80, 81, 82, 83, 84]⟩,
  ⟨21,93,25,25,`Peanis.Term.rec,`Peanis.Term.succ,2,113,97,98,0,1,5,0,1,false,false,false,.ctor,[(.succ .zero)],[21, 80, 81, 82, 83, 84, 25],[21, 80, 81, 82, 83, 84, 23]⟩
]
def ruleIds : List (Nat×Nat) := [
  (0,91),
  (1,97),
  (2,113),
  (3,133),
  (4,145)
]
def plans : List FormTermTree.Plan := [
  ⟨⟨140,139,21,.E,83,83,[]⟩,.ident⟩,
  ⟨⟨141,139,21,.E,23,23,[]⟩,.ident⟩,
  ⟨⟨142,139,21,.E,25,25,[]⟩,.ident⟩,
  ⟨⟨144,143,21,.C,92,81,[]⟩,.finish 1 12⟩,
  ⟨⟨143,139,21,.E,92,81,[144]⟩,.core 3⟩,
  ⟨⟨147,146,21,.E,82,82,[]⟩,.ident⟩,
  ⟨⟨148,146,21,.E,23,23,[]⟩,.ident⟩,
  ⟨⟨149,146,21,.E,92,81,[]⟩,.memo 4⟩,
  ⟨⟨146,145,21,.C,93,87,[147, 148, 149]⟩,.app 2 12 99 5 [6, 7]⟩,
  ⟨⟨145,139,21,.E,93,87,[146]⟩,.core 8⟩,
  ⟨⟨139,138,21,.C,85,88,[140, 141, 142, 143, 145]⟩,.app 0 12 94 0 [1, 2, 4, 9]⟩
]
def expectedIds : List Nat := [140, 141, 142, 144, 143, 147, 148, 149, 146, 145, 139]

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
    fun n i=>if n=`Peanis.Term.rec then lookup ruleIds i else none⟩

def checkCases : Option (List Bool) := do
  let o ← actualObs
  return events.map fun e=>(NativeFormTerm.check o e NatIotaAuthority.nty).isSome
#eval checkCases

set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
#eval checkCases == some [true,true,true]
def typedObs (o:NativeNatIota.Obs) : NativeTyping.Obs :=
  ⟨FormTermAuthority.env,0,
    fun c=>do let g ← o.contexts c; let ids ← lookup cx c; return ⟨ids.reverse,g.map erase⟩,
    fun c v=>(o.values c v).map erase,lookup tg,fun _=>none,fun _ v=>o.spines v⟩
def tree (o:NativeNatIota.Obs) : Option (List (FormTermTree.Verified (typedObs o))) :=
  FormTermTree.replay o (typedObs o) rfl rfl events [] plans
def treeIds : Option (List Nat) := do
  let o ← actualObs
  return (←tree o).map (·.f.id)
#eval treeIds
#eval treeIds == some expectedIds

def negative : Option (List Bool) := do
  let o ← actualObs
  let e ← events[0]?
  let a:=NatIotaAuthority.nty
  return [
    (NativeFormTerm.check o {e with rhsExpr:=0} a).isNone,
    (NativeFormTerm.check o {e with ordinal:=99} a).isNone,
    (NativeFormTerm.check o {e with assembled:=e.assembled.reverse} a).isNone,
    (NativeFormTerm.check o {e with major:=0} a).isNone,
    (NativeFormTerm.check o {e with nfields:=0} a).isNone,
    (NativeFormTerm.check o {e with eta:=true} a).isNone,
    (NativeFormTerm.check o {e with levels:=[]} a).isNone]
#eval negative




def oneCase (i:Nat) : Option Bool := do
  let o ← actualObs
  let e ← events[i]?
  return (NativeFormTerm.check o e NatIotaAuthority.nty).isSome
theorem pass0 : oneCase 0=some true := by decide +kernel
theorem pass1 : oneCase 1=some true := by decide +kernel
theorem pass2 : oneCase 2=some true := by decide +kernel
def oneNegative (i:Nat) : Option Bool := do
  let o ← actualObs
  let e ← events[0]?
  let a:=NatIotaAuthority.nty
  let altered:=match i with
    | 0=>{e with rhsExpr:=0}
    | 1=>{e with ordinal:=99}
    | 2=>{e with assembled:=e.assembled.reverse}
    | 3=>{e with major:=0}
    | 4=>{e with nfields:=0}
    | 5=>{e with eta:=true}
    | _=>{e with levels:=[]}
  return (NativeFormTerm.check o altered a).isNone
theorem neg0 : oneNegative 0=some true := by decide +kernel
theorem neg1 : oneNegative 1=some true := by decide +kernel
theorem neg2 : oneNegative 2=some true := by decide +kernel
theorem neg3 : oneNegative 3=some true := by decide +kernel
theorem neg4 : oneNegative 4=some true := by decide +kernel
theorem neg5 : oneNegative 5=some true := by decide +kernel
theorem neg6 : oneNegative 6=some true := by decide +kernel
#print axioms pass0
#print axioms pass1
#print axioms pass2
#print axioms neg0
#print axioms neg1
#print axioms neg2
#print axioms neg3
#print axioms neg4
#print axioms neg5
#print axioms neg6


end ActualTerm
