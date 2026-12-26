import TypedPiReadback
import RawSyntax
import EnvArena
import AuxReplay
import NativeFormTerm
open Lean4Lean CompactDependent NativeTyping SourceTrace DeclarationGate
namespace ActualForm
def tr : List RawSyntax.Row := [
  ⟨146,true,0,.const `Peanis.Form []⟩,
  ⟨1,true,0,.const `Nat []⟩,
  ⟨315,true,0,.lam 146 1⟩,
  ⟨3,true,0,.sort (.param 0)⟩,
  ⟨153,true,0,.pi 146 3⟩,
  ⟨5,false,1,.bvar 0⟩,
  ⟨154,true,0,.const `Peanis.Form.bot []⟩,
  ⟨155,false,1,.app 5 154⟩,
  ⟨36,true,0,.const `Peanis.Term []⟩,
  ⟨10,false,4,.bvar 3⟩,
  ⟨156,true,0,.const `Peanis.Form.eq []⟩,
  ⟨12,false,2,.bvar 1⟩,
  ⟨157,false,2,.app 156 12⟩,
  ⟨158,false,2,.app 157 5⟩,
  ⟨159,false,4,.app 10 158⟩,
  ⟨160,false,3,.pi 36 159⟩,
  ⟨161,false,2,.pi 36 160⟩,
  ⟨47,false,5,.bvar 4⟩,
  ⟨162,true,0,.const `Peanis.Form.mem []⟩,
  ⟨163,false,2,.app 162 12⟩,
  ⟨164,false,2,.app 163 5⟩,
  ⟨165,false,5,.app 47 164⟩,
  ⟨166,false,4,.pi 1 165⟩,
  ⟨167,false,3,.pi 36 166⟩,
  ⟨53,false,6,.bvar 5⟩,
  ⟨54,false,6,.app 53 12⟩,
  ⟨55,false,7,.bvar 6⟩,
  ⟨56,false,7,.app 55 12⟩,
  ⟨57,false,8,.bvar 7⟩,
  ⟨168,true,0,.const `Peanis.Form.imp []⟩,
  ⟨169,false,4,.app 168 10⟩,
  ⟨8,false,3,.bvar 2⟩,
  ⟨170,false,4,.app 169 8⟩,
  ⟨171,false,8,.app 57 170⟩,
  ⟨172,false,7,.pi 56 171⟩,
  ⟨173,false,6,.pi 54 172⟩,
  ⟨174,false,5,.pi 146 173⟩,
  ⟨175,false,4,.pi 146 174⟩,
  ⟨84,false,6,.app 53 5⟩,
  ⟨176,true,0,.const `Peanis.Form.allN []⟩,
  ⟨177,false,2,.app 176 12⟩,
  ⟨178,false,7,.app 55 177⟩,
  ⟨179,false,6,.pi 84 178⟩,
  ⟨180,false,5,.pi 146 179⟩,
  ⟨76,false,7,.app 55 5⟩,
  ⟨181,true,0,.const `Peanis.Form.allS []⟩,
  ⟨182,false,2,.app 181 12⟩,
  ⟨183,false,8,.app 57 182⟩,
  ⟨184,false,7,.pi 76 183⟩,
  ⟨185,false,6,.pi 146 184⟩,
  ⟨222,false,5,.app 47 12⟩,
  ⟨223,false,5,.app 222 5⟩,
  ⟨224,true,0,.const `Peanis.Form.rec [(.param 0)]⟩,
  ⟨67,false,9,.bvar 8⟩,
  ⟨225,false,9,.app 224 67⟩,
  ⟨226,false,9,.app 225 57⟩,
  ⟨227,false,9,.app 226 55⟩,
  ⟨228,false,9,.app 227 53⟩,
  ⟨229,false,9,.app 228 47⟩,
  ⟨230,false,9,.app 229 10⟩,
  ⟨231,false,9,.app 230 8⟩,
  ⟨232,false,9,.app 231 12⟩,
  ⟨233,false,9,.app 223 232⟩,
  ⟨234,false,9,.app 231 5⟩,
  ⟨235,false,9,.app 233 234⟩,
  ⟨236,false,8,.lam 146 235⟩,
  ⟨237,false,7,.lam 146 236⟩,
  ⟨238,false,6,.lam 185 237⟩,
  ⟨239,false,5,.lam 180 238⟩,
  ⟨240,false,4,.lam 175 239⟩,
  ⟨241,false,3,.lam 167 240⟩,
  ⟨242,false,2,.lam 161 241⟩,
  ⟨243,false,1,.lam 155 242⟩,
  ⟨244,true,0,.lam 153 243⟩,
  ⟨195,false,6,.lam 185 53⟩,
  ⟨196,false,5,.lam 180 195⟩,
  ⟨197,false,4,.lam 175 196⟩,
  ⟨198,false,3,.lam 167 197⟩,
  ⟨199,false,2,.lam 161 198⟩,
  ⟨200,false,1,.lam 155 199⟩,
  ⟨201,true,0,.lam 153 200⟩,
  ⟨9,false,3,.app 8 5⟩,
  ⟨245,false,8,.app 224 57⟩,
  ⟨246,false,8,.app 245 55⟩,
  ⟨247,false,8,.app 246 53⟩,
  ⟨248,false,8,.app 247 47⟩,
  ⟨249,false,8,.app 248 10⟩,
  ⟨250,false,8,.app 249 8⟩,
  ⟨251,false,8,.app 250 12⟩,
  ⟨252,false,8,.app 251 5⟩,
  ⟨253,false,8,.app 9 252⟩,
  ⟨254,false,7,.lam 146 253⟩,
  ⟨255,false,6,.lam 185 254⟩,
  ⟨256,false,5,.lam 180 255⟩,
  ⟨257,false,4,.lam 175 256⟩,
  ⟨258,false,3,.lam 167 257⟩,
  ⟨259,false,2,.lam 161 258⟩,
  ⟨260,false,1,.lam 155 259⟩,
  ⟨261,true,0,.lam 153 260⟩,
  ⟨202,false,7,.app 56 5⟩,
  ⟨203,false,6,.lam 36 202⟩,
  ⟨204,false,5,.lam 36 203⟩,
  ⟨205,false,6,.lam 185 204⟩,
  ⟨206,false,5,.lam 180 205⟩,
  ⟨207,false,4,.lam 175 206⟩,
  ⟨208,false,3,.lam 167 207⟩,
  ⟨209,false,2,.lam 161 208⟩,
  ⟨210,false,1,.lam 155 209⟩,
  ⟨211,true,0,.lam 153 210⟩,
  ⟨305,true,0,.pi 36 1⟩,
  ⟨306,true,0,.pi 36 305⟩,
  ⟨2,true,0,.pi 1 1⟩,
  ⟨307,true,0,.pi 36 2⟩,
  ⟨308,true,0,.pi 1 2⟩,
  ⟨309,true,0,.pi 146 308⟩,
  ⟨310,true,0,.pi 146 309⟩,
  ⟨311,true,0,.pi 146 2⟩
]
def er : List EnvArena.Row := [
  ⟨0,0,.empty,[]⟩
]
def vr : List TypedPiReadback.Row := [
  ⟨26,23,.ordinary (.const `Peanis.Form.rec [(.succ .zero)])⟩,
  ⟨26,24,.ordinary (.closure ⟨.lam,315,0,0,none⟩)⟩,
  ⟨26,97,.ordinary (.fvar)⟩,
  ⟨26,98,.ordinary (.fvar)⟩,
  ⟨26,99,.ordinary (.fvar)⟩,
  ⟨26,100,.ordinary (.fvar)⟩,
  ⟨26,101,.ordinary (.fvar)⟩,
  ⟨26,102,.ordinary (.fvar)⟩,
  ⟨26,25,.ordinary (.const `Peanis.Form.imp [])⟩,
  ⟨26,26,.ordinary (.const `Peanis.Form.bot [])⟩,
  ⟨26,27,.ordinary (.const `Peanis.Form.allN [])⟩,
  ⟨26,28,.ordinary (.const `Peanis.Form.eq [])⟩,
  ⟨26,29,.ordinary (.const `Peanis.Term.zero [])⟩,
  ⟨26,30,.ordinary (.const `Peanis.Term.var [])⟩,
  ⟨26,1,.ordinary (.const `Nat.zero [])⟩,
  ⟨26,31,.ordinary (.app 30 1 none [1])⟩,
  ⟨26,32,.ordinary (.app 28 2 none [29, 31])⟩,
  ⟨26,33,.ordinary (.app 27 1 none [32])⟩,
  ⟨26,34,.ordinary (.app 25 2 none [26, 33])⟩,
  ⟨26,103,.ordinary (.app 23 8 none [24, 97, 98, 99, 100, 101, 102, 34])⟩,
  ⟨26,109,.ordinary (.closure ⟨.lam,244,0,2,none⟩)⟩,
  ⟨26,110,.ordinary (.app 109 9 none [24, 97, 98, 99, 100, 101, 102, 26, 33])⟩,
  ⟨26,111,.ordinary (.app 23 8 none [24, 97, 98, 99, 100, 101, 102, 26])⟩,
  ⟨26,114,.ordinary (.closure ⟨.lam,201,0,2,none⟩)⟩,
  ⟨26,115,.ordinary (.app 114 7 none [24, 97, 98, 99, 100, 101, 102])⟩,
  ⟨26,112,.ordinary (.app 23 8 none [24, 97, 98, 99, 100, 101, 102, 33])⟩,
  ⟨26,116,.ordinary (.closure ⟨.lam,261,0,2,none⟩)⟩,
  ⟨26,117,.ordinary (.app 116 8 none [24, 97, 98, 99, 100, 101, 102, 32])⟩,
  ⟨26,118,.ordinary (.app 23 8 none [24, 97, 98, 99, 100, 101, 102, 32])⟩,
  ⟨26,120,.ordinary (.closure ⟨.lam,211,0,2,none⟩)⟩,
  ⟨26,121,.ordinary (.app 120 9 none [24, 97, 98, 99, 100, 101, 102, 29, 31])⟩,
  ⟨26,105,.ordinary (.app 98 2 none [29, 31])⟩,
  ⟨26,106,.ordinary (.app 101 2 none [32, 105])⟩,
  ⟨26,119,.ordinary (.app 101 2 none [32, 118])⟩,
  ⟨26,107,.ordinary (.app 100 4 none [26, 33, 97, 106])⟩,
  ⟨26,113,.ordinary (.app 100 4 none [26, 33, 111, 112])⟩,
  ⟨0,0,.ordinary (.const `Nat [])⟩,
  ⟨21,11,.ordinary (.const `Peanis.Term [])⟩,
  ⟨21,12,.ordinary (.closure ⟨.pi,306,0,0,some 11⟩)⟩,
  ⟨22,11,.ordinary (.const `Peanis.Term [])⟩,
  ⟨22,14,.ordinary (.closure ⟨.pi,307,0,0,some 11⟩)⟩,
  ⟨23,16,.ordinary (.const `Peanis.Form [])⟩,
  ⟨23,17,.ordinary (.closure ⟨.pi,310,0,0,some 16⟩)⟩,
  ⟨24,16,.ordinary (.const `Peanis.Form [])⟩,
  ⟨24,19,.ordinary (.closure ⟨.pi,311,0,0,some 16⟩)⟩,
  ⟨25,16,.ordinary (.const `Peanis.Form [])⟩,
  ⟨25,19,.ordinary (.closure ⟨.pi,311,0,0,some 16⟩)⟩
]
def ss : List (Nat×List VLevel) := [
  (0,[]),
  (1,[(.param 0),(.succ .zero)]),
  (2,[(.succ .zero),(.param 1)])
]
def cx : List (Nat×List Nat) := [
  (0,[]),
  (1,[10]),
  (2,[10, 13]),
  (3,[10, 13, 15]),
  (4,[10, 13, 15, 18]),
  (5,[10, 13, 15, 18, 20]),
  (6,[10, 13, 15, 18, 20, 21]),
  (7,[10, 13, 15, 18, 20, 21, 46]),
  (8,[10, 13, 15, 18, 20, 21, 46, 47]),
  (9,[10, 13, 15, 18, 20, 21, 51]),
  (10,[10, 13, 15, 18, 20, 21, 51, 52]),
  (11,[10, 13, 15, 18, 20, 21, 57]),
  (12,[10, 13, 15, 18, 20, 21, 57, 58]),
  (13,[10, 13, 15, 18, 20, 21, 64]),
  (14,[10, 13, 15, 18, 20, 21, 69]),
  (15,[80]),
  (16,[80, 81]),
  (17,[80, 81, 82]),
  (18,[80, 81, 82, 83]),
  (19,[80, 81, 82, 83, 84]),
  (20,[80, 81, 82, 83, 84, 85]),
  (21,[97]),
  (22,[97, 98]),
  (23,[97, 98, 99]),
  (24,[97, 98, 99, 100]),
  (25,[97, 98, 99, 100, 101]),
  (26,[97, 98, 99, 100, 101, 102])
]
def lt : List (Nat×Nat) := [
  (10,0),
  (13,12),
  (15,14),
  (18,17),
  (20,19),
  (21,19),
  (46,11),
  (47,11),
  (51,11),
  (52,0),
  (57,16),
  (58,16),
  (64,16),
  (69,16),
  (80,0),
  (81,12),
  (82,14),
  (83,17),
  (84,19),
  (85,19),
  (97,0),
  (98,12),
  (99,14),
  (100,17),
  (101,19),
  (102,19)
]
def cn : List (Nat×ClosureMachine.ClosureNode) := [
  (12,⟨.pi,306,0,0,some 11⟩),
  (14,⟨.pi,307,0,0,some 11⟩),
  (17,⟨.pi,310,0,0,some 16⟩),
  (19,⟨.pi,311,0,0,some 16⟩),
  (24,⟨.lam,315,0,0,none⟩),
  (109,⟨.lam,244,0,2,none⟩),
  (114,⟨.lam,201,0,2,none⟩),
  (116,⟨.lam,261,0,2,none⟩),
  (120,⟨.lam,211,0,2,none⟩)
]
def sp : List (Nat×(Nat×List Nat)) := [
  (31,(30,[1])),
  (32,(28,[29, 31])),
  (33,(27,[32])),
  (34,(25,[26, 33])),
  (35,(23,[24, 10, 13, 15, 18, 20, 21, 34])),
  (36,(13,[29, 31])),
  (37,(20,[32, 36])),
  (38,(18,[26, 33, 10, 37])),
  (39,(22,[0, 35, 38])),
  (44,(24,[26])),
  (48,(28,[46, 47])),
  (49,(24,[48])),
  (54,(53,[51, 52])),
  (55,(24,[54])),
  (59,(24,[57])),
  (60,(24,[58])),
  (61,(25,[57, 58])),
  (62,(24,[61])),
  (65,(24,[64])),
  (66,(27,[64])),
  (67,(24,[66])),
  (70,(24,[69])),
  (72,(71,[69])),
  (73,(24,[72])),
  (78,(24,[34])),
  (87,(23,[24, 80, 81, 82, 83, 84, 85, 34])),
  (88,(86,[0, 87])),
  (90,(22,[0, 87, 87])),
  (103,(23,[24, 97, 98, 99, 100, 101, 102, 34])),
  (104,(22,[0, 103, 103])),
  (105,(98,[29, 31])),
  (106,(101,[32, 105])),
  (107,(100,[26, 33, 97, 106])),
  (108,(22,[0, 103, 107])),
  (110,(109,[24, 97, 98, 99, 100, 101, 102, 26, 33])),
  (111,(23,[24, 97, 98, 99, 100, 101, 102, 26])),
  (112,(23,[24, 97, 98, 99, 100, 101, 102, 33])),
  (113,(100,[26, 33, 111, 112])),
  (115,(114,[24, 97, 98, 99, 100, 101, 102])),
  (117,(116,[24, 97, 98, 99, 100, 101, 102, 32])),
  (118,(23,[24, 97, 98, 99, 100, 101, 102, 32])),
  (119,(101,[32, 118])),
  (121,(120,[24, 97, 98, 99, 100, 101, 102, 29, 31]))
]
def tg : List (Nat×Tag) := [
  (0,.const),
  (1,.const),
  (7,.sort),
  (8,.sort),
  (9,.pi),
  (10,.fvar),
  (11,.const),
  (12,.pi),
  (13,.fvar),
  (14,.pi),
  (15,.fvar),
  (16,.const),
  (17,.pi),
  (18,.fvar),
  (19,.pi),
  (20,.fvar),
  (21,.fvar),
  (22,.const),
  (23,.const),
  (24,.lam),
  (25,.const),
  (26,.const),
  (27,.const),
  (28,.const),
  (29,.const),
  (30,.const),
  (31,.app),
  (32,.app),
  (33,.app),
  (34,.app),
  (35,.app),
  (36,.app),
  (37,.app),
  (38,.app),
  (39,.app),
  (40,.pi),
  (41,.pi),
  (42,.pi),
  (43,.other),
  (44,.app),
  (45,.pi),
  (46,.fvar),
  (47,.fvar),
  (48,.app),
  (49,.app),
  (50,.pi),
  (51,.fvar),
  (52,.fvar),
  (53,.const),
  (54,.app),
  (55,.app),
  (56,.pi),
  (57,.fvar),
  (58,.fvar),
  (59,.app),
  (60,.app),
  (61,.app),
  (62,.app),
  (63,.pi),
  (64,.fvar),
  (65,.app),
  (66,.app),
  (67,.app),
  (68,.pi),
  (69,.fvar),
  (70,.app),
  (71,.const),
  (72,.app),
  (73,.app),
  (74,.pi),
  (75,.pi),
  (76,.pi),
  (77,.pi),
  (78,.app),
  (79,.lam),
  (80,.fvar),
  (81,.fvar),
  (82,.fvar),
  (83,.fvar),
  (84,.fvar),
  (85,.fvar),
  (86,.const),
  (87,.app),
  (88,.app),
  (89,.pi),
  (90,.app),
  (91,.other),
  (92,.other),
  (93,.other),
  (94,.other),
  (95,.other),
  (96,.other),
  (97,.fvar),
  (98,.fvar),
  (99,.fvar),
  (100,.fvar),
  (101,.fvar),
  (102,.fvar),
  (103,.app),
  (104,.app),
  (105,.app),
  (106,.app),
  (107,.app),
  (108,.app),
  (109,.lam),
  (110,.app),
  (111,.app),
  (112,.app),
  (113,.app),
  (114,.lam),
  (115,.app),
  (116,.lam),
  (117,.app),
  (118,.app),
  (119,.app),
  (120,.lam),
  (121,.app)
]
def events : List NativeNatIota.Event := [
  ⟨26,103,34,34,`Peanis.Form.rec,`Peanis.Form.imp,3,244,109,110,0,1,6,0,2,false,false,false,.ctor,[(.succ .zero)],[24, 97, 98, 99, 100, 101, 102, 34],[24, 97, 98, 99, 100, 101, 102, 26, 33]⟩,
  ⟨26,111,26,26,`Peanis.Form.rec,`Peanis.Form.bot,0,201,114,115,0,1,6,0,0,false,false,false,.ctor,[(.succ .zero)],[24, 97, 98, 99, 100, 101, 102, 26],[24, 97, 98, 99, 100, 101, 102]⟩,
  ⟨26,112,33,33,`Peanis.Form.rec,`Peanis.Form.allN,4,261,116,117,0,1,6,0,1,false,false,false,.ctor,[(.succ .zero)],[24, 97, 98, 99, 100, 101, 102, 33],[24, 97, 98, 99, 100, 101, 102, 32]⟩,
  ⟨26,118,32,32,`Peanis.Form.rec,`Peanis.Form.eq,1,211,120,121,0,1,6,0,2,false,false,false,.ctor,[(.succ .zero)],[24, 97, 98, 99, 100, 101, 102, 32],[24, 97, 98, 99, 100, 101, 102, 29, 31]⟩
]
def ruleIds : List (Nat×Nat) := [
  (0,201),
  (1,211),
  (2,221),
  (3,244),
  (4,261),
  (5,270)
]
def plans : List FormTermTree.Plan := [
  ⟨⟨166,165,26,.E,100,100,[]⟩,.ident⟩,
  ⟨⟨167,165,26,.E,26,26,[]⟩,.ident⟩,
  ⟨⟨168,165,26,.E,33,33,[]⟩,.ident⟩,
  ⟨⟨170,169,26,.C,111,97,[]⟩,.finish 1 12⟩,
  ⟨⟨169,165,26,.E,111,97,[170]⟩,.core 3⟩,
  ⟨⟨173,172,26,.E,101,101,[]⟩,.ident⟩,
  ⟨⟨174,172,26,.E,32,32,[]⟩,.ident⟩,
  ⟨⟨176,175,26,.C,118,105,[]⟩,.finish 3 12⟩,
  ⟨⟨175,172,26,.E,118,105,[176]⟩,.core 7⟩,
  ⟨⟨172,171,26,.C,112,106,[173, 174, 175]⟩,.app 2 12 119 5 [6, 8]⟩,
  ⟨⟨171,165,26,.E,112,106,[172]⟩,.core 9⟩,
  ⟨⟨165,164,26,.C,103,107,[166, 167, 168, 169, 171]⟩,.app 0 12 113 0 [1, 2, 4, 10]⟩
]
def expectedIds : List Nat := [166, 167, 168, 170, 169, 173, 174, 176, 175, 172, 171, 165]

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
    fun n i=>if n=`Peanis.Form.rec then lookup ruleIds i else none⟩

def checkCases : Option (List Bool) := do
  let o ← actualObs
  return events.map fun e=>(NativeFormTerm.check o e NatIotaAuthority.nty).isSome
#eval checkCases

set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
#eval checkCases == some [true,true,true,true]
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

end ActualForm
