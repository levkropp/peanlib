import ScopedValue
import EnvArena
import RawSyntax
import ClosureLink
open Lean4Lean CompactDependent ClosureMachine
namespace ActualClosure
def tr0 : List RawSyntax.Row := [
  ⟨832,true,0,.sort (.param 3)⟩,
  ⟨7,false,2,.bvar 1⟩,
  ⟨836,true,0,.const `PProd [(.param 0),(.param 3)]⟩,
  ⟨10,false,4,.bvar 3⟩,
  ⟨837,false,4,.app 836 10⟩,
  ⟨28,false,3,.bvar 2⟩,
  ⟨838,false,4,.app 837 28⟩,
  ⟨839,false,3,.pi 7 838⟩,
  ⟨840,false,2,.pi 7 839⟩,
  ⟨841,false,1,.pi 832 840⟩,
  ⟨103,true,0,.const `Peanis.Term []⟩,
  ⟨1695,true,0,.lam 103 103⟩,
  ⟨880,true,0,.const `PProd [(.param 0),(.max (.succ .zero) (.param 0))]⟩,
  ⟨4,false,1,.bvar 0⟩,
  ⟨11,false,4,.app 10 4⟩,
  ⟨915,false,4,.app 880 11⟩,
  ⟨1528,true,0,.const `Peanis.Term.below [(.param 0)]⟩,
  ⟨1539,false,4,.app 1528 10⟩,
  ⟨1540,false,4,.app 1539 4⟩,
  ⟨1541,false,4,.app 915 1540⟩,
  ⟨1542,false,3,.lam 103 1541⟩,
  ⟨74,true,0,.const `Nat []⟩,
  ⟨921,true,0,.const `PProd.mk [(.param 0),(.max (.succ .zero) (.param 0))]⟩,
  ⟨108,true,0,.const `Peanis.Term.var []⟩,
  ⟨109,false,1,.app 108 4⟩,
  ⟨1544,false,4,.app 10 109⟩,
  ⟨1545,false,4,.app 921 1544⟩,
  ⟨871,true,0,.const `PUnit [(.max (.succ .zero) (.param 0))]⟩,
  ⟨1546,false,4,.app 1545 871⟩,
  ⟨110,false,2,.app 7 109⟩,
  ⟨925,true,0,.const `PUnit.unit [(.max (.succ .zero) (.param 0))]⟩,
  ⟨1547,false,2,.app 110 925⟩,
  ⟨1548,false,4,.app 1546 1547⟩,
  ⟨1549,false,4,.app 1548 925⟩,
  ⟨1550,false,3,.lam 74 1549⟩,
  ⟨2096,true,0,.const `HAdd.hAdd [.zero,.zero,.zero]⟩,
  ⟨2097,true,0,.app 2096 74⟩,
  ⟨2098,true,0,.app 2097 74⟩,
  ⟨2099,true,0,.app 2098 74⟩,
  ⟨2100,true,0,.const `instHAdd [.zero]⟩,
  ⟨2101,true,0,.app 2100 74⟩,
  ⟨2102,true,0,.const `instAddNat []⟩,
  ⟨2103,true,0,.app 2101 2102⟩,
  ⟨2104,true,0,.app 2099 2103⟩,
  ⟨2105,false,1,.app 2104 4⟩,
  ⟨1814,true,0,.const `OfNat.ofNat [.zero]⟩,
  ⟨1815,true,0,.app 1814 74⟩,
  ⟨2106,true,0,.nat 1⟩,
  ⟨2107,true,0,.app 1815 2106⟩,
  ⟨1818,true,0,.const `instOfNatNat []⟩,
  ⟨2108,true,0,.app 1818 2106⟩,
  ⟨2109,true,0,.app 2107 2108⟩,
  ⟨2110,false,1,.app 2105 2109⟩,
  ⟨2111,false,1,.app 108 2110⟩,
  ⟨2112,true,0,.lam 74 2111⟩,
  ⟨39,false,5,.bvar 4⟩,
  ⟨114,true,0,.const `Peanis.Term.succ []⟩,
  ⟨115,false,2,.app 114 7⟩,
  ⟨116,false,5,.app 39 115⟩,
  ⟨1560,false,5,.app 921 116⟩,
  ⟨285,false,5,.app 39 7⟩,
  ⟨949,false,5,.app 880 285⟩,
  ⟨1561,false,5,.app 1528 39⟩,
  ⟨1562,false,5,.app 1561 7⟩
]
def tr1 : List RawSyntax.Row := [
  ⟨1563,false,5,.app 949 1562⟩,
  ⟨1564,false,5,.app 1560 1563⟩,
  ⟨1565,false,3,.app 28 115⟩,
  ⟨1566,false,3,.app 1565 4⟩,
  ⟨1567,false,5,.app 1564 1566⟩,
  ⟨1568,false,5,.app 1567 4⟩,
  ⟨1569,false,4,.lam 1541 1568⟩,
  ⟨1570,false,3,.lam 103 1569⟩,
  ⟨41,false,6,.bvar 5⟩,
  ⟨119,false,6,.app 41 7⟩,
  ⟨953,false,6,.app 880 119⟩,
  ⟨1572,false,6,.app 1528 41⟩,
  ⟨1573,false,6,.app 1572 7⟩,
  ⟨1574,false,6,.app 953 1573⟩,
  ⟨120,false,7,.bvar 6⟩,
  ⟨123,true,0,.const `Peanis.Term.add []⟩,
  ⟨124,false,4,.app 123 10⟩,
  ⟨125,false,4,.app 124 28⟩,
  ⟨1575,false,7,.app 120 125⟩,
  ⟨1576,false,7,.app 921 1575⟩,
  ⟨879,true,0,.const `PProd [(.max (.succ .zero) (.param 0)),(.max (.succ .zero) (.param 0))]⟩,
  ⟨959,false,7,.app 120 10⟩,
  ⟨960,false,7,.app 880 959⟩,
  ⟨1577,false,7,.app 1528 120⟩,
  ⟨1578,false,7,.app 1577 10⟩,
  ⟨1579,false,7,.app 960 1578⟩,
  ⟨1580,false,7,.app 879 1579⟩,
  ⟨965,false,7,.app 120 28⟩,
  ⟨966,false,7,.app 880 965⟩,
  ⟨1581,false,7,.app 1577 28⟩,
  ⟨1582,false,7,.app 966 1581⟩,
  ⟨1583,false,7,.app 1580 1582⟩,
  ⟨1584,false,7,.app 1576 1583⟩,
  ⟨1585,false,5,.app 39 125⟩,
  ⟨972,true,0,.const `PProd.mk [(.max (.succ .zero) (.param 0)),(.max (.succ .zero) (.param 0))]⟩,
  ⟨1586,false,7,.app 972 1579⟩,
  ⟨1587,false,7,.app 1586 1582⟩,
  ⟨1588,false,7,.app 1587 7⟩,
  ⟨1589,false,7,.app 1588 4⟩,
  ⟨1590,false,7,.app 1585 1589⟩,
  ⟨1591,false,7,.app 1584 1590⟩,
  ⟨1592,false,7,.app 1591 1589⟩,
  ⟨1593,false,6,.lam 1574 1592⟩,
  ⟨1594,false,5,.lam 1563 1593⟩,
  ⟨1595,false,4,.lam 103 1594⟩,
  ⟨1596,false,3,.lam 103 1595⟩,
  ⟨133,true,0,.const `Peanis.Term.mul []⟩,
  ⟨134,false,4,.app 133 10⟩,
  ⟨135,false,4,.app 134 28⟩,
  ⟨1598,false,7,.app 120 135⟩,
  ⟨1599,false,7,.app 921 1598⟩,
  ⟨1600,false,7,.app 1599 1583⟩,
  ⟨1601,false,5,.app 39 135⟩,
  ⟨1602,false,7,.app 1601 1589⟩,
  ⟨1603,false,7,.app 1600 1602⟩,
  ⟨1604,false,7,.app 1603 1589⟩,
  ⟨1605,false,6,.lam 1574 1604⟩,
  ⟨1606,false,5,.lam 1563 1605⟩,
  ⟨1607,false,4,.lam 103 1606⟩,
  ⟨1608,false,3,.lam 103 1607⟩,
  ⟨1843,false,4,.lam 74 39⟩,
  ⟨808,true,0,.const `Unit []⟩,
  ⟨1846,false,3,.lam 808 10⟩,
  ⟨79,false,3,.app 28 4⟩
]
def tr2 : List RawSyntax.Row := [
  ⟨1848,false,2,.lam 74 79⟩,
  ⟨568,false,5,.app 39 4⟩,
  ⟨1827,false,4,.lam 74 568⟩,
  ⟨92,false,2,.app 7 4⟩,
  ⟨1831,false,1,.lam 74 92⟩,
  ⟨59,false,3,.app 28 7⟩,
  ⟨1805,false,5,.lam 568 59⟩,
  ⟨1806,false,4,.lam 74 1805⟩,
  ⟨2,true,0,.sort (.param 0)⟩,
  ⟨842,true,0,.pi 2 841⟩
]
def tr : List RawSyntax.Row := [tr0,tr1,tr2].flatten
def er0 : List EnvArena.Row := [
  ⟨0,0,.empty,[]⟩,
  ⟨1,203129,.run [some 312687] 0 1,[some 312687]⟩,
  ⟨2,203130,.run [some 312688,some 312687] 0 2,[some 312688,some 312687]⟩,
  ⟨3,203117,.run [some 24214,some 312636,some 24035] 0 3,[some 24214,some 312636,some 24035]⟩,
  ⟨4,11543,.dense [none,none,some 24035] 0 3 none,[none,none,some 24035]⟩,
  ⟨5,11634,.dense [some 24214,none,some 24035] 0 3 none,[some 24214,none,some 24035]⟩,
  ⟨6,203119,.run [some 24214,some 312638,some 24035] 0 3,[some 24214,some 312638,some 24035]⟩,
  ⟨7,27034,.run [some 47678,some 21,some 953,some 133] 0 4,[some 47678,some 21,some 953,some 133]⟩,
  ⟨8,11607,.dense [none,none,none,some 133] 0 4 none,[none,none,none,some 133]⟩,
  ⟨9,26843,.dense [none,none,some 953] 0 3 none,[none,none,some 953]⟩,
  ⟨10,11661,.dense [none,some 21] 0 2 none,[none,some 21]⟩,
  ⟨11,27035,.run [some 47678,some 21,some 1144,some 133] 0 4,[some 47678,some 21,some 1144,some 133]⟩,
  ⟨12,27036,.dense [none,none,some 1144] 0 3 none,[none,none,some 1144]⟩,
  ⟨13,27042,.run [some 24268,some 47354,some 47678,some 24183] 0 4,[some 24268,some 47354,some 47678,some 24183]⟩,
  ⟨14,11614,.dense [none,none,none,some 24183] 0 4 none,[none,none,none,some 24183]⟩,
  ⟨15,11665,.dense [some 24268] 0 1 none,[some 24268]⟩,
  ⟨16,27044,.run [some 24268,some 47680,some 47678,some 24183] 0 4,[some 24268,some 47680,some 47678,some 24183]⟩,
  ⟨17,27047,.run [some 24272,some 47357,some 47678,some 24190] 0 4,[some 24272,some 47357,some 47678,some 24190]⟩,
  ⟨18,11669,.dense [some 24272,none,none,some 24190] 0 4 none,[some 24272,none,none,some 24190]⟩,
  ⟨19,27049,.run [some 24272,some 47689,some 47678,some 24190] 0 4,[some 24272,some 47689,some 47678,some 24190]⟩,
  ⟨20,203095,.run [some 312635,some 106049] 0 2,[some 312635,some 106049]⟩,
  ⟨21,203096,.run [some 312635,some 171170] 0 2,[some 312635,some 171170]⟩,
  ⟨22,27039,.run [none,none,some 47678,some 24183] 0 4,[none,none,some 47678,some 24183]⟩,
  ⟨23,27053,.run [some 47678,none,none,some 24190] 0 4,[some 47678,none,none,some 24190]⟩,
  ⟨24,31247,.run [some 54550,some 21,some 949,some 133] 0 4,[some 54550,some 21,some 949,some 133]⟩,
  ⟨25,31248,.run [some 54550,some 21,some 1275,some 133] 0 4,[some 54550,some 21,some 1275,some 133]⟩,
  ⟨26,31251,.run [none,none,some 54550,some 24183] 0 4,[none,none,some 54550,some 24183]⟩,
  ⟨27,31253,.run [some 24268,some 40011,some 54550,some 24183] 0 4,[some 24268,some 40011,some 54550,some 24183]⟩,
  ⟨28,31255,.run [some 24268,some 54151,some 54550,some 24183] 0 4,[some 24268,some 54151,some 54550,some 24183]⟩,
  ⟨29,31258,.run [some 24272,some 40014,some 54550,some 24190] 0 4,[some 24272,some 40014,some 54550,some 24190]⟩,
  ⟨30,31260,.run [some 24272,some 54154,some 54550,some 24190] 0 4,[some 24272,some 54154,some 54550,some 24190]⟩,
  ⟨31,31261,.run [some 54550,none,none,some 24190] 0 4,[some 54550,none,none,some 24190]⟩,
  ⟨32,31508,.run [some 55014,some 21,some 950,some 133] 0 4,[some 55014,some 21,some 950,some 133]⟩,
  ⟨33,31509,.run [some 55014,some 21,some 1255,some 133] 0 4,[some 55014,some 21,some 1255,some 133]⟩,
  ⟨34,31512,.run [none,none,some 55014,some 24183] 0 4,[none,none,some 55014,some 24183]⟩,
  ⟨35,31514,.run [some 24268,some 41611,some 55014,some 24183] 0 4,[some 24268,some 41611,some 55014,some 24183]⟩,
  ⟨36,31516,.run [some 24268,some 52756,some 55014,some 24183] 0 4,[some 24268,some 52756,some 55014,some 24183]⟩,
  ⟨37,31519,.run [some 24272,some 41614,some 55014,some 24190] 0 4,[some 24272,some 41614,some 55014,some 24190]⟩
]
def er : List EnvArena.Row := [er0].flatten
def vr0 : List ScopedValue.Row := [
  ⟨26,24035,.closure ⟨.lam,1695,0,0,none⟩⟩,
  ⟨26,24027,.const `Peanis.Sub.num []⟩,
  ⟨26,23725,.const `Peanis.Sub.mk []⟩,
  ⟨26,23726,.const `Peanis.push []⟩,
  ⟨26,133,.const `Peanis.Term []⟩,
  ⟨26,18,.const `Peanis.Term.succ []⟩,
  ⟨26,21,.const `Peanis.Term.var []⟩,
  ⟨26,50,.small 1 0⟩,
  ⟨26,51,.app 21 1 none [50]⟩,
  ⟨26,52,.app 18 1 none [51]⟩,
  ⟨26,106048,.app 23726 3 none [133, 52, 21]⟩,
  ⟨26,23728,.const `id [(.succ .zero)]⟩,
  ⟨26,0,.const `Nat []⟩,
  ⟨26,23729,.app 23728 1 none [0]⟩,
  ⟨26,106049,.app 23725 2 none [106048, 23729]⟩,
  ⟨26,312635,.fvar⟩,
  ⟨26,312636,.app 24027 2 none [106049, 312635]⟩,
  ⟨26,312687,.app 24035 1 none [312636]⟩,
  ⟨26,8,.sort (.succ .zero)⟩,
  ⟨26,312692,.closure ⟨.pi,841,203129,10,some 8⟩⟩,
  ⟨26,24063,.const `Peanis.Term.below [(.succ .zero)]⟩,
  ⟨26,312688,.app 24063 2 none [24035, 312636]⟩,
  ⟨26,312693,.closure ⟨.pi,840,203130,10,some 312687⟩⟩,
  ⟨26,24047,.closure ⟨.lam,1542,11543,3,none⟩⟩,
  ⟨26,24036,.const `Peanis.Term.sub._f []⟩,
  ⟨26,24211,.closure ⟨.lam,2112,0,0,none⟩⟩,
  ⟨26,24214,.app 24036 1 none [24211]⟩,
  ⟨26,24220,.closure ⟨.lam,1550,11634,3,none⟩⟩,
  ⟨26,24223,.closure ⟨.lam,1570,11634,3,none⟩⟩,
  ⟨26,24224,.closure ⟨.lam,1596,11634,3,none⟩⟩,
  ⟨26,24225,.closure ⟨.lam,1608,11634,3,none⟩⟩,
  ⟨1,133,.const `Peanis.Term []⟩,
  ⟨1,24183,.closure ⟨.lam,1843,11607,0,none⟩⟩,
  ⟨1,17,.const `Peanis.Term.add []⟩,
  ⟨1,18,.const `Peanis.Term.succ []⟩,
  ⟨1,19,.const `Peanis.Term.zero []⟩,
  ⟨1,20,.app 18 1 none [19]⟩,
  ⟨1,21,.const `Peanis.Term.var []⟩,
  ⟨1,37,.small 4 0⟩,
  ⟨1,38,.app 21 1 none [37]⟩,
  ⟨1,953,.app 17 2 none [20, 38]⟩,
  ⟨1,47354,.closure ⟨.lam,1846,26843,0,none⟩⟩,
  ⟨1,24268,.closure ⟨.lam,1848,11661,0,none⟩⟩,
  ⟨1,61,.small 3 0⟩,
  ⟨1,62,.app 21 1 none [61]⟩,
  ⟨1,410,.app 18 1 none [62]⟩,
  ⟨1,1144,.app 17 2 none [953, 410]⟩,
  ⟨1,47680,.closure ⟨.lam,1846,27036,0,none⟩⟩,
  ⟨1,24190,.closure ⟨.lam,1827,11614,2,none⟩⟩,
  ⟨1,24272,.closure ⟨.lam,1831,11665,2,none⟩⟩,
  ⟨1,24275,.closure ⟨.lam,1806,11669,3,none⟩⟩,
  ⟨26,312691,.closure ⟨.pi,842,0,10,some 8⟩⟩,
  ⟨1,47678,.fvar⟩,
  ⟨2,54550,.fvar⟩,
  ⟨3,55014,.fvar⟩
]
def vr : List ScopedValue.Row := [vr0].flatten
def ss0 : List (Nat×List VLevel) := [
  (0,[(.param 0),(.param 1),(.param 2),(.param 3),(.param 4)]),
  (2,[(.param 0),(.succ .zero),(.param 2),(.param 3),(.param 4)]),
  (3,[(.succ .zero),(.param 1),(.param 2),(.param 3),(.param 4)]),
  (10,[(.succ .zero),(.param 1),(.param 2),(.succ .zero),(.param 4)])
]
def ss : List (Nat×List VLevel) := [ss0].flatten
def cx0 : List (Nat×List Nat) := [
  (1,[47678]),
  (2,[54550]),
  (3,[55014]),
  (26,[312635])
]
def cx : List (Nat×List Nat) := [cx0].flatten
def cn0 : List (Nat×ClosureNode) := [
  (24035,⟨.lam,1695,0,0,none⟩),
  (24047,⟨.lam,1542,11543,3,none⟩),
  (24183,⟨.lam,1843,11607,0,none⟩),
  (24190,⟨.lam,1827,11614,2,none⟩),
  (24211,⟨.lam,2112,0,0,none⟩),
  (24220,⟨.lam,1550,11634,3,none⟩),
  (24223,⟨.lam,1570,11634,3,none⟩),
  (24224,⟨.lam,1596,11634,3,none⟩),
  (24225,⟨.lam,1608,11634,3,none⟩),
  (24268,⟨.lam,1848,11661,0,none⟩),
  (24272,⟨.lam,1831,11665,2,none⟩),
  (24275,⟨.lam,1806,11669,3,none⟩),
  (47354,⟨.lam,1846,26843,0,none⟩),
  (47680,⟨.lam,1846,27036,0,none⟩),
  (312691,⟨.pi,842,0,10,some 8⟩),
  (312692,⟨.pi,841,203129,10,some 8⟩),
  (312693,⟨.pi,840,203130,10,some 312687⟩)
]
def cn : List (Nat×ClosureNode) := [cn0].flatten
def cc0 : List (Nat×Key×Nat) := [
  (774605,⟨841,203129,10,26⟩,312692),
  (774607,⟨840,203130,10,26⟩,312693),
  (774568,⟨1542,203117,3,26⟩,24047),
  (774569,⟨1550,203117,3,26⟩,24220),
  (774572,⟨1570,203117,3,26⟩,24223),
  (774573,⟨1596,203117,3,26⟩,24224),
  (774574,⟨1608,203117,3,26⟩,24225),
  (774576,⟨1542,203119,3,26⟩,24047),
  (774577,⟨1550,203119,3,26⟩,24220),
  (774580,⟨1570,203119,3,26⟩,24223),
  (774581,⟨1596,203119,3,26⟩,24224),
  (774582,⟨1608,203119,3,26⟩,24225),
  (89598,⟨1843,27034,0,1⟩,24183),
  (89600,⟨1846,27034,0,1⟩,47354),
  (89601,⟨1848,27034,0,1⟩,24268),
  (89602,⟨1843,27035,0,1⟩,24183),
  (89604,⟨1846,27035,0,1⟩,47680),
  (89605,⟨1848,27035,0,1⟩,24268),
  (89611,⟨1827,27042,2,1⟩,24190),
  (89614,⟨1831,27042,2,1⟩,24272),
  (89615,⟨1827,27044,2,1⟩,24190),
  (89618,⟨1831,27044,2,1⟩,24272),
  (89621,⟨1806,27047,3,1⟩,24275),
  (89625,⟨1806,27049,3,1⟩,24275),
  (774603,⟨842,0,10,26⟩,312691)
]
def cc : List (Nat×Key×Nat) := [cc0].flatten
def bc0 : List (Nat×Key×Nat) := [
  (774518,⟨4,203095,0,26⟩,312635),
  (774520,⟨4,203096,0,26⟩,312635),
  (89599,⟨4,27034,0,1⟩,47678),
  (89603,⟨4,27035,0,1⟩,47678),
  (89609,⟨28,27039,2,1⟩,47678),
  (89612,⟨28,27042,2,1⟩,47678),
  (89616,⟨28,27044,2,1⟩,47678),
  (89622,⟨28,27047,3,1⟩,47678),
  (89626,⟨28,27049,3,1⟩,47678),
  (89632,⟨4,27053,3,1⟩,47678),
  (105116,⟨4,31247,0,2⟩,54550),
  (105120,⟨4,31248,0,2⟩,54550),
  (105124,⟨28,31251,2,2⟩,54550),
  (105126,⟨28,31253,2,2⟩,54550),
  (105130,⟨28,31255,2,2⟩,54550),
  (105136,⟨28,31258,3,2⟩,54550),
  (105140,⟨28,31260,3,2⟩,54550),
  (105143,⟨4,31261,3,2⟩,54550),
  (106270,⟨4,31508,0,3⟩,55014),
  (106274,⟨4,31509,0,3⟩,55014),
  (106278,⟨28,31512,2,3⟩,55014),
  (106280,⟨28,31514,2,3⟩,55014),
  (106284,⟨28,31516,2,3⟩,55014),
  (106290,⟨28,31519,3,3⟩,55014)
]
def bc : List (Nat×Key×Nat) := [bc0].flatten
def ic0 : List (Nat×InstKey) := [
  (774606,⟨312692,312688,203130,312693,26⟩),
  (774604,⟨312691,312687,203129,312692,26⟩)
]
def ic : List (Nat×InstKey) := [ic0].flatten
def links0 : List (Nat×Nat) := [
  (774605,774606),
  (774603,774604)
]
def links : List (Nat×Nat) := [links0].flatten

def lookup {α:Type} : List (Nat×α)→Nat→Option α
 | [],_=>none
 | (i,v)::xs,k=>if i=k then some v else lookup xs k
def actualObs : Option Obs := do
  let ts←RawSyntax.decode tr []
  let es←EnvArena.decode er #[]
  let envIds := (er.map EnvArena.Row.rawId).toArray
  let et:=fun raw => do let i←envIds.toList.findIdx? (· == raw); es[i]?
  let tab:ScopedValue.Tables := ⟨RawSyntax.lookup ts,lookup ss,et,lookup cx⟩
  let vs←ScopedValue.decode tab vr []
  return ⟨tab.terms,tab.subs,tab.envs,ScopedValue.readVal vs,lookup cn⟩
def runActual : Option (Nat×Nat×Nat×Nat) := do
  let o←actualObs
  let cs←cc.mapM fun (id,k,v)=>do return (id,←checkClosure o k v)
  let bs←bc.mapM fun (id,k,v)=>do return (id,←checkBVar o k v)
  let ins←ic.mapM fun (id,k)=>do return (id,←checkInst o k)
  let okLinks := links.filter fun (a,b) =>
    match lookup cs a,lookup ins b with
    | some c,some i =>
      match bodyOf c.node c.view with
      | some body => decide (i.key.clo=c.out ∧ i.key.ctx=c.key.ctx)
      | none=>false
    | _,_=>false
  return (cs.length,bs.length,ins.length,okLinks.length)
#eval runActual
end ActualClosure
