import Replay
import QRFormalLinks
import QRSquareCorollariesLinked
open Peanis
namespace Peanlib.QRSquareLinks
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 128000000
def fullTarget : Form := Peanlib.QRLinks.discharge 1 QRSquareCorollariesLinked.target
def expectedFullTarget : Form := peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n3
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
= 4 11
imp 27 7
all 28
imp 29 7
= 12 5
imp 31 7
all 32
imp 33 7
= 3 11
imp 19 35
imp 34 36
all 37
imp 38 7
imp 30 39
imp 40 7
s 2
s 42
= 43 0
= 1 11
imp 44 45
+ 1 3
= 47 43
imp 48 7
all 49
imp 50 7
= 4 43
imp 52 7
all 53
imp 54 7
* 43 3
+ 56 1
= 57 5
imp 58 7
all 59
imp 60 7
imp 61 7
imp 55 62
imp 63 7
imp 51 64
imp 65 7
imp 46 66
imp 67 7
= 3 2
imp 69 7
* 5 5
v n4
* 72 11
+ 71 73
* 72 3
+ 13 75
= 74 76
imp 77 7
all 78
imp 79 7
imp 80 7
all 81
imp 82 7
imp 83 7
all 84
imp 85 7
* 13 11
+ 71 87
* 13 3
+ 72 89
= 88 90
imp 91 7
all 92
imp 93 7
imp 94 7
all 95
imp 96 7
imp 97 7
all 98
imp 99 7
imp 86 100
imp 100 86
imp 102 7
imp 101 103
imp 104 7
imp 70 105
imp 68 106
imp 41 107
imp 26 108
all 109
all 110
= 42 11
imp 44 112
+ 43 3
= 114 43
imp 115 7
all 116
imp 117 7
+ 56 42
= 119 5
imp 120 7
all 121
imp 122 7
imp 123 7
imp 118 124
imp 125 7
imp 51 126
imp 127 7
imp 113 128
imp 129 7
= 42 3
imp 44 131
= 119 11
imp 133 7
all 134
imp 135 7
imp 136 7
imp 118 137
imp 138 7
imp 51 139
imp 140 7
imp 132 141
imp 142 7
= 11 3
imp 144 7
imp 100 7
imp 86 146
imp 146 86
imp 148 7
imp 147 149
imp 150 7
imp 145 151
imp 143 152
imp 130 153
imp 41 154
imp 26 155
all 156
all 157
imp 158 7
imp 111 159
imp 160 7"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app (by rfl) QRSquareCorollariesLinked.paProof.2.2 Peanlib.QRLinks.fullDerivation
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ h=>nomatch h))
end
end Peanlib.QRSquareLinks
#print axioms Peanlib.QRSquareLinks.fullTargetExact
#print axioms Peanlib.QRSquareLinks.fullDerivation
#print axioms Peanlib.QRSquareLinks.fullPA
#print axioms Peanlib.QRSquareLinks.exportedNegative
