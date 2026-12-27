import Replay
import QuadNormUnitFormal
import NormMulLinked
import AssocTerminalLinked
namespace Peanlib.QuadNormAssociatedFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail AssocTerminalLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "v n15
z
= 0 1
v n13
v n12
* 3 4
= 5 1
v n11
v n10
* 7 8
= 9 1
v n14
* 0 11
= 12 1
v n9
v n8
* 14 15
= 16 1
v n7
v n6
* 18 19
= 20 1
v n5
v n4
* 22 23
= 24 1
* 14 14
* 15 15
+ 26 27
* 11 18
* 0 19
+ 29 30
* 31 18
* 0 18
* 11 19
+ 33 34
* 35 19
+ 32 36
+ 28 37
+ 38 23
* 15 14
+ 40 16
* 35 18
* 31 19
+ 42 43
+ 41 44
+ 45 22
= 39 46
v n3
v n2
* 48 49
= 50 1
v n1
v n0
* 52 53
= 54 1
* 14 48
* 15 49
+ 56 57
* 35 52
* 31 53
+ 59 60
+ 58 61
+ 62 1
* 15 48
* 14 49
+ 64 65
* 31 52
* 35 53
+ 67 68
+ 66 69
s 1
+ 70 71
= 63 72
* 14 52
* 15 53
+ 74 75
* 18 48
* 19 49
+ 77 78
+ 76 79
+ 80 1
* 15 52
* 14 53
+ 82 83
* 19 48
* 18 49
+ 85 86
+ 84 87
+ 88 1
= 81 89
* 3 14
* 4 15
+ 91 92
* 0 7
* 11 8
+ 94 95
* 96 18
* 11 7
* 0 8
+ 98 99
* 100 19
+ 97 101
+ 93 102
* 103 103
* 4 14
* 3 15
+ 105 106
* 100 18
* 96 19
+ 108 109
+ 107 110
* 111 111
+ 104 112
* 3 18
* 4 19
+ 114 115
* 7 14
* 8 15
+ 117 118
+ 116 119
* 11 120
* 4 18
* 3 19
+ 122 123
* 8 14
* 7 15
+ 125 126
+ 124 127
* 0 128
+ 121 129
* 130 120
* 0 120
* 11 128
+ 132 133
* 134 128
+ 131 135
+ 113 136
* 4 3
+ 138 5
* 96 7
* 100 8
+ 140 141
+ 139 142
+ 137 143
* 111 103
* 103 111
+ 145 146
* 134 120
* 130 128
+ 148 149
+ 147 150
* 3 3
* 4 4
+ 152 153
* 100 7
* 96 8
+ 155 156
+ 154 157
+ 151 158
= 144 159
imp 90 160
imp 73 161
imp 55 162
imp 51 163
imp 47 164
imp 25 165
imp 21 166
imp 17 167
imp 13 168
imp 10 169
imp 6 170
imp 2 171
all 172
all 173
all 174
all 175
all 176
all 177
all 178
all 179
all 180
all 181
all 182
all 183
all 184
all 185
all 186
all 187" 
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : AssocTerminalLinked.target = (.imp NormMulLinked.target (.imp Peanlib.QuadNormUnitFormal.fullTarget fullTarget)) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have t : Derives .pa [] (.imp NormMulLinked.target (.imp Peanlib.QuadNormUnitFormal.fullTarget fullTarget)) := terminalExact ▸ AssocTerminalLinked.paProof.2.2
  have h : Derives .pa [] (.imp Peanlib.QuadNormUnitFormal.fullTarget fullTarget) :=
    Derives.app (m := .pa) (a := NormMulLinked.target) NormMulLinked.paProof.2.1 t NormMulLinked.paProof.2.2
  exact Derives.app (m := .pa) (a := Peanlib.QuadNormUnitFormal.fullTarget) Peanlib.QuadNormUnitFormal.fullPA.2.1 h Peanlib.QuadNormUnitFormal.fullDerivation
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.QuadNormAssociatedFormal
#print axioms Peanlib.QuadNormAssociatedFormal.fullTargetExact
#print axioms Peanlib.QuadNormAssociatedFormal.fullDerivation
#print axioms Peanlib.QuadNormAssociatedFormal.fullPA
#print axioms Peanlib.QuadNormAssociatedFormal.exportedNegative
