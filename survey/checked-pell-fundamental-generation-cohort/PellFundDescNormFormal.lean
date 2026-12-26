import Replay
import PellFundDescNormLinked
import PellPowerNormLinked
namespace Peanlib.PellFundDescNormFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (PellFundDescNormLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "v n13
v n12
* 0 1
z
= 2 3
v n11
v n10
* 5 6
= 7 3
v n9
v n8
* 9 10
= 11 3
* 5 5
* 6 6
+ 13 14
* 9 9
* 10 10
+ 16 17
* 1 18
* 10 9
+ 20 11
* 0 21
+ 19 22
+ 15 23
+ 24 3
* 6 5
+ 26 7
* 0 18
* 1 21
+ 28 29
+ 27 30
s 3
+ 31 32
= 25 33
+ 32 5
s 35
v n0
+ 36 37
= 38 1
bot
imp 39 40
all 41
imp 42 40
s 9
+ 44 37
= 45 6
imp 46 40
all 47
imp 48 40
v n3
v n2
* 50 51
= 52 3
v n1
* 54 37
= 55 3
* 50 50
* 51 51
+ 57 58
v n16
* 54 54
* 37 37
+ 61 62
* 60 63
v n17
* 37 54
+ 66 55
* 65 67
+ 64 68
+ 59 69
+ 70 3
* 51 50
+ 72 52
* 65 63
* 60 67
+ 74 75
+ 73 76
+ 77 32
= 71 78
+ 32 50
s 80
+ 81 37
v n4
= 82 83
imp 84 40
all 85
imp 86 40
v n15
+ 60 88
+ 89 37
+ 83 50
= 90 91
imp 92 40
all 93
imp 94 40
imp 87 95
imp 79 96
imp 56 97
imp 53 98
all 99
all 100
all 101
all 102
imp 103 40
imp 49 104
imp 105 40
imp 106 40
imp 43 107
imp 108 40
v n7
v n6
* 110 111
= 112 3
v n5
* 114 83
= 115 3
* 110 110
* 111 111
+ 117 118
* 114 114
* 83 83
+ 120 121
* 1 122
* 83 114
+ 124 115
* 0 125
+ 123 126
+ 119 127
+ 128 3
* 111 110
+ 130 112
* 0 122
* 1 125
+ 132 133
+ 131 134
+ 135 32
= 129 136
+ 32 110
s 138
+ 139 37
= 140 10
imp 141 40
all 142
imp 143 40
s 114
+ 145 37
= 146 111
imp 147 40
all 148
imp 149 40
* 110 5
* 111 6
+ 151 152
* 114 10
* 83 9
+ 154 155
* 0 156
* 83 10
* 114 9
+ 158 159
* 1 160
+ 157 161
+ 153 162
+ 163 51
* 111 5
* 110 6
+ 165 166
* 1 156
* 0 160
+ 168 169
+ 167 170
+ 171 50
= 164 172
* 110 10
* 111 9
+ 174 175
* 114 5
* 83 6
+ 177 178
+ 176 179
+ 180 37
* 111 10
* 110 9
+ 182 183
* 83 5
* 114 6
+ 185 186
+ 184 187
+ 188 54
= 181 189
* 1 63
* 0 67
+ 191 192
+ 59 193
+ 194 3
* 0 63
* 1 67
+ 196 197
+ 73 198
+ 199 32
= 195 200
imp 190 201
imp 56 202
imp 173 203
imp 53 204
imp 150 205
imp 144 206
imp 137 207
imp 116 208
imp 113 209
imp 109 210
imp 34 211
imp 12 212
imp 8 213
imp 4 214
all 215
all 216
all 217
all 218
all 219
all 220
all 221
all 222
all 223
all 224
all 225
all 226
all 227
all 228"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellFundDescNormLinked.target = (.imp PellPowerNormLinked.target fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp PellPowerNormLinked.target fullTarget) := terminalExact ▸ PellFundDescNormLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := PellPowerNormLinked.target)
    PellPowerNormLinked.paProof.2.1 h0 PellPowerNormLinked.paProof.2.2
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellFundDescNormFormal
#print axioms Peanlib.PellFundDescNormFormal.fullTargetExact
#print axioms Peanlib.PellFundDescNormFormal.fullDerivation
#print axioms Peanlib.PellFundDescNormFormal.fullPA
#print axioms Peanlib.PellFundDescNormFormal.exportedNegative
