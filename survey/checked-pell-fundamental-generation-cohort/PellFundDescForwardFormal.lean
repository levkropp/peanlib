import Replay
import PellFundDescForwardLinked
import PellFundDescCancelLinked
namespace Peanlib.PellFundDescForwardFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (PellFundDescForwardLinked.target)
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
* 50 5
* 51 6
+ 191 192
* 54 9
* 37 10
+ 194 195
* 0 196
* 37 9
* 54 10
+ 198 199
* 1 200
+ 197 201
+ 193 202
+ 203 111
* 51 5
* 50 6
+ 205 206
* 1 196
* 0 200
+ 208 209
+ 207 210
+ 211 110
= 204 212
* 50 9
* 51 10
+ 214 215
* 54 5
* 37 6
+ 217 218
+ 216 219
+ 220 83
* 51 9
* 50 10
+ 222 223
* 37 5
* 54 6
+ 225 226
+ 224 227
+ 228 114
= 221 229
imp 230 40
imp 116 231
imp 232 40
imp 233 40
imp 213 234
imp 235 40
imp 236 40
imp 113 237
imp 238 40
imp 190 239
imp 56 240
imp 173 241
imp 53 242
imp 150 243
imp 144 244
imp 137 245
imp 116 246
imp 113 247
imp 109 248
imp 34 249
imp 12 250
imp 8 251
imp 4 252
all 253
all 254
all 255
all 256
all 257
all 258
all 259
all 260
all 261
all 262
all 263
all 264
all 265
all 266"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellFundDescForwardLinked.target = (.imp PellFundDescCancelLinked.target fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp PellFundDescCancelLinked.target fullTarget) := terminalExact ▸ PellFundDescForwardLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := PellFundDescCancelLinked.target)
    PellFundDescCancelLinked.paProof.2.1 h0 PellFundDescCancelLinked.paProof.2.2
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellFundDescForwardFormal
#print axioms Peanlib.PellFundDescForwardFormal.fullTargetExact
#print axioms Peanlib.PellFundDescForwardFormal.fullDerivation
#print axioms Peanlib.PellFundDescForwardFormal.fullPA
#print axioms Peanlib.PellFundDescForwardFormal.exportedNegative
