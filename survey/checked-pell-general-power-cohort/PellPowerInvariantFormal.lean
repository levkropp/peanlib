import Replay
import PellPowerInvariantLinked
import PellPowerNormLinked
import PellPowerGraphFormal
namespace Peanlib.PellPowerInvariantFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (PellPowerInvariantLinked.target))
def expectedFullTarget : Form :=
  peanis_table% "v n5
v n4
* 0 1
z
= 2 3
v n3
v n2
* 5 6
= 7 3
v n1
v n0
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
+ 32 3
* 35 35
+ 36 32
+ 3 3
* 38 38
+ 39 3
+ 37 40
* 41 41
+ 42 37
s 43
+ 44 10
* 32 9
s 46
= 45 47
bot
imp 48 49
all 50
imp 51 49
* 10 47
+ 53 43
= 6 54
imp 55 49
all 56
imp 57 49
imp 58 49
imp 52 59
imp 60 49
v n6
+ 62 0
* 63 63
+ 64 62
+ 1 5
* 66 66
+ 67 1
+ 65 68
* 69 69
+ 70 65
s 71
+ 72 10
v n7
s 74
* 75 9
s 76
= 73 77
imp 78 49
all 79
imp 80 49
* 10 77
+ 82 71
= 6 83
imp 84 49
all 85
imp 86 49
imp 87 49
imp 81 88
imp 89 49
s 5
+ 91 10
v n10
= 92 93
imp 94 49
all 95
imp 96 49
s 6
+ 98 10
* 91 1
s 100
= 99 101
imp 102 49
all 103
imp 104 49
* 10 101
+ 106 6
= 0 107
imp 108 49
all 109
imp 110 49
imp 111 49
imp 105 112
imp 113 49
s 9
+ 115 10
s 91
* 117 1
s 118
= 116 119
imp 120 49
all 121
imp 122 49
* 10 119
+ 124 9
= 0 125
imp 126 49
all 127
imp 128 49
imp 129 49
imp 123 130
imp 131 49
v n9
+ 74 62
* 134 134
+ 135 74
+ 0 1
* 137 137
+ 138 0
+ 136 139
* 140 140
+ 141 136
= 133 142
v n8
+ 5 6
* 145 145
+ 146 5
+ 9 10
* 148 148
+ 149 9
+ 147 150
* 151 151
+ 152 147
= 144 153
v n21
* 74 155
v n20
* 62 157
+ 156 158
v n23
v n19
* 0 161
v n18
* 1 163
+ 162 164
* 160 165
v n22
* 1 161
* 0 163
+ 168 169
* 167 170
+ 166 171
+ 159 172
+ 173 6
* 62 155
* 74 157
+ 175 176
* 167 165
* 160 170
+ 178 179
+ 177 180
+ 181 5
= 174 182
* 74 161
* 62 163
+ 184 185
* 0 155
* 1 157
+ 187 188
+ 186 189
+ 190 10
* 62 161
* 74 163
+ 192 193
* 1 155
* 0 157
+ 195 196
+ 194 197
+ 198 9
= 191 199
imp 200 49
imp 12 201
imp 202 49
imp 203 49
imp 183 204
imp 205 49
imp 206 49
imp 8 207
imp 208 49
imp 209 49
imp 154 210
imp 211 49
imp 212 49
imp 143 213
imp 214 49
imp 215 49
all 216
imp 217 49
imp 218 49
all 219
imp 220 49
imp 221 49
all 222
imp 223 49
imp 224 49
all 225
imp 226 49
imp 227 49
all 228
imp 229 49
imp 230 49
all 231
imp 232 49
imp 233 49
all 234
imp 235 49
imp 236 49
all 237
imp 238 49
imp 132 239
imp 114 240
imp 97 241
all 242
all 243
all 244
imp 245 49
imp 90 246
imp 247 49
imp 248 49
imp 61 249
imp 250 49
imp 251 49
all 252
imp 253 49
imp 254 49
all 255
imp 256 49
* 133 18
* 93 21
+ 258 259
+ 15 260
+ 261 3
* 93 18
* 133 21
+ 263 264
+ 27 265
+ 266 32
= 262 267
imp 268 49
imp 12 269
imp 270 49
imp 271 49
imp 8 272
imp 273 49
imp 257 274
all 275
all 276
all 277
all 278
all 279
imp 34 280
imp 12 281
imp 8 282
imp 4 283
all 284
all 285
all 286
all 287
all 288
all 289"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellPowerInvariantLinked.target = (.imp PellPowerNormLinked.target (.imp Peanlib.PellPowerGraphFormal.fullTarget fullTarget)) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp PellPowerNormLinked.target (.imp Peanlib.PellPowerGraphFormal.fullTarget fullTarget)) := terminalExact ▸ PellPowerInvariantLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := PellPowerNormLinked.target)
    PellPowerNormLinked.paProof.2.1 h0 PellPowerNormLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := Peanlib.PellPowerGraphFormal.fullTarget)
    Peanlib.PellPowerGraphFormal.fullPA.2.1 h1 Peanlib.PellPowerGraphFormal.fullDerivation
  exact h2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellPowerInvariantFormal
#print axioms Peanlib.PellPowerInvariantFormal.fullTargetExact
#print axioms Peanlib.PellPowerInvariantFormal.fullDerivation
#print axioms Peanlib.PellPowerInvariantFormal.fullPA
#print axioms Peanlib.PellPowerInvariantFormal.exportedNegative
