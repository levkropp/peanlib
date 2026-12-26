import Replay
import PellPowerXLinked
import PellPowerGraphFormal
import PellPowerInvariantFormal
namespace Peanlib.PellPowerXFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (PellPowerXLinked.target)))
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
s 5
+ 35 10
= 36 1
bot
imp 37 38
all 39
imp 40 38
+ 32 3
* 42 42
+ 43 32
+ 3 3
* 45 45
+ 46 3
+ 44 47
* 48 48
+ 49 44
s 50
+ 51 10
* 32 9
s 53
= 52 54
imp 55 38
all 56
imp 57 38
* 10 54
+ 59 50
= 6 60
imp 61 38
all 62
imp 63 38
imp 64 38
imp 58 65
imp 66 38
v n6
+ 68 0
* 69 69
+ 70 68
+ 1 5
* 72 72
+ 73 1
+ 71 74
* 75 75
+ 76 71
s 77
+ 78 10
v n7
s 80
* 81 9
s 82
= 79 83
imp 84 38
all 85
imp 86 38
* 10 83
+ 88 77
= 6 89
imp 90 38
all 91
imp 92 38
imp 93 38
imp 87 94
imp 95 38
v n10
= 36 97
imp 98 38
all 99
imp 100 38
s 6
+ 102 10
* 35 1
s 104
= 103 105
imp 106 38
all 107
imp 108 38
* 10 105
+ 110 6
= 0 111
imp 112 38
all 113
imp 114 38
imp 115 38
imp 109 116
imp 117 38
s 9
+ 119 10
s 35
* 121 1
s 122
= 120 123
imp 124 38
all 125
imp 126 38
* 10 123
+ 128 9
= 0 129
imp 130 38
all 131
imp 132 38
imp 133 38
imp 127 134
imp 135 38
v n9
+ 80 68
* 138 138
+ 139 80
+ 0 1
* 141 141
+ 142 0
+ 140 143
* 144 144
+ 145 140
= 137 146
v n8
+ 5 6
* 149 149
+ 150 5
+ 9 10
* 152 152
+ 153 9
+ 151 154
* 155 155
+ 156 151
= 148 157
v n21
* 80 159
v n20
* 68 161
+ 160 162
v n23
v n19
* 0 165
v n18
* 1 167
+ 166 168
* 164 169
v n22
* 1 165
* 0 167
+ 172 173
* 171 174
+ 170 175
+ 163 176
+ 177 6
* 68 159
* 80 161
+ 179 180
* 171 169
* 164 174
+ 182 183
+ 181 184
+ 185 5
= 178 186
* 80 165
* 68 167
+ 188 189
* 0 159
* 1 161
+ 191 192
+ 190 193
+ 194 10
* 68 165
* 80 167
+ 196 197
* 1 159
* 0 161
+ 199 200
+ 198 201
+ 202 9
= 195 203
imp 204 38
imp 12 205
imp 206 38
imp 207 38
imp 187 208
imp 209 38
imp 210 38
imp 8 211
imp 212 38
imp 213 38
imp 158 214
imp 215 38
imp 216 38
imp 147 217
imp 218 38
imp 219 38
all 220
imp 221 38
imp 222 38
all 223
imp 224 38
imp 225 38
all 226
imp 227 38
imp 228 38
all 229
imp 230 38
imp 231 38
all 232
imp 233 38
imp 234 38
all 235
imp 236 38
imp 237 38
all 238
imp 239 38
imp 240 38
all 241
imp 242 38
imp 136 243
imp 118 244
imp 101 245
all 246
all 247
all 248
imp 249 38
imp 96 250
imp 251 38
imp 252 38
imp 67 253
imp 254 38
imp 255 38
all 256
imp 257 38
imp 258 38
all 259
imp 260 38
imp 261 41
all 262
all 263
all 264
all 265
all 266
imp 41 267
imp 34 268
imp 12 269
imp 8 270
imp 4 271
all 272
all 273
all 274
all 275
all 276
all 277"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellPowerXLinked.target = (.imp Peanlib.PellPowerGraphFormal.fullTarget (.imp Peanlib.PellPowerInvariantFormal.fullTarget (.imp Replay.target fullTarget))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.PellPowerGraphFormal.fullTarget (.imp Peanlib.PellPowerInvariantFormal.fullTarget (.imp Replay.target fullTarget))) := terminalExact ▸ PellPowerXLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.PellPowerGraphFormal.fullTarget)
    Peanlib.PellPowerGraphFormal.fullPA.2.1 h0 Peanlib.PellPowerGraphFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := Peanlib.PellPowerInvariantFormal.fullTarget)
    Peanlib.PellPowerInvariantFormal.fullPA.2.1 h1 Peanlib.PellPowerInvariantFormal.fullDerivation
  have h3 := Derives.app (m := .pa) (a := Replay.target)
    Replay.paProof.2.1 h2 Replay.paProof.2.2
  exact h3
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellPowerXFormal
#print axioms Peanlib.PellPowerXFormal.fullTargetExact
#print axioms Peanlib.PellPowerXFormal.fullDerivation
#print axioms Peanlib.PellPowerXFormal.fullPA
#print axioms Peanlib.PellPowerXFormal.exportedNegative
