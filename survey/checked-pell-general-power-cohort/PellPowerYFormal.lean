import Replay
import PellPowerYLinked
import PellPowerGraphFormal
import PellPowerInvariantFormal
import PellPowerXFormal
namespace Peanlib.PellPowerYFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (PellPowerYLinked.target))))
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
s 9
+ 42 10
= 43 6
imp 44 38
all 45
imp 46 38
+ 32 3
* 48 48
+ 49 32
+ 3 3
* 51 51
+ 52 3
+ 50 53
* 54 54
+ 55 50
s 56
+ 57 10
* 32 9
s 59
= 58 60
imp 61 38
all 62
imp 63 38
* 10 60
+ 65 56
= 6 66
imp 67 38
all 68
imp 69 38
imp 70 38
imp 64 71
imp 72 38
v n6
+ 74 0
* 75 75
+ 76 74
+ 1 5
* 78 78
+ 79 1
+ 77 80
* 81 81
+ 82 77
s 83
+ 84 10
v n7
s 86
s 87
* 88 9
s 89
= 85 90
imp 91 38
all 92
imp 93 38
* 10 90
+ 95 83
= 6 96
imp 97 38
all 98
imp 99 38
imp 100 38
imp 94 101
imp 102 38
v n10
s 104
= 36 105
imp 106 38
all 107
imp 108 38
s 6
+ 110 10
* 35 1
s 112
= 111 113
imp 114 38
all 115
imp 116 38
* 10 113
+ 118 6
= 0 119
imp 120 38
all 121
imp 122 38
imp 123 38
imp 117 124
imp 125 38
s 35
* 127 1
s 128
= 43 129
imp 130 38
all 131
imp 132 38
* 10 129
+ 134 9
= 0 135
imp 136 38
all 137
imp 138 38
imp 139 38
imp 133 140
imp 141 38
v n9
+ 86 74
* 144 144
+ 145 86
+ 0 1
* 147 147
+ 148 0
+ 146 149
* 150 150
+ 151 146
= 143 152
v n8
+ 5 6
* 155 155
+ 156 5
+ 9 10
* 158 158
+ 159 9
+ 157 160
* 161 161
+ 162 157
= 154 163
v n21
* 86 165
v n20
* 74 167
+ 166 168
v n23
v n19
* 0 171
v n18
* 1 173
+ 172 174
* 170 175
v n22
* 1 171
* 0 173
+ 178 179
* 177 180
+ 176 181
+ 169 182
+ 183 6
* 74 165
* 86 167
+ 185 186
* 177 175
* 170 180
+ 188 189
+ 187 190
+ 191 5
= 184 192
* 86 171
* 74 173
+ 194 195
* 0 165
* 1 167
+ 197 198
+ 196 199
+ 200 10
* 74 171
* 86 173
+ 202 203
* 1 165
* 0 167
+ 205 206
+ 204 207
+ 208 9
= 201 209
imp 210 38
imp 12 211
imp 212 38
imp 213 38
imp 193 214
imp 215 38
imp 216 38
imp 8 217
imp 218 38
imp 219 38
imp 164 220
imp 221 38
imp 222 38
imp 153 223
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
imp 243 38
all 244
imp 245 38
imp 246 38
all 247
imp 248 38
imp 142 249
imp 126 250
imp 109 251
all 252
all 253
all 254
imp 255 38
imp 103 256
imp 257 38
imp 258 38
imp 73 259
imp 260 38
imp 261 38
all 262
imp 263 38
imp 264 38
all 265
imp 266 38
imp 267 47
all 268
all 269
all 270
all 271
all 272
imp 47 273
imp 41 274
imp 34 275
imp 12 276
imp 8 277
imp 4 278
all 279
all 280
all 281
all 282
all 283
all 284"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellPowerYLinked.target = (.imp Peanlib.PellPowerGraphFormal.fullTarget (.imp Peanlib.PellPowerInvariantFormal.fullTarget (.imp Peanlib.PellPowerXFormal.fullTarget (.imp Replay.target fullTarget)))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.PellPowerGraphFormal.fullTarget (.imp Peanlib.PellPowerInvariantFormal.fullTarget (.imp Peanlib.PellPowerXFormal.fullTarget (.imp Replay.target fullTarget)))) := terminalExact ▸ PellPowerYLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.PellPowerGraphFormal.fullTarget)
    Peanlib.PellPowerGraphFormal.fullPA.2.1 h0 Peanlib.PellPowerGraphFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := Peanlib.PellPowerInvariantFormal.fullTarget)
    Peanlib.PellPowerInvariantFormal.fullPA.2.1 h1 Peanlib.PellPowerInvariantFormal.fullDerivation
  have h3 := Derives.app (m := .pa) (a := Peanlib.PellPowerXFormal.fullTarget)
    Peanlib.PellPowerXFormal.fullPA.2.1 h2 Peanlib.PellPowerXFormal.fullDerivation
  have h4 := Derives.app (m := .pa) (a := Replay.target)
    Replay.paProof.2.1 h3 Replay.paProof.2.2
  exact h4
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellPowerYFormal
#print axioms Peanlib.PellPowerYFormal.fullTargetExact
#print axioms Peanlib.PellPowerYFormal.fullDerivation
#print axioms Peanlib.PellPowerYFormal.fullPA
#print axioms Peanlib.PellPowerYFormal.exportedNegative
