import Replay
import PellFundMonotonicNatNonnegLinked
import PellPowerGraphFormal
import PellPowerYFormal
namespace Peanlib.PellFundMonotonicNatNonnegFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (PellFundMonotonicNatNonnegLinked.target))
def expectedFullTarget : Form :=
  peanis_table% "v n10
v n9
* 0 1
z
= 2 3
v n8
v n7
* 5 6
= 7 3
v n6
v n5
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
+ 32 3
* 50 50
+ 51 32
+ 3 3
* 53 53
+ 54 3
+ 52 55
* 56 56
+ 57 52
s 58
+ 59 37
v n1
* 32 61
s 62
= 60 63
imp 64 40
all 65
imp 66 40
v n2
* 37 63
+ 69 58
= 68 70
imp 71 40
all 72
imp 73 40
imp 74 40
imp 67 75
imp 76 40
+ 9 10
* 78 78
+ 79 9
v n4
v n3
+ 81 82
* 83 83
+ 84 81
+ 80 85
* 86 86
+ 87 80
s 88
+ 89 37
s 6
* 91 61
s 92
= 90 93
imp 94 40
all 95
imp 96 40
* 37 93
+ 98 88
= 68 99
imp 100 40
all 101
imp 102 40
imp 103 40
imp 97 104
imp 105 40
s 82
+ 107 37
= 108 0
imp 109 40
all 110
imp 111 40
s 68
+ 113 37
* 107 81
s 115
= 114 116
imp 117 40
all 118
imp 119 40
* 37 116
+ 121 68
= 10 122
imp 123 40
all 124
imp 125 40
imp 126 40
imp 120 127
imp 128 40
s 61
+ 130 37
s 107
* 132 81
s 133
= 131 134
imp 135 40
all 136
imp 137 40
* 37 134
+ 139 61
= 10 140
imp 141 40
all 142
imp 143 40
imp 144 40
imp 138 145
imp 146 40
+ 6 9
* 148 148
+ 149 6
+ 10 81
* 151 151
+ 152 10
+ 150 153
* 154 154
+ 155 150
= 1 156
+ 82 68
* 158 158
+ 159 82
+ 61 37
* 161 161
+ 162 61
+ 160 163
* 164 164
+ 165 160
= 5 166
* 82 68
= 168 3
v n21
* 6 170
v n20
* 9 172
+ 171 173
v n23
v n19
* 10 176
v n18
* 81 178
+ 177 179
* 175 180
v n22
* 81 176
* 10 178
+ 183 184
* 182 185
+ 181 186
+ 174 187
+ 188 68
* 9 170
* 6 172
+ 190 191
* 182 180
* 175 185
+ 193 194
+ 192 195
+ 196 82
= 189 197
* 61 37
= 199 3
* 6 176
* 9 178
+ 201 202
* 10 170
* 81 172
+ 204 205
+ 203 206
+ 207 37
* 9 176
* 6 178
+ 209 210
* 81 170
* 10 172
+ 212 213
+ 211 214
+ 215 61
= 208 216
imp 217 40
imp 200 218
imp 219 40
imp 220 40
imp 198 221
imp 222 40
imp 223 40
imp 169 224
imp 225 40
imp 226 40
imp 167 227
imp 228 40
imp 229 40
imp 157 230
imp 231 40
imp 232 40
all 233
imp 234 40
imp 235 40
all 236
imp 237 40
imp 238 40
all 239
imp 240 40
imp 241 40
all 242
imp 243 40
imp 244 40
all 245
imp 246 40
imp 247 40
all 248
imp 249 40
imp 250 40
all 251
imp 252 40
imp 253 40
all 254
imp 255 40
imp 147 256
imp 129 257
imp 112 258
all 259
all 260
all 261
imp 262 40
imp 106 263
imp 264 40
imp 265 40
imp 77 266
imp 267 40
imp 268 40
all 269
imp 270 40
imp 271 40
all 272
imp 273 40
= 161 68
imp 275 40
all 276
imp 277 40
imp 274 278
imp 49 279
imp 43 280
imp 34 281
imp 12 282
imp 8 283
imp 4 284
all 285
all 286
all 287
all 288
all 289
all 290
all 291
all 292
all 293
all 294
all 295"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellFundMonotonicNatNonnegLinked.target = (.imp Peanlib.PellPowerGraphFormal.fullTarget (.imp Peanlib.PellPowerYFormal.fullTarget fullTarget)) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.PellPowerGraphFormal.fullTarget (.imp Peanlib.PellPowerYFormal.fullTarget fullTarget)) := terminalExact ▸ PellFundMonotonicNatNonnegLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.PellPowerGraphFormal.fullTarget)
    Peanlib.PellPowerGraphFormal.fullPA.2.1 h0 Peanlib.PellPowerGraphFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := Peanlib.PellPowerYFormal.fullTarget)
    Peanlib.PellPowerYFormal.fullPA.2.1 h1 Peanlib.PellPowerYFormal.fullDerivation
  exact h2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellFundMonotonicNatNonnegFormal
#print axioms Peanlib.PellFundMonotonicNatNonnegFormal.fullTargetExact
#print axioms Peanlib.PellFundMonotonicNatNonnegFormal.fullDerivation
#print axioms Peanlib.PellFundMonotonicNatNonnegFormal.fullPA
#print axioms Peanlib.PellFundMonotonicNatNonnegFormal.exportedNegative
