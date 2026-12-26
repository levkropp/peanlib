import Replay
import QuadraticFormalLinks
import LegendreSignedLinked
open Peanis
namespace Peanlib.LegendreSignedLinks
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 128000000
def universalBody : Form → Form :=
  Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot)
    (fun _ _ _ _ => .bot) (fun a _ => a) (fun _ _ => .bot)
def implicationBody : Form → Form :=
  Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot)
    (fun _ b _ _ => b) (fun _ _ => .bot) (fun _ _ => .bot)
def discharge (n : Nat) : Form → Form :=
  Nat.rec (motive := fun _ => Form → Form) (fun p=>p) (fun _ rec p=>rec (implicationBody p)) n
def fullTarget : Form := discharge 1 LegendreSignedLinked.target
def expectedFullTarget : Form := peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n11
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n12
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
* 13 11
+ 5 27
v n10
v n7
+ 29 30
* 13 3
+ 31 32
= 28 33
imp 34 7
all 35
imp 36 7
imp 37 7
all 38
imp 39 7
v n9
+ 41 27
v n8
v n6
+ 43 44
+ 45 32
= 42 46
imp 47 7
all 48
imp 49 7
imp 50 7
all 51
imp 52 7
* 5 41
* 29 43
+ 54 55
+ 56 27
* 5 43
* 29 41
+ 58 59
v n5
+ 60 61
+ 62 32
= 57 63
imp 64 7
all 65
imp 66 7
imp 67 7
all 68
imp 69 7
* 5 3
= 71 44
imp 72 7
all 73
imp 74 7
v n2
= 76 0
imp 75 77
imp 75 7
* 76 76
v n13
* 81 11
+ 80 82
* 81 3
+ 43 84
= 83 85
imp 86 7
all 87
imp 88 7
imp 89 7
all 90
imp 91 7
imp 92 7
all 93
imp 94 7
= 76 1
imp 95 96
imp 95 7
= 76 2
imp 98 99
imp 100 7
imp 97 101
imp 102 7
imp 79 103
imp 104 7
imp 78 105
imp 106 7
= 71 61
imp 108 7
all 109
imp 110 7
= 11 0
imp 111 112
imp 111 7
+ 30 84
= 83 115
imp 116 7
all 117
imp 118 7
imp 119 7
all 120
imp 121 7
imp 122 7
all 123
imp 124 7
= 11 1
imp 125 126
imp 125 7
= 11 2
imp 128 129
imp 130 7
imp 127 131
imp 132 7
imp 114 133
imp 134 7
imp 113 135
imp 136 7
v n4
= 71 138
imp 139 7
all 140
imp 141 7
= 3 0
imp 142 143
imp 142 7
+ 44 84
= 83 146
imp 147 7
all 148
imp 149 7
imp 150 7
all 151
imp 152 7
imp 153 7
all 154
imp 155 7
imp 156 18
imp 156 7
= 3 2
imp 158 159
imp 160 7
imp 157 161
imp 162 7
imp 145 163
imp 164 7
imp 144 165
imp 166 7
s 2
* 168 11
+ 76 169
v n3
* 138 171
* 168 3
+ 172 173
= 170 174
imp 175 7
all 176
imp 177 7
imp 178 7
all 179
imp 180 7
imp 167 181
imp 137 182
imp 107 183
imp 70 184
imp 53 185
imp 40 186
imp 26 187
all 188
all 189
all 190
all 191
all 192
all 193
all 194
all 195
all 196
all 197
all 198
* 171 3
= 200 76
imp 201 7
all 202
imp 203 7
imp 204 143
imp 204 7
* 61 11
+ 80 207
* 61 3
+ 138 209
= 208 210
imp 211 7
all 212
imp 213 7
imp 214 7
all 215
imp 216 7
imp 217 7
all 218
imp 219 7
imp 220 18
imp 220 7
imp 222 159
imp 223 7
imp 221 224
imp 225 7
imp 206 226
imp 227 7
imp 205 228
imp 229 7
imp 143 204
imp 205 7
imp 231 232
imp 233 7
imp 230 234
all 235
all 236
all 237
* 44 11
+ 61 239
* 44 3
+ 138 241
= 240 242
imp 243 7
all 244
imp 245 7
imp 246 7
all 247
imp 248 7
= 209 138
imp 250 7
all 251
imp 252 7
imp 253 112
imp 253 7
* 30 11
+ 80 256
* 30 3
+ 44 258
= 257 259
imp 260 7
all 261
imp 262 7
imp 263 7
all 264
imp 265 7
imp 266 7
all 267
imp 268 7
imp 269 126
imp 269 7
imp 271 129
imp 272 7
imp 270 273
imp 274 7
imp 255 275
imp 276 7
imp 254 277
imp 278 7
= 209 171
imp 280 7
all 281
imp 282 7
imp 283 143
imp 283 7
+ 61 258
= 257 286
imp 287 7
all 288
imp 289 7
imp 290 7
all 291
imp 292 7
imp 293 7
all 294
imp 295 7
imp 296 18
imp 296 7
imp 298 159
imp 299 7
imp 297 300
imp 301 7
imp 285 302
imp 303 7
imp 284 304
imp 305 7
= 11 3
imp 306 307
imp 279 308
imp 249 309
all 310
all 311
all 312
all 313
all 314
imp 315 7
imp 238 316
imp 317 7
imp 318 7
imp 199 319
imp 320 7"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app (by rfl) LegendreSignedLinked.paProof.2.2 Peanlib.QuadraticLinks.fullDerivation
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ h=>nomatch h))
end
end Peanlib.LegendreSignedLinks
#print axioms Peanlib.LegendreSignedLinks.fullTargetExact
#print axioms Peanlib.LegendreSignedLinks.fullDerivation
#print axioms Peanlib.LegendreSignedLinks.fullPA
#print axioms Peanlib.LegendreSignedLinks.exportedNegative
