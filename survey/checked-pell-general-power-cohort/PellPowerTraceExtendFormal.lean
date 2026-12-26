import Replay
import PellPowerTraceExtendLinked
import PellPowerBetaAppendLinked
namespace Peanlib.PellPowerTraceExtendFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (PellPowerTraceExtendLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "v n6
s 0
v n0
+ 1 2
z
s 4
v n1
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n2
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
v n5
s 24
+ 25 2
v n3
s 27
* 28 6
s 29
= 26 30
imp 31 10
all 32
imp 33 10
* 2 30
+ 35 24
= 14 36
imp 37 10
all 38
imp 39 10
imp 40 10
imp 34 41
imp 42 10
+ 28 2
= 44 0
imp 45 10
all 46
imp 47 10
s 14
+ 49 2
v n4
* 28 51
s 52
= 50 53
imp 54 10
all 55
imp 56 10
* 2 53
+ 58 14
= 24 59
imp 60 10
all 61
imp 62 10
imp 63 10
imp 57 64
imp 65 10
s 6
+ 67 2
s 28
* 69 51
s 70
= 68 71
imp 72 10
all 73
imp 74 10
* 2 71
+ 76 6
= 24 77
imp 78 10
all 79
imp 80 10
imp 81 10
imp 75 82
imp 83 10
v n9
v n7
+ 86 0
* 87 87
+ 88 86
+ 24 51
* 90 90
+ 91 24
+ 89 92
* 93 93
+ 94 89
= 85 95
v n8
+ 27 14
* 98 98
+ 99 27
+ 6 2
* 101 101
+ 102 6
+ 100 103
* 104 104
+ 105 100
= 97 106
* 27 14
= 108 4
v n20
* 86 110
v n19
* 0 112
+ 111 113
v n22
v n18
* 24 116
v n17
* 51 118
+ 117 119
* 115 120
v n21
* 51 116
* 24 118
+ 123 124
* 122 125
+ 121 126
+ 114 127
+ 128 14
* 0 110
* 86 112
+ 130 131
* 122 120
* 115 125
+ 133 134
+ 132 135
+ 136 27
= 129 137
* 6 2
= 139 4
* 86 116
* 0 118
+ 141 142
* 24 110
* 51 112
+ 144 145
+ 143 146
+ 147 2
* 0 116
* 86 118
+ 149 150
* 51 110
* 24 112
+ 152 153
+ 151 154
+ 155 6
= 148 156
imp 157 10
imp 140 158
imp 159 10
imp 160 10
imp 138 161
imp 162 10
imp 163 10
imp 109 164
imp 165 10
imp 166 10
imp 107 167
imp 168 10
imp 169 10
imp 96 170
imp 171 10
imp 172 10
all 173
imp 174 10
imp 175 10
all 176
imp 177 10
imp 178 10
all 179
imp 180 10
imp 181 10
all 182
imp 183 10
imp 184 10
all 185
imp 186 10
imp 187 10
all 188
imp 189 10
imp 190 10
all 191
imp 192 10
imp 193 10
all 194
imp 195 10
imp 84 196
imp 66 197
imp 48 198
all 199
all 200
all 201
imp 202 10
imp 43 203
imp 204 10
imp 205 10
imp 23 206
imp 207 10
imp 208 10
all 209
imp 210 10
imp 211 10
all 212
imp 213 10
v n10
= 215 95
= 85 106
v n15
* 86 218
v n14
* 0 220
+ 219 221
v n13
* 24 223
v n12
* 51 225
+ 224 226
* 118 227
v n16
* 51 223
* 24 225
+ 230 231
* 229 232
+ 228 233
+ 222 234
+ 235 14
* 0 218
* 86 220
+ 237 238
* 229 227
* 118 232
+ 240 241
+ 239 242
+ 243 27
= 236 244
* 86 223
* 0 225
+ 246 247
* 24 218
* 51 220
+ 249 250
+ 248 251
+ 252 2
* 0 223
* 86 225
+ 254 255
* 51 218
* 24 220
+ 257 258
+ 256 259
+ 260 6
= 253 261
imp 262 10
imp 140 263
imp 264 10
imp 265 10
imp 245 266
imp 267 10
imp 268 10
imp 109 269
imp 270 10
imp 271 10
imp 217 272
imp 273 10
imp 274 10
imp 216 275
imp 276 10
imp 277 10
all 278
imp 279 10
imp 280 10
all 281
imp 282 10
imp 283 10
all 284
imp 285 10
imp 286 10
all 287
imp 288 10
imp 289 10
all 290
imp 291 10
imp 292 10
all 293
imp 294 10
imp 295 10
all 296
imp 297 10
imp 298 10
all 299
imp 300 10
s 51
+ 302 2
* 69 6
s 304
= 303 305
imp 306 10
all 307
imp 308 10
* 2 305
+ 310 51
= 14 311
imp 312 10
all 313
imp 314 10
imp 315 10
imp 309 316
imp 317 10
= 44 1
imp 319 10
all 320
imp 321 10
imp 322 198
all 323
all 324
all 325
imp 326 10
imp 318 327
imp 328 10
imp 329 10
imp 23 330
imp 331 10
imp 332 10
all 333
imp 334 10
imp 335 10
all 336
imp 337 10
imp 301 338
imp 214 339
all 340
all 341
all 342
all 343
all 344
all 345
all 346
all 347
all 348
all 349"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellPowerTraceExtendLinked.target = (.imp PellPowerBetaAppendLinked.target fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp PellPowerBetaAppendLinked.target fullTarget) := terminalExact ▸ PellPowerTraceExtendLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := PellPowerBetaAppendLinked.target)
    PellPowerBetaAppendLinked.paProof.2.1 h0 PellPowerBetaAppendLinked.paProof.2.2
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellPowerTraceExtendFormal
#print axioms Peanlib.PellPowerTraceExtendFormal.fullTargetExact
#print axioms Peanlib.PellPowerTraceExtendFormal.fullDerivation
#print axioms Peanlib.PellPowerTraceExtendFormal.fullPA
#print axioms Peanlib.PellPowerTraceExtendFormal.exportedNegative
