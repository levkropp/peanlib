import Replay
import FaulFixedRow3Prefix2Linked
import FaulOddSecondSumFormal
namespace Peanlib.FaulFixedRow3Prefix2Formal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (FaulFixedRow3Prefix2Linked.target)
def expectedFullTarget : Form :=
  peanis_table% "z
s 0
v n0
+ 1 2
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
v n3
s 22
+ 23 2
s 1
s 25
* 26 4
s 27
= 24 28
imp 29 8
all 30
imp 31 8
* 2 28
+ 33 22
= 12 34
imp 35 8
all 36
imp 37 8
imp 38 8
imp 32 39
imp 40 8
s 4
+ 42 2
= 43 25
imp 44 8
all 45
imp 46 8
s 12
+ 48 2
v n4
* 23 50
s 51
= 49 52
imp 53 8
all 54
imp 55 8
v n5
* 2 52
+ 58 12
= 57 59
imp 60 8
all 61
imp 62 8
imp 63 8
imp 56 64
imp 65 8
s 57
v n11
* 67 68
s 69
= 49 70
imp 71 8
all 72
imp 73 8
v n12
* 2 70
+ 76 12
= 75 77
imp 78 8
all 79
imp 80 8
imp 81 8
imp 74 82
imp 83 8
s 26
+ 85 2
= 86 57
imp 87 8
all 88
imp 89 8
= 2 0
imp 90 91
+ 57 2
= 93 26
imp 94 8
all 95
imp 96 8
v n8
+ 98 22
= 99 26
+ 25 2
= 101 6
imp 102 8
all 103
imp 104 8
+ 13 1
= 12 106
imp 107 8
all 108
imp 109 8
imp 110 8
imp 105 111
imp 112 8
= 49 26
imp 114 8
all 115
imp 116 8
* 48 22
s 118
= 43 119
imp 120 8
all 121
imp 122 8
* 2 119
+ 124 4
= 50 125
imp 126 8
all 127
imp 128 8
imp 129 8
imp 123 130
imp 131 8
* 48 4
s 133
+ 134 2
s 48
* 136 22
s 137
= 135 138
imp 139 8
all 140
imp 141 8
* 2 138
+ 143 133
= 50 144
imp 145 8
all 146
imp 147 8
imp 148 8
imp 142 149
imp 150 8
imp 132 151
imp 117 152
all 153
all 154
+ 67 2
* 85 4
s 157
= 156 158
imp 159 8
all 160
imp 161 8
* 2 158
+ 163 57
= 12 164
imp 165 8
all 166
imp 167 8
imp 168 8
imp 162 169
imp 170 8
imp 171 8
imp 155 172
imp 173 8
imp 174 8
imp 113 175
imp 176 8
imp 177 8
all 178
imp 179 8
imp 180 8
all 181
imp 182 8
v n13
= 49 184
imp 185 8
all 186
imp 187 8
imp 188 152
all 189
all 190
s 50
+ 192 2
s 68
* 194 4
s 195
= 193 196
imp 197 8
all 198
imp 199 8
* 2 196
+ 201 50
= 12 202
imp 203 8
all 204
imp 205 8
imp 206 8
imp 200 207
imp 208 8
imp 209 8
imp 191 210
imp 211 8
imp 212 8
imp 113 213
imp 214 8
imp 215 8
all 216
imp 217 8
imp 218 8
all 219
imp 220 8
= 49 98
imp 222 8
all 223
imp 224 8
imp 225 152
all 226
all 227
v n6
s 229
* 230 4
s 231
= 24 232
imp 233 8
all 234
imp 235 8
* 2 232
+ 237 22
= 12 238
imp 239 8
all 240
imp 241 8
imp 242 8
imp 236 243
imp 244 8
imp 245 8
imp 228 246
imp 247 8
imp 248 8
imp 113 249
imp 250 8
imp 251 8
all 252
imp 253 8
imp 254 8
all 255
imp 256 8
* 4 2
* 258 50
= 259 12
imp 260 8
imp 257 261
imp 262 8
imp 263 8
imp 221 264
imp 265 8
imp 266 8
imp 183 267
imp 268 8
imp 269 8
imp 100 270
imp 271 8
imp 272 8
all 273
imp 274 8
imp 275 8
all 276
imp 277 8
imp 278 8
all 279
imp 280 8
imp 281 8
all 282
imp 283 8
imp 97 284
imp 285 8
imp 92 286
imp 287 8
= 12 258
imp 289 8
imp 288 290
imp 291 8
imp 292 8
imp 84 293
imp 294 8
imp 295 8
all 296
imp 297 8
imp 298 8
all 299
imp 300 8
+ 12 4
s 302
+ 303 2
s 23
* 305 50
s 306
= 304 307
imp 308 8
all 309
imp 310 8
* 2 307
+ 312 302
= 57 313
imp 314 8
all 315
imp 316 8
imp 317 8
imp 311 318
imp 319 8
imp 320 8
imp 301 321
imp 322 8
imp 323 8
imp 66 324
imp 325 8
imp 326 8
all 327
imp 328 8
imp 329 8
all 330
imp 331 8
imp 47 332
all 333
imp 334 8
imp 41 335
imp 336 8
imp 337 8
imp 21 338
imp 339 8
imp 340 8
all 341
imp 342 8
imp 343 8
all 344
imp 345 8
* 1 50
s 347
= 24 348
imp 349 8
all 350
imp 351 8
* 2 348
+ 353 22
= 57 354
imp 355 8
all 356
imp 357 8
imp 358 8
imp 352 359
imp 360 8
* 25 50
s 362
= 49 363
imp 364 8
all 365
imp 366 8
* 2 363
+ 368 12
= 57 369
imp 370 8
all 371
imp 372 8
imp 373 8
imp 367 374
imp 375 8
* 1 12
+ 0 377
+ 378 27
= 2 379
imp 376 380
imp 361 381
imp 346 382
all 383
all 384
all 385
all 386
all 387"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulFixedRow3Prefix2Linked.target = (.imp Peanlib.FaulOddSecondSumFormal.fullTarget fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.FaulOddSecondSumFormal.fullTarget fullTarget) := terminalExact ▸ FaulFixedRow3Prefix2Linked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.FaulOddSecondSumFormal.fullTarget)
    Peanlib.FaulOddSecondSumFormal.fullPA.2.1 h0 Peanlib.FaulOddSecondSumFormal.fullDerivation
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulFixedRow3Prefix2Formal
#print axioms Peanlib.FaulFixedRow3Prefix2Formal.fullTargetExact
#print axioms Peanlib.FaulFixedRow3Prefix2Formal.fullDerivation
#print axioms Peanlib.FaulFixedRow3Prefix2Formal.fullPA
#print axioms Peanlib.FaulFixedRow3Prefix2Formal.exportedNegative
