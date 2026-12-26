import Replay
import PellGeneratorNegzLinked
import PellPowerGraphFormal
namespace Peanlib.PellGeneratorNegzFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (PellGeneratorNegzLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "z
s 0
+ 1 0
* 2 2
+ 3 1
+ 0 0
* 5 5
+ 6 0
+ 4 7
* 8 8
+ 9 4
s 10
v n0
+ 11 12
v n1
* 1 14
s 15
= 13 16
bot
imp 17 18
all 19
imp 20 18
v n2
* 12 16
+ 23 10
= 22 24
imp 25 18
all 26
imp 27 18
imp 28 18
imp 21 29
imp 30 18
v n6
v n5
+ 32 33
* 34 34
+ 35 32
v n4
v n3
+ 37 38
* 39 39
+ 40 37
+ 36 41
* 42 42
+ 43 36
s 44
+ 45 12
v n7
s 47
* 48 14
s 49
= 46 50
imp 51 18
all 52
imp 53 18
* 12 50
+ 55 44
= 22 56
imp 57 18
all 58
imp 59 18
imp 60 18
imp 54 61
imp 62 18
s 38
+ 64 12
v n10
= 65 66
imp 67 18
all 68
imp 69 18
s 22
+ 71 12
* 64 37
s 73
= 72 74
imp 75 18
all 76
imp 77 18
* 12 74
+ 79 22
= 33 80
imp 81 18
all 82
imp 83 18
imp 84 18
imp 78 85
imp 86 18
s 14
+ 88 12
s 64
* 90 37
s 91
= 89 92
imp 93 18
all 94
imp 95 18
* 12 92
+ 97 14
= 33 98
imp 99 18
all 100
imp 101 18
imp 102 18
imp 96 103
imp 104 18
v n9
+ 47 32
* 107 107
+ 108 47
+ 33 37
* 110 110
+ 111 33
+ 109 112
* 113 113
+ 114 109
= 106 115
v n8
+ 38 22
* 118 118
+ 119 38
+ 14 12
* 121 121
+ 122 14
+ 120 123
* 124 124
+ 125 120
= 117 126
* 38 22
= 128 0
v n21
* 47 130
v n20
* 32 132
+ 131 133
v n23
v n19
* 33 136
v n18
* 37 138
+ 137 139
* 135 140
v n22
* 37 136
* 33 138
+ 143 144
* 142 145
+ 141 146
+ 134 147
+ 148 22
* 32 130
* 47 132
+ 150 151
* 142 140
* 135 145
+ 153 154
+ 152 155
+ 156 38
= 149 157
* 14 12
= 159 0
* 47 136
* 32 138
+ 161 162
* 33 130
* 37 132
+ 164 165
+ 163 166
+ 167 12
* 32 136
* 47 138
+ 169 170
* 37 130
* 33 132
+ 172 173
+ 171 174
+ 175 14
= 168 176
imp 177 18
imp 160 178
imp 179 18
imp 180 18
imp 158 181
imp 182 18
imp 183 18
imp 129 184
imp 185 18
imp 186 18
imp 127 187
imp 188 18
imp 189 18
imp 116 190
imp 191 18
imp 192 18
all 193
imp 194 18
imp 195 18
all 196
imp 197 18
imp 198 18
all 199
imp 200 18
imp 201 18
all 202
imp 203 18
imp 204 18
all 205
imp 206 18
imp 207 18
all 208
imp 209 18
imp 210 18
all 211
imp 212 18
imp 213 18
all 214
imp 215 18
imp 105 216
imp 87 217
imp 70 218
all 219
all 220
all 221
imp 222 18
imp 63 223
imp 224 18
imp 225 18
imp 31 226
imp 227 18
imp 228 18
all 229
imp 230 18
imp 231 18
all 232
imp 233 18
= 37 0
+ 38 37
* 236 236
+ 237 38
+ 36 238
* 239 239
+ 240 36
s 241
+ 242 12
= 243 16
imp 244 18
all 245
imp 246 18
+ 23 241
= 22 248
imp 249 18
all 250
imp 251 18
imp 252 18
imp 247 253
imp 254 18
= 65 0
imp 256 18
all 257
imp 258 18
imp 259 218
all 260
all 261
all 262
imp 263 18
imp 255 264
imp 265 18
imp 266 18
imp 31 267
imp 268 18
imp 269 18
all 270
imp 271 18
imp 272 18
all 273
imp 274 18
imp 235 275
= 0 0
+ 1 12
= 278 33
imp 279 18
all 280
imp 281 18
v n11
s 283
* 284 14
s 285
= 46 286
imp 287 18
all 288
imp 289 18
* 12 286
+ 291 44
= 22 292
imp 293 18
all 294
imp 295 18
imp 296 18
imp 290 297
imp 298 18
v n14
= 65 300
imp 301 18
all 302
imp 303 18
v n25
* 47 305
v n24
* 32 307
+ 306 308
v n27
* 33 135
* 37 142
+ 311 312
* 310 313
v n26
* 37 135
* 33 142
+ 316 317
* 315 318
+ 314 319
+ 309 320
+ 321 22
* 32 305
* 47 307
+ 323 324
* 315 313
* 310 318
+ 326 327
+ 325 328
+ 329 38
= 322 330
* 47 135
* 32 142
+ 332 333
* 33 305
* 37 307
+ 335 336
+ 334 337
+ 338 12
* 32 135
* 47 142
+ 340 341
* 37 305
* 33 307
+ 343 344
+ 342 345
+ 346 14
= 339 347
imp 348 18
imp 160 349
imp 350 18
imp 351 18
imp 331 352
imp 353 18
imp 354 18
imp 129 355
imp 356 18
imp 357 18
imp 127 358
imp 359 18
imp 360 18
imp 116 361
imp 362 18
imp 363 18
all 364
imp 365 18
imp 366 18
all 367
imp 368 18
imp 369 18
all 370
imp 371 18
imp 372 18
all 373
imp 374 18
imp 375 18
all 376
imp 377 18
imp 378 18
all 379
imp 380 18
imp 381 18
all 382
imp 383 18
imp 384 18
all 385
imp 386 18
imp 105 387
imp 87 388
imp 304 389
all 390
all 391
all 392
imp 393 18
imp 299 394
imp 395 18
imp 396 18
imp 31 397
imp 398 18
imp 399 18
all 400
imp 401 18
imp 402 18
all 403
imp 404 18
= 47 38
= 32 22
= 37 12
= 33 14
imp 409 18
imp 408 410
imp 411 18
imp 412 18
imp 407 413
imp 414 18
imp 415 18
imp 406 416
imp 417 18
imp 405 418
all 419
all 420
all 421
all 422
imp 282 423
imp 277 424
imp 425 18
imp 276 426
imp 427 18
imp 234 428
all 429
all 430
all 431
all 432
all 433
all 434
all 435
all 436
all 437
all 438
all 439"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellGeneratorNegzLinked.target = (.imp Peanlib.PellPowerGraphFormal.fullTarget fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.PellPowerGraphFormal.fullTarget fullTarget) := terminalExact ▸ PellGeneratorNegzLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.PellPowerGraphFormal.fullTarget)
    Peanlib.PellPowerGraphFormal.fullPA.2.1 h0 Peanlib.PellPowerGraphFormal.fullDerivation
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellGeneratorNegzFormal
#print axioms Peanlib.PellGeneratorNegzFormal.fullTargetExact
#print axioms Peanlib.PellGeneratorNegzFormal.fullDerivation
#print axioms Peanlib.PellGeneratorNegzFormal.fullPA
#print axioms Peanlib.PellGeneratorNegzFormal.exportedNegative
