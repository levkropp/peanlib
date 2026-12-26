import Replay
import EisensteinNormLinked
import EisensteinGcdLinked
import EisensteinGcdFormal
import EisensteinCoprimeLinked
import EisensteinGcdAppsLinked

namespace Peanlib.EisensteinGcdAppsFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

def fullTarget : Form :=
  Peanlib.EisensteinGcdFormal.implicationTail
    (Peanlib.EisensteinGcdFormal.implicationTail
      (Peanlib.EisensteinGcdFormal.implicationTail EisensteinGcdAppsLinked.target))
def expectedFullTarget : Form :=
  peanis_table% "v n3
v n2
* 0 1
z
= 2 3
v n1
v n0
* 5 6
= 7 3
bot
imp 8 9
imp 4 10
imp 11 9
v n7
* 13 0
v n6
* 15 1
+ 14 16
v n4
* 18 5
v n5
* 20 6
+ 19 21
+ 17 22
v n14
+ 23 24
* 15 0
* 13 1
+ 26 27
* 20 5
* 18 6
+ 29 30
+ 28 31
v n15
+ 32 33
= 25 34
* 13 5
* 15 6
+ 36 37
* 20 0
* 18 1
+ 39 40
+ 38 41
+ 42 22
v n12
+ 43 44
* 15 5
* 13 6
+ 46 47
* 18 0
* 20 1
+ 49 50
+ 48 51
+ 52 31
v n13
+ 53 54
= 45 55
imp 56 9
imp 35 57
imp 58 9
imp 59 9
all 60
imp 61 9
imp 62 9
all 63
imp 64 9
imp 65 9
all 66
imp 67 9
imp 68 9
all 69
imp 70 9
v n10
+ 23 72
v n11
+ 32 74
= 73 75
v n8
+ 43 77
v n9
+ 53 79
= 78 80
imp 81 9
imp 76 82
imp 83 9
imp 84 9
all 85
imp 86 9
imp 87 9
all 88
imp 89 9
imp 90 9
all 91
imp 92 9
imp 93 9
all 94
imp 95 9
v n19
* 13 97
v n18
* 15 99
+ 98 100
v n17
* 18 102
v n16
* 20 104
+ 103 105
+ 101 106
* 0 33
* 1 24
+ 108 109
* 6 54
* 5 44
+ 111 112
+ 110 113
+ 107 114
+ 115 72
* 15 97
* 13 99
+ 117 118
* 20 102
* 18 104
+ 120 121
+ 119 122
* 1 33
* 0 24
+ 124 125
* 5 54
* 6 44
+ 127 128
+ 126 129
+ 123 130
+ 131 74
= 116 132
* 13 102
* 15 104
+ 134 135
* 20 97
* 18 99
+ 137 138
+ 136 139
+ 140 106
* 0 54
* 1 44
+ 142 143
* 5 33
* 6 24
+ 145 146
+ 144 147
+ 148 113
+ 141 149
+ 150 77
* 15 102
* 13 104
+ 152 153
* 18 97
* 20 99
+ 155 156
+ 154 157
+ 158 122
* 1 54
* 0 44
+ 160 161
* 6 33
* 5 24
+ 163 164
+ 162 165
+ 166 129
+ 159 167
+ 168 79
= 151 169
imp 170 9
imp 133 171
imp 172 9
imp 173 9
all 174
imp 175 9
imp 176 9
all 177
imp 178 9
imp 179 9
all 180
imp 181 9
imp 182 9
all 183
imp 184 9
imp 185 9
all 186
imp 187 9
imp 188 9
all 189
imp 190 9
imp 191 9
all 192
imp 193 9
imp 194 9
all 195
imp 196 9
imp 197 9
imp 96 198
imp 199 9
imp 200 9
imp 71 201
imp 202 9
imp 203 9
imp 12 204
imp 205 9
imp 206 9
all 207
imp 208 9
imp 209 9
all 210
imp 211 9
imp 212 9
all 213
imp 214 9
imp 215 9
all 216
imp 217 9
all 218
all 219
all 220
all 221
all 222
all 223
all 224
all 225
+ 23 3
s 3
+ 32 228
= 227 229
+ 43 3
+ 53 3
= 231 232
imp 233 9
imp 230 234
imp 235 9
imp 236 9
all 237
imp 238 9
imp 239 9
all 240
imp 241 9
imp 242 9
all 243
imp 244 9
imp 245 9
all 246
imp 247 9
+ 115 3
+ 131 228
= 249 250
+ 150 3
+ 168 3
= 252 253
imp 254 9
imp 251 255
imp 256 9
imp 257 9
all 258
imp 259 9
imp 260 9
all 261
imp 262 9
imp 263 9
all 264
imp 265 9
imp 266 9
all 267
imp 268 9
imp 269 9
all 270
imp 271 9
imp 272 9
all 273
imp 274 9
imp 275 9
all 276
imp 277 9
imp 278 9
all 279
imp 280 9
imp 248 281
imp 197 282
all 283
all 284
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
* 0 74
* 1 72
+ 296 297
* 6 79
* 5 77
+ 299 300
+ 298 301
+ 107 302
+ 303 3
* 1 74
* 0 72
+ 305 306
* 5 79
* 6 77
+ 308 309
+ 307 310
+ 123 311
+ 312 228
= 304 313
* 0 79
* 1 77
+ 315 316
* 5 74
* 6 72
+ 318 319
+ 317 320
+ 321 301
+ 141 322
+ 323 3
* 1 79
* 0 77
+ 325 326
* 6 74
* 5 72
+ 328 329
+ 327 330
+ 331 310
+ 159 332
+ 333 3
= 324 334
imp 335 9
imp 314 336
imp 337 9
imp 338 9
all 339
imp 340 9
imp 341 9
all 342
imp 343 9
imp 344 9
all 345
imp 346 9
imp 347 9
all 348
imp 349 9
imp 350 9
all 351
imp 352 9
imp 353 9
all 354
imp 355 9
imp 356 9
all 357
imp 358 9
imp 359 9
all 360
imp 361 9
* 33 74
* 24 72
+ 363 364
* 44 79
* 54 77
+ 366 367
+ 365 368
* 0 369
* 24 74
* 33 72
+ 371 372
* 54 79
* 44 77
+ 374 375
+ 373 376
* 1 377
+ 370 378
* 33 79
* 24 77
+ 380 381
* 54 74
* 44 72
+ 383 384
+ 382 385
+ 386 368
* 6 387
* 24 79
* 33 77
+ 389 390
* 44 74
* 54 72
+ 392 393
+ 391 394
+ 395 376
* 5 396
+ 388 397
+ 379 398
+ 107 399
+ 400 3
* 1 369
* 0 377
+ 402 403
* 5 387
* 6 396
+ 405 406
+ 404 407
+ 123 408
+ 409 228
= 401 410
* 0 387
* 1 396
+ 412 413
* 5 369
* 6 377
+ 415 416
+ 414 417
+ 418 398
+ 141 419
+ 420 3
* 1 387
* 0 396
+ 422 423
* 6 369
* 5 377
+ 425 426
+ 424 427
+ 428 407
+ 159 429
+ 430 3
= 421 431
imp 432 9
imp 411 433
imp 434 9
imp 435 9
all 436
imp 437 9
imp 438 9
all 439
imp 440 9
imp 441 9
all 442
imp 443 9
imp 444 9
all 445
imp 446 9
imp 447 9
all 448
imp 449 9
imp 450 9
all 451
imp 452 9
imp 453 9
all 454
imp 455 9
imp 456 9
all 457
imp 458 9
imp 362 459
imp 281 460
all 461
all 462
all 463
all 464
all 465
all 466
all 467
all 468
all 469
all 470
all 471
all 472
imp 473 9
imp 295 474
imp 475 9
imp 476 9
imp 226 477
imp 478 9"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : EisensteinGcdAppsLinked.target =
    .imp Peanlib.EisensteinGcdFormal.fullTarget
      (.imp EisensteinCoprimeLinked.target (.imp EisensteinNormLinked.target fullTarget)) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h : Derives .pa [] (.imp Peanlib.EisensteinGcdFormal.fullTarget
      (.imp EisensteinCoprimeLinked.target (.imp EisensteinNormLinked.target fullTarget))) :=
    terminalExact ▸ EisensteinGcdAppsLinked.paProof.2.2
  have first : Derives .pa [] (.imp EisensteinCoprimeLinked.target (.imp EisensteinNormLinked.target fullTarget)) :=
    Derives.app (a := Peanlib.EisensteinGcdFormal.fullTarget)
      Peanlib.EisensteinGcdFormal.fullPA.2.1 h Peanlib.EisensteinGcdFormal.fullDerivation
  have second : Derives .pa [] (.imp EisensteinNormLinked.target fullTarget) :=
    Derives.app (a := EisensteinCoprimeLinked.target) EisensteinCoprimeLinked.paProof.2.1 first EisensteinCoprimeLinked.paProof.2.2
  exact Derives.app (a := EisensteinNormLinked.target) EisensteinNormLinked.paProof.2.1 second EisensteinNormLinked.paProof.2.2

theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.EisensteinGcdAppsFormal

#print axioms Peanlib.EisensteinGcdAppsFormal.fullTargetExact
#print axioms Peanlib.EisensteinGcdAppsFormal.fullDerivation
#print axioms Peanlib.EisensteinGcdAppsFormal.fullPA
#print axioms Peanlib.EisensteinGcdAppsFormal.exportedNegative
