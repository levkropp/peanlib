import Replay
import FaulKernelFullCancelLinked
import FaulEvenTotalLinked
import FaulOddTotalLinked
import FaulKernelEvenPrefixShiftOddFormal
import FaulAlternatingBinomialZeroFormal
import FaulKernelOddPrefixShiftOddFormal
import FaulKernelEvenPrefixShiftEvenFormal
import FaulKernelOddPrefixShiftEvenFormal
namespace Peanlib.FaulKernelFullCancelFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (FaulKernelFullCancelLinked.target)))))))
def expectedFullTarget : Form :=
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
z
s 10
+ 11 2
v n1
* 11 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n2
* 2 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
s 4
+ 30 2
v n6
s 32
s 33
* 34 13
s 35
= 31 36
imp 37 6
all 38
imp 39 6
* 2 36
+ 41 4
= 20 42
imp 43 6
all 44
imp 45 6
imp 46 6
imp 40 47
imp 48 6
s 13
+ 50 2
v n7
s 52
= 51 53
imp 54 6
all 55
imp 56 6
s 20
+ 58 2
* 1 4
s 60
= 59 61
imp 62 6
all 63
imp 64 6
v n5
* 2 61
+ 67 20
= 66 68
imp 69 6
all 70
imp 71 6
imp 72 6
imp 65 73
imp 74 6
v n12
s 76
+ 77 2
= 78 32
imp 79 6
all 80
imp 81 6
= 2 10
imp 82 83
+ 32 2
= 85 76
imp 86 6
all 87
imp 88 6
v n9
+ 90 0
v n15
= 91 92
s 11
+ 94 2
= 95 15
imp 96 6
all 97
imp 98 6
+ 21 11
= 20 100
imp 101 6
all 102
imp 103 6
imp 104 6
imp 99 105
imp 106 6
v n20
= 59 108
imp 109 6
all 110
imp 111 6
* 58 0
s 113
= 51 114
imp 115 6
all 116
imp 117 6
* 2 114
+ 119 13
= 4 120
imp 121 6
all 122
imp 123 6
imp 124 6
imp 118 125
imp 126 6
* 58 13
s 128
+ 129 2
s 58
* 131 0
s 132
= 130 133
imp 134 6
all 135
imp 136 6
* 2 133
+ 138 128
= 4 139
imp 140 6
all 141
imp 142 6
imp 143 6
imp 137 144
imp 145 6
imp 127 146
imp 112 147
all 148
all 149
s 66
+ 151 2
v n18
s 153
* 154 13
s 155
= 152 156
imp 157 6
all 158
imp 159 6
* 2 156
+ 161 66
= 20 162
imp 163 6
all 164
imp 165 6
imp 166 6
imp 160 167
imp 168 6
imp 169 6
imp 150 170
imp 171 6
imp 172 6
imp 107 173
imp 174 6
imp 175 6
all 176
imp 177 6
imp 178 6
all 179
imp 180 6
v n14
= 59 182
imp 183 6
all 184
imp 185 6
imp 186 147
all 187
all 188
* 77 13
s 190
= 31 191
imp 192 6
all 193
imp 194 6
* 2 191
+ 196 4
= 20 197
imp 198 6
all 199
imp 200 6
imp 201 6
imp 195 202
imp 203 6
imp 204 6
imp 189 205
imp 206 6
imp 207 6
imp 107 208
imp 209 6
imp 210 6
all 211
imp 212 6
imp 213 6
all 214
imp 215 6
v n8
= 59 217
imp 218 6
all 219
imp 220 6
imp 221 147
all 222
all 223
* 33 13
s 225
= 3 226
imp 227 6
all 228
imp 229 6
* 2 226
+ 231 0
= 20 232
imp 233 6
all 234
imp 235 6
imp 236 6
imp 230 237
imp 238 6
imp 239 6
imp 224 240
imp 241 6
imp 242 6
imp 107 243
imp 244 6
imp 245 6
all 246
imp 247 6
imp 248 6
all 249
imp 250 6
* 13 2
* 252 4
= 253 20
imp 254 6
imp 251 255
imp 256 6
imp 257 6
imp 216 258
imp 259 6
imp 260 6
imp 181 261
imp 262 6
imp 263 6
imp 93 264
imp 265 6
imp 266 6
all 267
imp 268 6
imp 269 6
all 270
imp 271 6
imp 272 6
all 273
imp 274 6
imp 275 6
all 276
imp 277 6
imp 89 278
imp 279 6
imp 84 280
imp 281 6
+ 2 2
= 32 283
imp 284 6
all 285
imp 286 6
= 20 2
imp 287 288
imp 287 6
= 20 10
imp 290 291
imp 292 6
imp 289 293
imp 294 6
imp 295 6
imp 282 296
imp 297 6
imp 298 6
all 299
imp 300 6
v n10
= 152 302
imp 303 6
all 304
imp 305 6
imp 306 83
+ 302 2
= 308 66
imp 309 6
all 310
imp 311 6
v n13
+ 313 0
= 314 217
= 59 313
imp 316 6
all 317
imp 318 6
imp 319 147
all 320
all 321
v n11
s 323
* 324 13
s 325
= 152 326
imp 327 6
all 328
imp 329 6
* 2 326
+ 331 66
= 20 332
imp 333 6
all 334
imp 335 6
imp 336 6
imp 330 337
imp 338 6
imp 339 6
imp 322 340
imp 341 6
imp 342 6
imp 107 343
imp 344 6
imp 345 6
all 346
imp 347 6
imp 348 6
all 349
imp 350 6
= 59 153
imp 352 6
all 353
imp 354 6
imp 355 147
all 356
all 357
v n16
s 359
* 360 13
s 361
= 31 362
imp 363 6
all 364
imp 365 6
* 2 362
+ 367 4
= 20 368
imp 369 6
all 370
imp 371 6
imp 372 6
imp 366 373
imp 374 6
imp 375 6
imp 358 376
imp 377 6
imp 378 6
imp 107 379
imp 380 6
imp 381 6
all 382
imp 383 6
imp 384 6
all 385
imp 386 6
imp 387 258
imp 388 6
imp 389 6
imp 351 390
imp 391 6
imp 392 6
imp 315 393
imp 394 6
imp 395 6
all 396
imp 397 6
imp 398 6
all 399
imp 400 6
imp 401 6
all 402
imp 403 6
imp 404 6
all 405
imp 406 6
imp 312 407
imp 408 6
imp 307 409
imp 410 6
= 20 252
imp 412 6
imp 411 413
imp 414 6
imp 415 6
imp 301 416
imp 417 6
imp 418 6
all 419
imp 420 6
imp 421 6
all 422
imp 423 6
+ 20 13
s 425
+ 426 2
s 1
* 428 4
s 429
= 427 430
imp 431 6
all 432
imp 433 6
* 2 430
+ 435 425
= 66 436
imp 437 6
all 438
imp 439 6
imp 440 6
imp 434 441
imp 442 6
imp 443 6
imp 424 444
imp 445 6
imp 446 6
imp 75 447
imp 448 6
imp 449 6
all 450
imp 451 6
imp 452 6
all 453
imp 454 6
imp 57 455
all 456
imp 457 6
imp 49 458
imp 459 6
imp 460 6
imp 29 461
imp 462 6
imp 463 6
all 464
imp 465 6
imp 466 6
all 467
imp 468 6
= 3 36
imp 470 6
all 471
imp 472 6
+ 41 0
= 20 474
imp 475 6
all 476
imp 477 6
imp 478 6
imp 473 479
imp 480 6
imp 290 288
imp 287 291
imp 483 6
imp 482 484
imp 485 6
imp 486 6
imp 282 487
imp 488 6
imp 489 6
all 490
imp 491 6
imp 492 416
imp 493 6
imp 494 6
all 495
imp 496 6
imp 497 6
all 498
imp 499 6
imp 500 444
imp 501 6
imp 502 6
imp 75 503
imp 504 6
imp 505 6
all 506
imp 507 6
imp 508 6
all 509
imp 510 6
imp 57 511
all 512
imp 513 6
imp 481 514
imp 515 6
imp 516 6
imp 29 517
imp 518 6
imp 519 6
all 520
imp 521 6
imp 522 6
all 523
imp 524 6
= 13 2
imp 525 526
imp 469 527
imp 9 528
all 529
all 530
all 531
all 532"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulKernelFullCancelLinked.target = (.imp FaulEvenTotalLinked.target (.imp FaulOddTotalLinked.target (.imp Peanlib.FaulKernelEvenPrefixShiftOddFormal.fullTarget (.imp Peanlib.FaulAlternatingBinomialZeroFormal.fullTarget (.imp Peanlib.FaulKernelOddPrefixShiftOddFormal.fullTarget (.imp Peanlib.FaulKernelEvenPrefixShiftEvenFormal.fullTarget (.imp Peanlib.FaulKernelOddPrefixShiftEvenFormal.fullTarget fullTarget))))))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulEvenTotalLinked.target (.imp FaulOddTotalLinked.target (.imp Peanlib.FaulKernelEvenPrefixShiftOddFormal.fullTarget (.imp Peanlib.FaulAlternatingBinomialZeroFormal.fullTarget (.imp Peanlib.FaulKernelOddPrefixShiftOddFormal.fullTarget (.imp Peanlib.FaulKernelEvenPrefixShiftEvenFormal.fullTarget (.imp Peanlib.FaulKernelOddPrefixShiftEvenFormal.fullTarget fullTarget))))))) := terminalExact ▸ FaulKernelFullCancelLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulEvenTotalLinked.target)
    FaulEvenTotalLinked.paProof.2.1 h0 FaulEvenTotalLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := FaulOddTotalLinked.target)
    FaulOddTotalLinked.paProof.2.1 h1 FaulOddTotalLinked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := Peanlib.FaulKernelEvenPrefixShiftOddFormal.fullTarget)
    Peanlib.FaulKernelEvenPrefixShiftOddFormal.fullPA.2.1 h2 Peanlib.FaulKernelEvenPrefixShiftOddFormal.fullDerivation
  have h4 := Derives.app (m := .pa) (a := Peanlib.FaulAlternatingBinomialZeroFormal.fullTarget)
    Peanlib.FaulAlternatingBinomialZeroFormal.fullPA.2.1 h3 Peanlib.FaulAlternatingBinomialZeroFormal.fullDerivation
  have h5 := Derives.app (m := .pa) (a := Peanlib.FaulKernelOddPrefixShiftOddFormal.fullTarget)
    Peanlib.FaulKernelOddPrefixShiftOddFormal.fullPA.2.1 h4 Peanlib.FaulKernelOddPrefixShiftOddFormal.fullDerivation
  have h6 := Derives.app (m := .pa) (a := Peanlib.FaulKernelEvenPrefixShiftEvenFormal.fullTarget)
    Peanlib.FaulKernelEvenPrefixShiftEvenFormal.fullPA.2.1 h5 Peanlib.FaulKernelEvenPrefixShiftEvenFormal.fullDerivation
  have h7 := Derives.app (m := .pa) (a := Peanlib.FaulKernelOddPrefixShiftEvenFormal.fullTarget)
    Peanlib.FaulKernelOddPrefixShiftEvenFormal.fullPA.2.1 h6 Peanlib.FaulKernelOddPrefixShiftEvenFormal.fullDerivation
  exact h7
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulKernelFullCancelFormal
#print axioms Peanlib.FaulKernelFullCancelFormal.fullTargetExact
#print axioms Peanlib.FaulKernelFullCancelFormal.fullDerivation
#print axioms Peanlib.FaulKernelFullCancelFormal.fullPA
#print axioms Peanlib.FaulKernelFullCancelFormal.exportedNegative
