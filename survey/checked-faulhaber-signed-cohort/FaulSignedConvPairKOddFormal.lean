import Replay
import FaulSignedConvPairKOddLinked
import FaulKernelEvenTotalLinked
import FaulKernelOddTotalLinked
import FaulKernelTruncatedOddFormal
namespace Peanlib.FaulSignedConvPairKOddFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (FaulSignedConvPairKOddLinked.target)))
def expectedFullTarget : Form :=
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n1
= 4 5
bot
imp 6 7
all 8
imp 9 7
+ 3 3
= 5 11
imp 12 7
all 13
imp 14 7
imp 15 7
+ 1 3
* 1 5
s 18
= 17 19
imp 20 7
all 21
imp 22 7
v n2
* 3 19
+ 25 0
= 24 26
imp 27 7
all 28
imp 29 7
imp 30 7
imp 23 31
imp 32 7
v n4
s 34
+ 35 3
v n5
s 37
* 38 5
s 39
= 36 40
imp 41 7
all 42
imp 43 7
* 3 40
+ 45 34
= 24 46
imp 47 7
all 48
imp 49 7
imp 50 7
imp 44 51
imp 52 7
s 5
+ 54 3
v n6
= 55 56
imp 57 7
all 58
imp 59 7
s 24
+ 61 3
v n3
s 63
* 64 34
s 65
= 62 66
imp 67 7
all 68
imp 69 7
* 3 66
+ 71 24
= 37 72
imp 73 7
all 74
imp 75 7
imp 76 7
imp 70 77
imp 78 7
v n11
s 80
+ 81 3
= 82 56
imp 83 7
all 84
imp 85 7
= 3 0
imp 86 87
+ 56 3
= 89 80
imp 90 7
all 91
imp 92 7
v n9
+ 94 63
v n14
= 95 96
= 4 19
imp 98 7
all 99
imp 100 7
+ 25 1
= 24 102
imp 103 7
all 104
imp 105 7
imp 106 7
imp 101 107
imp 108 7
v n19
= 62 110
imp 111 7
all 112
imp 113 7
* 61 63
s 115
= 55 116
imp 117 7
all 118
imp 119 7
* 3 116
+ 121 5
= 34 122
imp 123 7
all 124
imp 125 7
imp 126 7
imp 120 127
imp 128 7
* 61 5
s 130
+ 131 3
s 61
* 133 63
s 134
= 132 135
imp 136 7
all 137
imp 138 7
* 3 135
+ 140 130
= 34 141
imp 142 7
all 143
imp 144 7
imp 145 7
imp 139 146
imp 147 7
imp 129 148
imp 114 149
all 150
all 151
+ 38 3
v n17
s 154
* 155 5
s 156
= 153 157
imp 158 7
all 159
imp 160 7
* 3 157
+ 162 37
= 24 163
imp 164 7
all 165
imp 166 7
imp 167 7
imp 161 168
imp 169 7
imp 170 7
imp 152 171
imp 172 7
imp 173 7
imp 109 174
imp 175 7
imp 176 7
all 177
imp 178 7
imp 179 7
all 180
imp 181 7
= 62 96
imp 183 7
all 184
imp 185 7
imp 186 149
all 187
all 188
v n12
s 190
* 191 5
s 192
= 36 193
imp 194 7
all 195
imp 196 7
* 3 193
+ 198 34
= 24 199
imp 200 7
all 201
imp 202 7
imp 203 7
imp 197 204
imp 205 7
imp 206 7
imp 189 207
imp 208 7
imp 209 7
imp 109 210
imp 211 7
imp 212 7
all 213
imp 214 7
imp 215 7
all 216
imp 217 7
v n8
= 62 219
imp 220 7
all 221
imp 222 7
imp 223 149
all 224
all 225
+ 64 3
s 56
* 228 5
s 229
= 227 230
imp 231 7
all 232
imp 233 7
* 3 230
+ 235 63
= 24 236
imp 237 7
all 238
imp 239 7
imp 240 7
imp 234 241
imp 242 7
imp 243 7
imp 226 244
imp 245 7
imp 246 7
imp 109 247
imp 248 7
imp 249 7
all 250
imp 251 7
imp 252 7
all 253
imp 254 7
* 5 3
* 256 34
= 257 24
imp 258 7
imp 255 259
imp 260 7
imp 261 7
imp 218 262
imp 263 7
imp 264 7
imp 182 265
imp 266 7
imp 267 7
imp 97 268
imp 269 7
imp 270 7
all 271
imp 272 7
imp 273 7
all 274
imp 275 7
imp 276 7
all 277
imp 278 7
imp 279 7
all 280
imp 281 7
imp 93 282
imp 283 7
imp 88 284
imp 285 7
= 56 11
imp 287 7
all 288
imp 289 7
= 24 3
imp 290 291
imp 290 7
= 24 0
imp 293 294
imp 295 7
imp 292 296
imp 297 7
imp 298 7
imp 286 299
imp 300 7
imp 301 7
all 302
imp 303 7
= 153 1
imp 305 7
all 306
imp 307 7
imp 308 87
= 17 37
imp 310 7
all 311
imp 312 7
+ 1 63
= 314 219
v n13
= 62 316
imp 317 7
all 318
imp 319 7
imp 320 149
all 321
all 322
* 81 5
s 324
= 153 325
imp 326 7
all 327
imp 328 7
* 3 325
+ 330 37
= 24 331
imp 332 7
all 333
imp 334 7
imp 335 7
imp 329 336
imp 337 7
imp 338 7
imp 323 339
imp 340 7
imp 341 7
imp 109 342
imp 343 7
imp 344 7
all 345
imp 346 7
imp 347 7
all 348
imp 349 7
= 62 1
imp 351 7
all 352
imp 353 7
imp 354 149
all 355
all 356
* 2 5
s 358
= 36 359
imp 360 7
all 361
imp 362 7
* 3 359
+ 364 34
= 24 365
imp 366 7
all 367
imp 368 7
imp 369 7
imp 363 370
imp 371 7
imp 372 7
imp 357 373
imp 374 7
imp 375 7
imp 109 376
imp 377 7
imp 378 7
all 379
imp 380 7
imp 381 7
all 382
imp 383 7
imp 384 262
imp 385 7
imp 386 7
imp 350 387
imp 388 7
imp 389 7
imp 315 390
imp 391 7
imp 392 7
all 393
imp 394 7
imp 395 7
all 396
imp 397 7
imp 398 7
all 399
imp 400 7
imp 401 7
all 402
imp 403 7
imp 313 404
imp 405 7
imp 309 406
imp 407 7
= 24 256
imp 409 7
imp 408 410
imp 411 7
imp 412 7
imp 304 413
imp 414 7
imp 415 7
all 416
imp 417 7
imp 418 7
all 419
imp 420 7
+ 24 5
s 422
+ 423 3
s 64
* 425 34
s 426
= 424 427
imp 428 7
all 429
imp 430 7
* 3 427
+ 432 422
= 37 433
imp 434 7
all 435
imp 436 7
imp 437 7
imp 431 438
imp 439 7
imp 440 7
imp 421 441
imp 442 7
imp 443 7
imp 79 444
imp 445 7
imp 446 7
all 447
imp 448 7
imp 449 7
all 450
imp 451 7
imp 60 452
all 453
imp 454 7
imp 53 455
imp 456 7
imp 457 7
imp 33 458
imp 459 7
imp 460 7
all 461
imp 462 7
imp 463 7
all 464
imp 465 7
= 227 40
imp 467 7
all 468
imp 469 7
+ 45 63
= 24 471
imp 472 7
all 473
imp 474 7
imp 475 7
imp 470 476
imp 477 7
imp 293 291
imp 290 294
imp 480 7
imp 479 481
imp 482 7
imp 483 7
imp 286 484
imp 485 7
imp 486 7
all 487
imp 488 7
imp 489 413
imp 490 7
imp 491 7
all 492
imp 493 7
imp 494 7
all 495
imp 496 7
imp 497 441
imp 498 7
imp 499 7
imp 79 500
imp 501 7
imp 502 7
all 503
imp 504 7
imp 505 7
all 506
imp 507 7
imp 60 508
all 509
imp 510 7
imp 478 511
imp 512 7
imp 513 7
imp 33 514
imp 515 7
imp 516 7
all 517
imp 518 7
imp 519 7
all 520
imp 521 7
+ 3 24
= 5 523
imp 524 7
imp 522 525
imp 526 7
imp 527 7
imp 466 528
imp 529 7
imp 530 7
all 531
imp 532 7
imp 533 7
all 534
imp 535 7
imp 16 536
imp 10 537
all 538"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulSignedConvPairKOddLinked.target = (.imp FaulKernelEvenTotalLinked.target (.imp FaulKernelOddTotalLinked.target (.imp Peanlib.FaulKernelTruncatedOddFormal.fullTarget fullTarget))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulKernelEvenTotalLinked.target (.imp FaulKernelOddTotalLinked.target (.imp Peanlib.FaulKernelTruncatedOddFormal.fullTarget fullTarget))) := terminalExact ▸ FaulSignedConvPairKOddLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulKernelEvenTotalLinked.target)
    FaulKernelEvenTotalLinked.paProof.2.1 h0 FaulKernelEvenTotalLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := FaulKernelOddTotalLinked.target)
    FaulKernelOddTotalLinked.paProof.2.1 h1 FaulKernelOddTotalLinked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := Peanlib.FaulKernelTruncatedOddFormal.fullTarget)
    Peanlib.FaulKernelTruncatedOddFormal.fullPA.2.1 h2 Peanlib.FaulKernelTruncatedOddFormal.fullDerivation
  exact h3
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulSignedConvPairKOddFormal
#print axioms Peanlib.FaulSignedConvPairKOddFormal.fullTargetExact
#print axioms Peanlib.FaulSignedConvPairKOddFormal.fullDerivation
#print axioms Peanlib.FaulSignedConvPairKOddFormal.fullPA
#print axioms Peanlib.FaulSignedConvPairKOddFormal.exportedNegative
