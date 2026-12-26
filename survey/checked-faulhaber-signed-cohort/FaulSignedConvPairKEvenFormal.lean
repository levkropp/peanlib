import Replay
import FaulSignedConvPairKEvenLinked
import FaulKernelEvenTotalLinked
import FaulKernelOddTotalLinked
import FaulKernelTruncatedEvenFormal
namespace Peanlib.FaulSignedConvPairKEvenFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (FaulSignedConvPairKEvenLinked.target)))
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
+ 1 3
* 1 5
s 17
= 16 18
imp 19 7
all 20
imp 21 7
v n2
* 3 18
+ 24 0
= 23 25
imp 26 7
all 27
imp 28 7
imp 29 7
imp 22 30
imp 31 7
v n4
s 33
+ 34 3
v n5
s 36
* 37 5
s 38
= 35 39
imp 40 7
all 41
imp 42 7
* 3 39
+ 44 33
= 23 45
imp 46 7
all 47
imp 48 7
imp 49 7
imp 43 50
imp 51 7
s 5
+ 53 3
v n6
= 54 55
imp 56 7
all 57
imp 58 7
s 23
+ 60 3
v n3
s 62
* 63 33
s 64
= 61 65
imp 66 7
all 67
imp 68 7
* 3 65
+ 70 23
= 36 71
imp 72 7
all 73
imp 74 7
imp 75 7
imp 69 76
imp 77 7
v n11
s 79
+ 80 3
= 81 55
imp 82 7
all 83
imp 84 7
= 3 0
imp 85 86
+ 55 3
= 88 79
imp 89 7
all 90
imp 91 7
v n9
+ 93 62
v n14
= 94 95
= 4 18
imp 97 7
all 98
imp 99 7
+ 24 1
= 23 101
imp 102 7
all 103
imp 104 7
imp 105 7
imp 100 106
imp 107 7
v n19
= 61 109
imp 110 7
all 111
imp 112 7
* 60 62
s 114
= 54 115
imp 116 7
all 117
imp 118 7
* 3 115
+ 120 5
= 33 121
imp 122 7
all 123
imp 124 7
imp 125 7
imp 119 126
imp 127 7
* 60 5
s 129
+ 130 3
s 60
* 132 62
s 133
= 131 134
imp 135 7
all 136
imp 137 7
* 3 134
+ 139 129
= 33 140
imp 141 7
all 142
imp 143 7
imp 144 7
imp 138 145
imp 146 7
imp 128 147
imp 113 148
all 149
all 150
+ 37 3
v n17
s 153
* 154 5
s 155
= 152 156
imp 157 7
all 158
imp 159 7
* 3 156
+ 161 36
= 23 162
imp 163 7
all 164
imp 165 7
imp 166 7
imp 160 167
imp 168 7
imp 169 7
imp 151 170
imp 171 7
imp 172 7
imp 108 173
imp 174 7
imp 175 7
all 176
imp 177 7
imp 178 7
all 179
imp 180 7
= 61 95
imp 182 7
all 183
imp 184 7
imp 185 148
all 186
all 187
v n12
s 189
* 190 5
s 191
= 35 192
imp 193 7
all 194
imp 195 7
* 3 192
+ 197 33
= 23 198
imp 199 7
all 200
imp 201 7
imp 202 7
imp 196 203
imp 204 7
imp 205 7
imp 188 206
imp 207 7
imp 208 7
imp 108 209
imp 210 7
imp 211 7
all 212
imp 213 7
imp 214 7
all 215
imp 216 7
v n8
= 61 218
imp 219 7
all 220
imp 221 7
imp 222 148
all 223
all 224
+ 63 3
s 55
* 227 5
s 228
= 226 229
imp 230 7
all 231
imp 232 7
* 3 229
+ 234 62
= 23 235
imp 236 7
all 237
imp 238 7
imp 239 7
imp 233 240
imp 241 7
imp 242 7
imp 225 243
imp 244 7
imp 245 7
imp 108 246
imp 247 7
imp 248 7
all 249
imp 250 7
imp 251 7
all 252
imp 253 7
* 5 3
* 255 33
= 256 23
imp 257 7
imp 254 258
imp 259 7
imp 260 7
imp 217 261
imp 262 7
imp 263 7
imp 181 264
imp 265 7
imp 266 7
imp 96 267
imp 268 7
imp 269 7
all 270
imp 271 7
imp 272 7
all 273
imp 274 7
imp 275 7
all 276
imp 277 7
imp 278 7
all 279
imp 280 7
imp 92 281
imp 282 7
imp 87 283
imp 284 7
= 55 11
imp 286 7
all 287
imp 288 7
= 23 3
imp 289 290
imp 289 7
= 23 0
imp 292 293
imp 294 7
imp 291 295
imp 296 7
imp 297 7
imp 285 298
imp 299 7
imp 300 7
all 301
imp 302 7
= 152 1
imp 304 7
all 305
imp 306 7
imp 307 86
= 16 36
imp 309 7
all 310
imp 311 7
+ 1 62
= 313 218
v n13
= 61 315
imp 316 7
all 317
imp 318 7
imp 319 148
all 320
all 321
* 80 5
s 323
= 152 324
imp 325 7
all 326
imp 327 7
* 3 324
+ 329 36
= 23 330
imp 331 7
all 332
imp 333 7
imp 334 7
imp 328 335
imp 336 7
imp 337 7
imp 322 338
imp 339 7
imp 340 7
imp 108 341
imp 342 7
imp 343 7
all 344
imp 345 7
imp 346 7
all 347
imp 348 7
= 61 1
imp 350 7
all 351
imp 352 7
imp 353 148
all 354
all 355
* 2 5
s 357
= 35 358
imp 359 7
all 360
imp 361 7
* 3 358
+ 363 33
= 23 364
imp 365 7
all 366
imp 367 7
imp 368 7
imp 362 369
imp 370 7
imp 371 7
imp 356 372
imp 373 7
imp 374 7
imp 108 375
imp 376 7
imp 377 7
all 378
imp 379 7
imp 380 7
all 381
imp 382 7
imp 383 261
imp 384 7
imp 385 7
imp 349 386
imp 387 7
imp 388 7
imp 314 389
imp 390 7
imp 391 7
all 392
imp 393 7
imp 394 7
all 395
imp 396 7
imp 397 7
all 398
imp 399 7
imp 400 7
all 401
imp 402 7
imp 312 403
imp 404 7
imp 308 405
imp 406 7
= 23 255
imp 408 7
imp 407 409
imp 410 7
imp 411 7
imp 303 412
imp 413 7
imp 414 7
all 415
imp 416 7
imp 417 7
all 418
imp 419 7
+ 23 5
s 421
+ 422 3
s 63
* 424 33
s 425
= 423 426
imp 427 7
all 428
imp 429 7
* 3 426
+ 431 421
= 36 432
imp 433 7
all 434
imp 435 7
imp 436 7
imp 430 437
imp 438 7
imp 439 7
imp 420 440
imp 441 7
imp 442 7
imp 78 443
imp 444 7
imp 445 7
all 446
imp 447 7
imp 448 7
all 449
imp 450 7
imp 59 451
all 452
imp 453 7
imp 52 454
imp 455 7
imp 456 7
imp 32 457
imp 458 7
imp 459 7
all 460
imp 461 7
imp 462 7
all 463
imp 464 7
= 226 39
imp 466 7
all 467
imp 468 7
+ 44 62
= 23 470
imp 471 7
all 472
imp 473 7
imp 474 7
imp 469 475
imp 476 7
imp 292 290
imp 289 293
imp 479 7
imp 478 480
imp 481 7
imp 482 7
imp 285 483
imp 484 7
imp 485 7
all 486
imp 487 7
imp 488 412
imp 489 7
imp 490 7
all 491
imp 492 7
imp 493 7
all 494
imp 495 7
imp 496 440
imp 497 7
imp 498 7
imp 78 499
imp 500 7
imp 501 7
all 502
imp 503 7
imp 504 7
all 505
imp 506 7
imp 59 507
all 508
imp 509 7
imp 477 510
imp 511 7
imp 512 7
imp 32 513
imp 514 7
imp 515 7
all 516
imp 517 7
imp 518 7
all 519
imp 520 7
+ 5 23
= 522 3
imp 523 7
imp 521 524
imp 525 7
imp 526 7
imp 465 527
imp 528 7
imp 529 7
all 530
imp 531 7
imp 532 7
all 533
imp 534 7
imp 15 535
imp 10 536
all 537"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulSignedConvPairKEvenLinked.target = (.imp FaulKernelEvenTotalLinked.target (.imp FaulKernelOddTotalLinked.target (.imp Peanlib.FaulKernelTruncatedEvenFormal.fullTarget fullTarget))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulKernelEvenTotalLinked.target (.imp FaulKernelOddTotalLinked.target (.imp Peanlib.FaulKernelTruncatedEvenFormal.fullTarget fullTarget))) := terminalExact ▸ FaulSignedConvPairKEvenLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulKernelEvenTotalLinked.target)
    FaulKernelEvenTotalLinked.paProof.2.1 h0 FaulKernelEvenTotalLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := FaulKernelOddTotalLinked.target)
    FaulKernelOddTotalLinked.paProof.2.1 h1 FaulKernelOddTotalLinked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := Peanlib.FaulKernelTruncatedEvenFormal.fullTarget)
    Peanlib.FaulKernelTruncatedEvenFormal.fullPA.2.1 h2 Peanlib.FaulKernelTruncatedEvenFormal.fullDerivation
  exact h3
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulSignedConvPairKEvenFormal
#print axioms Peanlib.FaulSignedConvPairKEvenFormal.fullTargetExact
#print axioms Peanlib.FaulSignedConvPairKEvenFormal.fullDerivation
#print axioms Peanlib.FaulSignedConvPairKEvenFormal.fullPA
#print axioms Peanlib.FaulSignedConvPairKEvenFormal.exportedNegative
