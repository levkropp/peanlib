import Replay
import PellApproxCcollisionLinked
import PellApproxCrecordFormal
import PellApproxClabelFormal
import PellApproxCtableLinked
import PellApproxDduplicateLinked
namespace Peanlib.PellApproxCcollisionFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (PellApproxCcollisionLinked.target))))
def expectedFullTarget : Form :=
  peanis_table% "z
s 0
v n0
+ 1 2
v n1
= 3 4
bot
imp 5 6
all 7
imp 8 6
* 2 2
= 4 10
imp 11 6
all 12
v n3
s 14
+ 15 2
v n2
= 16 17
imp 18 6
all 19
imp 20 6
s 17
+ 22 2
s 1
s 24
s 25
v n4
* 26 27
+ 28 24
* 29 29
* 29 30
* 29 31
s 32
= 23 33
imp 34 6
all 35
imp 36 6
+ 24 2
* 1 4
s 39
= 38 40
imp 41 6
all 42
imp 43 6
* 2 40
+ 45 1
= 17 46
imp 47 6
all 48
imp 49 6
imp 50 6
imp 44 51
imp 52 6
v n18
= 23 54
imp 55 6
all 56
imp 57 6
s 4
+ 59 2
* 22 14
s 61
= 60 62
imp 63 6
all 64
imp 65 6
* 2 62
+ 67 4
= 27 68
imp 69 6
all 70
imp 71 6
imp 72 6
imp 66 73
imp 74 6
* 4 25
s 76
+ 77 2
s 22
* 79 14
s 80
= 78 81
imp 82 6
all 83
imp 84 6
* 2 81
+ 86 76
= 27 87
imp 88 6
all 89
imp 90 6
imp 91 6
imp 85 92
imp 93 6
imp 75 94
imp 58 95
all 96
all 97
v n16
s 99
* 100 4
s 101
= 16 102
imp 103 6
all 104
imp 105 6
* 2 102
+ 107 14
= 17 108
imp 109 6
all 110
imp 111 6
imp 112 6
imp 106 113
imp 114 6
imp 115 6
imp 98 116
imp 117 6
imp 118 6
imp 53 119
imp 120 6
imp 121 6
all 122
imp 123 6
imp 124 6
all 125
imp 126 6
v n5
= 23 128
imp 129 6
all 130
imp 131 6
v n19
* 26 133
s 26
+ 134 135
* 4 136
s 137
+ 138 2
= 139 81
imp 140 6
all 141
imp 142 6
+ 86 137
= 27 144
imp 145 6
all 146
imp 147 6
imp 148 6
imp 143 149
imp 150 6
imp 75 151
imp 132 152
all 153
all 154
v n13
s 156
+ 157 2
* 15 4
s 159
= 158 160
imp 161 6
all 162
imp 163 6
* 2 160
+ 165 156
= 17 166
imp 167 6
all 168
imp 169 6
imp 170 6
imp 164 171
imp 172 6
imp 173 6
imp 155 174
imp 175 6
imp 176 6
imp 53 177
imp 178 6
imp 179 6
all 180
imp 181 6
imp 182 6
all 183
imp 184 6
imp 185 6
imp 127 186
imp 187 6
imp 188 6
all 189
imp 190 6
s 54
= 23 192
imp 193 6
all 194
imp 195 6
imp 196 95
all 197
all 198
s 100
* 200 4
s 201
= 16 202
imp 203 6
all 204
imp 205 6
* 2 202
+ 207 14
= 17 208
imp 209 6
all 210
imp 211 6
imp 212 6
imp 206 213
imp 214 6
imp 215 6
imp 199 216
imp 217 6
imp 218 6
imp 53 219
imp 220 6
imp 221 6
all 222
imp 223 6
imp 224 6
all 225
imp 226 6
v n12
s 228
+ 229 2
= 230 160
imp 231 6
all 232
imp 233 6
+ 165 228
= 17 235
imp 236 6
all 237
imp 238 6
imp 239 6
imp 234 240
imp 241 6
imp 242 6
imp 155 243
imp 244 6
imp 245 6
imp 53 246
imp 247 6
imp 248 6
all 249
imp 250 6
imp 251 6
all 252
imp 253 6
imp 254 6
imp 227 255
imp 256 6
imp 257 6
all 258
imp 259 6
v n10
s 261
+ 262 2
v n7
= 263 264
imp 265 6
all 266
imp 267 6
+ 264 2
v n9
= 269 270
imp 271 6
all 272
imp 273 6
v n8
+ 275 2
v n14
* 277 264
= 276 278
imp 279 6
all 280
imp 281 6
* 128 27
= 283 0
* 264 264
+ 285 27
v n6
* 287 287
* 156 288
+ 289 128
= 286 290
+ 287 128
= 3 292
imp 293 6
all 294
imp 295 6
s 292
+ 297 2
* 26 277
+ 299 24
= 298 300
imp 301 6
all 302
imp 303 6
imp 304 6
imp 296 305
imp 306 6
imp 307 6
imp 291 308
imp 309 6
imp 310 6
imp 284 311
imp 312 6
s 27
+ 314 2
= 315 292
imp 316 6
all 317
imp 318 6
+ 128 27
* 320 4
+ 321 14
= 322 264
imp 323 6
imp 319 324
imp 325 6
= 16 292
imp 327 6
all 328
imp 329 6
* 320 2
+ 331 17
= 332 287
imp 333 6
imp 330 334
imp 335 6
s 287
+ 337 2
= 338 300
imp 339 6
all 340
imp 341 6
s 128
+ 343 2
= 344 300
imp 345 6
all 346
imp 347 6
= 315 300
imp 349 6
all 350
imp 351 6
= 16 300
imp 353 6
all 354
imp 355 6
* 26 156
+ 357 24
* 358 128
+ 359 27
* 358 360
+ 361 14
* 358 362
+ 363 17
= 261 364
imp 365 6
imp 356 366
imp 367 6
imp 368 6
imp 352 369
imp 370 6
imp 371 6
imp 348 372
imp 373 6
imp 374 6
imp 342 375
imp 376 6
imp 377 6
imp 336 378
imp 379 6
imp 380 6
imp 326 381
imp 382 6
imp 383 6
imp 313 384
imp 385 6
imp 386 6
imp 282 387
imp 388 6
imp 389 6
imp 274 390
imp 391 6
imp 392 6
imp 268 393
imp 394 6
imp 395 6
imp 260 396
imp 397 6
imp 398 6
imp 191 399
imp 400 6
imp 401 6
all 402
imp 403 6
imp 404 6
all 405
imp 406 6
imp 407 6
all 408
imp 409 6
imp 410 6
all 411
imp 412 6
imp 413 6
all 414
imp 415 6
imp 416 6
all 417
imp 418 6
imp 419 6
all 420
imp 421 6
imp 422 6
all 423
imp 424 6
imp 425 6
all 426
imp 427 6
imp 428 6
all 429
imp 430 6
v n17
= 23 432
imp 433 6
all 434
imp 435 6
imp 436 95
all 437
all 438
v n15
s 440
* 441 4
s 442
= 16 443
imp 444 6
all 445
imp 446 6
* 2 443
+ 448 14
= 17 449
imp 450 6
all 451
imp 452 6
imp 453 6
imp 447 454
imp 455 6
imp 456 6
imp 439 457
imp 458 6
imp 459 6
imp 53 460
imp 461 6
imp 462 6
all 463
imp 464 6
imp 465 6
all 466
imp 467 6
imp 468 186
imp 469 6
imp 470 6
all 471
imp 472 6
s 432
= 23 474
imp 475 6
all 476
imp 477 6
imp 478 95
all 479
all 480
s 441
* 482 4
s 483
= 16 484
imp 485 6
all 486
imp 487 6
* 2 484
+ 489 14
= 17 490
imp 491 6
all 492
imp 493 6
imp 494 6
imp 488 495
imp 496 6
imp 497 6
imp 481 498
imp 499 6
imp 500 6
imp 53 501
imp 502 6
imp 503 6
all 504
imp 505 6
imp 506 6
all 507
imp 508 6
imp 509 255
imp 510 6
imp 511 6
all 512
imp 513 6
imp 514 396
imp 515 6
imp 516 6
imp 473 517
imp 518 6
imp 519 6
all 520
imp 521 6
imp 522 6
all 523
imp 524 6
imp 525 6
all 526
imp 527 6
imp 528 6
all 529
imp 530 6
imp 531 6
all 532
imp 533 6
imp 534 6
all 535
imp 536 6
imp 537 6
all 538
imp 539 6
imp 540 6
all 541
imp 542 6
imp 543 6
all 544
imp 545 6
imp 546 6
all 547
imp 548 6
imp 549 6
imp 431 550
imp 551 6
imp 552 6
imp 37 553
imp 554 6
imp 555 6
imp 21 556
imp 557 6
imp 558 6
all 559
imp 560 6
imp 561 6
all 562
imp 563 6
imp 564 6
all 565
imp 566 6
imp 13 567
imp 9 568
all 569"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellApproxCcollisionLinked.target = (.imp Peanlib.PellApproxCrecordFormal.fullTarget (.imp Peanlib.PellApproxClabelFormal.fullTarget (.imp PellApproxCtableLinked.target (.imp PellApproxDduplicateLinked.target fullTarget)))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.PellApproxCrecordFormal.fullTarget (.imp Peanlib.PellApproxClabelFormal.fullTarget (.imp PellApproxCtableLinked.target (.imp PellApproxDduplicateLinked.target fullTarget)))) := terminalExact ▸ PellApproxCcollisionLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.PellApproxCrecordFormal.fullTarget)
    Peanlib.PellApproxCrecordFormal.fullPA.2.1 h0 Peanlib.PellApproxCrecordFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := Peanlib.PellApproxClabelFormal.fullTarget)
    Peanlib.PellApproxClabelFormal.fullPA.2.1 h1 Peanlib.PellApproxClabelFormal.fullDerivation
  have h3 := Derives.app (m := .pa) (a := PellApproxCtableLinked.target)
    PellApproxCtableLinked.paProof.2.1 h2 PellApproxCtableLinked.paProof.2.2
  have h4 := Derives.app (m := .pa) (a := PellApproxDduplicateLinked.target)
    PellApproxDduplicateLinked.paProof.2.1 h3 PellApproxDduplicateLinked.paProof.2.2
  exact h4
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellApproxCcollisionFormal
#print axioms Peanlib.PellApproxCcollisionFormal.fullTargetExact
#print axioms Peanlib.PellApproxCcollisionFormal.fullDerivation
#print axioms Peanlib.PellApproxCcollisionFormal.fullPA
#print axioms Peanlib.PellApproxCcollisionFormal.exportedNegative
