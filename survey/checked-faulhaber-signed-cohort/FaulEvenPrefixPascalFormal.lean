import Replay
import FaulEvenPrefixPascalLinked
import FaulEvenTermPascalLinked
namespace Peanlib.FaulEvenPrefixPascalFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (FaulEvenPrefixPascalLinked.target)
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
v n5
s 22
+ 23 2
v n6
s 25
s 26
* 27 4
s 28
= 24 29
imp 30 8
all 31
imp 32 8
* 2 29
+ 34 22
= 12 35
imp 36 8
all 37
imp 38 8
imp 39 8
imp 33 40
imp 41 8
s 4
+ 43 2
v n7
s 45
= 44 46
imp 47 8
all 48
imp 49 8
s 12
+ 51 2
v n3
s 53
v n4
* 54 55
s 56
= 52 57
imp 58 8
all 59
imp 60 8
* 2 57
+ 62 12
= 22 63
imp 64 8
all 65
imp 66 8
imp 67 8
imp 61 68
imp 69 8
v n11
s 71
s 72
+ 73 2
= 74 55
imp 75 8
all 76
imp 77 8
= 2 0
imp 78 79
+ 55 2
= 81 72
imp 82 8
all 83
imp 84 8
+ 45 53
v n14
s 87
= 86 88
s 1
+ 90 2
= 91 6
imp 92 8
all 93
imp 94 8
+ 13 1
= 12 96
imp 97 8
all 98
imp 99 8
imp 100 8
imp 95 101
imp 102 8
v n19
s 104
= 52 105
imp 106 8
all 107
imp 108 8
* 51 53
s 110
= 44 111
imp 112 8
all 113
imp 114 8
* 2 111
+ 116 4
= 55 117
imp 118 8
all 119
imp 120 8
imp 121 8
imp 115 122
imp 123 8
* 51 4
s 125
+ 126 2
s 51
* 128 53
s 129
= 127 130
imp 131 8
all 132
imp 133 8
* 2 130
+ 135 125
= 55 136
imp 137 8
all 138
imp 139 8
imp 140 8
imp 134 141
imp 142 8
imp 124 143
imp 109 144
all 145
all 146
v n17
s 148
s 149
* 150 4
s 151
= 24 152
imp 153 8
all 154
imp 155 8
* 2 152
+ 157 22
= 12 158
imp 159 8
all 160
imp 161 8
imp 162 8
imp 156 163
imp 164 8
imp 165 8
imp 147 166
imp 167 8
imp 168 8
imp 103 169
imp 170 8
imp 171 8
all 172
imp 173 8
imp 174 8
all 175
imp 176 8
v n12
= 52 178
imp 179 8
all 180
imp 181 8
imp 182 144
all 183
all 184
s 55
+ 186 2
v n10
s 188
* 189 4
s 190
= 187 191
imp 192 8
all 193
imp 194 8
* 2 191
+ 196 55
= 12 197
imp 198 8
all 199
imp 200 8
imp 201 8
imp 195 202
imp 203 8
imp 204 8
imp 185 205
imp 206 8
imp 207 8
imp 103 208
imp 209 8
imp 210 8
all 211
imp 212 8
imp 213 8
all 214
imp 215 8
v n8
= 52 217
imp 218 8
all 219
imp 220 8
imp 221 144
all 222
all 223
+ 54 2
* 26 4
s 226
= 225 227
imp 228 8
all 229
imp 230 8
* 2 227
+ 232 53
= 12 233
imp 234 8
all 235
imp 236 8
imp 237 8
imp 231 238
imp 239 8
imp 240 8
imp 224 241
imp 242 8
imp 243 8
imp 103 244
imp 245 8
imp 246 8
all 247
imp 248 8
imp 249 8
all 250
imp 251 8
* 4 2
* 253 55
= 254 12
imp 255 8
imp 252 256
imp 257 8
imp 258 8
imp 216 259
imp 260 8
imp 261 8
imp 177 262
imp 263 8
imp 264 8
imp 89 265
imp 266 8
imp 267 8
all 268
imp 269 8
imp 270 8
all 271
imp 272 8
imp 273 8
all 274
imp 275 8
imp 276 8
all 277
imp 278 8
imp 85 279
imp 280 8
imp 80 281
imp 282 8
+ 2 2
= 55 284
imp 285 8
all 286
imp 287 8
= 4 2
imp 288 289
imp 288 8
= 4 0
imp 291 292
imp 293 8
imp 290 294
imp 295 8
imp 296 8
imp 283 297
imp 298 8
imp 299 8
all 300
imp 301 8
+ 12 4
s 303
+ 304 2
s 54
* 306 55
s 307
= 305 308
imp 309 8
all 310
imp 311 8
* 2 308
+ 313 303
= 22 314
imp 315 8
all 316
imp 317 8
imp 318 8
imp 312 319
imp 320 8
imp 321 8
imp 302 322
imp 323 8
imp 324 8
imp 70 325
imp 326 8
imp 327 8
all 328
imp 329 8
imp 330 8
all 331
imp 332 8
imp 50 333
all 334
imp 335 8
imp 42 336
imp 337 8
imp 338 8
imp 21 339
imp 340 8
imp 341 8
all 342
imp 343 8
imp 344 8
all 345
imp 346 8
= 187 29
imp 348 8
all 349
imp 350 8
+ 34 55
= 12 352
imp 353 8
all 354
imp 355 8
imp 356 8
imp 351 357
imp 358 8
+ 72 2
= 360 55
imp 361 8
all 362
imp 363 8
imp 364 79
= 81 71
imp 366 8
all 367
imp 368 8
= 86 87
= 52 104
imp 371 8
all 372
imp 373 8
imp 374 144
all 375
all 376
* 149 4
s 378
= 24 379
imp 380 8
all 381
imp 382 8
* 2 379
+ 384 22
= 12 385
imp 386 8
all 387
imp 388 8
imp 389 8
imp 383 390
imp 391 8
imp 392 8
imp 377 393
imp 394 8
imp 395 8
imp 103 396
imp 397 8
imp 398 8
all 399
imp 400 8
imp 401 8
all 402
imp 403 8
imp 404 262
imp 405 8
imp 406 8
imp 370 407
imp 408 8
imp 409 8
all 410
imp 411 8
imp 412 8
all 413
imp 414 8
imp 415 8
all 416
imp 417 8
imp 418 8
all 419
imp 420 8
imp 369 421
imp 422 8
imp 365 423
imp 424 8
imp 425 297
imp 426 8
imp 427 8
all 428
imp 429 8
imp 430 322
imp 431 8
imp 432 8
imp 70 433
imp 434 8
imp 435 8
all 436
imp 437 8
imp 438 8
all 439
imp 440 8
imp 50 441
all 442
imp 443 8
imp 359 444
imp 445 8
imp 446 8
imp 21 447
imp 448 8
imp 449 8
all 450
imp 451 8
imp 452 8
all 453
imp 454 8
= 44 45
imp 456 8
all 457
imp 458 8
imp 291 289
imp 288 292
imp 461 8
imp 460 462
imp 463 8
imp 464 8
imp 425 465
imp 466 8
imp 467 8
all 468
imp 469 8
imp 470 322
imp 471 8
imp 472 8
imp 70 473
imp 474 8
imp 475 8
all 476
imp 477 8
imp 478 8
all 479
imp 480 8
imp 459 481
all 482
imp 483 8
imp 240 484
imp 485 8
imp 486 8
imp 21 487
imp 488 8
imp 489 8
all 490
imp 491 8
imp 492 8
all 493
imp 494 8
+ 4 2
= 12 496
imp 495 497
imp 455 498
imp 347 499
all 500
all 501
all 502
all 503
all 504"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulEvenPrefixPascalLinked.target = (.imp FaulEvenTermPascalLinked.target fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulEvenTermPascalLinked.target fullTarget) := terminalExact ▸ FaulEvenPrefixPascalLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulEvenTermPascalLinked.target)
    FaulEvenTermPascalLinked.paProof.2.1 h0 FaulEvenTermPascalLinked.paProof.2.2
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulEvenPrefixPascalFormal
#print axioms Peanlib.FaulEvenPrefixPascalFormal.fullTargetExact
#print axioms Peanlib.FaulEvenPrefixPascalFormal.fullDerivation
#print axioms Peanlib.FaulEvenPrefixPascalFormal.fullPA
#print axioms Peanlib.FaulEvenPrefixPascalFormal.exportedNegative
