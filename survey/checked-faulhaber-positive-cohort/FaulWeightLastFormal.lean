import Replay
import FaulWeightLastLinked
import FaulWtermValueFormal
namespace Peanlib.FaulWeightLastFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (FaulWeightLastLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "v n5
s 0
v n0
+ 1 2
v n6
= 3 4
bot
imp 5 6
all 7
imp 8 6
z
s 10
s 11
+ 12 2
v n1
* 11 14
s 15
= 13 16
imp 17 6
all 18
imp 19 6
v n2
* 2 16
+ 22 11
= 21 23
imp 24 6
all 25
imp 26 6
imp 27 6
imp 20 28
imp 29 6
s 21
+ 31 2
v n15
= 32 33
imp 34 6
all 35
imp 36 6
s 14
+ 38 2
v n3
* 31 40
s 41
= 39 42
imp 43 6
all 44
imp 45 6
v n4
* 2 42
+ 48 14
= 47 49
imp 50 6
all 51
imp 52 6
imp 53 6
imp 46 54
imp 55 6
* 31 14
s 57
+ 58 2
s 31
* 60 40
s 61
= 59 62
imp 63 6
all 64
imp 65 6
* 2 62
+ 67 57
= 47 68
imp 69 6
all 70
imp 71 6
imp 72 6
imp 66 73
imp 74 6
imp 56 75
imp 37 76
all 77
all 78
v n7
s 80
+ 81 2
v n13
s 83
* 84 14
s 85
= 82 86
imp 87 6
all 88
imp 89 6
* 2 86
+ 91 80
= 21 92
imp 93 6
all 94
imp 95 6
imp 96 6
imp 90 97
imp 98 6
imp 99 6
imp 79 100
imp 101 6
imp 102 6
imp 30 103
imp 104 6
imp 105 6
all 106
imp 107 6
imp 108 6
all 109
imp 110 6
v n14
s 112
= 32 113
imp 114 6
all 115
imp 116 6
imp 117 76
all 118
all 119
s 4
+ 121 2
v n12
s 123
s 124
* 125 14
s 126
= 122 127
imp 128 6
all 129
imp 130 6
* 2 127
+ 132 4
= 21 133
imp 134 6
all 135
imp 136 6
imp 137 6
imp 131 138
imp 139 6
imp 140 6
imp 120 141
imp 142 6
imp 143 6
imp 30 144
imp 145 6
imp 146 6
all 147
imp 148 6
imp 149 6
all 150
imp 151 6
= 40 10
= 21 10
imp 153 154
+ 11 2
= 156 47
imp 157 6
all 158
imp 159 6
= 39 0
imp 161 6
all 162
imp 163 6
* 47 40
+ 165 2
= 166 0
imp 167 6
imp 164 168
imp 169 6
imp 170 6
all 171
imp 172 6
imp 160 173
imp 174 6
imp 155 175
imp 176 6
v n10
s 178
s 179
+ 180 2
= 181 178
imp 182 6
all 183
imp 184 6
= 14 10
imp 185 186
+ 178 2
= 188 179
imp 189 6
all 190
imp 191 6
+ 83 40
= 193 84
v n18
s 195
= 32 196
imp 197 6
all 198
imp 199 6
imp 200 76
all 201
all 202
v n16
s 204
s 205
* 206 14
s 207
= 3 208
imp 209 6
all 210
imp 211 6
* 2 208
+ 213 0
= 21 214
imp 215 6
all 216
imp 217 6
imp 218 6
imp 212 219
imp 220 6
imp 221 6
imp 203 222
imp 223 6
imp 224 6
imp 30 225
imp 226 6
imp 227 6
all 228
imp 229 6
imp 230 6
all 231
imp 232 6
= 32 195
imp 234 6
all 235
imp 236 6
imp 237 76
all 238
all 239
s 47
+ 241 2
* 205 14
s 243
= 242 244
imp 245 6
all 246
imp 247 6
* 2 244
+ 249 47
= 21 250
imp 251 6
all 252
imp 253 6
imp 254 6
imp 248 255
imp 256 6
imp 257 6
imp 240 258
imp 259 6
imp 260 6
imp 30 261
imp 262 6
imp 263 6
all 264
imp 265 6
imp 266 6
all 267
imp 268 6
v n8
= 32 270
imp 271 6
all 272
imp 273 6
imp 274 76
all 275
all 276
s 40
+ 278 2
* 121 14
s 280
= 279 281
imp 282 6
all 283
imp 284 6
* 2 281
+ 286 40
= 21 287
imp 288 6
all 289
imp 290 6
imp 291 6
imp 285 292
imp 293 6
imp 294 6
imp 277 295
imp 296 6
imp 297 6
imp 30 298
imp 299 6
imp 300 6
all 301
imp 302 6
imp 303 6
all 304
imp 305 6
* 14 2
* 307 0
= 308 21
imp 309 6
imp 306 310
imp 311 6
imp 312 6
imp 269 313
imp 314 6
imp 315 6
imp 233 316
imp 317 6
imp 318 6
imp 194 319
imp 320 6
imp 321 6
all 322
imp 323 6
imp 324 6
all 325
imp 326 6
imp 327 6
all 328
imp 329 6
imp 330 6
all 331
imp 332 6
imp 192 333
imp 334 6
imp 187 335
imp 336 6
* 179 123
s 338
= 39 339
imp 340 6
all 341
imp 342 6
* 2 339
+ 344 14
= 83 345
imp 346 6
all 347
imp 348 6
imp 349 6
imp 343 350
imp 351 6
* 21 14
* 353 2
= 270 354
imp 355 6
imp 352 356
imp 357 6
imp 358 6
imp 337 359
imp 360 6
imp 361 6
imp 177 362
imp 363 6
imp 364 6
imp 152 365
imp 366 6
imp 367 6
imp 111 368
imp 369 6
imp 370 6
all 371
imp 372 6
imp 373 6
all 374
imp 375 6
imp 376 6
all 377
imp 378 6
imp 379 6
all 380
imp 381 6
imp 382 6
all 383
imp 384 6
* 1 80
s 386
= 39 387
imp 388 6
all 389
imp 390 6
* 2 387
+ 392 14
= 270 393
imp 394 6
all 395
imp 396 6
imp 397 6
imp 391 398
imp 399 6
= 32 178
imp 401 6
all 402
imp 403 6
imp 404 76
all 405
all 406
s 270
* 408 14
s 409
= 3 410
imp 411 6
all 412
imp 413 6
* 2 410
+ 415 0
= 21 416
imp 417 6
all 418
imp 419 6
imp 420 6
imp 414 421
imp 422 6
imp 423 6
imp 407 424
imp 425 6
imp 426 6
imp 30 427
imp 428 6
imp 429 6
all 430
imp 431 6
imp 432 6
all 433
imp 434 6
v n9
= 32 436
imp 437 6
all 438
imp 439 6
imp 440 76
all 441
all 442
* 81 14
s 444
= 242 445
imp 446 6
all 447
imp 448 6
* 2 445
+ 450 47
= 21 451
imp 452 6
all 453
imp 454 6
imp 455 6
imp 449 456
imp 457 6
imp 458 6
imp 443 459
imp 460 6
imp 461 6
imp 30 462
imp 463 6
imp 464 6
all 465
imp 466 6
imp 467 6
all 468
imp 469 6
* 40 14
* 21 2
= 471 472
imp 470 473
imp 435 474
imp 400 475
imp 385 476
imp 9 477
all 478
all 479
all 480
all 481
all 482
all 483
all 484
all 485"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulWeightLastLinked.target = (.imp Peanlib.FaulWtermValueFormal.fullTarget fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.FaulWtermValueFormal.fullTarget fullTarget) := terminalExact ▸ FaulWeightLastLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.FaulWtermValueFormal.fullTarget)
    Peanlib.FaulWtermValueFormal.fullPA.2.1 h0 Peanlib.FaulWtermValueFormal.fullDerivation
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulWeightLastFormal
#print axioms Peanlib.FaulWeightLastFormal.fullTargetExact
#print axioms Peanlib.FaulWeightLastFormal.fullDerivation
#print axioms Peanlib.FaulWeightLastFormal.fullPA
#print axioms Peanlib.FaulWeightLastFormal.exportedNegative
