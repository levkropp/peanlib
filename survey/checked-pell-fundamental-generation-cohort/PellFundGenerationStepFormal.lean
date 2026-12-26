import Replay
import PellFundGenerationStepLinked
import PellFundGenerationBaseLinked
import PellFundGenerationAdvanceFormal
namespace Peanlib.PellFundGenerationStepFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (PellFundGenerationStepLinked.target))
def expectedFullTarget : Form :=
  peanis_table% "v n6
v n5
* 0 1
z
= 2 3
v n4
v n3
* 5 6
= 7 3
v n2
v n1
* 9 10
= 11 3
* 5 5
* 6 6
+ 13 14
* 9 9
* 10 10
+ 16 17
* 1 18
* 10 9
+ 20 11
* 0 21
+ 19 22
+ 15 23
+ 24 3
* 6 5
+ 26 7
* 0 18
* 1 21
+ 28 29
+ 27 30
s 3
+ 31 32
= 25 33
+ 32 5
s 35
v n0
+ 36 37
= 38 1
bot
imp 39 40
all 41
imp 42 40
s 9
+ 44 37
= 45 6
imp 46 40
all 47
imp 48 40
* 6 9
= 50 3
* 10 37
= 52 3
+ 14 16
v n9
* 37 37
+ 17 56
* 55 57
v n10
* 37 10
+ 60 52
* 59 61
+ 58 62
+ 54 63
+ 64 3
* 9 6
+ 66 50
* 59 57
* 55 61
+ 68 69
+ 67 70
+ 71 32
= 65 72
+ 32 6
s 74
+ 75 37
= 76 5
imp 77 40
all 78
imp 79 40
v n8
+ 55 81
+ 82 37
+ 5 6
= 83 84
imp 85 40
all 86
imp 87 40
imp 80 88
imp 73 89
imp 53 90
imp 51 91
all 92
all 93
all 94
all 95
imp 96 40
imp 49 97
imp 98 40
imp 99 40
imp 43 100
imp 101 40
s 10
+ 103 37
= 104 9
imp 105 40
all 106
imp 107 40
v n11
* 109 61
+ 68 110
+ 54 111
+ 112 3
* 109 57
+ 114 62
+ 67 115
+ 116 32
= 113 117
s 6
+ 119 37
= 120 5
imp 121 40
all 122
imp 123 40
+ 10 37
= 125 9
imp 126 40
all 127
imp 128 40
+ 6 9
= 130 5
+ 1 5
= 125 132
imp 133 40
all 134
imp 135 40
+ 32 3
* 137 137
+ 138 32
+ 3 3
* 140 140
+ 141 3
+ 139 142
* 143 143
+ 144 139
s 145
+ 146 37
* 32 10
s 148
= 147 149
imp 150 40
all 151
imp 152 40
* 37 149
+ 154 145
= 9 155
imp 156 40
all 157
imp 158 40
imp 159 40
imp 153 160
imp 161 40
v n7
+ 163 0
* 164 164
+ 165 163
* 132 132
+ 167 1
+ 166 168
* 169 169
+ 170 166
s 171
+ 172 37
* 119 10
s 174
= 173 175
imp 176 40
all 177
imp 178 40
* 37 175
+ 180 171
= 9 181
imp 182 40
all 183
imp 184 40
imp 185 40
imp 179 186
imp 187 40
= 120 0
imp 189 40
all 190
imp 191 40
* 119 5
s 193
= 45 194
imp 195 40
all 196
imp 197 40
* 37 194
+ 199 9
= 1 200
imp 201 40
all 202
imp 203 40
imp 204 40
imp 198 205
imp 206 40
s 119
* 208 5
s 209
= 104 210
imp 211 40
all 212
imp 213 40
* 37 210
+ 215 10
= 1 216
imp 217 40
all 218
imp 219 40
imp 220 40
imp 214 221
imp 222 40
= 55 171
* 130 130
+ 225 6
* 125 125
+ 227 10
+ 226 228
* 229 229
+ 230 226
= 81 231
v n23
* 163 233
v n22
* 0 235
+ 234 236
v n25
v n21
* 1 239
v n20
* 5 241
+ 240 242
* 238 243
v n24
* 5 239
* 1 241
+ 246 247
* 245 248
+ 244 249
+ 237 250
+ 251 9
* 0 233
* 163 235
+ 253 254
* 245 243
* 238 248
+ 256 257
+ 255 258
+ 259 6
= 252 260
* 163 239
* 0 241
+ 262 263
* 1 233
* 5 235
+ 265 266
+ 264 267
+ 268 37
* 0 239
* 163 241
+ 270 271
* 5 233
* 1 235
+ 273 274
+ 272 275
+ 276 10
= 269 277
imp 278 40
imp 53 279
imp 280 40
imp 281 40
imp 261 282
imp 283 40
imp 284 40
imp 51 285
imp 286 40
imp 287 40
imp 232 288
imp 289 40
imp 290 40
imp 224 291
imp 292 40
imp 293 40
all 294
imp 295 40
imp 296 40
all 297
imp 298 40
imp 299 40
all 300
imp 301 40
imp 302 40
all 303
imp 304 40
imp 305 40
all 306
imp 307 40
imp 308 40
all 309
imp 310 40
imp 311 40
all 312
imp 313 40
imp 314 40
all 315
imp 316 40
imp 223 317
imp 207 318
imp 192 319
all 320
all 321
all 322
imp 323 40
imp 188 324
imp 325 40
imp 326 40
imp 162 327
imp 328 40
imp 329 40
all 330
imp 331 40
imp 332 40
all 333
imp 334 40
imp 335 40
imp 136 336
imp 337 40
imp 338 40
all 339
imp 340 40
imp 131 341
imp 129 342
imp 124 343
imp 118 344
imp 53 345
imp 51 346
all 347
all 348
all 349
all 350
imp 108 351
all 352
+ 254 270
v n19
* 5 355
+ 247 356
* 245 357
* 1 355
+ 242 359
* 233 360
+ 358 361
+ 354 362
+ 363 9
+ 236 262
* 233 357
* 245 360
+ 366 367
+ 365 368
+ 369 6
= 364 370
* 0 355
+ 271 372
+ 274 246
+ 373 374
+ 375 37
* 163 355
+ 263 377
+ 266 240
+ 378 379
+ 380 10
= 376 381
imp 382 40
imp 53 383
imp 384 40
imp 385 40
imp 371 386
imp 387 40
imp 388 40
imp 51 389
imp 390 40
imp 391 40
imp 232 392
imp 393 40
imp 394 40
imp 224 395
imp 396 40
imp 397 40
all 398
imp 399 40
imp 400 40
all 401
imp 402 40
imp 403 40
all 404
imp 405 40
imp 406 40
all 407
imp 408 40
imp 409 40
all 410
imp 411 40
imp 412 40
all 413
imp 414 40
imp 415 40
all 416
imp 417 40
imp 418 40
all 419
imp 420 40
imp 223 421
imp 207 422
imp 192 423
all 424
all 425
all 426
imp 427 40
imp 188 428
imp 429 40
imp 430 40
imp 162 431
imp 432 40
imp 433 40
all 434
imp 435 40
imp 436 40
all 437
imp 438 40
imp 439 40
imp 136 440
imp 441 40
imp 442 40
all 443
imp 444 40
imp 131 445
imp 129 446
imp 124 447
imp 73 448
imp 53 449
imp 51 450
all 451
all 452
all 453
all 454
imp 353 455
imp 102 456
imp 34 457
imp 12 458
imp 8 459
imp 4 460
all 461
all 462
all 463
all 464
all 465
all 466
all 467"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellFundGenerationStepLinked.target = (.imp PellFundGenerationBaseLinked.target (.imp Peanlib.PellFundGenerationAdvanceFormal.fullTarget fullTarget)) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp PellFundGenerationBaseLinked.target (.imp Peanlib.PellFundGenerationAdvanceFormal.fullTarget fullTarget)) := terminalExact ▸ PellFundGenerationStepLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := PellFundGenerationBaseLinked.target)
    PellFundGenerationBaseLinked.paProof.2.1 h0 PellFundGenerationBaseLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := Peanlib.PellFundGenerationAdvanceFormal.fullTarget)
    Peanlib.PellFundGenerationAdvanceFormal.fullPA.2.1 h1 Peanlib.PellFundGenerationAdvanceFormal.fullDerivation
  exact h2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellFundGenerationStepFormal
#print axioms Peanlib.PellFundGenerationStepFormal.fullTargetExact
#print axioms Peanlib.PellFundGenerationStepFormal.fullDerivation
#print axioms Peanlib.PellFundGenerationStepFormal.fullPA
#print axioms Peanlib.PellFundGenerationStepFormal.exportedNegative
