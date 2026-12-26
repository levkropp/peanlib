import Replay
import EisensteinSignLinked
import EisensteinCubeNineLinked
import EisensteinDomainLinked
import EisensteinLambdaFourLinked
namespace Peanlib.EisensteinSignFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (EisensteinSignLinked.target)))
def expectedFullTarget : Form :=
  peanis_table% "z
v n3
* 0 1
s 0
v n2
* 3 4
+ 2 5
v n1
* 0 7
v n0
* 3 9
+ 8 10
+ 6 11
v n26
+ 12 13
* 3 1
* 0 4
+ 15 16
* 3 7
* 0 9
+ 18 19
+ 17 20
v n27
+ 21 22
= 14 23
+ 11 17
+ 25 11
v n24
+ 26 27
+ 20 6
+ 29 20
v n25
+ 30 31
= 28 32
bot
imp 33 34
imp 24 35
imp 36 34
imp 37 34
all 38
imp 39 34
imp 40 34
all 41
imp 42 34
imp 43 34
all 44
imp 45 34
imp 46 34
all 47
imp 48 34
imp 49 34
v n22
+ 12 51
v n23
+ 21 53
= 52 54
v n20
+ 26 56
v n21
+ 30 58
= 57 59
imp 60 34
imp 55 61
imp 62 34
imp 63 34
all 64
imp 65 34
imp 66 34
all 67
imp 68 34
imp 69 34
all 70
imp 71 34
imp 72 34
all 73
imp 74 34
imp 75 34
* 22 22
* 13 13
+ 77 78
* 27 31
* 31 27
+ 80 81
+ 79 82
+ 83 4
* 13 22
* 22 13
+ 85 86
* 31 31
* 27 27
+ 88 89
+ 87 90
+ 91 1
= 84 92
* 22 31
* 13 27
+ 94 95
* 31 22
* 27 13
+ 97 98
+ 96 99
+ 100 82
+ 101 9
* 13 31
* 22 27
+ 103 104
* 27 22
* 31 13
+ 106 107
+ 105 108
+ 109 90
+ 110 7
= 102 111
imp 112 34
imp 93 113
imp 114 34
* 1 22
* 4 13
+ 116 117
* 9 31
* 7 27
+ 119 120
+ 118 121
v n18
+ 122 123
* 4 22
* 1 13
+ 125 126
* 7 31
* 9 27
+ 128 129
+ 127 130
v n19
+ 131 132
= 124 133
* 1 31
* 4 27
+ 135 136
* 7 22
* 9 13
+ 138 139
+ 137 140
+ 141 121
v n16
+ 142 143
* 4 31
* 1 27
+ 145 146
* 9 22
* 7 13
+ 148 149
+ 147 150
+ 151 130
v n17
+ 152 153
= 144 154
imp 155 34
imp 134 156
imp 157 34
imp 158 34
imp 115 159
imp 160 34
imp 161 34
all 162
imp 163 34
imp 164 34
all 165
imp 166 34
imp 167 34
all 168
imp 169 34
imp 170 34
all 171
imp 172 34
* 53 53
* 51 51
+ 174 175
* 56 58
* 58 56
+ 177 178
+ 176 179
+ 180 4
* 51 53
* 53 51
+ 182 183
* 58 58
* 56 56
+ 185 186
+ 184 187
+ 188 1
= 181 189
* 53 58
* 51 56
+ 191 192
* 58 53
* 56 51
+ 194 195
+ 193 196
+ 197 179
+ 198 9
* 51 58
* 53 56
+ 200 201
* 56 53
* 58 51
+ 203 204
+ 202 205
+ 206 187
+ 207 7
= 199 208
imp 209 34
imp 190 210
imp 211 34
* 1 53
* 4 51
+ 213 214
* 9 58
* 7 56
+ 216 217
+ 215 218
v n14
+ 219 220
* 4 53
* 1 51
+ 222 223
* 7 58
* 9 56
+ 225 226
+ 224 227
v n15
+ 228 229
= 221 230
* 1 58
* 4 56
+ 232 233
* 7 53
* 9 51
+ 235 236
+ 234 237
+ 238 218
v n12
+ 239 240
* 4 58
* 1 56
+ 242 243
* 9 53
* 7 51
+ 245 246
+ 244 247
+ 248 227
v n13
+ 249 250
= 241 251
imp 252 34
imp 231 253
imp 254 34
imp 255 34
imp 212 256
imp 257 34
imp 258 34
all 259
imp 260 34
imp 261 34
all 262
imp 263 34
imp 264 34
all 265
imp 266 34
imp 267 34
all 268
imp 269 34
v n11
* 271 1
v n10
* 273 4
+ 272 274
v n8
* 276 7
v n9
* 278 9
+ 277 279
+ 275 280
+ 281 0
* 273 1
* 271 4
+ 283 284
* 278 7
* 276 9
+ 286 287
+ 285 288
+ 289 3
= 282 290
* 271 7
* 273 9
+ 292 293
* 278 1
* 276 4
+ 295 296
+ 294 297
+ 298 280
+ 299 0
* 273 7
* 271 9
+ 301 302
* 276 1
* 278 4
+ 304 305
+ 303 306
+ 307 288
+ 308 0
= 300 309
imp 310 34
imp 291 311
imp 312 34
imp 313 34
all 314
imp 315 34
imp 316 34
all 317
imp 318 34
imp 319 34
all 320
imp 321 34
imp 322 34
all 323
imp 324 34
v n7
* 326 271
v n6
* 328 273
+ 327 329
v n4
* 331 278
v n5
* 333 276
+ 332 334
+ 330 335
+ 229 336
+ 337 4
* 328 271
* 326 273
+ 339 340
* 333 278
* 331 276
+ 342 343
+ 341 344
+ 220 345
+ 346 1
= 338 347
* 326 278
* 328 276
+ 349 350
* 333 271
* 331 273
+ 352 353
+ 351 354
+ 355 335
+ 250 356
+ 357 9
* 328 278
* 326 276
+ 359 360
* 331 271
* 333 273
+ 362 363
+ 361 364
+ 365 344
+ 240 366
+ 367 7
= 358 368
imp 369 34
imp 348 370
imp 371 34
+ 2 16
s 3
s 374
* 375 7
+ 376 19
+ 373 377
+ 378 328
* 375 9
+ 8 380
+ 373 381
+ 382 326
= 379 383
+ 8 19
* 375 4
+ 2 386
+ 385 387
+ 388 377
+ 389 331
* 375 1
+ 391 16
+ 385 392
+ 393 381
+ 394 333
= 390 395
imp 396 34
imp 384 397
imp 398 34
imp 399 34
all 400
imp 401 34
imp 402 34
all 403
imp 404 34
imp 405 34
all 406
imp 407 34
imp 408 34
all 409
imp 410 34
+ 326 0
+ 328 3
= 412 413
+ 333 0
+ 331 0
= 415 416
imp 417 34
imp 414 418
imp 419 34
imp 420 34
+ 326 3
+ 328 0
= 422 423
imp 424 418
imp 425 34
imp 421 426
imp 411 427
imp 372 428
imp 325 429
imp 270 430
imp 173 431
imp 76 432
imp 50 433
all 434
all 435
all 436
all 437
all 438
all 439
all 440
all 441
all 442
all 443
all 444
all 445
all 446
all 447
all 448
all 449
all 450
all 451
all 452
all 453
all 454
all 455
all 456
all 457"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : EisensteinSignLinked.target = (.imp EisensteinCubeNineLinked.target (.imp EisensteinDomainLinked.target (.imp EisensteinLambdaFourLinked.target fullTarget))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp EisensteinCubeNineLinked.target (.imp EisensteinDomainLinked.target (.imp EisensteinLambdaFourLinked.target fullTarget))) := terminalExact ▸ EisensteinSignLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := EisensteinCubeNineLinked.target)
    EisensteinCubeNineLinked.paProof.2.1 h0 EisensteinCubeNineLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := EisensteinDomainLinked.target)
    EisensteinDomainLinked.paProof.2.1 h1 EisensteinDomainLinked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := EisensteinLambdaFourLinked.target)
    EisensteinLambdaFourLinked.paProof.2.1 h2 EisensteinLambdaFourLinked.paProof.2.2
  exact h3
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.EisensteinSignFormal

#print axioms Peanlib.EisensteinSignFormal.fullTargetExact
#print axioms Peanlib.EisensteinSignFormal.fullDerivation
#print axioms Peanlib.EisensteinSignFormal.fullPA
#print axioms Peanlib.EisensteinSignFormal.exportedNegative
