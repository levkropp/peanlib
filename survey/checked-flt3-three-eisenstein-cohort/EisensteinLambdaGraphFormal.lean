import Replay
import EisensteinLambdaGraphLinked
import EisensteinDomainLinked
import EisensteinCubeGraphLinked
import EisensteinLambdaPrimeLinked
namespace Peanlib.EisensteinLambdaGraphFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (EisensteinLambdaGraphLinked.target)))
def expectedFullTarget : Form :=
  peanis_table% "z
* 0 0
s 0
* 2 2
+ 1 3
* 0 2
* 2 0
+ 5 6
+ 4 7
v n2
+ 8 9
+ 6 5
+ 3 1
+ 11 12
v n3
+ 13 14
= 10 15
+ 7 11
+ 17 7
v n0
+ 18 19
+ 12 4
+ 21 12
v n1
+ 22 23
= 20 24
bot
imp 25 26
imp 16 27
imp 28 26
* 14 0
* 9 2
+ 30 31
* 19 2
* 23 0
+ 33 34
+ 32 35
+ 36 0
* 9 0
* 14 2
+ 38 39
* 23 2
* 19 0
+ 41 42
+ 40 43
s 2
s 45
+ 44 46
= 37 47
+ 39 38
+ 34 33
+ 49 50
+ 51 35
+ 52 0
+ 31 30
+ 42 41
+ 54 55
+ 56 43
s 46
s 58
s 59
+ 57 60
= 53 61
imp 62 26
imp 48 63
imp 64 26
imp 65 26
imp 29 66
imp 67 26
imp 68 26
all 69
imp 70 26
imp 71 26
all 72
imp 73 26
imp 74 26
all 75
imp 76 26
imp 77 26
all 78
imp 79 26
+ 1 1
* 46 0
* 0 46
+ 82 83
+ 81 84
+ 85 9
* 46 46
+ 1 87
+ 81 88
+ 89 14
= 86 90
+ 1 83
+ 1 82
+ 92 93
+ 94 84
+ 95 19
+ 82 1
+ 92 97
+ 98 88
+ 99 23
= 96 100
imp 101 26
imp 91 102
imp 103 26
+ 30 38
* 23 46
+ 42 106
+ 105 107
s 60
s 109
s 110
s 111
s 112
s 113
s 114
s 115
s 116
s 117
s 118
s 119
s 120
s 121
s 122
s 123
s 124
s 125
s 126
s 127
s 128
+ 108 129
+ 38 30
* 19 46
+ 34 132
+ 131 133
+ 134 0
= 130 135
* 9 46
+ 30 137
+ 34 42
+ 138 139
+ 140 107
+ 141 0
* 14 46
+ 38 143
+ 42 34
+ 144 145
+ 146 133
+ 147 0
= 142 148
imp 149 26
imp 136 150
imp 151 26
imp 152 26
imp 104 153
imp 154 26
imp 155 26
all 156
imp 157 26
imp 158 26
all 159
imp 160 26
imp 161 26
all 162
imp 163 26
imp 164 26
all 165
imp 166 26
* 0 14
* 2 9
+ 168 169
* 0 23
* 2 19
+ 171 172
+ 170 173
v n6
+ 174 175
* 2 14
* 0 9
+ 177 178
* 2 23
* 0 19
+ 180 181
+ 179 182
v n7
+ 183 184
= 176 185
+ 173 179
+ 187 173
v n4
+ 188 189
+ 182 170
+ 191 182
v n5
+ 192 193
= 190 194
imp 195 26
imp 186 196
imp 197 26
imp 198 26
all 199
imp 200 26
imp 201 26
all 202
imp 203 26
imp 204 26
all 205
imp 206 26
imp 207 26
all 208
imp 209 26
v n11
* 211 211
v n10
* 213 213
+ 212 214
v n8
v n9
* 216 217
* 217 216
+ 218 219
+ 215 220
+ 221 9
* 213 211
* 211 213
+ 223 224
* 217 217
* 216 216
+ 226 227
+ 225 228
+ 229 14
= 222 230
* 211 217
* 213 216
+ 232 233
* 217 211
* 216 213
+ 235 236
+ 234 237
+ 238 220
+ 239 19
* 213 217
* 211 216
+ 241 242
* 216 211
* 217 213
+ 244 245
+ 243 246
+ 247 228
+ 248 23
= 240 249
imp 250 26
imp 231 251
imp 252 26
* 14 211
* 9 213
+ 254 255
* 19 217
* 23 216
+ 257 258
+ 256 259
+ 260 175
* 9 211
* 14 213
+ 262 263
* 23 217
* 19 216
+ 265 266
+ 264 267
+ 268 184
= 261 269
* 14 217
* 9 216
+ 271 272
* 23 211
* 19 213
+ 274 275
+ 273 276
+ 277 259
+ 278 189
* 9 217
* 14 216
+ 280 281
* 19 211
* 23 213
+ 283 284
+ 282 285
+ 286 267
+ 287 193
= 279 288
imp 289 26
imp 270 290
imp 291 26
imp 292 26
imp 253 293
imp 294 26
imp 295 26
all 296
imp 297 26
imp 298 26
all 299
imp 300 26
imp 301 26
all 302
imp 303 26
imp 304 26
all 305
imp 306 26
+ 174 213
+ 183 211
= 308 309
+ 188 216
+ 192 217
= 311 312
imp 313 26
imp 310 314
imp 315 26
imp 316 26
all 317
imp 318 26
imp 319 26
all 320
imp 321 26
imp 322 26
all 323
imp 324 26
imp 325 26
all 326
imp 327 26
imp 307 328
imp 210 329
all 330
all 331
all 332
all 333
all 334
all 335
all 336
all 337
* 111 9
+ 168 339
* 111 23
+ 341 181
+ 340 342
+ 343 175
* 111 14
+ 345 178
* 111 19
+ 171 347
+ 346 348
+ 349 184
= 344 350
+ 348 340
+ 352 342
+ 353 189
+ 342 346
+ 355 348
+ 356 193
= 354 357
imp 358 26
imp 351 359
imp 360 26
imp 361 26
all 362
imp 363 26
imp 364 26
all 365
imp 366 26
imp 367 26
all 368
imp 369 26
imp 370 26
all 371
imp 372 26
+ 168 178
* 46 23
+ 375 181
+ 374 376
+ 377 213
* 46 19
+ 171 379
+ 374 380
+ 381 211
= 378 382
+ 171 181
* 46 9
+ 168 385
+ 384 386
+ 387 376
+ 388 216
* 46 14
+ 390 178
+ 384 391
+ 392 380
+ 393 217
= 389 394
imp 395 26
imp 383 396
imp 397 26
imp 398 26
all 399
imp 400 26
imp 401 26
all 402
imp 403 26
imp 404 26
all 405
imp 406 26
imp 407 26
all 408
imp 409 26
imp 373 410
imp 307 411
imp 328 412
all 413
all 414
all 415
all 416
all 417
all 418
all 419
all 420
imp 421 26
imp 338 422
imp 423 26
imp 424 26
imp 167 425
imp 426 26
imp 427 26
imp 80 428
imp 429 26"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : EisensteinLambdaGraphLinked.target = (.imp EisensteinDomainLinked.target (.imp EisensteinCubeGraphLinked.target (.imp EisensteinLambdaPrimeLinked.target fullTarget))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp EisensteinDomainLinked.target (.imp EisensteinCubeGraphLinked.target (.imp EisensteinLambdaPrimeLinked.target fullTarget))) := terminalExact ▸ EisensteinLambdaGraphLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := EisensteinDomainLinked.target)
    EisensteinDomainLinked.paProof.2.1 h0 EisensteinDomainLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := EisensteinCubeGraphLinked.target)
    EisensteinCubeGraphLinked.paProof.2.1 h1 EisensteinCubeGraphLinked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := EisensteinLambdaPrimeLinked.target)
    EisensteinLambdaPrimeLinked.paProof.2.1 h2 EisensteinLambdaPrimeLinked.paProof.2.2
  exact h3
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.EisensteinLambdaGraphFormal

#print axioms Peanlib.EisensteinLambdaGraphFormal.fullTargetExact
#print axioms Peanlib.EisensteinLambdaGraphFormal.fullDerivation
#print axioms Peanlib.EisensteinLambdaGraphFormal.fullPA
#print axioms Peanlib.EisensteinLambdaGraphFormal.exportedNegative
