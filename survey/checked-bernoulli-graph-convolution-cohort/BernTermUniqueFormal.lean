import Replay
import BernTermUniqueLinked
namespace Peanlib.BernTermUniqueFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (BernTermUniqueLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "v n2
s 0
v n0
+ 1 2
v n5
s 4
v n7
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n8
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
z
s 24
s 25
+ 26 2
v n1
* 25 28
s 29
= 27 30
imp 31 10
all 32
imp 33 10
* 2 30
+ 35 25
= 0 36
imp 37 10
all 38
imp 39 10
imp 40 10
imp 34 41
imp 42 10
v n14
= 3 44
imp 45 10
all 46
imp 47 10
s 28
+ 49 2
v n3
* 1 51
s 52
= 50 53
imp 54 10
all 55
imp 56 10
v n4
* 2 53
+ 59 28
= 58 60
imp 61 10
all 62
imp 63 10
imp 64 10
imp 57 65
imp 66 10
* 1 28
s 68
+ 69 2
s 1
* 71 51
s 72
= 70 73
imp 74 10
all 75
imp 76 10
* 2 73
+ 78 68
= 58 79
imp 80 10
all 81
imp 82 10
imp 83 10
imp 77 84
imp 85 10
imp 67 86
imp 48 87
all 88
all 89
v n6
s 91
+ 92 2
v n12
s 94
* 95 28
s 96
= 93 97
imp 98 10
all 99
imp 100 10
* 2 97
+ 102 91
= 0 103
imp 104 10
all 105
imp 106 10
imp 107 10
imp 101 108
imp 109 10
imp 110 10
imp 90 111
imp 112 10
imp 113 10
imp 43 114
imp 115 10
imp 116 10
all 117
imp 118 10
imp 119 10
all 120
imp 121 10
v n13
s 123
= 3 124
imp 125 10
all 126
imp 127 10
imp 128 87
all 129
all 130
+ 5 2
v n11
s 133
s 134
* 135 28
s 136
= 132 137
imp 138 10
all 139
imp 140 10
* 2 137
+ 142 4
= 0 143
imp 144 10
all 145
imp 146 10
imp 147 10
imp 141 148
imp 149 10
imp 150 10
imp 131 151
imp 152 10
imp 153 10
imp 43 154
imp 155 10
imp 156 10
all 157
imp 158 10
imp 159 10
all 160
imp 161 10
= 0 24
= 28 24
imp 163 164
+ 25 2
= 166 51
imp 167 10
all 168
imp 169 10
= 50 58
imp 171 10
all 172
imp 173 10
* 51 0
+ 175 2
= 176 58
imp 177 10
imp 174 178
imp 179 10
imp 180 10
all 181
imp 182 10
imp 170 183
imp 184 10
imp 165 185
imp 186 10
v n10
s 188
s 189
+ 190 2
v n9
= 191 192
imp 193 10
all 194
imp 195 10
= 2 24
imp 196 197
+ 192 2
= 199 189
imp 200 10
all 201
imp 202 10
+ 94 51
= 204 124
v n18
s 206
= 3 207
imp 208 10
all 209
imp 210 10
imp 211 87
all 212
all 213
v n16
s 215
s 216
* 217 28
s 218
= 132 219
imp 220 10
all 221
imp 222 10
* 2 219
+ 224 4
= 0 225
imp 226 10
all 227
imp 228 10
imp 229 10
imp 223 230
imp 231 10
imp 232 10
imp 214 233
imp 234 10
imp 235 10
imp 43 236
imp 237 10
imp 238 10
all 239
imp 240 10
imp 241 10
all 242
imp 243 10
v n17
= 3 245
imp 246 10
all 247
imp 248 10
imp 249 87
all 250
all 251
s 58
+ 253 2
v n15
s 255
* 256 28
s 257
= 254 258
imp 259 10
all 260
imp 261 10
* 2 258
+ 263 58
= 0 264
imp 265 10
all 266
imp 267 10
imp 268 10
imp 262 269
imp 270 10
imp 271 10
imp 252 272
imp 273 10
imp 274 10
imp 43 275
imp 276 10
imp 277 10
all 278
imp 279 10
imp 280 10
all 281
imp 282 10
= 3 14
imp 284 10
all 285
imp 286 10
imp 287 87
all 288
all 289
s 51
+ 291 2
* 92 28
s 293
= 292 294
imp 295 10
all 296
imp 297 10
* 2 294
+ 299 51
= 0 300
imp 301 10
all 302
imp 303 10
imp 304 10
imp 298 305
imp 306 10
imp 307 10
imp 290 308
imp 309 10
imp 310 10
imp 43 311
imp 312 10
imp 313 10
all 314
imp 315 10
imp 316 10
all 317
imp 318 10
* 28 2
* 320 58
= 321 0
imp 322 10
imp 319 323
imp 324 10
imp 325 10
imp 283 326
imp 327 10
imp 328 10
imp 244 329
imp 330 10
imp 331 10
imp 205 332
imp 333 10
imp 334 10
all 335
imp 336 10
imp 337 10
all 338
imp 339 10
imp 340 10
all 341
imp 342 10
imp 343 10
all 344
imp 345 10
imp 203 346
imp 347 10
imp 198 348
imp 349 10
= 58 320
imp 351 10
imp 350 352
imp 353 10
imp 354 10
imp 187 355
imp 356 10
imp 357 10
imp 162 358
imp 359 10
imp 360 10
imp 122 361
imp 362 10
imp 363 10
all 364
imp 365 10
imp 366 10
all 367
imp 368 10
imp 369 10
all 370
imp 371 10
imp 372 10
all 373
imp 374 10
* 2 28
= 51 376
imp 377 10
imp 375 378
imp 379 10
imp 380 10
imp 23 381
imp 382 10
imp 383 10
all 384
imp 385 10
imp 386 10
all 387
imp 388 10
= 0 376
imp 390 10
imp 375 391
imp 392 10
imp 393 10
imp 23 394
imp 395 10
imp 396 10
all 397
imp 398 10
imp 399 10
all 400
imp 401 10
= 28 2
imp 402 403
imp 389 404
all 405
all 406
all 407
all 408
all 409
all 410"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : BernTermUniqueLinked.target = (.imp Replay.target fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Replay.target fullTarget) := terminalExact ▸ BernTermUniqueLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Replay.target)
    Replay.paProof.2.1 h0 Replay.paProof.2.2
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.BernTermUniqueFormal
#print axioms Peanlib.BernTermUniqueFormal.fullTargetExact
#print axioms Peanlib.BernTermUniqueFormal.fullDerivation
#print axioms Peanlib.BernTermUniqueFormal.fullPA
#print axioms Peanlib.BernTermUniqueFormal.exportedNegative
