import Replay
import FaulPolynomialZeroLinked
import FaulPolytermZeroLinked
namespace Peanlib.FaulPolynomialZeroFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (FaulPolynomialZeroLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "v n1
v n0
+ 0 1
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
s 9
+ 10 1
* 10 0
s 12
= 11 13
imp 14 5
all 15
imp 16 5
* 1 13
+ 18 9
= 3 19
imp 20 5
all 21
imp 22 5
imp 23 5
imp 17 24
imp 25 5
v n3
s 27
+ 28 1
v n4
s 30
* 31 0
s 32
= 29 33
imp 34 5
all 35
imp 36 5
* 1 33
+ 38 27
= 3 39
imp 40 5
all 41
imp 42 5
imp 43 5
imp 37 44
imp 45 5
s 0
+ 47 1
v n5
= 48 49
imp 50 5
all 51
imp 52 5
s 3
+ 54 1
* 28 30
s 56
= 55 57
imp 58 5
all 59
imp 60 5
* 1 57
+ 62 3
= 49 63
imp 64 5
all 65
imp 66 5
imp 67 5
imp 61 68
imp 69 5
v n7
+ 71 1
v n12
= 72 73
imp 74 5
all 75
imp 76 5
v n6
+ 78 27
v n11
= 79 80
imp 77 81
+ 73 1
= 83 71
imp 84 5
all 85
imp 86 5
= 27 9
imp 87 88
imp 89 5
imp 82 90
imp 91 5
s 71
v n13
* 93 94
s 95
= 29 96
imp 97 5
all 98
imp 99 5
v n14
* 1 96
+ 102 27
= 101 103
imp 104 5
all 105
imp 106 5
imp 107 5
imp 100 108
imp 109 5
s 73
+ 111 1
= 112 71
imp 113 5
all 114
imp 115 5
= 0 9
imp 116 117
v n10
+ 119 27
v n15
= 120 121
s 10
+ 123 1
= 124 13
imp 125 5
all 126
imp 127 5
+ 18 10
= 3 129
imp 130 5
all 131
imp 132 5
imp 133 5
imp 128 134
imp 135 5
v n20
= 55 137
imp 138 5
all 139
imp 140 5
* 54 27
s 142
= 48 143
imp 144 5
all 145
imp 146 5
* 1 143
+ 148 0
= 30 149
imp 150 5
all 151
imp 152 5
imp 153 5
imp 147 154
imp 155 5
* 54 0
s 157
+ 158 1
s 54
* 160 27
s 161
= 159 162
imp 163 5
all 164
imp 165 5
* 1 162
+ 167 157
= 30 168
imp 169 5
all 170
imp 171 5
imp 172 5
imp 166 173
imp 174 5
imp 156 175
imp 141 176
all 177
all 178
s 49
+ 180 1
v n18
s 182
* 183 0
s 184
= 181 185
imp 186 5
all 187
imp 188 5
* 1 185
+ 190 49
= 3 191
imp 192 5
all 193
imp 194 5
imp 195 5
imp 189 196
imp 197 5
imp 198 5
imp 179 199
imp 200 5
imp 201 5
imp 136 202
imp 203 5
imp 204 5
all 205
imp 206 5
imp 207 5
all 208
imp 209 5
= 55 121
imp 211 5
all 212
imp 213 5
imp 214 176
all 215
all 216
+ 31 1
s 94
* 219 0
s 220
= 218 221
imp 222 5
all 223
imp 224 5
* 1 221
+ 226 30
= 3 227
imp 228 5
all 229
imp 230 5
imp 231 5
imp 225 232
imp 233 5
imp 234 5
imp 217 235
imp 236 5
imp 237 5
imp 136 238
imp 239 5
imp 240 5
all 241
imp 242 5
imp 243 5
all 244
imp 245 5
v n8
= 55 247
imp 248 5
all 249
imp 250 5
imp 251 176
all 252
all 253
s 78
* 255 0
s 256
= 29 257
imp 258 5
all 259
imp 260 5
* 1 257
+ 262 27
= 3 263
imp 264 5
all 265
imp 266 5
imp 267 5
imp 261 268
imp 269 5
imp 270 5
imp 254 271
imp 272 5
imp 273 5
imp 136 274
imp 275 5
imp 276 5
all 277
imp 278 5
imp 279 5
all 280
imp 281 5
* 0 1
* 283 49
= 284 3
imp 285 5
imp 282 286
imp 287 5
imp 288 5
imp 246 289
imp 290 5
imp 291 5
imp 210 292
imp 293 5
imp 294 5
imp 122 295
imp 296 5
imp 297 5
all 298
imp 299 5
imp 300 5
all 301
imp 302 5
imp 303 5
all 304
imp 305 5
imp 306 5
all 307
imp 308 5
imp 77 309
imp 310 5
imp 118 311
imp 312 5
* 0 9
s 314
+ 315 1
= 316 162
imp 317 5
all 318
imp 319 5
+ 167 314
= 30 321
imp 322 5
all 323
imp 324 5
imp 325 5
imp 320 326
imp 327 5
imp 156 328
imp 251 329
all 330
all 331
imp 332 271
imp 333 5
imp 334 5
imp 136 335
imp 336 5
imp 337 5
all 338
imp 339 5
imp 340 5
all 341
imp 342 5
* 3 0
* 344 1
= 30 345
imp 346 5
imp 343 347
imp 348 5
imp 349 5
imp 313 350
imp 351 5
imp 352 5
imp 110 353
imp 354 5
imp 355 5
imp 92 356
imp 357 5
imp 358 5
all 359
imp 360 5
imp 361 5
all 362
imp 363 5
imp 364 5
all 365
imp 366 5
imp 367 5
all 368
imp 369 5
+ 3 0
s 371
+ 372 1
s 28
* 374 30
s 375
= 373 376
imp 377 5
all 378
imp 379 5
* 1 376
+ 381 371
= 49 382
imp 383 5
all 384
imp 385 5
imp 386 5
imp 380 387
imp 388 5
imp 389 5
imp 370 390
imp 391 5
imp 392 5
imp 70 393
imp 394 5
imp 395 5
all 396
imp 397 5
imp 398 5
all 399
imp 400 5
imp 53 401
all 402
imp 403 5
imp 46 404
imp 405 5
imp 406 5
imp 26 407
imp 408 5
imp 409 5
all 410
imp 411 5
imp 412 5
all 413
imp 414 5
= 1 9
imp 415 416
all 417
imp 8 418
all 419
all 420
all 421
all 422"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulPolynomialZeroLinked.target = (.imp FaulPolytermZeroLinked.target fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulPolytermZeroLinked.target fullTarget) := terminalExact ▸ FaulPolynomialZeroLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulPolytermZeroLinked.target)
    FaulPolytermZeroLinked.paProof.2.1 h0 FaulPolytermZeroLinked.paProof.2.2
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulPolynomialZeroFormal
#print axioms Peanlib.FaulPolynomialZeroFormal.fullTargetExact
#print axioms Peanlib.FaulPolynomialZeroFormal.fullDerivation
#print axioms Peanlib.FaulPolynomialZeroFormal.fullPA
#print axioms Peanlib.FaulPolynomialZeroFormal.exportedNegative
