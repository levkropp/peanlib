import Replay
import QuadraticFormalLinks
import JacobiZeroLinked
open Peanis
namespace Peanlib.JacobiZeroLinks
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 128000000
def universalBody : Form → Form :=
  Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot)
    (fun _ _ _ _ => .bot) (fun a _ => a) (fun _ _ => .bot)
def implicationBody : Form → Form :=
  Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot)
    (fun _ b _ _ => b) (fun _ _ => .bot) (fun _ _ => .bot)
def discharge (n : Nat) : Form → Form :=
  Nat.rec (motive := fun _ => Form → Form) (fun p=>p) (fun _ rec p=>rec (implicationBody p)) n
def fullTarget : Form := discharge 1 JacobiZeroLinked.target
def expectedFullTarget : Form := peanis_table% "v n3
s 0
v n0
+ 1 2
v n4
s 4
v n1
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n2
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
s 14
+ 24 2
v n6
= 25 26
imp 27 10
all 28
imp 29 10
s 6
+ 31 2
v n7
* 24 33
s 34
= 32 35
imp 36 10
all 37
imp 38 10
v n8
* 2 35
+ 41 6
= 40 42
imp 43 10
all 44
imp 45 10
imp 46 10
imp 39 47
imp 48 10
* 24 0
s 50
= 32 51
imp 52 10
all 53
imp 54 10
* 2 51
+ 56 6
= 4 57
imp 58 10
all 59
imp 60 10
imp 61 10
imp 55 62
imp 63 10
imp 49 64
imp 30 65
all 66
all 67
imp 68 10
imp 23 69
imp 70 10
imp 71 10
all 72
imp 73 10
imp 74 10
all 75
imp 76 10
all 77
all 78
all 79
all 80
v n5
= 25 82
imp 83 10
all 84
imp 85 10
* 24 26
s 87
= 32 88
imp 89 10
all 90
imp 91 10
* 2 88
+ 93 6
= 33 94
imp 95 10
all 96
imp 97 10
imp 98 10
imp 92 99
imp 100 10
z
s 102
s 103
+ 104 2
= 105 6
imp 106 10
all 107
imp 108 10
* 6 2
= 110 14
imp 111 10
all 112
imp 113 10
= 2 103
imp 115 10
= 2 6
imp 116 117
imp 114 118
all 119
imp 120 10
imp 109 121
imp 122 10
imp 101 123
imp 86 124
all 125
all 126
* 103 6
s 128
= 105 129
imp 130 10
all 131
imp 132 10
* 2 129
+ 134 103
= 14 135
imp 136 10
all 137
imp 138 10
imp 139 10
imp 133 140
imp 141 10
+ 5 2
s 82
* 144 6
s 145
= 143 146
imp 147 10
all 148
imp 149 10
* 2 146
+ 151 4
= 14 152
imp 153 10
all 154
imp 155 10
imp 156 10
imp 150 157
imp 158 10
= 32 26
imp 160 10
all 161
imp 162 10
* 1 4
s 164
= 25 165
imp 166 10
all 167
imp 168 10
* 2 165
+ 170 14
= 82 171
imp 172 10
all 173
imp 174 10
imp 175 10
imp 169 176
imp 177 10
v n10
* 5 179
s 180
= 32 181
imp 182 10
all 183
imp 184 10
v n11
* 2 181
+ 187 6
= 186 188
imp 189 10
all 190
imp 191 10
imp 192 10
imp 185 193
imp 194 10
= 2 102
= 6 102
imp 196 197
imp 196 10
v n15
* 0 6
+ 200 201
v n14
+ 203 14
* 0 2
+ 204 205
= 202 206
imp 207 10
all 208
imp 209 10
imp 210 10
all 211
imp 212 10
* 14 2
= 214 6
imp 215 10
all 216
imp 217 10
= 14 102
imp 218 219
imp 218 10
* 14 14
* 4 6
+ 222 223
* 4 2
+ 0 225
= 224 226
imp 227 10
all 228
imp 229 10
imp 230 10
all 231
imp 232 10
imp 233 10
all 234
imp 235 10
= 14 103
imp 236 237
imp 236 10
= 14 104
imp 239 240
imp 241 10
imp 238 242
imp 243 10
imp 221 244
imp 245 10
imp 220 246
imp 247 10
imp 248 10
imp 213 249
imp 250 10
imp 251 10
all 252
imp 253 10
imp 199 254
imp 255 10
imp 198 256
imp 257 10
imp 258 10
imp 195 259
imp 260 10
imp 261 10
all 262
imp 263 10
* 14 6
s 265
+ 266 2
s 1
* 268 4
s 269
= 267 270
imp 271 10
all 272
imp 273 10
* 2 270
+ 275 265
= 82 276
imp 277 10
all 278
imp 279 10
imp 280 10
imp 274 281
imp 282 10
imp 283 10
imp 264 284
imp 285 10
imp 286 10
imp 178 287
imp 288 10
imp 289 10
all 290
imp 291 10
imp 292 10
all 293
imp 294 10
imp 163 295
all 296
imp 297 10
imp 159 298
imp 299 10
imp 300 10
imp 142 301
imp 302 10
imp 303 10
all 304
imp 305 10
imp 306 10
all 307
imp 308 10
= 3 146
imp 310 10
all 311
imp 312 10
+ 151 0
= 14 314
imp 315 10
all 316
imp 317 10
imp 318 10
imp 313 319
imp 320 10
v n9
* 1 322
s 323
= 32 324
imp 325 10
all 326
imp 327 10
* 2 324
+ 329 6
= 179 330
imp 331 10
all 332
imp 333 10
imp 334 10
imp 328 335
imp 336 10
imp 337 284
imp 338 10
imp 339 10
imp 178 340
imp 341 10
imp 342 10
all 343
imp 344 10
imp 345 10
all 346
imp 347 10
imp 163 348
all 349
imp 350 10
imp 321 351
imp 352 10
imp 353 10
imp 142 354
imp 355 10
imp 356 10
all 357
imp 358 10
imp 359 10
all 360
imp 361 10
s 104
* 363 6
+ 0 364
* 363 2
+ 102 366
= 365 367
imp 368 10
all 369
imp 370 10
imp 371 10
all 372
imp 373 10
+ 322 265
+ 40 214
= 375 376
imp 377 10
all 378
imp 379 10
imp 380 10
all 381
imp 382 10
imp 383 10
imp 114 384
imp 385 10
imp 386 10
imp 123 387
imp 388 10
imp 389 10
all 390
imp 391 10
imp 374 392
imp 392 374
imp 394 10
imp 393 395
imp 396 10
imp 362 397
imp 309 398
imp 127 399
all 400
all 401
all 402
all 403
all 404
all 405
all 406
imp 407 10
imp 81 408
imp 409 10"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app (by rfl) JacobiZeroLinked.paProof.2.2 Peanlib.QuadraticLinks.fullDerivation
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ h=>nomatch h))
end
end Peanlib.JacobiZeroLinks
#print axioms Peanlib.JacobiZeroLinks.fullTargetExact
#print axioms Peanlib.JacobiZeroLinks.fullDerivation
#print axioms Peanlib.JacobiZeroLinks.fullPA
#print axioms Peanlib.JacobiZeroLinks.exportedNegative
