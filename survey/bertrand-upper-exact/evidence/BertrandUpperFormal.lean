import BertrandTrace
import BertrandSupport
import Replay
import BertrandPrimorial
import BertrandUpperTerminal
open Peanis
namespace BertrandUpperFormal
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384

noncomputable def implicationBody : Form → Form :=
  Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot)
    (fun _ b _ _ => b) (fun _ _ => .bot) (fun _ _ => .bot)
noncomputable def discharge (n : Nat) : Form → Form :=
  Nat.rec (motive := fun _ => Form → Form) (fun p => p)
    (fun _ rec p => rec (implicationBody p)) n

noncomputable def fullTarget : Form := discharge 4 BertrandUpperTerminal.target
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app (by rfl) (Derives.app (by rfl) (Derives.app (by rfl) (Derives.app (by rfl) (BertrandUpperTerminal.paProof.2.2) (BertrandTrace.paProof.2.2)) (BertrandSupport.paProof.2.2)) (Replay.paProof.2.2)) (BertrandPrimorial.paProof.2.2)
def expectedFullTarget : Form :=
  peanis_table% "z
s 0
s 1
s 2
v n0
+ 3 4
v n6
= 5 6
bot
imp 7 8
all 9
imp 10 8
+ 2 4
v n1
= 12 13
imp 14 8
all 15
imp 16 8
* 13 4
v n2
= 18 19
imp 20 8
all 21
imp 22 8
= 4 1
imp 24 8
= 4 13
imp 25 26
imp 23 27
all 28
imp 29 8
imp 17 30
imp 31 8
v n7
s 33
+ 34 4
= 35 13
imp 36 8
all 37
imp 38 8
* 2 33
s 40
+ 41 4
= 42 13
imp 43 8
all 44
imp 45 8
imp 39 46
imp 32 47
all 48
v n5
* 50 50
+ 51 4
* 2 6
= 52 53
imp 54 8
all 55
imp 56 8
s 53
+ 58 4
s 50
* 60 60
= 59 61
imp 62 8
all 63
imp 64 8
imp 65 8
imp 57 66
imp 67 8
= 3 0
v n3
= 70 0
imp 69 71
+ 1 4
= 73 3
imp 74 8
all 75
imp 76 8
s 13
+ 78 4
= 79 3
imp 80 8
all 81
imp 82 8
v n4
* 3 84
+ 85 4
= 86 53
imp 87 8
imp 83 88
imp 89 8
imp 90 8
all 91
imp 92 8
imp 77 93
imp 94 8
imp 72 95
imp 96 8
= 59 6
imp 98 8
all 99
imp 100 8
= 19 0
imp 101 102
+ 6 4
= 104 53
imp 105 8
all 106
imp 107 8
v n9
+ 109 70
* 2 109
= 110 111
* 1 13
s 113
= 12 114
imp 115 8
all 116
imp 117 8
* 4 114
+ 119 1
= 19 120
imp 121 8
all 122
imp 123 8
imp 124 8
imp 118 125
imp 126 8
s 19
+ 128 4
v n14
* 2 130
= 129 131
imp 132 8
all 133
imp 134 8
* 128 70
s 136
= 79 137
imp 138 8
all 139
imp 140 8
* 4 137
+ 142 13
= 84 143
imp 144 8
all 145
imp 146 8
imp 147 8
imp 141 148
imp 149 8
* 128 13
s 151
+ 152 4
s 128
* 154 70
s 155
= 153 156
imp 157 8
all 158
imp 159 8
* 4 156
+ 161 151
= 84 162
imp 163 8
all 164
imp 165 8
imp 166 8
imp 160 167
imp 168 8
imp 150 169
imp 135 170
all 171
all 172
+ 60 4
v n12
* 2 175
s 176
* 177 13
s 178
= 174 179
imp 180 8
all 181
imp 182 8
* 4 179
+ 184 50
= 19 185
imp 186 8
all 187
imp 188 8
imp 189 8
imp 183 190
imp 191 8
imp 192 8
imp 173 193
imp 194 8
imp 195 8
imp 127 196
imp 197 8
imp 198 8
all 199
imp 200 8
imp 201 8
all 202
imp 203 8
= 129 130
imp 205 8
all 206
imp 207 8
imp 208 170
all 209
all 210
s 84
+ 212 4
s 175
* 214 13
s 215
= 213 216
imp 217 8
all 218
imp 219 8
* 4 216
+ 221 84
= 19 222
imp 223 8
all 224
imp 225 8
imp 226 8
imp 220 227
imp 228 8
imp 229 8
imp 211 230
imp 231 8
imp 232 8
imp 127 233
imp 234 8
imp 235 8
all 236
imp 237 8
imp 238 8
all 239
imp 240 8
v n8
= 129 242
imp 243 8
all 244
imp 245 8
imp 246 170
all 247
all 248
s 70
+ 250 4
s 6
* 252 13
s 253
= 251 254
imp 255 8
all 256
imp 257 8
* 4 254
+ 259 70
= 19 260
imp 261 8
all 262
imp 263 8
imp 264 8
imp 258 265
imp 266 8
imp 267 8
imp 249 268
imp 269 8
imp 270 8
imp 127 271
imp 272 8
imp 273 8
all 274
imp 275 8
imp 276 8
all 277
imp 278 8
* 18 6
= 280 19
imp 281 8
imp 279 282
imp 283 8
imp 284 8
imp 241 285
imp 286 8
imp 287 8
imp 204 288
imp 289 8
imp 290 8
imp 112 291
imp 292 8
imp 293 8
all 294
imp 295 8
imp 296 8
all 297
imp 298 8
imp 299 8
all 300
imp 301 8
imp 302 8
all 303
imp 304 8
imp 108 305
imp 306 8
imp 103 307
imp 308 8
= 129 109
imp 310 8
all 311
imp 312 8
v n10
* 2 314
* 13 315
s 316
+ 317 4
= 318 156
imp 319 8
all 320
imp 321 8
+ 161 316
= 84 323
imp 324 8
all 325
imp 326 8
imp 327 8
imp 322 328
imp 329 8
imp 150 330
imp 313 331
all 332
all 333
* 34 13
s 335
= 213 336
imp 337 8
all 338
imp 339 8
* 4 336
+ 341 84
= 19 342
imp 343 8
all 344
imp 345 8
imp 346 8
imp 340 347
imp 348 8
imp 349 8
imp 334 350
imp 351 8
imp 352 8
imp 127 353
imp 354 8
imp 355 8
all 356
imp 357 8
imp 358 8
all 359
imp 360 8
s 3
* 13 362
s 363
+ 364 4
= 365 156
imp 366 8
all 367
imp 368 8
+ 161 363
= 84 370
imp 371 8
all 372
imp 373 8
imp 374 8
imp 369 375
imp 376 8
imp 150 377
imp 246 378
all 379
all 380
imp 381 268
imp 382 8
imp 383 8
imp 127 384
imp 385 8
imp 386 8
all 387
imp 388 8
imp 389 8
all 390
imp 391 8
+ 70 4
* 19 13
= 393 394
imp 395 8
all 396
imp 397 8
imp 392 398
imp 361 399
imp 309 400
imp 97 401
imp 68 402
imp 49 403
imp 11 404
all 405
all 406
all 407
all 408
all 409
all 410"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨by decide, by decide, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ h => nomatch h))
end BertrandUpperFormal
#print axioms BertrandUpperFormal.fullDerivation
#print axioms BertrandUpperFormal.fullTargetExact
#print axioms BertrandUpperFormal.fullPA
#print axioms BertrandUpperFormal.exportedNegative
