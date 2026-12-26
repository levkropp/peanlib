import Replay
import PellApproxClabelLinked
import PellApproxLboundFormal
namespace Peanlib.PellApproxClabelFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (PellApproxClabelLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n17
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
s 2
* 5 49
s 50
+ 51 3
s 23
* 53 32
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 39 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 48 68
imp 29 69
all 70
all 71
s 32
+ 73 3
v n15
s 75
* 76 5
s 77
= 74 78
imp 79 9
all 80
imp 81 9
* 3 78
+ 83 32
= 13 84
imp 85 9
all 86
imp 87 9
imp 88 9
imp 82 89
imp 90 9
imp 91 9
imp 72 92
imp 93 9
imp 94 9
imp 22 95
imp 96 9
imp 97 9
all 98
imp 99 9
imp 100 9
all 101
imp 102 9
v n5
= 24 104
imp 105 9
all 106
imp 107 9
s 49
v n18
* 109 110
s 109
+ 111 112
* 5 113
s 114
+ 115 3
= 116 55
imp 117 9
all 118
imp 119 9
+ 60 114
= 39 121
imp 122 9
all 123
imp 124 9
imp 125 9
imp 120 126
imp 127 9
imp 48 128
imp 108 129
all 130
all 131
v n13
s 133
+ 134 3
* 73 5
s 136
= 135 137
imp 138 9
all 139
imp 140 9
* 3 137
+ 142 133
= 13 143
imp 144 9
all 145
imp 146 9
imp 147 9
imp 141 148
imp 149 9
imp 150 9
imp 132 151
imp 152 9
imp 153 9
imp 22 154
imp 155 9
imp 156 9
all 157
imp 158 9
imp 159 9
all 160
imp 161 9
imp 162 9
imp 103 163
imp 164 9
imp 165 9
all 166
imp 167 9
s 25
= 24 169
imp 170 9
all 171
imp 172 9
imp 173 69
all 174
all 175
s 76
* 177 5
s 178
= 74 179
imp 180 9
all 181
imp 182 9
* 3 179
+ 184 32
= 13 185
imp 186 9
all 187
imp 188 9
imp 189 9
imp 183 190
imp 191 9
imp 192 9
imp 176 193
imp 194 9
imp 195 9
imp 22 196
imp 197 9
imp 198 9
all 199
imp 200 9
imp 201 9
all 202
imp 203 9
v n12
s 205
+ 206 3
= 207 137
imp 208 9
all 209
imp 210 9
+ 142 205
= 13 212
imp 213 9
all 214
imp 215 9
imp 216 9
imp 211 217
imp 218 9
imp 219 9
imp 132 220
imp 221 9
imp 222 9
imp 22 223
imp 224 9
imp 225 9
all 226
imp 227 9
imp 228 9
all 229
imp 230 9
imp 231 9
imp 204 232
imp 233 9
imp 234 9
all 235
imp 236 9
v n10
s 238
+ 239 3
v n7
= 240 241
imp 242 9
all 243
imp 244 9
+ 241 3
v n9
= 246 247
imp 248 9
all 249
imp 250 9
v n8
+ 252 3
* 133 241
= 253 254
imp 255 9
all 256
imp 257 9
* 104 39
= 259 0
* 241 241
+ 261 39
v n6
* 263 263
* 205 264
+ 265 104
= 262 266
+ 1 3
+ 263 104
= 268 269
imp 270 9
all 271
imp 272 9
s 269
+ 274 3
* 109 133
+ 276 2
= 275 277
imp 278 9
all 279
imp 280 9
imp 281 9
imp 273 282
imp 283 9
imp 284 9
imp 267 285
imp 286 9
imp 287 9
imp 260 288
imp 289 9
s 39
+ 291 3
= 292 269
imp 293 9
all 294
imp 295 9
+ 104 39
* 297 5
+ 298 32
= 299 241
imp 300 9
imp 296 301
imp 302 9
= 74 269
imp 304 9
all 305
imp 306 9
* 297 3
+ 308 13
= 309 263
imp 310 9
imp 307 311
imp 312 9
s 263
+ 314 3
= 315 277
imp 316 9
all 317
imp 318 9
s 104
+ 320 3
= 321 277
imp 322 9
all 323
imp 324 9
= 292 277
imp 326 9
all 327
imp 328 9
= 74 277
imp 330 9
all 331
imp 332 9
* 109 205
+ 334 2
* 335 104
+ 336 39
* 335 337
+ 338 32
* 335 339
+ 340 13
= 238 341
imp 342 9
imp 333 343
imp 344 9
imp 345 9
imp 329 346
imp 347 9
imp 348 9
imp 325 349
imp 350 9
imp 351 9
imp 319 352
imp 353 9
imp 354 9
imp 313 355
imp 356 9
imp 357 9
imp 303 358
imp 359 9
imp 360 9
imp 290 361
imp 362 9
imp 363 9
imp 258 364
imp 365 9
imp 366 9
imp 251 367
imp 368 9
imp 369 9
imp 245 370
imp 371 9
imp 372 9
imp 237 373
imp 374 9
imp 375 9
imp 168 376
imp 377 9
imp 378 9
all 379
imp 380 9
imp 381 9
all 382
imp 383 9
imp 384 9
all 385
imp 386 9
imp 387 9
all 388
imp 389 9
imp 390 9
all 391
imp 392 9
imp 393 9
all 394
imp 395 9
imp 396 9
all 397
imp 398 9
imp 399 9
all 400
imp 401 9
imp 402 9
all 403
imp 404 9
imp 405 9
all 406
imp 407 9
* 109 32
+ 409 2
* 410 410
* 410 411
* 410 412
= 31 413
imp 414 9
all 415
imp 416 9
imp 408 417
all 418
all 419
all 420"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellApproxClabelLinked.target = (.imp Peanlib.PellApproxLboundFormal.fullTarget fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.PellApproxLboundFormal.fullTarget fullTarget) := terminalExact ▸ PellApproxClabelLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.PellApproxLboundFormal.fullTarget)
    Peanlib.PellApproxLboundFormal.fullPA.2.1 h0 Peanlib.PellApproxLboundFormal.fullDerivation
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellApproxClabelFormal
#print axioms Peanlib.PellApproxClabelFormal.fullTargetExact
#print axioms Peanlib.PellApproxClabelFormal.fullDerivation
#print axioms Peanlib.PellApproxClabelFormal.fullPA
#print axioms Peanlib.PellApproxClabelFormal.exportedNegative
