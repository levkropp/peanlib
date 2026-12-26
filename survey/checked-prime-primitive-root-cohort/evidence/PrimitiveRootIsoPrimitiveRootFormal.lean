import PrimitiveRootIsoReplay
import PrimitiveRootIsoPrimitiveEulerLinked
import PrimitiveRootIsoPrimitiveUnityLinked
import PrimitiveRootIsoPrimitiveOrdersLinked
import PrimitiveRootIsoPrimitiveLucasLinked
import PrimitiveRootIsoPrimitiveFLTLinked
import PrimitiveRootIsoPrimitivePPLinked
import PrimitiveRootIsoPrimitiveAllLinked
import PrimitiveRootIsoPrimitiveReachLinked
namespace Peanlib.PrimitiveRootIsoPrimitiveRootFormal
open PrimitiveRootPA.Peanis
noncomputable section
set_option maxHeartbeats 512000000
set_option maxRecDepth 32768
def implicationBody : Form → Form :=
  Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot)
    (fun _ b _ _ => b) (fun _ _ => .bot) (fun _ _ => .bot)
def dropPremises (n : Nat) : Form → Form :=
  Nat.rec (motive := fun _ => Form → Form) (fun p => p)
    (fun _ rec p => rec (implicationBody p)) n
def fltTarget : Form := dropPremises 1 PrimitiveRootIsoPrimitiveFLTLinked.target
def ppTarget : Form := dropPremises 3 PrimitiveRootIsoPrimitivePPLinked.target
def allTarget : Form := dropPremises 2 PrimitiveRootIsoPrimitiveAllLinked.target
def fullTarget : Form := dropPremises 3 PrimitiveRootIsoReplay.target
def expectedFullTarget : Form := primitive_root_pa_table% "z
s 0
s 1
v n0
+ 2 3
v n1
s 5
= 4 6
bot
imp 7 8
all 9
imp 10 8
* 5 3
v n2
s 13
= 12 14
imp 15 8
all 16
imp 17 8
= 3 1
imp 19 8
= 3 6
imp 20 21
imp 18 22
all 23
imp 24 8
imp 11 25
imp 26 8
+ 1 3
= 28 5
imp 29 8
all 30
imp 31 8
+ 6 3
= 33 14
imp 34 8
all 35
imp 36 8
* 1 5
s 38
= 4 39
imp 40 8
all 41
imp 42 8
* 3 39
+ 44 1
= 13 45
imp 46 8
all 47
imp 48 8
imp 49 8
imp 43 50
imp 51 8
+ 14 3
v n7
= 53 54
imp 55 8
all 56
imp 57 8
v n3
* 14 59
s 60
= 33 61
imp 62 8
all 63
imp 64 8
v n4
* 3 61
+ 67 5
= 66 68
imp 69 8
all 70
imp 71 8
imp 72 8
imp 65 73
imp 74 8
v n6
* 5 76
s 77
+ 78 3
s 14
* 80 59
s 81
= 79 82
imp 83 8
all 84
imp 85 8
* 3 82
+ 87 77
= 66 88
imp 89 8
all 90
imp 91 8
imp 92 8
imp 86 93
imp 94 8
imp 75 95
imp 58 96
all 97
all 98
s 59
+ 100 3
v n5
s 102
* 103 5
s 104
= 101 105
imp 106 8
all 107
imp 108 8
* 3 105
+ 110 59
= 13 111
imp 112 8
all 113
imp 114 8
imp 115 8
imp 109 116
imp 117 8
imp 118 8
imp 99 119
imp 120 8
imp 121 8
imp 52 122
imp 123 8
imp 124 8
all 125
imp 126 8
imp 127 8
all 128
imp 129 8
s 66
* 131 5
+ 13 132
* 131 3
+ 1 134
= 133 135
imp 136 8
all 137
imp 138 8
imp 139 8
all 140
imp 141 8
imp 142 8
imp 130 143
imp 144 8
imp 145 8
all 146
imp 147 8
= 4 59
imp 149 8
all 150
imp 151 8
= 12 66
imp 153 8
all 154
imp 155 8
= 3 59
imp 20 157
imp 156 158
all 159
imp 160 8
imp 152 161
imp 162 8
* 59 3
= 164 102
imp 165 8
all 166
imp 167 8
= 13 0
= 5 0
imp 169 170
= 28 59
imp 172 8
all 173
imp 174 8
= 33 66
imp 176 8
all 177
imp 178 8
* 59 13
+ 180 3
= 181 102
imp 182 8
imp 179 183
imp 184 8
imp 185 8
all 186
imp 187 8
imp 175 188
imp 189 8
imp 171 190
imp 191 8
= 53 76
imp 193 8
all 194
imp 195 8
v n8
* 5 197
s 198
+ 199 3
= 200 82
imp 201 8
all 202
imp 203 8
+ 87 198
= 66 205
imp 206 8
all 207
imp 208 8
imp 209 8
imp 204 210
imp 211 8
imp 75 212
imp 196 213
all 214
all 215
s 132
= 101 217
imp 218 8
all 219
imp 220 8
* 3 217
+ 222 59
= 13 223
imp 224 8
all 225
imp 226 8
imp 227 8
imp 221 228
imp 229 8
imp 230 8
imp 216 231
imp 232 8
imp 233 8
imp 52 234
imp 235 8
imp 236 8
all 237
imp 238 8
imp 239 8
all 240
imp 241 8
s 76
* 243 5
+ 13 244
* 243 3
+ 1 246
= 245 247
imp 248 8
all 249
imp 250 8
imp 251 8
all 252
imp 253 8
imp 254 8
imp 242 255
imp 192 256
imp 168 257
imp 163 258
all 259
all 260
all 261
= 33 100
imp 263 8
all 264
imp 265 8
= 53 102
imp 267 8
all 268
imp 269 8
+ 66 246
= 245 271
imp 272 8
all 273
imp 274 8
imp 275 8
all 276
imp 277 8
imp 278 8
imp 242 279
imp 280 8
imp 281 8
imp 270 282
imp 283 8
imp 284 8
all 285
imp 286 8
imp 287 8
all 288
imp 289 8
imp 266 290
imp 32 291
all 292
imp 293 8
imp 262 294
imp 295 8
imp 296 8
imp 148 297
imp 298 8
imp 299 8
imp 37 300
imp 301 8
imp 302 8
imp 32 303
imp 304 8
imp 305 8
all 306
imp 307 8
imp 27 308
all 309
s 3
= 13 311
* 5 54
s 313
+ 314 3
= 315 82
imp 316 8
all 317
imp 318 8
+ 87 313
= 66 320
imp 321 8
all 322
imp 323 8
imp 324 8
imp 319 325
imp 326 8
imp 75 327
imp 196 328
all 329
all 330
imp 331 231
imp 332 8
imp 333 8
imp 52 334
imp 335 8
imp 336 8
all 337
imp 338 8
imp 339 8
all 340
imp 341 8
* 102 5
+ 13 343
* 102 3
+ 1 345
= 344 346
imp 347 8
all 348
imp 349 8
imp 350 8
all 351
imp 352 8
imp 353 8
imp 342 354
imp 355 8
imp 356 8
all 357
imp 358 8
= 164 66
imp 360 8
all 361
imp 362 8
= 181 66
imp 364 8
imp 179 365
imp 366 8
imp 367 8
all 368
imp 369 8
imp 175 370
imp 371 8
imp 171 372
imp 373 8
v n9
* 5 375
s 376
+ 377 3
= 378 82
imp 379 8
all 380
imp 381 8
+ 87 376
= 66 383
imp 384 8
all 385
imp 386 8
imp 387 8
imp 382 388
imp 389 8
imp 75 390
imp 196 391
all 392
all 393
imp 394 231
imp 395 8
imp 396 8
imp 52 397
imp 398 8
imp 399 8
all 400
imp 401 8
imp 402 8
all 403
imp 404 8
* 54 5
+ 13 406
* 54 3
+ 1 408
= 407 409
imp 410 8
all 411
imp 412 8
imp 413 8
all 414
imp 415 8
imp 416 8
imp 405 417
imp 374 418
imp 363 419
imp 163 420
all 421
all 422
all 423
imp 424 163
imp 359 425
imp 32 426
imp 312 427
all 428
all 429
all 430
imp 431 8
imp 310 432
imp 433 8"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fltDerivation : Derives .pa [] fltTarget :=
  Derives.app rfl PrimitiveRootIsoPrimitiveFLTLinked.paProof.2.2 PrimitiveRootIsoPrimitiveEulerLinked.paProof.2.2
theorem ppDerivation : Derives .pa [] ppTarget :=
  Derives.app rfl (Derives.app rfl (Derives.app rfl PrimitiveRootIsoPrimitivePPLinked.paProof.2.2 PrimitiveRootIsoPrimitiveUnityLinked.paProof.2.2) fltDerivation) PrimitiveRootIsoPrimitiveOrdersLinked.paProof.2.2
theorem allDerivation : Derives .pa [] allTarget :=
  Derives.app rfl (Derives.app rfl PrimitiveRootIsoPrimitiveAllLinked.paProof.2.2 ppDerivation) PrimitiveRootIsoPrimitiveOrdersLinked.paProof.2.2
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app rfl (Derives.app rfl (Derives.app rfl PrimitiveRootIsoReplay.paProof.2.2 allDerivation) PrimitiveRootIsoPrimitiveReachLinked.paProof.2.2) PrimitiveRootIsoPrimitiveLucasLinked.paProof.2.2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : (((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ n0)) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = (Nat.succ n0)) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = (Nat.succ n0))))) → False)) → False) → ((∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ n0)) → False)) → False) → (((((∀ n2 : Nat, (((((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((n2 + ((Nat.succ n0) * n3)) = ((Nat.succ 0) + ((Nat.succ n0) * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2)))) → False)) → False) → (((∀ n5 : Nat, (((n2 * n5) = n0) → False)) → False) → (((((n2 = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n2) → False)) → False) → ((((n2 * n3) + n5) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + ((Nat.succ n0) * n5)) = ((Nat.succ 0) + ((Nat.succ n0) * n6))) → False)) → False) → False)) → False) → False)))))))) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ n0)) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n0) → False)) → False) → (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + ((Nat.succ n0) * n5)) = (n2 + ((Nat.succ n0) * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n0 = (Nat.succ n2)) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n0 * n4)) = ((Nat.succ 0) + (n0 * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n3) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n3) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n3)))) → False)) → False) → (((∀ n6 : Nat, (((n3 * n6) = n2) → False)) → False) → (((((n3 = 0) → (n4 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n3) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n3) → False)) → False) → ((((n3 * n4) + n6) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)))))))) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False)))))))) → False)) → False) :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ m => nomatch m))
end
end Peanlib.PrimitiveRootIsoPrimitiveRootFormal
#print axioms Peanlib.PrimitiveRootIsoPrimitiveRootFormal.fullTargetExact
#print axioms Peanlib.PrimitiveRootIsoPrimitiveRootFormal.fltDerivation
#print axioms Peanlib.PrimitiveRootIsoPrimitiveRootFormal.ppDerivation
#print axioms Peanlib.PrimitiveRootIsoPrimitiveRootFormal.allDerivation
#print axioms Peanlib.PrimitiveRootIsoPrimitiveRootFormal.fullDerivation
#print axioms Peanlib.PrimitiveRootIsoPrimitiveRootFormal.fullPA
#print axioms Peanlib.PrimitiveRootIsoPrimitiveRootFormal.exportedNegative
