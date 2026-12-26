import PrimitiveRootFormal
import PrimePowerLinked_unique
import PrimePowerLinked_pascal
import PrimePowerLinked_choose
import PrimePowerLinked_term
import PrimePowerLinked_prefix
import PrimePowerLinked_power
import PrimePowerLinked_lift
import PrimePowerLinked_order
import PrimePowerLinked_totientprime
import PrimePowerLinked_countdvd
import PrimePowerLinked_countmultiple
import PrimePowerLinked_totientval
import PrimePowerLinked_ordnosmall
import PrimePowerLinked_cpower
import PrimePowerLinked_totient
import CarmOddLinked
namespace Peanlib.CarmOddFormal
open Peanis
noncomputable section
set_option maxHeartbeats 512000000
set_option maxRecDepth 32768
open Peanlib.PrimitiveRootFormal (dropPremises)
def target_pascal : Form := dropPremises 1 PrimePowerLinked_pascal.target
def target_choose : Form := dropPremises 2 PrimePowerLinked_choose.target
def target_term : Form := dropPremises 1 PrimePowerLinked_term.target
def target_prefix : Form := dropPremises 1 PrimePowerLinked_prefix.target
def target_power : Form := dropPremises 1 PrimePowerLinked_power.target
def target_lift : Form := dropPremises 1 PrimePowerLinked_lift.target
def target_order : Form := dropPremises 2 PrimePowerLinked_order.target
def target_totientval : Form := dropPremises 3 PrimePowerLinked_totientval.target
def target_totient : Form := dropPremises 7 PrimePowerLinked_totient.target
theorem derive_pascal : Derives .pa [] target_pascal := (Derives.app rfl PrimePowerLinked_pascal.paProof.2.2 PrimePowerLinked_unique.paProof.2.2)
theorem derive_choose : Derives .pa [] target_choose := (Derives.app rfl (Derives.app rfl PrimePowerLinked_choose.paProof.2.2 derive_pascal) PrimePowerLinked_unique.paProof.2.2)
theorem derive_term : Derives .pa [] target_term := (Derives.app rfl PrimePowerLinked_term.paProof.2.2 derive_choose)
theorem derive_prefix : Derives .pa [] target_prefix := (Derives.app rfl PrimePowerLinked_prefix.paProof.2.2 derive_term)
theorem derive_power : Derives .pa [] target_power := (Derives.app rfl PrimePowerLinked_power.paProof.2.2 derive_prefix)
theorem derive_lift : Derives .pa [] target_lift := (Derives.app rfl PrimePowerLinked_lift.paProof.2.2 derive_power)
theorem derive_order : Derives .pa [] target_order := (Derives.app rfl (Derives.app rfl PrimePowerLinked_order.paProof.2.2 derive_lift) PrimitiveOrdersLinked.paProof.2.2)
theorem derive_totientval : Derives .pa [] target_totientval := (Derives.app rfl (Derives.app rfl (Derives.app rfl PrimePowerLinked_totientval.paProof.2.2 PrimePowerLinked_totientprime.paProof.2.2) PrimePowerLinked_countdvd.paProof.2.2) PrimePowerLinked_countmultiple.paProof.2.2)
theorem derive_totient : Derives .pa [] target_totient := (Derives.app rfl (Derives.app rfl (Derives.app rfl (Derives.app rfl (Derives.app rfl (Derives.app rfl (Derives.app rfl PrimePowerLinked_totient.paProof.2.2 Peanlib.PrimitiveRootFormal.fullDerivation) PrimitiveEulerLinked.paProof.2.2) derive_order) PrimitiveOrdersLinked.paProof.2.2) derive_totientval) PrimePowerLinked_ordnosmall.paProof.2.2) PrimePowerLinked_cpower.paProof.2.2)
def fullTarget : Form := dropPremises 4 CarmOddLinked.target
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
z
s 82
s 83
+ 84 2
v n5
= 85 86
imp 87 10
all 88
imp 89 10
* 6 2
= 91 26
imp 92 10
all 93
imp 94 10
= 2 83
imp 96 10
= 2 86
imp 97 98
imp 95 99
all 100
imp 101 10
imp 90 102
imp 103 10
= 4 84
imp 105 10
* 83 6
s 107
= 85 108
imp 109 10
all 110
imp 111 10
* 2 108
+ 113 83
= 14 114
imp 115 10
all 116
imp 117 10
imp 118 10
imp 112 119
imp 120 10
= 25 40
imp 122 10
all 123
imp 124 10
v n9
* 6 126
s 127
+ 128 2
s 24
* 130 0
s 131
= 129 132
imp 133 10
all 134
imp 135 10
* 2 132
+ 137 127
= 4 138
imp 139 10
all 140
imp 141 10
imp 142 10
imp 136 143
imp 144 10
imp 64 145
imp 125 146
all 147
all 148
s 86
+ 150 2
s 26
* 152 6
s 153
= 151 154
imp 155 10
all 156
imp 157 10
* 2 154
+ 159 86
= 14 160
imp 161 10
all 162
imp 163 10
imp 164 10
imp 158 165
imp 166 10
imp 167 10
imp 149 168
imp 169 10
imp 170 10
imp 121 171
imp 172 10
imp 173 10
all 174
imp 175 10
imp 176 10
all 177
imp 178 10
= 14 82
= 6 82
imp 180 181
+ 83 2
= 183 0
imp 184 10
all 185
imp 186 10
= 183 14
imp 188 10
all 189
imp 190 10
= 91 0
imp 192 10
all 193
imp 194 10
imp 195 96
imp 95 196
all 197
* 6 26
s 199
+ 200 2
= 201 132
imp 202 10
all 203
imp 204 10
+ 137 199
= 4 206
imp 207 10
all 208
imp 209 10
imp 210 10
imp 205 211
imp 212 10
imp 64 213
imp 125 214
all 215
all 216
= 3 154
imp 218 10
all 219
imp 220 10
+ 159 0
= 14 222
imp 223 10
all 224
imp 225 10
imp 226 10
imp 221 227
imp 228 10
imp 229 10
imp 217 230
imp 231 10
imp 232 10
imp 121 233
imp 234 10
imp 235 10
all 236
imp 237 10
imp 238 10
all 239
imp 240 10
* 26 6
+ 14 242
* 26 2
+ 83 244
= 243 245
imp 246 10
all 247
imp 248 10
imp 249 10
all 250
imp 251 10
imp 241 252
imp 198 253
all 254
all 255
imp 256 10
imp 191 257
imp 258 10
= 183 6
imp 260 10
all 261
imp 262 10
= 91 33
imp 264 10
all 265
imp 266 10
imp 267 196
all 268
= 25 33
imp 270 10
all 271
imp 272 10
imp 273 214
all 274
all 275
* 150 6
s 277
= 3 278
imp 279 10
all 280
imp 281 10
* 2 278
+ 283 0
= 14 284
imp 285 10
all 286
imp 287 10
imp 288 10
imp 282 289
imp 290 10
imp 291 10
imp 276 292
imp 293 10
imp 294 10
imp 121 295
imp 296 10
imp 297 10
all 298
imp 299 10
imp 300 10
all 301
imp 302 10
* 33 6
+ 14 304
* 33 2
+ 83 306
= 305 307
imp 308 10
all 309
imp 310 10
imp 311 10
all 312
imp 313 10
imp 303 314
imp 269 315
all 316
all 317
imp 318 10
imp 263 319
imp 320 10
+ 0 2
= 322 6
imp 323 10
all 324
imp 325 10
imp 321 326
all 327
imp 328 10
imp 259 329
imp 330 10
imp 187 331
imp 332 10
imp 182 333
imp 334 10
= 183 108
imp 336 10
all 337
imp 338 10
+ 113 82
= 14 340
imp 341 10
all 342
imp 343 10
imp 344 10
imp 339 345
imp 346 10
= 91 40
imp 348 10
all 349
imp 350 10
imp 351 196
all 352
s 31
+ 354 2
= 355 132
imp 356 10
all 357
imp 358 10
+ 137 31
= 4 360
imp 361 10
all 362
imp 363 10
imp 364 10
imp 359 365
imp 366 10
imp 353 367
imp 353 10
= 32 132
imp 370 10
all 371
imp 372 10
+ 137 6
= 4 374
imp 375 10
all 376
imp 377 10
imp 378 10
imp 373 379
imp 380 10
imp 369 381
imp 382 10
imp 368 383
imp 384 10
imp 64 385
imp 273 386
all 387
all 388
imp 389 292
imp 390 10
imp 391 10
imp 347 392
imp 393 10
imp 394 10
all 395
imp 396 10
imp 397 10
all 398
imp 399 10
= 6 2
imp 400 401
imp 335 402
imp 179 403
imp 106 404
imp 104 405
all 406
all 407
all 408
all 409
all 410
imp 411 10
imp 81 412
imp 413 10"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app rfl (Derives.app rfl (Derives.app rfl (Derives.app rfl CarmOddLinked.paProof.2.2 derive_totient) derive_totientval) PrimePowerLinked_cpower.paProof.2.2) PrimitiveEulerLinked.paProof.2.2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : (Peanis.negative fullTarget).denote Peanis.emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ mem => nomatch mem))
end
end Peanlib.CarmOddFormal
#print axioms Peanlib.CarmOddFormal.fullTargetExact
#print axioms Peanlib.CarmOddFormal.fullDerivation
#print axioms Peanlib.CarmOddFormal.fullPA
#print axioms Peanlib.CarmOddFormal.exportedNegative
