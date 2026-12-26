import PrimitiveHistory
import PrimitiveGrowth
import PrimitivePrimepower
import PrimitiveOrder
import PrimitivePeriodexcludes
import PrimitivePerioddiff
import Replay
import PrimitiveLeafvaluation
import PrimitiveValmul
import PrimitiveCellunique
import PrimitiveProjbase
import PrimitiveProjstep
import PrimitiveProjpos
import PrimitiveProjscalebase
import PrimitiveProjscalestep
import PrimitiveProjscale
import PrimitiveScale
import PrimitiveCancelatq
import PrimitiveCancelafterq
import PrimitiveCancelbase
import PrimitiveCancelstep
import PrimitiveCancel
import PrimitiveFactorperiod
import PrimitiveFactorization
import PrimitiveExistence
import PrimitiveBounded
import PrimitiveTerminal
open Peanis
namespace PrimitiveFormal
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384

noncomputable def implicationBody : Form → Form :=
  Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot)
    (fun _ b _ _ => b) (fun _ _ => .bot) (fun _ _ => .bot)
noncomputable def discharge (n : Nat) : Form → Form :=
  Nat.rec (motive := fun _ => Form → Form) (fun p => p)
    (fun _ rec p => rec (implicationBody p)) n

noncomputable def productboundsTarget : Form := discharge 1 Replay.target
theorem productboundsDerivation : Derives .pa [] productboundsTarget :=
  Derives.app (by rfl) (Replay.paProof.2.2) (PrimitiveHistory.paProof.2.2)
noncomputable def leafvaluationTarget : Form := discharge 2 PrimitiveLeafvaluation.target
theorem leafvaluationDerivation : Derives .pa [] leafvaluationTarget :=
  Derives.app (by rfl) (Derives.app (by rfl) (PrimitiveLeafvaluation.paProof.2.2) (PrimitivePerioddiff.paProof.2.2)) (PrimitivePrimepower.paProof.2.2)
noncomputable def projbaseTarget : Form := discharge 1 PrimitiveProjbase.target
theorem projbaseDerivation : Derives .pa [] projbaseTarget :=
  Derives.app (by rfl) (PrimitiveProjbase.paProof.2.2) (PrimitiveHistory.paProof.2.2)
noncomputable def projstepTarget : Form := discharge 1 PrimitiveProjstep.target
theorem projstepDerivation : Derives .pa [] projstepTarget :=
  Derives.app (by rfl) (PrimitiveProjstep.paProof.2.2) (PrimitiveHistory.paProof.2.2)
noncomputable def projposTarget : Form := discharge 3 PrimitiveProjpos.target
theorem projposDerivation : Derives .pa [] projposTarget :=
  Derives.app (by rfl) (Derives.app (by rfl) (Derives.app (by rfl) (PrimitiveProjpos.paProof.2.2) (PrimitiveHistory.paProof.2.2)) (PrimitiveCellunique.paProof.2.2)) (productboundsDerivation)
noncomputable def projscalebaseTarget : Form := discharge 2 PrimitiveProjscalebase.target
theorem projscalebaseDerivation : Derives .pa [] projscalebaseTarget :=
  Derives.app (by rfl) (Derives.app (by rfl) (PrimitiveProjscalebase.paProof.2.2) (projbaseDerivation)) (leafvaluationDerivation)
noncomputable def projscalestepTarget : Form := discharge 3 PrimitiveProjscalestep.target
theorem projscalestepDerivation : Derives .pa [] projscalestepTarget :=
  Derives.app (by rfl) (Derives.app (by rfl) (Derives.app (by rfl) (PrimitiveProjscalestep.paProof.2.2) (projstepDerivation)) (projposDerivation)) (PrimitiveValmul.paProof.2.2)
noncomputable def projscaleTarget : Form := discharge 2 PrimitiveProjscale.target
theorem projscaleDerivation : Derives .pa [] projscaleTarget :=
  Derives.app (by rfl) (Derives.app (by rfl) (PrimitiveProjscale.paProof.2.2) (projscalebaseDerivation)) (projscalestepDerivation)
noncomputable def scaleTarget : Form := discharge 1 PrimitiveScale.target
theorem scaleDerivation : Derives .pa [] scaleTarget :=
  Derives.app (by rfl) (PrimitiveScale.paProof.2.2) (projscaleDerivation)
noncomputable def cancelatqTarget : Form := discharge 3 PrimitiveCancelatq.target
theorem cancelatqDerivation : Derives .pa [] cancelatqTarget :=
  Derives.app (by rfl) (Derives.app (by rfl) (Derives.app (by rfl) (PrimitiveCancelatq.paProof.2.2) (scaleDerivation)) (productboundsDerivation)) (PrimitiveValmul.paProof.2.2)
noncomputable def cancelafterqTarget : Form := discharge 2 PrimitiveCancelafterq.target
theorem cancelafterqDerivation : Derives .pa [] cancelafterqTarget :=
  Derives.app (by rfl) (Derives.app (by rfl) (PrimitiveCancelafterq.paProof.2.2) (productboundsDerivation)) (PrimitiveValmul.paProof.2.2)
noncomputable def cancelstepTarget : Form := discharge 3 PrimitiveCancelstep.target
theorem cancelstepDerivation : Derives .pa [] cancelstepTarget :=
  Derives.app (by rfl) (Derives.app (by rfl) (Derives.app (by rfl) (PrimitiveCancelstep.paProof.2.2) (PrimitiveHistory.paProof.2.2)) (cancelafterqDerivation)) (cancelatqDerivation)
noncomputable def cancelTarget : Form := discharge 2 PrimitiveCancel.target
theorem cancelDerivation : Derives .pa [] cancelTarget :=
  Derives.app (by rfl) (Derives.app (by rfl) (PrimitiveCancel.paProof.2.2) (PrimitiveCancelbase.paProof.2.2)) (cancelstepDerivation)
noncomputable def factorperiodTarget : Form := discharge 2 PrimitiveFactorperiod.target
theorem factorperiodDerivation : Derives .pa [] factorperiodTarget :=
  Derives.app (by rfl) (Derives.app (by rfl) (PrimitiveFactorperiod.paProof.2.2) (PrimitiveHistory.paProof.2.2)) (PrimitivePerioddiff.paProof.2.2)
noncomputable def existenceTarget : Form := discharge 7 PrimitiveExistence.target
theorem existenceDerivation : Derives .pa [] existenceTarget :=
  Derives.app (by rfl) (Derives.app (by rfl) (Derives.app (by rfl) (Derives.app (by rfl) (Derives.app (by rfl) (Derives.app (by rfl) (Derives.app (by rfl) (PrimitiveExistence.paProof.2.2) (productboundsDerivation)) (PrimitiveGrowth.paProof.2.2)) (PrimitiveFactorization.paProof.2.2)) (factorperiodDerivation)) (cancelDerivation)) (PrimitivePeriodexcludes.paProof.2.2)) (PrimitivePerioddiff.paProof.2.2)
noncomputable def boundedTarget : Form := discharge 3 PrimitiveBounded.target
theorem boundedDerivation : Derives .pa [] boundedTarget :=
  Derives.app (by rfl) (Derives.app (by rfl) (Derives.app (by rfl) (PrimitiveBounded.paProof.2.2) (PrimitiveHistory.paProof.2.2)) (existenceDerivation)) (PrimitiveOrder.paProof.2.2)
noncomputable def fullTarget : Form := discharge 1 PrimitiveTerminal.target
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app (by rfl) (PrimitiveTerminal.paProof.2.2) (boundedDerivation)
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
v n6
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
v n7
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
s 39
* 75 5
s 76
= 74 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 32
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 72 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
imp 102 9
all 103
imp 104 9
all 105
all 106
* 23 5
s 108
+ 109 3
= 110 55
imp 111 9
all 112
imp 113 9
+ 60 108
= 39 115
imp 116 9
all 117
imp 118 9
imp 119 9
imp 114 120
imp 121 9
imp 48 122
imp 29 123
all 124
all 125
imp 126 91
imp 127 9
imp 128 9
imp 22 129
imp 130 9
imp 131 9
all 132
imp 133 9
imp 134 9
all 135
imp 136 9
imp 137 9
all 138
imp 139 9
all 140
+ 1 3
= 142 25
imp 143 9
all 144
imp 145 9
v n9
= 24 147
imp 148 9
all 149
imp 150 9
imp 151 123
all 152
all 153
+ 75 3
s 49
* 156 5
s 157
= 155 158
imp 159 9
all 160
imp 161 9
* 3 158
+ 163 39
= 13 164
imp 165 9
all 166
imp 167 9
imp 168 9
imp 162 169
imp 170 9
imp 171 9
imp 154 172
imp 173 9
imp 174 9
imp 22 175
imp 176 9
imp 177 9
all 178
imp 179 9
imp 180 9
all 181
imp 182 9
v n10
= 24 184
imp 185 9
all 186
imp 187 9
* 5 2
s 189
+ 190 3
= 191 55
imp 192 9
all 193
imp 194 9
+ 60 189
= 39 196
imp 197 9
all 198
imp 199 9
imp 200 9
imp 195 201
imp 202 9
imp 48 203
imp 188 204
all 205
all 206
s 25
+ 208 3
v n8
s 210
* 211 5
s 212
= 209 213
imp 214 9
all 215
imp 216 9
* 3 213
+ 218 25
= 13 219
imp 220 9
all 221
imp 222 9
imp 223 9
imp 217 224
imp 225 9
imp 226 9
imp 207 227
imp 228 9
imp 229 9
imp 22 230
imp 231 9
imp 232 9
all 233
imp 234 9
imp 235 9
all 236
imp 237 9
= 24 210
imp 239 9
all 240
imp 241 9
imp 242 204
all 243
all 244
v n5
s 246
+ 247 3
* 208 5
s 249
= 248 250
imp 251 9
all 252
imp 253 9
* 3 250
+ 255 246
= 13 256
imp 257 9
all 258
imp 259 9
imp 260 9
imp 254 261
imp 262 9
imp 263 9
imp 245 264
imp 265 9
imp 266 9
imp 22 267
imp 268 9
imp 269 9
all 270
imp 271 9
imp 272 9
all 273
imp 274 9
* 184 25
+ 49 1
* 276 277
* 5 278
s 279
+ 280 3
= 281 55
imp 282 9
all 283
imp 284 9
+ 60 279
= 39 286
imp 287 9
all 288
imp 289 9
imp 290 9
imp 285 291
imp 292 9
imp 48 293
imp 188 294
all 295
all 296
+ 32 1
s 298
+ 299 3
= 300 213
imp 301 9
all 302
imp 303 9
+ 218 298
= 13 305
imp 306 9
all 307
imp 308 9
imp 309 9
imp 304 310
imp 311 9
imp 312 9
imp 297 313
imp 314 9
imp 315 9
imp 22 316
imp 317 9
imp 318 9
all 319
imp 320 9
imp 321 9
all 322
imp 323 9
= 4 5
imp 325 9
all 326
imp 327 9
* 5 3
= 329 13
imp 330 9
all 331
imp 332 9
= 3 1
imp 334 9
= 3 5
imp 335 336
imp 333 337
all 338
imp 339 9
imp 328 340
imp 341 9
= 209 5
imp 343 9
all 344
imp 345 9
* 210 5
+ 13 347
* 210 3
+ 1 349
= 348 350
imp 351 9
all 352
imp 353 9
imp 354 9
all 355
imp 356 9
+ 5 3
= 358 13
imp 359 9
all 360
imp 361 9
imp 362 9
imp 357 363
imp 364 9
imp 365 9
imp 346 366
imp 367 9
imp 368 9
imp 342 369
imp 370 9
imp 371 9
all 372
imp 373 9
imp 324 374
imp 275 375
imp 238 376
imp 183 377
imp 146 378
all 379
all 380
all 381
all 382
all 383
all 384
imp 385 9
imp 141 386
imp 387 9
imp 388 9
imp 107 389
imp 390 9"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨by decide, by decide, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ h => nomatch h))
end PrimitiveFormal
#print axioms PrimitiveFormal.productboundsDerivation
#print axioms PrimitiveFormal.leafvaluationDerivation
#print axioms PrimitiveFormal.projbaseDerivation
#print axioms PrimitiveFormal.projstepDerivation
#print axioms PrimitiveFormal.projposDerivation
#print axioms PrimitiveFormal.projscalebaseDerivation
#print axioms PrimitiveFormal.projscalestepDerivation
#print axioms PrimitiveFormal.projscaleDerivation
#print axioms PrimitiveFormal.scaleDerivation
#print axioms PrimitiveFormal.cancelatqDerivation
#print axioms PrimitiveFormal.cancelafterqDerivation
#print axioms PrimitiveFormal.cancelstepDerivation
#print axioms PrimitiveFormal.cancelDerivation
#print axioms PrimitiveFormal.factorperiodDerivation
#print axioms PrimitiveFormal.existenceDerivation
#print axioms PrimitiveFormal.boundedDerivation
#print axioms PrimitiveFormal.fullDerivation
#print axioms PrimitiveFormal.fullTargetExact
#print axioms PrimitiveFormal.fullPA
#print axioms PrimitiveFormal.exportedNegative
