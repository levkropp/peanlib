import OddClassIsoFormal
import FullClassIsoFourCyclicLinked_zero
import FullClassIsoFourCyclicLinked_fixed
import FullClassIsoFourCyclicLinked_three8
import FullClassIsoFourCyclicLinked_generic
import FullClassIsoFourCyclicLinked_eight
import FullClassIsoFourCyclicLinked_fourneg
import FullClassIsoFourCyclicLinked_terminal
import FullClassIsoFullClassLinked_double
import FullClassIsoFullClassLinked_forward
import FullClassIsoFullClassLinked_backward
import FullClassIsoFullClassLinked_terminal
namespace Peanlib.FullClassIsoFormal
open PrimitiveRootPA.Peanis
noncomputable section
set_option maxHeartbeats 512000000
set_option maxRecDepth 32768
open Peanlib.PrimitiveRootIsoPrimitiveRootFormal (dropPremises)
def target_generic : Form := dropPremises 2 FullClassIsoFourCyclicLinked_generic.target
def target_eight : Form := dropPremises 2 FullClassIsoFourCyclicLinked_eight.target
def target_fourneg : Form := dropPremises 2 FullClassIsoFourCyclicLinked_fourneg.target
def target_fourclass : Form := dropPremises 3 FullClassIsoFourCyclicLinked_terminal.target
def target_forward : Form := dropPremises 3 FullClassIsoFullClassLinked_forward.target
def target_backward : Form := dropPremises 3 FullClassIsoFullClassLinked_backward.target
def fullTarget : Form := dropPremises 2 FullClassIsoFullClassLinked_terminal.target
def expectedFullTarget : Form := primitive_root_pa_table% "v n0
z
= 0 1
v n3
v n2
* 3 4
= 5 1
v n1
* 7 0
= 8 1
* 3 7
* 4 0
+ 10 11
+ 12 1
* 4 7
* 3 0
+ 14 15
s 1
+ 16 17
= 13 18
s 7
+ 20 0
s 17
= 21 22
bot
imp 23 24
all 25
imp 26 24
v n4
+ 28 1
+ 3 17
= 29 30
imp 31 24
imp 2 32
imp 33 24
imp 34 24
= 0 17
+ 28 17
+ 3 1
= 37 38
imp 39 24
imp 36 40
imp 41 24
imp 35 42
imp 43 24
imp 27 44
imp 45 24
imp 46 24
all 47
imp 48 24
imp 19 49
imp 9 50
imp 6 51
all 52
all 53
all 54
all 55
imp 56 24
imp 2 57
imp 58 24
imp 59 24
imp 2 24
s 4
+ 62 0
= 63 3
imp 64 24
all 65
imp 66 24
= 21 3
imp 68 24
all 69
imp 70 24
* 28 7
+ 5 72
* 28 0
+ 17 74
= 73 75
imp 76 24
all 77
imp 78 24
imp 79 24
all 80
imp 81 24
imp 82 24
imp 71 83
imp 84 24
imp 85 24
imp 67 86
imp 87 24
v n5
= 63 89
imp 90 24
all 91
imp 92 24
= 21 89
imp 94 24
all 95
imp 96 24
v n6
* 98 7
+ 5 99
* 98 0
+ 17 101
= 100 102
imp 103 24
all 104
imp 105 24
imp 106 24
all 107
imp 108 24
imp 109 24
imp 97 110
imp 111 24
imp 112 24
imp 93 113
imp 114 24
+ 22 0
* 17 7
s 117
= 116 118
imp 119 24
all 120
imp 121 24
* 0 118
+ 123 17
= 4 124
imp 125 24
all 126
imp 127 24
imp 128 24
imp 122 129
imp 130 24
= 63 98
imp 132 24
all 133
imp 134 24
* 62 3
s 136
= 21 137
imp 138 24
all 139
imp 140 24
* 0 137
+ 142 7
= 28 143
imp 144 24
all 145
imp 146 24
imp 147 24
imp 141 148
imp 149 24
v n10
* 7 151
s 152
+ 153 0
s 62
* 155 3
s 156
= 154 157
imp 158 24
all 159
imp 160 24
* 0 157
+ 162 152
= 28 163
imp 164 24
all 165
imp 166 24
imp 167 24
imp 161 168
imp 169 24
imp 150 170
imp 135 171
all 172
all 173
s 3
+ 175 0
s 28
* 177 7
s 178
= 176 179
imp 180 24
all 181
imp 182 24
* 0 179
+ 184 3
= 4 185
imp 186 24
all 187
imp 188 24
imp 189 24
imp 183 190
imp 191 24
imp 192 24
imp 174 193
imp 194 24
imp 195 24
imp 131 196
imp 197 24
imp 198 24
all 199
imp 200 24
imp 201 24
all 202
imp 203 24
v n8
* 205 7
+ 4 206
* 205 0
+ 89 208
= 207 209
imp 210 24
all 211
imp 212 24
imp 213 24
all 214
imp 215 24
imp 216 24
imp 204 217
imp 218 24
imp 219 24
v n9
* 7 221
s 222
+ 223 0
= 224 157
imp 225 24
all 226
imp 227 24
+ 162 222
= 28 229
imp 230 24
all 231
imp 232 24
imp 233 24
imp 228 234
imp 235 24
imp 150 236
imp 135 237
all 238
all 239
imp 240 193
imp 241 24
imp 242 24
imp 131 243
imp 244 24
imp 245 24
all 246
imp 247 24
imp 248 24
all 249
imp 250 24
imp 251 217
imp 252 24
imp 220 253
imp 254 24
all 255
imp 256 24
imp 257 24
all 258
imp 259 24
imp 115 260
all 261
all 262
imp 263 24
imp 88 264
imp 265 24
imp 266 24
all 267
imp 268 24
imp 269 24
all 270
imp 271 24
imp 272 24
imp 61 273
imp 274 24
imp 60 275
imp 36 24
= 0 22
imp 278 24
s 22
s 280
= 0 281
imp 282 24
= 116 3
imp 284 24
all 285
imp 286 24
= 8 28
imp 288 24
all 289
imp 290 24
= 0 3
imp 277 292
imp 291 293
all 294
imp 295 24
imp 287 296
imp 297 24
* 22 0
+ 299 17
= 3 300
imp 301 24
all 302
imp 303 24
+ 17 0
= 305 4
imp 306 24
all 307
imp 308 24
v n7
* 7 310
s 311
+ 312 0
= 313 157
imp 314 24
all 315
imp 316 24
+ 162 311
= 28 318
imp 319 24
all 320
imp 321 24
imp 322 24
imp 317 323
imp 324 24
imp 150 325
imp 135 326
all 327
all 328
imp 329 193
imp 330 24
imp 331 24
imp 131 332
imp 333 24
imp 334 24
all 335
imp 336 24
imp 337 24
all 338
imp 339 24
= 3 0
imp 341 24
= 3 299
imp 342 343
imp 344 24
imp 340 345
imp 346 24
imp 347 24
imp 309 348
imp 349 24
imp 350 24
imp 304 351
imp 352 24
imp 353 24
imp 298 354
imp 355 24
imp 356 24
all 357
imp 358 24
imp 359 24
all 360
imp 361 24
imp 362 24
all 363
imp 364 24
imp 283 365
imp 279 366
imp 277 367
imp 61 368
imp 276 369
imp 369 276
imp 371 24
imp 370 372
imp 373 24
+ 3 0
= 375 28
imp 376 24
all 377
imp 378 24
+ 4 0
= 380 28
imp 381 24
all 382
imp 383 24
imp 384 357
imp 385 24
imp 386 24
imp 379 387
imp 388 24
imp 389 24
all 390
imp 391 24
imp 392 24
all 393
imp 394 24
imp 395 24
all 396
imp 397 24
imp 283 398
imp 279 399
imp 277 400
imp 61 401
imp 276 402
imp 403 24
imp 374 404
imp 405 24
all 406"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem derive_generic : Derives .pa [] target_generic := (Derives.app rfl (Derives.app rfl FullClassIsoFourCyclicLinked_generic.paProof.2.2 Peanlib.OddClassIsoFormal.derive_unit) OddClassIsoCompositeLinked_uniq.paProof.2.2)
theorem derive_eight : Derives .pa [] target_eight := (Derives.app rfl (Derives.app rfl FullClassIsoFourCyclicLinked_eight.paProof.2.2 derive_generic) FullClassIsoFourCyclicLinked_three8.paProof.2.2)
theorem derive_fourneg : Derives .pa [] target_fourneg := (Derives.app rfl (Derives.app rfl FullClassIsoFourCyclicLinked_fourneg.paProof.2.2 Peanlib.OddClassIsoFormal.derive_strong) derive_eight)
theorem derive_fourclass : Derives .pa [] target_fourclass := (Derives.app rfl (Derives.app rfl (Derives.app rfl FullClassIsoFourCyclicLinked_terminal.paProof.2.2 FullClassIsoFourCyclicLinked_zero.paProof.2.2) FullClassIsoFourCyclicLinked_fixed.paProof.2.2) derive_fourneg)
theorem derive_forward : Derives .pa [] target_forward := (Derives.app rfl (Derives.app rfl (Derives.app rfl FullClassIsoFullClassLinked_forward.paProof.2.2 Peanlib.OddClassIsoFormal.fullDerivation) derive_fourclass) FullClassIsoFullClassLinked_double.paProof.2.2)
theorem derive_backward : Derives .pa [] target_backward := (Derives.app rfl (Derives.app rfl (Derives.app rfl FullClassIsoFullClassLinked_backward.paProof.2.2 Peanlib.OddClassIsoFormal.fullDerivation) derive_fourclass) FullClassIsoFullClassLinked_double.paProof.2.2)
theorem fullDerivation : Derives .pa [] fullTarget := (Derives.app rfl (Derives.app rfl FullClassIsoFullClassLinked_terminal.paProof.2.2 derive_forward) derive_backward)
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget := ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : (∀ n0 : Nat, ((((((((((n0 = 0) → ((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n1 * n2) = 0) → (((n3 * n4) = 0) → (((((n1 * n3) + (n2 * n4)) + 0) = (((n2 * n3) + (n1 * n4)) + (Nat.succ 0))) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((((n5 = 0) → (((n1 + 0) = (n2 + (Nat.succ 0))) → False)) → False) → False) → (((n5 = (Nat.succ 0)) → (((n1 + (Nat.succ 0)) = (n2 + 0)) → False)) → False)) → False)) → False) → False)) → False)))))))) → False)) → False) → False) → ((((n0 = 0) → False) → (((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n0) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n4) + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n3 + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n3 + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n0 = 0) → False) → (((n0 = (Nat.succ 0)) → False) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (((n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → (((((∀ n4 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n4) + (Nat.succ 0))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n0 = n3) → False) → (n0 = ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) → (((((n0 = 0) → False) → (((n0 = (Nat.succ 0)) → False) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (((n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → (((((∀ n4 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n4) + (Nat.succ 0))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n0 = n3) → False) → (n0 = ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((n0 = 0) → ((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n1 * n2) = 0) → (((n3 * n4) = 0) → (((((n1 * n3) + (n2 * n4)) + 0) = (((n2 * n3) + (n1 * n4)) + (Nat.succ 0))) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((((n5 = 0) → (((n1 + 0) = (n2 + (Nat.succ 0))) → False)) → False) → False) → (((n5 = (Nat.succ 0)) → (((n1 + (Nat.succ 0)) = (n2 + 0)) → False)) → False)) → False)) → False) → False)) → False)))))))) → False)) → False) → False) → ((((n0 = 0) → False) → (((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n0) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n4) + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n3 + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n3 + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → (((((((n0 = 0) → ((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n1 * n2) = 0) → (((n3 * n4) = 0) → (((((n1 * n3) + (n2 * n4)) + 0) = (((n2 * n3) + (n1 * n4)) + (Nat.succ 0))) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((((n5 = 0) → (((n1 + 0) = (n2 + (Nat.succ 0))) → False)) → False) → False) → (((n5 = (Nat.succ 0)) → (((n1 + (Nat.succ 0)) = (n2 + 0)) → False)) → False)) → False)) → False) → False)) → False)))))))) → False)) → False) → False) → ((((n0 = 0) → False) → (((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n0) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n4) + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n3 + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n3 + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n0 = 0) → False) → (((n0 = (Nat.succ 0)) → False) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (((n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → (((((∀ n4 : Nat, (((n2 + n4) = n0) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → (((((∀ n4 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n4) + (Nat.succ 0))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n0 = n3) → False) → (n0 = ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) → False)) → False)) := (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ m => nomatch m))
end
end Peanlib.FullClassIsoFormal
#print axioms Peanlib.FullClassIsoFormal.fullTargetExact
#print axioms Peanlib.FullClassIsoFormal.derive_generic
#print axioms Peanlib.FullClassIsoFormal.derive_eight
#print axioms Peanlib.FullClassIsoFormal.derive_fourneg
#print axioms Peanlib.FullClassIsoFormal.derive_fourclass
#print axioms Peanlib.FullClassIsoFormal.derive_forward
#print axioms Peanlib.FullClassIsoFormal.derive_backward
#print axioms Peanlib.FullClassIsoFormal.fullDerivation
#print axioms Peanlib.FullClassIsoFormal.fullPA
#print axioms Peanlib.FullClassIsoFormal.exportedNegative
