import CarmichaelFormal
import CarmTwoOrder
import CarmTwoProject
import CarmTwoComplete
namespace Peanlib.CarmTwoFormal
open Peanis
noncomputable section
set_option maxHeartbeats 512000000
set_option maxRecDepth 32768
open Peanlib.CarmichaelFormal (implicationBody)
def fullTarget : Form := implicationBody (implicationBody CarmTwoComplete.target)
def expectedFullTarget : Form := peanis_table% "v n4
z
s 1
s 2
= 0 3
bot
imp 4 5
v n0
+ 3 7
v n1
* 2 9
s 10
= 8 11
imp 12 5
all 13
imp 14 5
v n2
* 7 11
+ 17 2
= 16 18
imp 19 5
all 20
imp 21 5
imp 22 5
imp 15 23
imp 24 5
s 16
+ 26 7
v n9
= 27 28
imp 29 5
all 30
imp 31 5
s 9
+ 33 7
v n3
* 26 35
s 36
= 34 37
imp 38 5
all 39
imp 40 5
* 7 37
+ 42 9
= 0 43
imp 44 5
all 45
imp 46 5
imp 47 5
imp 41 48
imp 49 5
* 9 3
s 51
+ 52 7
s 26
* 54 35
s 55
= 53 56
imp 57 5
all 58
imp 59 5
* 7 56
+ 61 51
= 0 62
imp 63 5
all 64
imp 65 5
imp 66 5
imp 60 67
imp 68 5
imp 50 69
imp 32 70
all 71
all 72
v n6
s 74
+ 75 7
v n7
s 77
* 78 9
s 79
= 76 80
imp 81 5
all 82
imp 83 5
* 7 80
+ 85 74
= 16 86
imp 87 5
all 88
imp 89 5
imp 90 5
imp 84 91
imp 92 5
imp 93 5
imp 73 94
imp 95 5
imp 96 5
imp 25 97
imp 98 5
imp 99 5
all 100
imp 101 5
imp 102 5
all 103
imp 104 5
= 35 1
= 16 1
imp 106 107
+ 2 7
= 109 0
imp 110 5
all 111
imp 112 5
= 109 35
imp 114 5
all 115
imp 116 5
* 9 7
= 118 77
imp 119 5
all 120
imp 121 5
= 118 35
imp 123 5
all 124
imp 125 5
= 7 2
imp 126 127
imp 122 128
all 129
* 9 74
s 131
+ 132 7
= 133 56
imp 134 5
all 135
imp 136 5
+ 61 131
= 0 138
imp 139 5
all 140
imp 141 5
imp 142 5
imp 137 143
imp 144 5
imp 50 145
imp 32 146
all 147
all 148
s 35
+ 150 7
= 151 80
imp 152 5
all 153
imp 154 5
+ 85 35
= 16 156
imp 157 5
all 158
imp 159 5
imp 160 5
imp 155 161
imp 162 5
imp 163 5
imp 149 164
imp 165 5
imp 166 5
imp 25 167
imp 168 5
imp 169 5
all 170
imp 171 5
imp 172 5
all 173
imp 174 5
* 77 9
+ 16 176
* 77 7
+ 2 178
= 177 179
imp 180 5
all 181
imp 182 5
imp 183 5
all 184
imp 185 5
imp 175 186
imp 130 187
all 188
all 189
imp 190 5
imp 117 191
imp 192 5
= 109 9
imp 194 5
all 195
imp 196 5
v n8
= 118 198
imp 199 5
all 200
imp 201 5
imp 202 128
all 203
= 27 77
imp 205 5
all 206
imp 207 5
imp 208 146
all 209
all 210
v n5
s 212
* 213 9
s 214
= 151 215
imp 216 5
all 217
imp 218 5
* 7 215
+ 220 35
= 16 221
imp 222 5
all 223
imp 224 5
imp 225 5
imp 219 226
imp 227 5
imp 228 5
imp 211 229
imp 230 5
imp 231 5
imp 25 232
imp 233 5
imp 234 5
all 235
imp 236 5
imp 237 5
all 238
imp 239 5
* 198 9
+ 16 241
* 198 7
+ 2 243
= 242 244
imp 245 5
all 246
imp 247 5
imp 248 5
all 249
imp 250 5
imp 240 251
imp 204 252
all 253
all 254
imp 255 5
imp 197 256
imp 257 5
+ 0 7
= 259 9
imp 260 5
all 261
imp 262 5
imp 258 263
all 264
imp 265 5
imp 193 266
imp 267 5
imp 113 268
imp 269 5
imp 108 270
imp 271 5
= 8 212
imp 273 5
all 274
imp 275 5
+ 3 9
= 277 0
imp 276 278
+ 212 7
= 280 3
imp 281 5
all 282
imp 283 5
= 9 1
imp 284 285
imp 286 5
imp 279 287
imp 288 5
= 27 74
imp 290 5
all 291
imp 292 5
imp 293 70
all 294
all 295
s 0
* 297 9
s 298
= 151 299
imp 300 5
all 301
imp 302 5
* 7 299
+ 304 35
= 16 305
imp 306 5
all 307
imp 308 5
imp 309 5
imp 303 310
imp 311 5
imp 312 5
imp 296 313
imp 314 5
imp 315 5
imp 25 316
imp 317 5
imp 318 5
all 319
imp 320 5
imp 321 5
all 322
imp 323 5
= 16 7
imp 324 325
imp 289 326
imp 272 327
imp 105 328
imp 6 329
all 330
all 331
all 332
all 333
all 334
= 2 1
= 7 1
imp 336 337
= 109 2
imp 339 5
all 340
imp 341 5
= 118 2
imp 343 5
all 344
imp 345 5
imp 346 128
all 347
+ 16 10
* 2 7
+ 2 350
= 349 351
imp 352 5
all 353
imp 354 5
imp 355 5
all 356
imp 357 5
imp 240 358
imp 348 359
all 360
all 361
imp 362 5
imp 197 363
imp 364 5
+ 16 7
= 366 9
imp 367 5
all 368
imp 369 5
imp 365 370
all 371
imp 372 5
imp 365 373
imp 374 5
imp 342 375
imp 376 5
imp 338 377
imp 378 5
imp 379 127
all 380
= 3 1
imp 382 337
= 109 3
imp 384 5
all 385
imp 386 5
= 118 3
imp 388 5
all 389
imp 390 5
imp 391 128
all 392
* 3 9
+ 16 394
* 3 7
+ 2 396
= 395 397
imp 398 5
all 399
imp 400 5
imp 401 5
all 402
imp 403 5
imp 240 404
imp 393 405
all 406
all 407
imp 408 5
imp 197 409
imp 410 5
imp 411 370
all 412
imp 413 5
imp 411 414
imp 415 5
imp 387 416
imp 417 5
imp 383 418
imp 419 5
imp 420 127
all 421
imp 422 5
imp 381 423
imp 424 5
imp 425 5
imp 335 426
imp 427 5"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app rfl (Derives.app rfl CarmTwoComplete.paProof.2.2 CarmTwoOrder.paProof.2.2) (Derives.app rfl CarmTwoProject.paProof.2.2 Peanlib.CarmichaelFormal.fullDerivation)
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : (Peanis.negative fullTarget).denote Peanis.emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ mem => nomatch mem))
end
end Peanlib.CarmTwoFormal
#print axioms Peanlib.CarmTwoFormal.fullTargetExact
#print axioms Peanlib.CarmTwoFormal.fullDerivation
#print axioms Peanlib.CarmTwoFormal.fullPA
#print axioms Peanlib.CarmTwoFormal.exportedNegative
