import CarmTwoFormal
import CarmLargeTotientLinked
namespace Peanlib.CarmLargeTotientFormal
open Peanis
noncomputable section
set_option maxHeartbeats 512000000
set_option maxRecDepth 32768
open Peanlib.CarmichaelFormal (implicationBody)
def fullTarget : Form := implicationBody CarmLargeTotientLinked.target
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
s 84
+ 85 2
= 86 4
imp 87 10
all 88
imp 89 10
+ 84 2
* 83 6
s 92
= 91 93
imp 94 10
all 95
imp 96 10
* 2 93
+ 98 83
= 14 99
imp 100 10
all 101
imp 102 10
imp 103 10
imp 97 104
imp 105 10
= 25 40
imp 107 10
all 108
imp 109 10
* 6 84
s 111
+ 112 2
s 24
* 114 0
s 115
= 113 116
imp 117 10
all 118
imp 119 10
* 2 116
+ 121 111
= 4 122
imp 123 10
all 124
imp 125 10
imp 126 10
imp 120 127
imp 128 10
imp 64 129
imp 110 130
all 131
all 132
v n5
s 134
+ 135 2
s 26
* 137 6
s 138
= 136 139
imp 140 10
all 141
imp 142 10
* 2 139
+ 144 134
= 14 145
imp 146 10
all 147
imp 148 10
imp 149 10
imp 143 150
imp 151 10
imp 152 10
imp 133 153
imp 154 10
imp 155 10
imp 106 156
imp 157 10
imp 158 10
all 159
imp 160 10
imp 161 10
all 162
imp 163 10
= 14 82
= 6 82
imp 165 166
+ 83 2
= 168 0
imp 169 10
all 170
imp 171 10
= 168 14
imp 173 10
all 174
imp 175 10
* 6 2
= 177 26
imp 178 10
all 179
imp 180 10
= 177 0
imp 182 10
all 183
imp 184 10
= 2 83
imp 185 186
imp 181 187
all 188
* 6 26
s 190
+ 191 2
= 192 116
imp 193 10
all 194
imp 195 10
+ 121 190
= 4 197
imp 198 10
all 199
imp 200 10
imp 201 10
imp 196 202
imp 203 10
imp 64 204
imp 110 205
all 206
all 207
= 3 139
imp 209 10
all 210
imp 211 10
+ 144 0
= 14 213
imp 214 10
all 215
imp 216 10
imp 217 10
imp 212 218
imp 219 10
imp 220 10
imp 208 221
imp 222 10
imp 223 10
imp 106 224
imp 225 10
imp 226 10
all 227
imp 228 10
imp 229 10
all 230
imp 231 10
* 26 6
+ 14 233
* 26 2
+ 83 235
= 234 236
imp 237 10
all 238
imp 239 10
imp 240 10
all 241
imp 242 10
imp 232 243
imp 189 244
all 245
all 246
imp 247 10
imp 176 248
imp 249 10
= 168 6
imp 251 10
all 252
imp 253 10
= 177 33
imp 255 10
all 256
imp 257 10
imp 258 187
all 259
= 25 33
imp 261 10
all 262
imp 263 10
imp 264 205
all 265
all 266
* 135 6
s 268
= 3 269
imp 270 10
all 271
imp 272 10
* 2 269
+ 274 0
= 14 275
imp 276 10
all 277
imp 278 10
imp 279 10
imp 273 280
imp 281 10
imp 282 10
imp 267 283
imp 284 10
imp 285 10
imp 106 286
imp 287 10
imp 288 10
all 289
imp 290 10
imp 291 10
all 292
imp 293 10
* 33 6
+ 14 295
* 33 2
+ 83 297
= 296 298
imp 299 10
all 300
imp 301 10
imp 302 10
all 303
imp 304 10
imp 294 305
imp 260 306
all 307
all 308
imp 309 10
imp 254 310
imp 311 10
+ 0 2
= 313 6
imp 314 10
all 315
imp 316 10
imp 312 317
all 318
imp 319 10
imp 250 320
imp 321 10
imp 172 322
imp 323 10
imp 167 324
imp 325 10
= 168 93
imp 327 10
all 328
imp 329 10
+ 98 82
= 14 331
imp 332 10
all 333
imp 334 10
imp 335 10
imp 330 336
imp 337 10
= 177 40
imp 339 10
all 340
imp 341 10
imp 342 187
all 343
s 31
+ 345 2
= 346 116
imp 347 10
all 348
imp 349 10
+ 121 31
= 4 351
imp 352 10
all 353
imp 354 10
imp 355 10
imp 350 356
imp 357 10
imp 344 358
imp 344 10
= 32 116
imp 361 10
all 362
imp 363 10
+ 121 6
= 4 365
imp 366 10
all 367
imp 368 10
imp 369 10
imp 364 370
imp 371 10
imp 360 372
imp 373 10
imp 359 374
imp 375 10
imp 64 376
imp 264 377
all 378
all 379
imp 380 283
imp 381 10
imp 382 10
imp 338 383
imp 384 10
imp 385 10
all 386
imp 387 10
imp 388 10
all 389
imp 390 10
* 84 6
= 392 2
imp 391 393
imp 326 394
imp 164 395
imp 90 396
all 397
all 398
all 399
all 400
imp 401 10
imp 81 402
imp 403 10"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app rfl CarmLargeTotientLinked.paProof.2.2 Peanlib.CarmTwoFormal.fullDerivation
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : (Peanis.negative fullTarget).denote Peanis.emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ mem => nomatch mem))
end
end Peanlib.CarmLargeTotientFormal
#print axioms Peanlib.CarmLargeTotientFormal.fullTargetExact
#print axioms Peanlib.CarmLargeTotientFormal.fullDerivation
#print axioms Peanlib.CarmLargeTotientFormal.fullPA
#print axioms Peanlib.CarmLargeTotientFormal.exportedNegative
