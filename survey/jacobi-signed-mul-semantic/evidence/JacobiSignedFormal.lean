import Replay
import QuadraticFormalLinks
import LegendreSignedFormal
import JacobiSignedLinked
open Peanis
namespace Peanlib.JacobiSignedLinks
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
def fullTarget : Form := .allN (.allN (.allN (.allN (.allN (.allN (discharge 1 (universalBody (universalBody (universalBody (universalBody (universalBody (universalBody (JacobiSignedLinked.target)))))))))))))
def expectedFullTarget : Form := peanis_table% "v n2
s 0
v n0
+ 1 2
v n6
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
s 10
+ 11 2
v n7
* 1 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n8
* 2 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
z
s 30
s 31
+ 32 2
= 33 10
imp 34 6
all 35
imp 36 6
* 10 2
= 38 0
imp 39 6
all 40
imp 41 6
= 2 31
imp 43 6
= 2 10
imp 44 45
imp 42 46
all 47
imp 48 6
imp 37 49
imp 50 6
imp 29 51
imp 9 52
all 53
all 54
* 31 10
s 56
= 33 57
imp 58 6
all 59
imp 60 6
* 2 57
+ 62 31
= 0 63
imp 64 6
all 65
imp 66 6
imp 67 6
imp 61 68
imp 69 6
v n5
s 71
+ 72 2
s 4
* 74 10
s 75
= 73 76
imp 77 6
all 78
imp 79 6
* 2 76
+ 81 71
= 0 82
imp 83 6
all 84
imp 85 6
imp 86 6
imp 80 87
imp 88 6
= 12 13
imp 90 6
all 91
imp 92 6
v n3
s 94
v n4
* 95 96
s 97
= 3 98
imp 99 6
all 100
imp 101 6
* 2 98
+ 103 0
= 71 104
imp 105 6
all 106
imp 107 6
imp 108 6
imp 102 109
imp 110 6
s 96
v n11
* 112 113
s 114
= 12 115
imp 116 6
all 117
imp 118 6
v n12
* 2 115
+ 121 10
= 120 122
imp 123 6
all 124
imp 125 6
imp 126 6
imp 119 127
imp 128 6
= 2 30
= 10 30
imp 130 131
imp 130 6
v n18
* 94 10
+ 134 135
v n17
+ 137 0
* 94 2
+ 138 139
= 136 140
imp 141 6
all 142
imp 143 6
imp 144 6
all 145
imp 146 6
* 0 2
= 148 10
imp 149 6
all 150
imp 151 6
= 0 30
imp 152 153
imp 152 6
* 0 0
* 96 10
+ 156 157
* 96 2
+ 94 159
= 158 160
imp 161 6
all 162
imp 163 6
imp 164 6
all 165
imp 166 6
imp 167 6
all 168
imp 169 6
= 0 31
imp 170 171
imp 170 6
= 0 32
imp 173 174
imp 175 6
imp 172 176
imp 177 6
imp 155 178
imp 179 6
imp 154 180
imp 181 6
imp 182 6
imp 147 183
imp 184 6
imp 185 6
all 186
imp 187 6
imp 133 188
imp 189 6
imp 132 190
imp 191 6
imp 192 6
imp 129 193
imp 194 6
imp 195 6
all 196
imp 197 6
* 0 10
s 199
+ 200 2
s 95
* 202 96
s 203
= 201 204
imp 205 6
all 206
imp 207 6
* 2 204
+ 209 199
= 71 210
imp 211 6
all 212
imp 213 6
imp 214 6
imp 208 215
imp 216 6
imp 217 6
imp 198 218
imp 219 6
imp 220 6
imp 111 221
imp 222 6
imp 223 6
all 224
imp 225 6
imp 226 6
all 227
imp 228 6
imp 93 229
all 230
imp 231 6
imp 89 232
imp 233 6
imp 234 6
imp 70 235
imp 236 6
imp 237 6
all 238
imp 239 6
imp 240 6
all 241
imp 242 6
+ 112 2
= 244 76
imp 245 6
all 246
imp 247 6
+ 81 96
= 0 249
imp 250 6
all 251
imp 252 6
imp 253 6
imp 248 254
imp 255 6
v n16
+ 257 135
v n15
+ 259 0
+ 260 139
= 258 261
imp 262 6
all 263
imp 264 6
imp 265 6
all 266
imp 267 6
imp 268 183
imp 269 6
imp 270 6
all 271
imp 272 6
imp 133 273
imp 274 6
imp 132 275
imp 276 6
imp 277 6
imp 129 278
imp 279 6
imp 280 6
all 281
imp 282 6
imp 283 218
imp 284 6
imp 285 6
imp 111 286
imp 287 6
imp 288 6
all 289
imp 290 6
imp 291 6
all 292
imp 293 6
imp 93 294
all 295
imp 296 6
imp 256 297
imp 298 6
imp 299 6
imp 70 300
imp 301 6
imp 302 6
all 303
imp 304 6
imp 305 6
all 306
imp 307 6
+ 95 2
= 309 76
imp 310 6
all 311
imp 312 6
+ 81 94
= 0 314
imp 315 6
all 316
imp 317 6
imp 318 6
imp 313 319
imp 320 6
* 134 257
* 137 259
+ 322 323
+ 324 135
* 134 259
* 137 257
+ 326 327
+ 328 0
+ 329 139
= 325 330
imp 331 6
all 332
imp 333 6
imp 334 6
all 335
imp 336 6
imp 337 183
imp 338 6
imp 339 6
all 340
imp 341 6
imp 133 342
imp 343 6
imp 132 344
imp 345 6
imp 346 6
imp 129 347
imp 348 6
imp 349 6
all 350
imp 351 6
imp 352 218
imp 353 6
imp 354 6
imp 111 355
imp 356 6
imp 357 6
all 358
imp 359 6
imp 360 6
all 361
imp 362 6
imp 93 363
all 364
imp 365 6
imp 321 366
imp 367 6
imp 368 6
imp 70 369
imp 370 6
imp 371 6
all 372
imp 373 6
imp 374 6
all 375
imp 376 6
s 32
* 378 10
+ 0 379
* 96 94
* 378 2
+ 381 382
= 380 383
imp 384 6
all 385
imp 386 6
imp 387 6
all 388
imp 389 6
imp 377 390
imp 308 391
imp 243 392
imp 55 393
all 394
all 395
all 396
all 397
all 398
all 399
all 400
all 401
all 402
all 403"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.genN (Derives.genN (Derives.genN (Derives.genN (Derives.genN (Derives.genN (Derives.app (by rfl) (Derives.specN (.var 0) (by rfl) (Derives.specN (.var 1) (by rfl) (Derives.specN (.var 2) (by rfl) (Derives.specN (.var 3) (by rfl) (Derives.specN (.var 4) (by rfl) (Derives.specN (.var 5) (by rfl) (JacobiSignedLinked.paProof.2.2))))))) Peanlib.LegendreSignedLinks.fullDerivation))))))
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ h=>nomatch h))
end
end Peanlib.JacobiSignedLinks
#print axioms Peanlib.JacobiSignedLinks.fullTargetExact
#print axioms Peanlib.JacobiSignedLinks.fullDerivation
#print axioms Peanlib.JacobiSignedLinks.fullPA
#print axioms Peanlib.JacobiSignedLinks.exportedNegative
