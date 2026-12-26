import Replay
import QuadraticFormalLinks
import QRGaussLinked
import GaussAuxLinked
open Peanis
namespace Peanlib.GaussAuxLinks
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
def fullTarget : Form := discharge 2 GaussAuxLinked.target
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
= 85 33
imp 86 10
all 87
imp 88 10
* 6 2
= 90 40
imp 91 10
all 92
imp 93 10
= 2 83
imp 95 10
= 2 33
imp 96 97
imp 94 98
all 99
imp 100 10
imp 89 101
imp 102 10
= 84 82
= 4 82
imp 104 105
+ 83 2
= 107 84
imp 108 10
all 109
imp 110 10
= 32 84
imp 112 10
all 113
imp 114 10
v n5
* 84 116
+ 117 2
= 118 33
imp 119 10
imp 115 120
imp 121 10
imp 122 10
all 123
imp 124 10
imp 111 125
imp 126 10
imp 106 127
imp 128 10
= 26 1
* 33 2
= 131 26
imp 132 10
all 133
imp 134 10
imp 135 10
* 83 6
s 137
= 85 138
imp 139 10
all 140
imp 141 10
* 2 138
+ 143 83
= 14 144
imp 145 10
all 146
imp 147 10
imp 148 10
imp 142 149
imp 150 10
v n9
= 25 152
imp 153 10
all 154
imp 155 10
v n10
* 6 157
s 158
+ 159 2
s 24
* 161 0
s 162
= 160 163
imp 164 10
all 165
imp 166 10
* 2 163
+ 168 158
= 4 169
imp 170 10
all 171
imp 172 10
imp 173 10
imp 167 174
imp 175 10
imp 64 176
imp 156 177
all 178
all 179
s 116
+ 181 2
s 33
* 183 6
s 184
= 182 185
imp 186 10
all 187
imp 188 10
* 2 185
+ 190 116
= 14 191
imp 192 10
all 193
imp 194 10
imp 195 10
imp 189 196
imp 197 10
imp 198 10
imp 180 199
imp 200 10
imp 201 10
imp 151 202
imp 203 10
imp 204 10
all 205
imp 206 10
imp 207 10
all 208
imp 209 10
= 107 138
imp 211 10
all 212
imp 213 10
+ 143 82
= 14 215
imp 216 10
all 217
imp 218 10
imp 219 10
imp 214 220
imp 221 10
v n11
= 223 82
* 157 24
= 2 225
imp 224 226
v n12
= 107 228
imp 229 10
all 230
imp 231 10
= 32 228
imp 233 10
all 234
imp 235 10
* 228 2
+ 237 6
* 223 1
= 238 239
imp 240 10
all 241
imp 242 10
imp 243 10
imp 236 244
imp 245 10
imp 232 246
imp 247 10
imp 227 248
imp 249 10
s 157
+ 251 2
= 252 6
imp 253 10
all 254
imp 255 10
imp 256 10
imp 250 257
imp 258 10
imp 259 10
all 260
imp 261 10
s 31
+ 263 2
= 264 163
imp 265 10
all 266
imp 267 10
+ 168 31
= 4 269
imp 270 10
all 271
imp 272 10
imp 273 10
imp 268 274
imp 275 10
imp 262 276
imp 262 10
= 32 163
imp 279 10
all 280
imp 281 10
+ 168 6
= 4 283
imp 284 10
all 285
imp 286 10
imp 287 10
imp 282 288
imp 289 10
imp 278 290
imp 291 10
imp 277 292
imp 293 10
imp 64 294
imp 156 295
all 296
all 297
+ 5 2
= 299 185
imp 300 10
all 301
imp 302 10
+ 190 4
= 14 304
imp 305 10
all 306
imp 307 10
imp 308 10
imp 303 309
imp 310 10
imp 311 10
imp 298 312
imp 313 10
imp 314 10
imp 222 315
imp 316 10
imp 317 10
all 318
imp 319 10
imp 320 10
all 321
imp 322 10
* 6 40
s 324
+ 325 2
= 326 163
imp 327 10
all 328
imp 329 10
+ 168 324
= 4 331
imp 332 10
all 333
imp 334 10
imp 335 10
imp 330 336
imp 337 10
imp 64 338
imp 30 339
all 340
all 341
imp 23 10
imp 342 343
imp 344 10
imp 345 10
imp 151 346
imp 347 10
imp 348 10
all 349
imp 350 10
imp 351 10
all 352
imp 353 10
* 40 6
+ 4 355
* 40 2
+ 14 357
= 356 358
imp 359 10
all 360
imp 361 10
imp 362 10
all 363
imp 364 10
imp 354 365
imp 323 366
imp 210 367
imp 136 368
imp 130 369
imp 129 370
imp 103 371
all 372
all 373
all 374
all 375
all 376
all 377
all 378
imp 379 10
imp 81 380
imp 381 10"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app (by rfl)
    (Derives.app (by rfl) GaussAuxLinked.paProof.2.2 QRGaussLinked.paProof.2.2)
    Peanlib.QuadraticLinks.fullDerivation
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ h=>nomatch h))
end
end Peanlib.GaussAuxLinks
#print axioms Peanlib.GaussAuxLinks.fullTargetExact
#print axioms Peanlib.GaussAuxLinks.fullDerivation
#print axioms Peanlib.GaussAuxLinks.fullPA
#print axioms Peanlib.GaussAuxLinks.exportedNegative
