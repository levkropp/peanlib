import Replay
import BernTermTotalLinked
import BernCoeffTotalLinked
namespace Peanlib.BernTermTotalFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (BernTermTotalLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "v n2
s 0
v n0
+ 1 2
v n4
s 4
v n6
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n7
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
z
s 24
s 25
+ 26 2
v n1
* 25 28
s 29
= 27 30
imp 31 10
all 32
imp 33 10
* 2 30
+ 35 25
= 0 36
imp 37 10
all 38
imp 39 10
imp 40 10
imp 34 41
imp 42 10
v n13
= 3 44
imp 45 10
all 46
imp 47 10
s 28
+ 49 2
v n3
* 1 51
s 52
= 50 53
imp 54 10
all 55
imp 56 10
* 2 53
+ 58 28
= 4 59
imp 60 10
all 61
imp 62 10
imp 63 10
imp 57 64
imp 65 10
* 1 28
s 67
+ 68 2
s 1
* 70 51
s 71
= 69 72
imp 73 10
all 74
imp 75 10
* 2 72
+ 77 67
= 4 78
imp 79 10
all 80
imp 81 10
imp 82 10
imp 76 83
imp 84 10
imp 66 85
imp 48 86
all 87
all 88
s 6
+ 90 2
v n11
s 92
* 93 28
s 94
= 91 95
imp 96 10
all 97
imp 98 10
* 2 95
+ 100 6
= 0 101
imp 102 10
all 103
imp 104 10
imp 105 10
imp 99 106
imp 107 10
imp 108 10
imp 89 109
imp 110 10
imp 111 10
imp 43 112
imp 113 10
imp 114 10
all 115
imp 116 10
imp 117 10
all 118
imp 119 10
v n12
s 121
= 3 122
imp 123 10
all 124
imp 125 10
imp 126 86
all 127
all 128
v n5
s 130
+ 131 2
v n10
s 133
s 134
* 135 28
s 136
= 132 137
imp 138 10
all 139
imp 140 10
* 2 137
+ 142 130
= 0 143
imp 144 10
all 145
imp 146 10
imp 147 10
imp 141 148
imp 149 10
imp 150 10
imp 129 151
imp 152 10
imp 153 10
imp 43 154
imp 155 10
imp 156 10
all 157
imp 158 10
imp 159 10
all 160
imp 161 10
= 0 24
= 28 24
imp 163 164
+ 25 2
= 166 51
imp 167 10
all 168
imp 169 10
= 50 4
imp 171 10
all 172
imp 173 10
* 51 0
+ 175 2
= 176 4
imp 177 10
imp 174 178
imp 179 10
imp 180 10
all 181
imp 182 10
imp 170 183
imp 184 10
imp 165 185
imp 186 10
v n9
s 188
s 189
+ 190 2
v n8
= 191 192
imp 193 10
all 194
imp 195 10
= 2 24
imp 196 197
+ 192 2
= 199 189
imp 200 10
all 201
imp 202 10
+ 92 51
= 204 122
v n17
s 206
= 3 207
imp 208 10
all 209
imp 210 10
imp 211 86
all 212
all 213
v n15
s 215
s 216
* 217 28
s 218
= 132 219
imp 220 10
all 221
imp 222 10
* 2 219
+ 224 130
= 0 225
imp 226 10
all 227
imp 228 10
imp 229 10
imp 223 230
imp 231 10
imp 232 10
imp 214 233
imp 234 10
imp 235 10
imp 43 236
imp 237 10
imp 238 10
all 239
imp 240 10
imp 241 10
all 242
imp 243 10
v n16
= 3 245
imp 246 10
all 247
imp 248 10
imp 249 86
all 250
all 251
+ 5 2
v n14
s 254
* 255 28
s 256
= 253 257
imp 258 10
all 259
imp 260 10
* 2 257
+ 262 4
= 0 263
imp 264 10
all 265
imp 266 10
imp 267 10
imp 261 268
imp 269 10
imp 270 10
imp 252 271
imp 272 10
imp 273 10
imp 43 274
imp 275 10
imp 276 10
all 277
imp 278 10
imp 279 10
all 280
imp 281 10
= 3 192
imp 283 10
all 284
imp 285 10
imp 286 86
all 287
all 288
s 51
+ 290 2
* 90 28
s 292
= 291 293
imp 294 10
all 295
imp 296 10
* 2 293
+ 298 51
= 0 299
imp 300 10
all 301
imp 302 10
imp 303 10
imp 297 304
imp 305 10
imp 306 10
imp 289 307
imp 308 10
imp 309 10
imp 43 310
imp 311 10
imp 312 10
all 313
imp 314 10
imp 315 10
all 316
imp 317 10
* 28 2
* 319 4
= 320 0
imp 321 10
imp 318 322
imp 323 10
imp 324 10
imp 282 325
imp 326 10
imp 327 10
imp 244 328
imp 329 10
imp 330 10
imp 205 331
imp 332 10
imp 333 10
all 334
imp 335 10
imp 336 10
all 337
imp 338 10
imp 339 10
all 340
imp 341 10
imp 342 10
all 343
imp 344 10
imp 203 345
imp 346 10
imp 198 347
imp 348 10
= 4 319
imp 350 10
imp 349 351
imp 352 10
imp 353 10
imp 187 354
imp 355 10
imp 356 10
imp 162 357
imp 358 10
imp 359 10
imp 120 360
imp 361 10
imp 362 10
all 363
imp 364 10
imp 365 10
all 366
imp 367 10
imp 368 10
all 369
imp 370 10
imp 371 10
all 372
imp 373 10
* 2 28
= 0 375
imp 376 10
imp 374 377
imp 378 10
imp 379 10
imp 23 380
imp 381 10
imp 382 10
all 383
imp 384 10
imp 385 10
all 386
imp 387 10
imp 388 10
all 389
imp 390 10
all 391
all 392
all 393
all 394"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : BernTermTotalLinked.target = (.imp BernCoeffTotalLinked.target fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp BernCoeffTotalLinked.target fullTarget) := terminalExact ▸ BernTermTotalLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := BernCoeffTotalLinked.target)
    BernCoeffTotalLinked.paProof.2.1 h0 BernCoeffTotalLinked.paProof.2.2
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.BernTermTotalFormal
#print axioms Peanlib.BernTermTotalFormal.fullTargetExact
#print axioms Peanlib.BernTermTotalFormal.fullDerivation
#print axioms Peanlib.BernTermTotalFormal.fullPA
#print axioms Peanlib.BernTermTotalFormal.exportedNegative
