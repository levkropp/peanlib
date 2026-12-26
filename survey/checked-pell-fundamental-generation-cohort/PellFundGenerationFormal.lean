import Replay
import PellFundGenerationLinked
import PellFundGenerationStepFormal
namespace Peanlib.PellFundGenerationFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (PellFundGenerationLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "v n9
v n8
* 0 1
z
= 2 3
v n7
v n6
* 5 6
= 7 3
v n5
v n4
* 9 10
= 11 3
* 5 5
* 6 6
+ 13 14
* 9 9
* 10 10
+ 16 17
* 1 18
* 10 9
+ 20 11
* 0 21
+ 19 22
+ 15 23
+ 24 3
* 6 5
+ 26 7
* 0 18
* 1 21
+ 28 29
+ 27 30
s 3
+ 31 32
= 25 33
+ 32 5
s 35
v n0
+ 36 37
= 38 1
bot
imp 39 40
all 41
imp 42 40
s 9
+ 44 37
= 45 6
imp 46 40
all 47
imp 48 40
v n3
v n2
* 50 51
= 52 3
v n1
* 54 37
= 55 3
* 50 50
* 51 51
+ 57 58
v n12
* 54 54
* 37 37
+ 61 62
* 60 63
v n13
* 37 54
+ 66 55
* 65 67
+ 64 68
+ 59 69
+ 70 3
* 51 50
+ 72 52
* 65 63
* 60 67
+ 74 75
+ 73 76
+ 77 32
= 71 78
+ 32 50
s 80
+ 81 37
= 82 10
imp 83 40
all 84
imp 85 40
v n11
+ 60 87
+ 88 37
+ 10 50
= 89 90
imp 91 40
all 92
imp 93 40
imp 86 94
imp 79 95
imp 56 96
imp 53 97
all 98
all 99
all 100
all 101
imp 102 40
imp 49 103
imp 104 40
imp 105 40
imp 43 106
imp 107 40
* 1 63
* 0 67
+ 109 110
+ 59 111
+ 112 3
* 0 63
* 1 67
+ 114 115
+ 73 116
+ 117 32
= 113 118
s 50
+ 120 37
= 121 10
imp 122 40
all 123
imp 124 40
+ 54 37
= 126 51
imp 127 40
all 128
imp 129 40
+ 9 10
= 126 131
imp 132 40
all 133
imp 134 40
+ 32 3
* 136 136
+ 137 32
+ 3 3
* 139 139
+ 140 3
+ 138 141
* 142 142
+ 143 138
s 144
+ 145 37
* 32 54
s 147
= 146 148
imp 149 40
all 150
imp 151 40
* 37 148
+ 153 144
= 51 154
imp 155 40
all 156
imp 157 40
imp 158 40
imp 152 159
imp 160 40
+ 5 6
* 162 162
+ 163 5
* 131 131
+ 165 9
+ 164 166
* 167 167
+ 168 164
s 169
+ 170 37
* 120 54
s 172
= 171 173
imp 174 40
all 175
imp 176 40
* 37 173
+ 178 169
= 51 179
imp 180 40
all 181
imp 182 40
imp 183 40
imp 177 184
imp 185 40
= 121 6
imp 187 40
all 188
imp 189 40
s 51
+ 191 37
* 120 10
s 193
= 192 194
imp 195 40
all 196
imp 197 40
* 37 194
+ 199 51
= 9 200
imp 201 40
all 202
imp 203 40
imp 204 40
imp 198 205
imp 206 40
s 54
+ 208 37
s 120
* 210 10
s 211
= 209 212
imp 213 40
all 214
imp 215 40
* 37 212
+ 217 54
= 9 218
imp 219 40
all 220
imp 221 40
imp 222 40
imp 216 223
imp 224 40
= 0 169
+ 50 51
* 227 227
+ 228 50
* 126 126
+ 230 54
+ 229 231
* 232 232
+ 233 229
= 1 234
v n21
* 5 236
v n20
* 6 238
+ 237 239
v n23
v n19
* 9 242
v n18
* 10 244
+ 243 245
* 241 246
v n22
* 10 242
* 9 244
+ 249 250
* 248 251
+ 247 252
+ 240 253
+ 254 51
* 6 236
* 5 238
+ 256 257
* 248 246
* 241 251
+ 259 260
+ 258 261
+ 262 50
= 255 263
* 5 242
* 6 244
+ 265 266
* 9 236
* 10 238
+ 268 269
+ 267 270
+ 271 37
* 6 242
* 5 244
+ 273 274
* 10 236
* 9 238
+ 276 277
+ 275 278
+ 279 54
= 272 280
imp 281 40
imp 56 282
imp 283 40
imp 284 40
imp 264 285
imp 286 40
imp 287 40
imp 53 288
imp 289 40
imp 290 40
imp 235 291
imp 292 40
imp 293 40
imp 226 294
imp 295 40
imp 296 40
all 297
imp 298 40
imp 299 40
all 300
imp 301 40
imp 302 40
all 303
imp 304 40
imp 305 40
all 306
imp 307 40
imp 308 40
all 309
imp 310 40
imp 311 40
all 312
imp 313 40
imp 314 40
all 315
imp 316 40
imp 317 40
all 318
imp 319 40
imp 225 320
imp 207 321
imp 190 322
all 323
all 324
all 325
imp 326 40
imp 186 327
imp 328 40
imp 329 40
imp 161 330
imp 331 40
imp 332 40
all 333
imp 334 40
imp 335 40
all 336
imp 337 40
imp 338 40
imp 135 339
imp 340 40
imp 341 40
all 342
imp 343 40
imp 130 344
imp 125 345
imp 119 346
imp 56 347
imp 53 348
imp 108 349
imp 34 350
imp 12 351
imp 8 352
imp 4 353
all 354
all 355
all 356
all 357
all 358
all 359
all 360
all 361
all 362
all 363"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellFundGenerationLinked.target = (.imp Peanlib.PellFundGenerationStepFormal.fullTarget fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.PellFundGenerationStepFormal.fullTarget fullTarget) := terminalExact ▸ PellFundGenerationLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.PellFundGenerationStepFormal.fullTarget)
    Peanlib.PellFundGenerationStepFormal.fullPA.2.1 h0 Peanlib.PellFundGenerationStepFormal.fullDerivation
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellFundGenerationFormal
#print axioms Peanlib.PellFundGenerationFormal.fullTargetExact
#print axioms Peanlib.PellFundGenerationFormal.fullDerivation
#print axioms Peanlib.PellFundGenerationFormal.fullPA
#print axioms Peanlib.PellFundGenerationFormal.exportedNegative
