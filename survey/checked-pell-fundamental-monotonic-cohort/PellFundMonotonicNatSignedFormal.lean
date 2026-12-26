import Replay
import PellFundMonotonicNatSignedLinked
import PellPowerInvariantFormal
import PellFundMonotonicNatNonnegFormal
import PellFundMonotonicNatStrictFormal
namespace Peanlib.PellFundMonotonicNatSignedFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (PellFundMonotonicNatSignedLinked.target)))
def expectedFullTarget : Form :=
  peanis_table% "v n15
v n14
* 0 1
z
= 2 3
v n13
v n12
* 5 6
= 7 3
v n11
v n10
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
s 10
+ 50 37
v n9
= 51 52
imp 53 40
all 54
imp 55 40
+ 32 3
* 57 57
+ 58 32
+ 3 3
* 60 60
+ 61 3
+ 59 62
* 63 63
+ 64 59
s 65
+ 66 37
v n1
* 32 68
s 69
= 67 70
imp 71 40
all 72
imp 73 40
v n2
* 37 70
+ 76 65
= 75 77
imp 78 40
all 79
imp 80 40
imp 81 40
imp 74 82
imp 83 40
+ 10 52
* 85 85
+ 86 10
v n8
v n7
+ 88 89
* 90 90
+ 91 88
+ 87 92
* 93 93
+ 94 87
s 95
+ 96 37
s 6
* 98 68
s 99
= 97 100
imp 101 40
all 102
imp 103 40
* 37 100
+ 105 95
= 75 106
imp 107 40
all 108
imp 109 40
imp 110 40
imp 104 111
imp 112 40
v n3
s 114
+ 115 37
= 116 0
imp 117 40
all 118
imp 119 40
s 75
+ 121 37
v n4
* 115 123
s 124
= 122 125
imp 126 40
all 127
imp 128 40
v n5
* 37 125
+ 131 75
= 130 132
imp 133 40
all 134
imp 135 40
imp 136 40
imp 129 137
imp 138 40
s 68
+ 140 37
s 115
* 142 123
s 143
= 141 144
imp 145 40
all 146
imp 147 40
* 37 144
+ 149 68
= 130 150
imp 151 40
all 152
imp 153 40
imp 154 40
imp 148 155
imp 156 40
v n6
+ 89 158
* 159 159
+ 160 89
+ 130 123
* 162 162
+ 163 130
+ 161 164
* 165 165
+ 166 161
= 52 167
+ 114 75
* 169 169
+ 170 114
+ 68 37
* 172 172
+ 173 68
+ 171 174
* 175 175
+ 176 171
= 88 177
* 114 75
= 179 3
v n26
* 89 181
v n25
* 158 183
+ 182 184
v n28
v n24
* 130 187
v n23
* 123 189
+ 188 190
* 186 191
v n27
* 123 187
* 130 189
+ 194 195
* 193 196
+ 192 197
+ 185 198
+ 199 75
* 158 181
* 89 183
+ 201 202
* 193 191
* 186 196
+ 204 205
+ 203 206
+ 207 114
= 200 208
* 68 37
= 210 3
* 89 187
* 158 189
+ 212 213
* 130 181
* 123 183
+ 215 216
+ 214 217
+ 218 37
* 158 187
* 89 189
+ 220 221
* 123 181
* 130 183
+ 223 224
+ 222 225
+ 226 68
= 219 227
imp 228 40
imp 211 229
imp 230 40
imp 231 40
imp 209 232
imp 233 40
imp 234 40
imp 180 235
imp 236 40
imp 237 40
imp 178 238
imp 239 40
imp 240 40
imp 168 241
imp 242 40
imp 243 40
all 244
imp 245 40
imp 246 40
all 247
imp 248 40
imp 249 40
all 250
imp 251 40
imp 252 40
all 253
imp 254 40
imp 255 40
all 256
imp 257 40
imp 258 40
all 259
imp 260 40
imp 261 40
all 262
imp 263 40
imp 264 40
all 265
imp 266 40
imp 157 267
imp 139 268
imp 120 269
all 270
all 271
all 272
imp 273 40
imp 113 274
imp 275 40
imp 276 40
imp 84 277
imp 278 40
imp 279 40
all 280
imp 281 40
imp 282 40
all 283
imp 284 40
+ 158 130
* 286 286
+ 287 158
+ 123 114
* 289 289
+ 290 123
+ 288 291
* 292 292
+ 293 288
s 294
+ 295 37
* 44 68
s 297
= 296 298
imp 299 40
all 300
imp 301 40
* 37 298
+ 303 294
= 75 304
imp 305 40
all 306
imp 307 40
imp 308 40
imp 302 309
imp 310 40
= 116 1
imp 312 40
all 313
imp 314 40
imp 315 269
all 316
all 317
all 318
imp 319 40
imp 311 320
imp 321 40
imp 322 40
imp 84 323
imp 324 40
imp 325 40
all 326
imp 327 40
imp 328 40
all 329
imp 330 40
+ 158 68
s 332
+ 333 37
+ 130 75
= 334 335
imp 336 40
all 337
imp 338 40
imp 331 339
imp 285 340
imp 56 341
imp 49 342
imp 43 343
imp 34 344
imp 12 345
imp 8 346
imp 4 347
all 348
all 349
all 350
all 351
all 352
all 353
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
theorem terminalExact : PellFundMonotonicNatSignedLinked.target = (.imp Peanlib.PellPowerInvariantFormal.fullTarget (.imp Peanlib.PellFundMonotonicNatNonnegFormal.fullTarget (.imp Peanlib.PellFundMonotonicNatStrictFormal.fullTarget fullTarget))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.PellPowerInvariantFormal.fullTarget (.imp Peanlib.PellFundMonotonicNatNonnegFormal.fullTarget (.imp Peanlib.PellFundMonotonicNatStrictFormal.fullTarget fullTarget))) := terminalExact ▸ PellFundMonotonicNatSignedLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.PellPowerInvariantFormal.fullTarget)
    Peanlib.PellPowerInvariantFormal.fullPA.2.1 h0 Peanlib.PellPowerInvariantFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := Peanlib.PellFundMonotonicNatNonnegFormal.fullTarget)
    Peanlib.PellFundMonotonicNatNonnegFormal.fullPA.2.1 h1 Peanlib.PellFundMonotonicNatNonnegFormal.fullDerivation
  have h3 := Derives.app (m := .pa) (a := Peanlib.PellFundMonotonicNatStrictFormal.fullTarget)
    Peanlib.PellFundMonotonicNatStrictFormal.fullPA.2.1 h2 Peanlib.PellFundMonotonicNatStrictFormal.fullDerivation
  exact h3
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellFundMonotonicNatSignedFormal
#print axioms Peanlib.PellFundMonotonicNatSignedFormal.fullTargetExact
#print axioms Peanlib.PellFundMonotonicNatSignedFormal.fullDerivation
#print axioms Peanlib.PellFundMonotonicNatSignedFormal.fullPA
#print axioms Peanlib.PellFundMonotonicNatSignedFormal.exportedNegative
