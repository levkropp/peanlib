import Replay
import PellFundMonotonicNatSuccLinked
import PellPowerGraphFormal
import PellPowerXFormal
import PellPowerYFormal
import PellPowerInvariantFormal
import PellFundMonotonicNatNonnegFormal
namespace Peanlib.PellFundMonotonicNatSuccFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (PellFundMonotonicNatSuccLinked.target)))))
def expectedFullTarget : Form :=
  peanis_table% "v n14
v n13
* 0 1
z
= 2 3
v n12
v n11
* 5 6
= 7 3
v n10
v n9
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
+ 32 3
* 50 50
+ 51 32
+ 3 3
* 53 53
+ 54 3
+ 52 55
* 56 56
+ 57 52
s 58
+ 59 37
v n1
* 32 61
s 62
= 60 63
imp 64 40
all 65
imp 66 40
v n2
* 37 63
+ 69 58
= 68 70
imp 71 40
all 72
imp 73 40
imp 74 40
imp 67 75
imp 76 40
+ 9 10
* 78 78
+ 79 9
v n8
v n7
+ 81 82
* 83 83
+ 84 81
+ 80 85
* 86 86
+ 87 80
s 88
+ 89 37
s 6
* 91 61
s 92
= 90 93
imp 94 40
all 95
imp 96 40
* 37 93
+ 98 88
= 68 99
imp 100 40
all 101
imp 102 40
imp 103 40
imp 97 104
imp 105 40
v n3
s 107
+ 108 37
= 109 0
imp 110 40
all 111
imp 112 40
s 68
+ 114 37
v n4
* 108 116
s 117
= 115 118
imp 119 40
all 120
imp 121 40
v n5
* 37 118
+ 124 68
= 123 125
imp 126 40
all 127
imp 128 40
imp 129 40
imp 122 130
imp 131 40
s 61
+ 133 37
s 108
* 135 116
s 136
= 134 137
imp 138 40
all 139
imp 140 40
* 37 137
+ 142 61
= 123 143
imp 144 40
all 145
imp 146 40
imp 147 40
imp 141 148
imp 149 40
v n6
+ 82 151
* 152 152
+ 153 82
+ 123 116
* 155 155
+ 156 123
+ 154 157
* 158 158
+ 159 154
= 10 160
+ 107 68
* 162 162
+ 163 107
+ 61 37
* 165 165
+ 166 61
+ 164 167
* 168 168
+ 169 164
= 81 170
* 107 68
= 172 3
v n25
* 82 174
v n24
* 151 176
+ 175 177
v n27
v n23
* 123 180
v n22
* 116 182
+ 181 183
* 179 184
v n26
* 116 180
* 123 182
+ 187 188
* 186 189
+ 185 190
+ 178 191
+ 192 68
* 151 174
* 82 176
+ 194 195
* 186 184
* 179 189
+ 197 198
+ 196 199
+ 200 107
= 193 201
* 61 37
= 203 3
* 82 180
* 151 182
+ 205 206
* 123 174
* 116 176
+ 208 209
+ 207 210
+ 211 37
* 151 180
* 82 182
+ 213 214
* 116 174
* 123 176
+ 216 217
+ 215 218
+ 219 61
= 212 220
imp 221 40
imp 204 222
imp 223 40
imp 224 40
imp 202 225
imp 226 40
imp 227 40
imp 173 228
imp 229 40
imp 230 40
imp 171 231
imp 232 40
imp 233 40
imp 161 234
imp 235 40
imp 236 40
all 237
imp 238 40
imp 239 40
all 240
imp 241 40
imp 242 40
all 243
imp 244 40
imp 245 40
all 246
imp 247 40
imp 248 40
all 249
imp 250 40
imp 251 40
all 252
imp 253 40
imp 254 40
all 255
imp 256 40
imp 257 40
all 258
imp 259 40
imp 150 260
imp 132 261
imp 113 262
all 263
all 264
all 265
imp 266 40
imp 106 267
imp 268 40
imp 269 40
imp 77 270
imp 271 40
imp 272 40
all 273
imp 274 40
imp 275 40
all 276
imp 277 40
+ 151 123
* 279 279
+ 280 151
+ 116 107
* 282 282
+ 283 116
+ 281 284
* 285 285
+ 286 281
s 287
+ 288 37
s 91
* 290 61
s 291
= 289 292
imp 293 40
all 294
imp 295 40
* 37 292
+ 297 287
= 68 298
imp 299 40
all 300
imp 301 40
imp 302 40
imp 296 303
imp 304 40
s 0
= 109 306
imp 307 40
all 308
imp 309 40
imp 310 262
all 311
all 312
all 313
imp 314 40
imp 305 315
imp 316 40
imp 317 40
imp 77 318
imp 319 40
imp 320 40
all 321
imp 322 40
imp 323 40
all 324
imp 325 40
s 279
+ 327 37
+ 68 61
= 328 329
imp 330 40
all 331
imp 332 40
imp 326 333
imp 278 334
imp 49 335
imp 43 336
imp 34 337
imp 12 338
imp 8 339
imp 4 340
all 341
all 342
all 343
all 344
all 345
all 346
all 347
all 348
all 349
all 350
all 351
all 352
all 353
all 354
all 355"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellFundMonotonicNatSuccLinked.target = (.imp Peanlib.PellPowerGraphFormal.fullTarget (.imp Peanlib.PellPowerXFormal.fullTarget (.imp Peanlib.PellPowerYFormal.fullTarget (.imp Peanlib.PellPowerInvariantFormal.fullTarget (.imp Peanlib.PellFundMonotonicNatNonnegFormal.fullTarget fullTarget))))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.PellPowerGraphFormal.fullTarget (.imp Peanlib.PellPowerXFormal.fullTarget (.imp Peanlib.PellPowerYFormal.fullTarget (.imp Peanlib.PellPowerInvariantFormal.fullTarget (.imp Peanlib.PellFundMonotonicNatNonnegFormal.fullTarget fullTarget))))) := terminalExact ▸ PellFundMonotonicNatSuccLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.PellPowerGraphFormal.fullTarget)
    Peanlib.PellPowerGraphFormal.fullPA.2.1 h0 Peanlib.PellPowerGraphFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := Peanlib.PellPowerXFormal.fullTarget)
    Peanlib.PellPowerXFormal.fullPA.2.1 h1 Peanlib.PellPowerXFormal.fullDerivation
  have h3 := Derives.app (m := .pa) (a := Peanlib.PellPowerYFormal.fullTarget)
    Peanlib.PellPowerYFormal.fullPA.2.1 h2 Peanlib.PellPowerYFormal.fullDerivation
  have h4 := Derives.app (m := .pa) (a := Peanlib.PellPowerInvariantFormal.fullTarget)
    Peanlib.PellPowerInvariantFormal.fullPA.2.1 h3 Peanlib.PellPowerInvariantFormal.fullDerivation
  have h5 := Derives.app (m := .pa) (a := Peanlib.PellFundMonotonicNatNonnegFormal.fullTarget)
    Peanlib.PellFundMonotonicNatNonnegFormal.fullPA.2.1 h4 Peanlib.PellFundMonotonicNatNonnegFormal.fullDerivation
  exact h5
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellFundMonotonicNatSuccFormal
#print axioms Peanlib.PellFundMonotonicNatSuccFormal.fullTargetExact
#print axioms Peanlib.PellFundMonotonicNatSuccFormal.fullDerivation
#print axioms Peanlib.PellFundMonotonicNatSuccFormal.fullPA
#print axioms Peanlib.PellFundMonotonicNatSuccFormal.exportedNegative
