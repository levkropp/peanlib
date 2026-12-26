import LLHalfLinked
import LLOrderLinked
import LLOrderProjectionLinked
import LLCardinalityLinked
namespace Peanlib.LucasLehmerSufficiencyFormal
open Peanis
noncomputable section
set_option maxHeartbeats 512000000
set_option maxRecDepth 32768
def implicationBody : Form → Form :=
  Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot)
    (fun _ b _ _ => b) (fun _ _ => .bot) (fun _ _ => .bot)
def fullTarget : Form := implicationBody (implicationBody (implicationBody Replay.target))
def expectedFullTarget : Form := peanis_table% "z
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
v n9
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
* 5 2
s 49
+ 50 3
s 23
* 52 32
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 39 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 48 67
imp 29 68
all 69
all 70
v n6
s 72
+ 73 3
v n7
s 75
* 76 5
s 77
= 74 78
imp 79 9
all 80
imp 81 9
* 3 78
+ 83 72
= 13 84
imp 85 9
all 86
imp 87 9
imp 88 9
imp 82 89
imp 90 9
imp 91 9
imp 71 92
imp 93 9
imp 94 9
imp 22 95
imp 96 9
imp 97 9
all 98
imp 99 9
imp 100 9
all 101
imp 102 9
s 25
s 104
= 24 105
imp 106 9
all 107
imp 108 9
imp 109 68
all 110
all 111
v n5
s 113
+ 114 3
s 76
s 116
* 117 5
s 118
= 115 119
imp 120 9
all 121
imp 122 9
* 3 119
+ 124 113
= 13 125
imp 126 9
all 127
imp 128 9
imp 129 9
imp 123 130
imp 131 9
imp 132 9
imp 112 133
imp 134 9
imp 135 9
imp 22 136
imp 137 9
imp 138 9
all 139
imp 140 9
imp 141 9
all 142
imp 143 9
+ 5 1
= 145 13
= 4 13
imp 147 9
all 148
imp 149 9
= 4 5
imp 150 151
+ 13 3
= 153 2
imp 154 9
all 155
imp 156 9
= 3 0
imp 157 158
imp 159 9
imp 152 160
imp 161 9
= 39 0
s 2
s 164
= 13 165
imp 163 166
+ 1 3
= 168 113
imp 169 9
all 170
imp 171 9
s 32
+ 173 3
= 174 113
imp 175 9
all 176
imp 177 9
* 113 3
+ 179 32
= 180 165
imp 181 9
all 182
imp 183 9
imp 184 9
imp 178 185
imp 186 9
imp 172 187
imp 188 9
imp 167 189
imp 190 9
= 174 7
imp 192 9
all 193
imp 194 9
+ 14 32
= 13 196
imp 197 9
all 198
imp 199 9
imp 200 9
imp 195 201
imp 202 9
v n10
= 24 204
imp 205 9
all 206
imp 207 9
= 75 0
* 5 5
+ 210 72
= 3 211
imp 209 212
v n8
= 168 214
imp 215 9
all 216
imp 217 9
= 31 214
imp 219 9
all 220
imp 221 9
* 214 3
+ 223 5
* 13 13
+ 225 75
= 224 226
imp 227 9
all 228
imp 229 9
imp 230 9
imp 222 231
imp 232 9
imp 218 233
imp 234 9
imp 213 235
imp 236 9
s 173
* 238 39
s 239
= 31 240
imp 241 9
all 242
imp 243 9
* 3 240
+ 245 5
= 113 246
imp 247 9
all 248
imp 249 9
imp 250 9
imp 244 251
imp 252 9
imp 253 9
imp 237 254
imp 255 9
imp 256 9
all 257
imp 258 9
imp 48 259
imp 208 260
all 261
all 262
s 214
* 264 5
s 265
= 168 266
imp 267 9
all 268
imp 269 9
* 3 266
+ 271 0
= 13 272
imp 273 9
all 274
imp 275 9
imp 276 9
imp 270 277
imp 278 9
imp 279 9
imp 263 280
imp 281 9
imp 282 9
imp 203 283
imp 284 9
imp 285 9
imp 191 286
imp 287 9
imp 288 9
all 289
imp 290 9
imp 291 9
all 292
imp 293 9
imp 294 9
all 295
imp 296 9
* 5 3
= 298 32
imp 299 9
all 300
imp 301 9
= 3 1
imp 303 9
= 3 13
imp 304 305
imp 302 306
all 307
imp 308 9
imp 150 309
imp 310 9
imp 297 311
imp 162 312
imp 146 313
imp 144 314
imp 103 315
all 316
all 317
all 318
all 319
all 320"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app rfl (Derives.app rfl (Derives.app rfl Replay.paProof.2.2 LLHalfLinked.paProof.2.2)
    (Derives.app rfl LLOrderProjectionLinked.paProof.2.2 LLOrderLinked.paProof.2.2)) LLCardinalityLinked.paProof.2.2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : (Peanis.negative fullTarget).denote Peanis.emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ mem => nomatch mem))
end
end Peanlib.LucasLehmerSufficiencyFormal
#print axioms Peanlib.LucasLehmerSufficiencyFormal.fullTargetExact
#print axioms Peanlib.LucasLehmerSufficiencyFormal.fullDerivation
#print axioms Peanlib.LucasLehmerSufficiencyFormal.fullPA
#print axioms Peanlib.LucasLehmerSufficiencyFormal.exportedNegative
