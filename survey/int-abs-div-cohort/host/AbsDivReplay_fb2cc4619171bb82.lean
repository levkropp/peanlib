import IntMoreReplays

namespace Replay_absdiv_auto_fb2cc4619171bb82
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n2
s 0
v n0
+ 1 2
v n1
+ 1 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
s 4
+ 11 2
= 12 5
imp 13 7
all 14
imp 15 7
imp 16 7
imp 10 17
imp 18 7
all 19
all 20"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "z
v n0
+ 0 1
= 2 1
all 3
v n1
s 5
+ 6 1
+ 5 1
s 8
= 7 9
all 10
all 11
+ 1 5
= 8 13
all 14
all 15
v n2
+ 17 5
+ 18 1
+ 17 8
= 19 20
all 21
all 22
all 23
s 17
+ 25 5
= 7 26
bot
imp 27 28
all 29
imp 30 28
+ 25 1
= 32 26
imp 33 28
all 34
imp 35 28
hyp
= 7 7
spec 34 1 37
refl 7
law 40
mp 38 39 41
intro 42
mp 36 37 43
s 1
+ 45 5
= 46 7
spec 29 5 37
+ 6 17
= 49 1
s 0
+ 51 13
= 1 26
= 26 1
+ 51 5
+ 55 1
+ 51 17
+ 57 5
= 58 1
+ 51 8
+ 51 18
+ 51 1
= 61 62
+ 17 1
+ 1 17
= 64 65
spec 15 5 37
spec 66 1 67
refl 60
law 69
subst 63 8 13 68 70
+ 57 1
+ 51 64
= 72 73
= 56 60
all 75
spec 23 51 37
spec 76 5 77
spec 74 1 78
subst 59 60 52 71 79
= 26 13
= 25 1
+ 5 51
spec 66 51 67
+ 17 51
= 1 85
= 85 1
+ 5 0
s 88
+ 17 0
s 90
= 91 45
add0 5
law 93
refl 89
law 95
subst 92 88 5 94 96
addS 5 0
law 98
subst 87 89 6 97 99
refl 83
law 101
subst 86 83 6 100 102
subst 82 83 55 84 103
subst 81 6 55 104 41
subst 54 56 52 80 105
subst 53 7 52 106 41
+ 62 5
spec 76 1 77
spec 75 5 109
= 49 65
= 6 1
+ 1 51
spec 15 1 37
spec 14 51 114
= 1 83
= 83 1
+ 1 0
s 118
= 89 45
add0 1
law 121
refl 119
law 123
subst 120 118 1 122 124
addS 1 0
law 126
subst 117 119 45 125 127
refl 113
law 129
subst 116 113 45 128 130
subst 112 113 62 115 131
refl 46
law 133
subst 111 45 62 132 134
subst 50 108 52 110 135
subst 50 52 7 107 136
mp 47 48 137
intro 138
mp 31 44 139
intro 140
gen 141
gen 142
intro 143
+ 18 45
+ 5 45
+ 17 146
= 145 147
imp 21 148
all 149
+ 8 0
+ 5 118
= 151 152
ind 21
+ 18 0
= 155 1
= 18 64
= 1 88
refl 118
law 159
subst 158 118 1 122 160
refl 8
law 162
subst 157 1 118 161 163
add0 8
law 165
subst 156 8 152 164 166
mp 153 154 167
v n3
+ 169 17
+ 170 6
= 171 1
s 19
+ 170 5
s 174
= 175 1
s 20
+ 169 18
s 178
= 179 1
+ 17 9
s 18
+ 169 182
+ 169 1
= 183 184
+ 17 6
= 1 186
addS 5 1
law 188
refl 146
law 190
subst 187 146 9 189 191
refl 181
law 193
subst 185 9 146 192 194
= 1 183
addS 17 8
law 197
subst 196 181 177 198 194
subst 180 181 147 195 199
= 175 45
refl 173
law 202
subst 201 19 20 37 203
subst 176 177 147 200 204
addS 18 1
law 206
subst 172 173 147 205 207
intro 208
gen 209
mp 150 168 210
gen 211
gen 212
mp 24 144 213
intro 214
= 146 46
imp 14 216
all 217
= 118 2
ind 14
= 88 1
+ 0 5
= 1 222
spec 3 1 37
refl 2
law 225
subst 223 2 1 224 226
subst 221 1 2 227 122
mp 219 220 228
= 186 1
= 182 1
s 13
= 1 49
spec 11 1 37
spec 10 5 234
subst 233 46 232 235 134
= 182 45
refl 9
law 238
subst 237 8 13 37 239
subst 231 232 46 236 240
subst 230 9 46 241 189
intro 242
gen 243
mp 218 229 244
gen 245
mp 16 215 246
intro 247
+ 6 45
s 146
= 249 250
imp 10 251
all 252
+ 45 0
= 254 119
ind 10
+ 6 0
= 257 1
= 6 45
refl 45
law 260
subst 259 1 118 161 261
add0 45
law 263
subst 258 45 119 262 264
mp 255 256 265
+ 25 6
= 267 1
s 7
s 26
= 270 1
s 9
s 182
= 273 45
refl 272
law 275
subst 274 9 146 192 276
= 270 45
refl 269
law 279
subst 278 7 9 37 280
subst 271 272 250 277 281
addS 6 1
law 283
subst 268 269 250 282 284
intro 285
gen 286
mp 253 266 287
gen 288
mp 12 248 289
intro 290
+ 0 45
= 292 45
imp 3 293
all 294
+ 0 0
= 296 0
ind 3
add0 0
law 299
mp 297 298 300
+ 0 6
= 302 1
s 2
s 222
= 305 45
refl 304
law 307
subst 306 2 1 37 308
addS 0 1
law 310
subst 303 304 45 309 311
intro 312
gen 313
mp 295 301 314
mp 4 291 315"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = ((Nat.succ n0) + n1)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = ((Nat.succ n0) + n1)) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = ((Nat.succ n0) + n1))) ∧ (∃ n2 : Nat, (((Nat.succ n1) + n2) = ((Nat.succ n0) + n1)))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_absdiv_auto_fb2cc4619171bb82
