import IntTrancheReplays

namespace Replay_modeq_auto_36665d78e28c5722
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n3
z
v n2
v n1
* 2 3
v n0
* 0 5
+ 4 6
+ 1 7
+ 0 8
* 0 3
* 2 5
+ 10 11
+ 1 12
+ 2 13
= 9 14
bot
imp 15 16
all 17
imp 18 16
imp 19 16
all 20
imp 21 16
all 22
all 23"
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
s 0
* 1 17
= 18 1
all 19
v n2
* 5 17
* 21 1
+ 22 23
+ 0 24
+ 21 25
* 21 17
* 5 1
+ 27 28
+ 0 29
+ 5 30
= 26 31
bot
imp 32 33
all 34
imp 35 33
v n3
* 21 5
* 37 1
+ 38 39
+ 0 40
+ 37 41
* 37 5
+ 43 23
+ 0 44
+ 21 45
= 42 46
imp 47 33
all 48
imp 49 33
imp 50 33
hyp
spec 51 17 52
* 5 0
+ 18 54
+ 0 55
+ 5 56
* 1 0
+ 22 58
+ 0 59
+ 1 60
= 57 61
spec 34 0 52
* 21 0
+ 22 64
+ 0 65
+ 21 66
= 67 1
+ 27 54
+ 0 69
+ 5 70
= 1 71
= 71 8
= 70 1
+ 0 5
spec 3 5 52
= 70 2
= 69 1
+ 5 0
add0 5
law 80
+ 5 58
+ 21 54
+ 21 1
= 83 84
mul0 1
law 86
refl 82
law 88
subst 85 58 0 87 89
+ 1 54
= 69 91
spec 19 5 52
refl 59
law 94
subst 92 22 5 93 95
subst 78 82 79 90 96
subst 78 79 5 81 97
refl 60
law 99
subst 77 59 5 98 100
subst 74 75 5 76 101
refl 61
law 103
subst 73 60 5 102 104
subst 72 61 13 105 104
+ 1 21
= 84 107
spec 15 5 52
spec 108 1 109
= 67 84
= 66 1
spec 3 1 52
= 66 2
= 65 1
+ 1 0
add0 1
law 117
+ 5 64
= 119 8
mul0 5
law 121
refl 91
law 123
subst 120 54 0 122 124
+ 1 64
= 65 126
spec 19 1 52
refl 55
law 129
subst 127 18 1 128 130
subst 115 91 116 125 131
subst 115 116 1 118 132
refl 56
law 134
subst 114 55 1 133 135
subst 112 2 1 113 136
refl 57
law 138
subst 111 56 1 137 139
subst 68 8 13 110 140
subst 68 13 61 106 141
mp 62 63 142
intro 143
mp 36 53 144
intro 145
gen 146
gen 147
intro 148
= 22 1
+ 58 1
+ 54 5
= 152 1
= 152 13
refl 151
law 155
subst 154 58 0 87 156
subst 153 2 1 113 157
mulS 1 0
law 159
subst 150 151 1 158 160
gen 161
mp 20 149 162
intro 163
s 1
+ 5 165
+ 165 5
= 166 167
imp 14 168
all 169
= 116 2
ind 14
= 79 1
= 1 75
refl 2
law 175
subst 174 2 1 113 176
subst 173 1 2 177 118
mp 171 172 178
+ 21 6
= 180 1
+ 21 5
s 182
= 183 1
s 13
+ 6 21
= 1 186
spec 11 1 52
spec 10 5 188
refl 167
law 190
subst 187 167 185 189 191
= 183 165
refl 9
law 194
subst 193 8 13 52 195
subst 184 185 167 192 196
addS 5 1
law 198
subst 181 9 167 197 199
intro 200
gen 201
mp 170 179 202
gen 203
mp 16 164 204
intro 205
+ 6 165
s 166
= 207 208
imp 10 209
all 210
+ 165 0
s 116
= 212 213
ind 10
+ 6 0
= 216 1
= 6 165
= 1 79
refl 116
law 220
subst 219 116 1 118 221
refl 165
law 223
subst 218 1 116 222 224
add0 165
law 226
subst 217 165 213 225 227
mp 214 215 228
s 21
+ 230 6
= 231 1
s 7
+ 230 5
s 234
= 235 1
s 9
s 183
= 238 165
= 1 180
refl 166
law 241
subst 240 166 9 199 242
refl 237
law 244
subst 239 9 166 243 245
= 235 165
refl 233
law 248
subst 247 7 9 52 249
subst 236 237 208 246 250
addS 6 1
law 252
subst 232 233 208 251 253
intro 254
gen 255
mp 211 229 256
gen 257
mp 12 206 258
intro 259
+ 0 165
= 261 165
imp 3 262
all 263
+ 0 0
= 265 0
ind 3
add0 0
law 268
mp 266 267 269
+ 0 6
= 271 1
s 2
s 75
= 274 165
refl 273
law 276
subst 275 2 1 52 277
addS 0 1
law 279
subst 272 273 165 278 280
intro 281
gen 282
mp 264 270 283
mp 4 260 284"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + (0 + ((n1 * n2) + (n0 * n3)))) = (n1 + (0 + ((n0 * n2) + (n1 * n3))))) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, ((n0 + (0 + ((n1 * n2) + (n0 * n3)))) = (n1 + (0 + ((n0 * n2) + (n1 * n3))))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_modeq_auto_36665d78e28c5722
