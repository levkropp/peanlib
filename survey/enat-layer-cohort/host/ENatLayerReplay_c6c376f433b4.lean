import IntMoreReplays

namespace Replay_enatl_liftcode_c6c376f433b4
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n2
v n1
s 1
= 0 2
v n0
s 4
= 0 5
= 1 4
imp 6 7
imp 7 6
bot
imp 9 10
imp 8 11
imp 12 10
imp 3 13
all 14
all 15
all 16"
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
+ 17 1
= 18 8
= 17 5
imp 19 20
all 21
all 22
all 23
= 5 1
s 1
= 17 26
imp 25 27
imp 27 25
hyp
s 0
+ 5 31
+ 1 31
= 32 33
v n3
+ 35 1
= 36 8
= 35 5
imp 37 38
all 39
spec 23 5 30
spec 40 1 41
spec 21 31 42
mp 34 43 30
intro 44
+ 17 31
= 46 1
s 17
= 48 1
= 35 1
= 6 1
+ 31 1
= 1 32
spec 15 1 30
spec 14 31 54
refl 33
law 56
subst 53 33 52 55 57
= 32 1
+ 1 0
s 60
+ 5 0
s 62
= 63 26
add0 1
law 65
refl 61
law 67
subst 64 60 1 66 68
addS 1 0
law 70
subst 59 61 26 69 71
subst 53 33 26 72 57
subst 51 33 52 55 73
subst 51 52 33 58 74
subst 50 26 33 75 30
= 1 35
refl 17
law 78
subst 77 17 6 30 79
subst 49 17 33 76 80
+ 31 5
= 1 48
+ 1 17
= 18 84
spec 15 5 30
spec 85 31 86
= 1 46
+ 17 0
s 89
= 90 26
add0 5
law 92
refl 63
law 94
subst 91 62 5 93 95
addS 5 0
law 97
subst 47 63 6 96 98
refl 32
law 100
subst 88 32 6 99 101
subst 49 32 82 87 102
refl 6
law 104
subst 83 6 82 103 105
subst 47 82 6 106 87
subst 47 6 33 81 107
mp 34 45 108
intro 109
mp 29 30 110
= 48 26
subst 112 5 1 30 105
subst 50 6 26 113 30
intro 114
mp 28 111 115
intro 116
intro 117
gen 118
gen 119
gen 120
intro 121
+ 17 26
+ 5 26
= 123 124
imp 125 20
imp 21 126
all 127
= 62 60
imp 129 25
ind 21
= 17 1
= 89 1
subst 133 60 1 66 30
= 1 89
refl 62
law 136
subst 135 62 5 93 137
subst 132 62 1 134 138
intro 139
mp 130 131 140
s 18
= 142 9
inj 18 8
law 144
+ 35 5
s 146
= 147 1
+ 35 6
= 149 1
addS 5 1
law 151
subst 150 124 9 152 30
= 1 149
addS 17 1
law 155
refl 123
law 157
subst 154 123 142 156 158
subst 148 123 9 153 159
mp 143 145 160
mp 19 30 161
intro 162
intro 163
gen 164
mp 128 141 165
gen 166
gen 167
mp 24 122 168
intro 169
+ 26 5
= 124 171
imp 14 172
all 173
= 60 2
ind 14
= 62 1
+ 0 5
= 1 178
spec 3 1 30
refl 2
law 181
subst 179 2 1 180 182
subst 177 1 2 183 66
mp 175 176 184
+ 17 6
= 186 1
+ 17 5
s 188
= 189 1
s 13
+ 6 17
= 1 192
spec 11 1 30
spec 10 5 194
refl 171
law 196
subst 193 171 191 195 197
= 189 26
refl 9
law 200
subst 199 8 13 30 201
subst 190 191 171 198 202
subst 187 9 171 203 152
intro 204
gen 205
mp 174 185 206
gen 207
mp 16 170 208
intro 209
+ 6 26
s 124
= 211 212
imp 10 213
all 214
+ 26 0
= 216 61
ind 10
+ 6 0
= 219 1
= 6 26
= 1 62
refl 60
law 223
subst 222 60 1 66 224
refl 26
law 226
subst 221 1 60 225 227
add0 26
law 229
subst 220 26 61 228 230
mp 217 218 231
+ 48 6
= 233 1
s 7
+ 48 5
s 236
= 237 1
s 9
s 189
= 240 26
= 1 186
refl 124
law 243
subst 242 124 9 152 244
refl 239
law 246
subst 241 9 124 245 247
= 237 26
refl 235
law 250
subst 249 7 9 30 251
subst 238 239 212 248 252
addS 6 1
law 254
subst 234 235 212 253 255
intro 256
gen 257
mp 215 232 258
gen 259
mp 12 210 260
intro 261
+ 0 26
= 263 26
imp 3 264
all 265
+ 0 0
= 267 0
ind 3
add0 0
law 270
mp 268 269 271
+ 0 6
= 273 1
s 2
s 178
= 276 26
refl 275
law 278
subst 277 2 1 30 279
addS 0 1
law 281
subst 274 275 26 280 282
intro 283
gen 284
mp 266 272 285
mp 4 262 286"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n0 = (Nat.succ n1)) → ((((n0 = (Nat.succ n2)) → (n1 = n2)) → (((n1 = n2) → (n0 = (Nat.succ n2))) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n0 = (Nat.succ n1)) → (((n0 = (Nat.succ n2)) → (n1 = n2)) ∧ ((n1 = n2) → (n0 = (Nat.succ n2)))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_enatl_liftcode_c6c376f433b4
