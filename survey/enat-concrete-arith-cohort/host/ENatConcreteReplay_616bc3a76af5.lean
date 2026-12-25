import IntMoreReplays

namespace Replay_enatc_subcancel_616bc3a76af5
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n2
v n1
+ 0 1
v n3
= 2 3
v n0
+ 1 5
= 6 3
= 5 0
imp 7 8
imp 4 9
all 10
all 11
all 12
all 13"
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
+ 1 17
= 25 13
imp 26 20
all 27
all 28
all 29
+ 5 17
= 31 8
v n3
= 1 33
+ 1 33
= 35 13
= 33 5
imp 36 37
v n4
+ 1 39
= 40 13
= 39 5
imp 41 42
all 43
hyp
spec 29 17 45
spec 44 1 46
spec 38 5 47
mp 32 48 45
refl 17
law 50
subst 34 17 1 49 51
intro 52
+ 17 33
= 54 1
+ 17 5
+ 33 17
= 57 1
= 1 56
refl 8
law 60
subst 59 8 33 45 61
subst 58 33 8 62 45
= 1 57
+ 33 1
= 65 35
spec 15 17 45
spec 66 5 67
refl 56
law 69
subst 64 56 31 68 70
subst 55 56 8 63 71
mp 32 53 72
intro 73
intro 74
gen 75
gen 76
gen 77
gen 78
intro 79
= 65 18
= 33 17
imp 81 82
+ 39 1
= 84 8
imp 85 42
all 86
spec 23 17 45
spec 87 5 88
spec 83 1 89
+ 33 5
= 91 1
+ 5 33
= 93 1
spec 15 1 45
spec 14 5 95
subst 94 13 8 96 45
spec 66 1 67
subst 92 25 8 97 98
mp 19 90 99
intro 100
gen 101
gen 102
gen 103
mp 30 80 104
intro 105
s 1
+ 17 107
+ 5 107
= 108 109
imp 110 20
imp 21 111
all 112
+ 5 0
+ 1 0
= 114 115
= 5 1
imp 116 117
ind 21
= 17 1
+ 17 0
= 121 1
add0 1
law 123
subst 122 115 1 124 45
= 1 121
add0 5
law 127
refl 114
law 129
subst 126 114 5 128 130
subst 120 114 1 125 131
intro 132
mp 118 119 133
s 18
= 135 9
inj 18 8
law 137
s 91
= 139 1
+ 33 6
= 141 1
addS 5 1
law 143
subst 142 109 9 144 45
= 1 141
addS 17 1
law 147
refl 108
law 149
subst 146 108 135 148 150
subst 140 108 9 145 151
mp 136 138 152
mp 19 45 153
intro 154
intro 155
gen 156
mp 113 134 157
gen 158
gen 159
mp 24 106 160
intro 161
+ 107 5
= 109 163
imp 14 164
all 165
= 115 2
ind 14
= 114 1
+ 0 5
= 1 170
spec 3 1 45
refl 2
law 173
subst 171 2 1 172 174
subst 169 1 2 175 124
mp 167 168 176
+ 17 6
= 178 1
s 56
= 180 1
s 13
+ 6 17
= 1 183
spec 11 1 45
spec 10 5 185
refl 163
law 187
subst 184 163 182 186 188
= 180 107
refl 9
law 191
subst 190 8 13 45 192
subst 181 182 163 189 193
subst 179 9 163 194 144
intro 195
gen 196
mp 166 177 197
gen 198
mp 16 162 199
intro 200
+ 6 107
s 109
= 202 203
imp 10 204
all 205
+ 107 0
s 115
= 207 208
ind 10
+ 6 0
= 211 1
= 6 107
= 1 114
refl 115
law 215
subst 214 115 1 124 216
refl 107
law 218
subst 213 1 115 217 219
add0 107
law 221
subst 212 107 208 220 222
mp 209 210 223
s 17
+ 225 6
= 226 1
s 7
+ 225 5
s 229
= 230 1
s 9
s 180
= 233 107
= 1 178
refl 109
law 236
subst 235 109 9 144 237
refl 232
law 239
subst 234 9 109 238 240
= 230 107
refl 228
law 243
subst 242 7 9 45 244
subst 231 232 203 241 245
addS 6 1
law 247
subst 227 228 203 246 248
intro 249
gen 250
mp 206 224 251
gen 252
mp 12 201 253
intro 254
+ 0 107
= 256 107
imp 3 257
all 258
+ 0 0
= 260 0
ind 3
add0 0
law 263
mp 261 262 264
+ 0 6
= 266 1
s 2
s 170
= 269 107
refl 268
law 271
subst 270 2 1 45 272
addS 0 1
law 274
subst 267 268 107 273 275
intro 276
gen 277
mp 259 265 278
mp 4 255 279"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n1 + n2) = n0) → (((n2 + n3) = n0) → (n3 = n1))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n1 + n2) = n0) → (((n2 + n3) = n0) → (n3 = n1))))))) :=
  exportedNegative

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_enatc_subcancel_616bc3a76af5
