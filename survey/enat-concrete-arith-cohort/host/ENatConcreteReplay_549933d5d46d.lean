import IntMoreReplays

namespace Replay_enatc_addcancel_549933d5d46d
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n2
v n1
+ 0 1
v n0
+ 0 3
= 2 4
= 1 3
imp 5 6
imp 6 5
bot
imp 8 9
imp 7 10
imp 11 9
all 12
all 13
all 14"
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
= 5 1
+ 17 5
= 32 18
imp 31 33
imp 33 31
hyp
v n3
+ 1 37
= 38 13
= 37 5
imp 39 40
all 41
spec 29 5 36
spec 42 1 43
spec 27 17 44
mp 33 45 36
intro 46
mp 35 36 47
+ 37 17
+ 37 1
= 49 50
refl 32
law 52
subst 51 5 1 36 53
intro 54
mp 34 48 55
intro 56
gen 57
gen 58
gen 59
intro 60
= 50 18
= 37 17
imp 62 63
v n4
+ 65 1
= 66 8
= 65 5
imp 67 68
all 69
spec 23 17 36
spec 70 5 71
spec 64 1 72
+ 37 5
= 74 1
+ 5 37
= 76 1
spec 15 1 36
spec 14 5 78
subst 77 13 8 79 36
= 50 38
spec 15 17 36
spec 81 1 82
subst 75 25 8 80 83
mp 19 73 84
intro 85
gen 86
gen 87
gen 88
mp 30 61 89
intro 90
s 1
+ 17 92
+ 5 92
= 93 94
imp 95 20
imp 21 96
all 97
+ 5 0
+ 1 0
= 99 100
imp 101 31
ind 21
= 17 1
+ 17 0
= 105 1
add0 1
law 107
subst 106 100 1 108 36
= 1 105
add0 5
law 111
refl 99
law 113
subst 110 99 5 112 114
subst 104 99 1 109 115
intro 116
mp 102 103 117
s 18
= 119 9
inj 18 8
law 121
s 74
= 123 1
+ 37 6
= 125 1
addS 5 1
law 127
subst 126 94 9 128 36
= 1 125
addS 17 1
law 131
refl 93
law 133
subst 130 93 119 132 134
subst 124 93 9 129 135
mp 120 122 136
mp 19 36 137
intro 138
intro 139
gen 140
mp 98 118 141
gen 142
gen 143
mp 24 91 144
intro 145
+ 92 5
= 94 147
imp 14 148
all 149
= 100 2
ind 14
= 99 1
+ 0 5
= 1 154
spec 3 1 36
refl 2
law 157
subst 155 2 1 156 158
subst 153 1 2 159 108
mp 151 152 160
+ 17 6
= 162 1
s 32
= 164 1
s 13
+ 6 17
= 1 167
spec 11 1 36
spec 10 5 169
refl 147
law 171
subst 168 147 166 170 172
= 164 92
refl 9
law 175
subst 174 8 13 36 176
subst 165 166 147 173 177
subst 163 9 147 178 128
intro 179
gen 180
mp 150 161 181
gen 182
mp 16 146 183
intro 184
+ 6 92
s 94
= 186 187
imp 10 188
all 189
+ 92 0
s 100
= 191 192
ind 10
+ 6 0
= 195 1
= 6 92
= 1 99
refl 100
law 199
subst 198 100 1 108 200
refl 92
law 202
subst 197 1 100 201 203
add0 92
law 205
subst 196 92 192 204 206
mp 193 194 207
s 17
+ 209 6
= 210 1
s 7
+ 209 5
s 213
= 214 1
s 9
s 164
= 217 92
= 1 162
refl 94
law 220
subst 219 94 9 128 221
refl 216
law 223
subst 218 9 94 222 224
= 214 92
refl 212
law 227
subst 226 7 9 36 228
subst 215 216 187 225 229
addS 6 1
law 231
subst 211 212 187 230 232
intro 233
gen 234
mp 190 208 235
gen 236
mp 12 185 237
intro 238
+ 0 92
= 240 92
imp 3 241
all 242
+ 0 0
= 244 0
ind 3
add0 0
law 247
mp 245 246 248
+ 0 6
= 250 1
s 2
s 154
= 253 92
refl 252
law 255
subst 254 2 1 36 256
addS 0 1
law 258
subst 251 252 92 257 259
intro 260
gen 261
mp 243 249 262
mp 4 239 263"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 + n1) = (n0 + n2)) → (n1 = n2)) → (((n1 = n2) → ((n0 + n1) = (n0 + n2))) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 + n1) = (n0 + n2)) → (n1 = n2)) ∧ ((n1 = n2) → ((n0 + n1) = (n0 + n2))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_enatc_addcancel_549933d5d46d
