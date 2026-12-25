import IntTrancheReplays

namespace Replay_modeq_auto_8c41087a147d475c
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n3
v n2
v n4
v n1
* 2 3
v n5
v n0
* 5 6
+ 4 7
+ 1 8
+ 0 9
* 5 3
* 2 6
+ 11 12
+ 0 13
+ 1 14
= 10 15
bot
imp 16 17
all 18
imp 19 17
imp 20 17
all 21
imp 22 17
all 23
all 24
all 25
all 26"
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
v n3
* 18 0
v n4
* 20 1
+ 19 21
+ 5 22
+ 17 23
* 20 0
* 18 1
+ 25 26
+ 17 27
+ 5 28
= 24 29
bot
imp 30 31
all 32
imp 33 31
* 20 5
v n5
* 36 1
+ 35 37
+ 17 38
+ 18 39
* 36 5
+ 41 21
+ 18 42
+ 17 43
= 40 44
imp 45 31
all 46
imp 47 31
imp 48 31
hyp
spec 49 0 50
* 17 0
+ 52 19
+ 1 53
+ 5 54
+ 19 52
+ 5 56
+ 1 57
= 55 58
spec 32 0 50
+ 19 25
+ 5 61
+ 17 62
= 63 1
+ 25 19
+ 17 65
+ 5 66
= 1 67
= 67 8
= 66 1
+ 5 0
add0 5
law 72
+ 17 1
= 66 74
= 65 1
+ 0 0
add0 0
law 78
+ 0 52
+ 0 19
= 81 2
mul0 17
law 83
refl 80
law 85
subst 82 52 0 84 86
+ 1 19
= 65 88
mul0 18
law 90
refl 56
law 92
subst 89 19 0 91 93
subst 76 80 77 87 94
subst 76 77 0 79 95
refl 57
law 97
subst 75 56 0 96 98
subst 70 71 5 73 99
refl 58
law 101
subst 69 57 5 100 102
subst 68 58 13 103 102
+ 1 17
= 74 105
spec 15 5 50
spec 106 1 107
= 63 74
= 62 1
+ 1 0
add0 1
law 112
= 62 8
= 61 1
+ 0 25
= 116 2
refl 81
law 118
subst 117 19 0 91 119
+ 1 25
= 61 121
refl 53
law 123
subst 122 52 0 84 124
subst 115 81 77 120 125
subst 115 77 0 79 126
refl 54
law 128
subst 114 53 0 127 129
subst 110 111 1 113 130
refl 55
law 132
subst 109 54 1 131 133
subst 64 8 13 108 134
subst 64 13 58 104 135
mp 59 60 136
intro 137
mp 34 51 138
intro 139
gen 140
gen 141
gen 142
gen 143
intro 144
s 1
+ 5 146
+ 146 5
= 147 148
imp 14 149
all 150
= 111 2
ind 14
= 71 1
+ 0 5
= 1 155
spec 3 1 50
refl 2
law 158
subst 156 2 1 157 159
subst 154 1 2 160 113
mp 152 153 161
+ 17 6
= 163 1
+ 17 5
s 165
= 166 1
s 13
+ 6 17
= 1 169
spec 11 1 50
spec 10 5 171
refl 148
law 173
subst 170 148 168 172 174
= 166 146
refl 9
law 177
subst 176 8 13 50 178
subst 167 168 148 175 179
addS 5 1
law 181
subst 164 9 148 180 182
intro 183
gen 184
mp 151 162 185
gen 186
mp 16 145 187
intro 188
+ 6 146
s 147
= 190 191
imp 10 192
all 193
+ 146 0
s 111
= 195 196
ind 10
+ 6 0
= 199 1
= 6 146
= 1 71
refl 111
law 203
subst 202 111 1 113 204
refl 146
law 206
subst 201 1 111 205 207
add0 146
law 209
subst 200 146 196 208 210
mp 197 198 211
s 17
+ 213 6
= 214 1
s 7
+ 213 5
s 217
= 218 1
s 9
s 166
= 221 146
= 1 163
refl 147
law 224
subst 223 147 9 182 225
refl 220
law 227
subst 222 9 147 226 228
= 218 146
refl 216
law 231
subst 230 7 9 50 232
subst 219 220 191 229 233
addS 6 1
law 235
subst 215 216 191 234 236
intro 237
gen 238
mp 194 212 239
gen 240
mp 12 189 241
intro 242
+ 0 146
= 244 146
imp 3 245
all 246
= 77 0
ind 3
mp 248 249 79
+ 0 6
= 251 1
s 2
s 155
= 254 146
refl 253
law 256
subst 255 2 1 50 257
addS 0 1
law 259
subst 252 253 146 258 260
intro 261
gen 262
mp 247 250 263
mp 4 243 264"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((n2 + (n3 + ((n1 * n4) + (n0 * n5)))) = (n3 + (n2 + ((n0 * n4) + (n1 * n5))))) → False)) → False) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, ((n2 + (n3 + ((n1 * n4) + (n0 * n5)))) = (n3 + (n2 + ((n0 * n4) + (n1 * n5))))))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_modeq_auto_8c41087a147d475c
