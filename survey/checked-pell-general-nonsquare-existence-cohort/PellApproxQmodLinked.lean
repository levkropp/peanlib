import Replay

namespace PellApproxQmodLinked
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n1
v n0
* 0 1
z
= 2 3
= 0 3
bot
imp 5 6
= 1 3
imp 7 8
imp 4 9
all 10
all 11
v n3
v n2
+ 13 14
* 15 0
+ 13 16
* 15 1
+ 14 18
= 17 19
imp 20 6
all 21
imp 22 6
imp 23 6
all 24
imp 25 6
imp 4 26
all 27
all 28
imp 12 29"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "z
v n0
+ 0 1
= 2 1
all 3
s 0
* 1 5
= 6 1
all 7
v n1
* 9 1
= 10 0
= 9 0
bot
imp 12 13
= 1 0
imp 14 15
imp 11 16
all 17
all 18
imp 19 19
v n3
v n2
+ 21 22
* 23 9
+ 21 24
* 23 1
+ 22 26
= 25 27
imp 28 13
all 29
imp 30 13
imp 31 13
all 32
imp 33 13
hyp
+ 22 9
* 36 0
+ 22 37
* 36 1
+ 9 39
= 38 40
imp 41 13
all 42
imp 43 13
spec 32 0 35
+ 9 1
* 46 0
+ 9 47
* 46 5
+ 1 49
= 48 50
spec 42 5 35
+ 22 1
* 53 0
+ 22 54
* 53 5
+ 1 56
= 55 57
= 1 9
* 22 1
= 60 0
= 22 0
imp 62 13
imp 63 15
imp 61 64
mp 19 35 35
spec 18 9 66
spec 65 1 67
mp 11 68 35
mp 14 69 35
refl 1
law 71
subst 59 1 0 70 72
+ 22 0
* 74 0
+ 22 75
= 76 1
+ 9 0
* 78 5
+ 0 79
* 74 5
+ 0 81
= 1 82
= 82 1
+ 0 9
spec 3 9 35
= 82 2
= 81 1
* 9 5
spec 7 9 35
= 81 6
add0 9
law 92
refl 79
law 94
subst 91 78 9 93 95
subst 88 89 9 90 96
refl 80
law 98
subst 87 79 9 97 99
subst 84 85 9 86 100
subst 83 80 9 101 99
= 76 53
* 78 0
= 75 1
* 9 0
mul0 9
law 107
* 1 0
= 75 109
refl 104
law 111
subst 110 78 9 93 112
subst 105 106 0 108 113
+ 9 104
refl 115
law 116
subst 103 104 0 114 117
subst 77 78 9 93 118
subst 77 9 80 102 119
subst 58 0 1 73 120
mp 51 52 121
intro 122
mp 44 45 123
intro 124
mp 34 35 125
intro 126
* 36 5
+ 22 128
= 129 40
imp 130 13
all 131
imp 132 13
spec 32 5 35
+ 9 49
+ 1 47
= 135 136
spec 131 0 35
+ 1 9
* 139 5
+ 1 140
* 139 0
+ 9 142
= 141 143
= 1 22
refl 9
law 146
subst 145 9 0 35 147
* 85 5
+ 0 149
= 150 1
* 2 0
+ 1 152
* 85 0
+ 9 154
= 1 155
= 155 1
+ 1 0
add0 1
law 159
= 155 46
= 154 1
mul0 1
law 163
= 154 109
spec 3 1 35
refl 152
law 167
subst 165 2 1 166 168
subst 162 109 0 164 169
refl 153
law 171
subst 161 152 0 170 172
subst 157 158 1 160 173
subst 156 153 1 174 172
= 150 2
* 2 5
= 149 1
spec 7 1 35
= 149 6
refl 177
law 181
subst 180 2 1 166 182
subst 178 6 1 179 183
+ 0 177
refl 185
law 186
subst 176 177 1 184 187
subst 151 2 1 166 188
subst 151 1 153 175 189
subst 144 0 9 148 190
mp 137 138 191
intro 192
mp 133 134 193
intro 194
mp 34 35 195
intro 196
mp 14 127 197
intro 198
dne 199
intro 200
gen 201
gen 202
intro 203
intro 204
intro 35
mp 20 205 206
intro 207
= 89 1
+ 109 1
+ 106 9
= 211 1
= 211 139
refl 210
law 214
subst 213 109 0 164 215
subst 212 2 1 166 216
mulS 1 0
law 218
subst 209 210 1 217 219
gen 220
mp 8 208 221
intro 222
s 1
+ 0 224
= 225 224
imp 3 226
all 227
+ 0 0
= 229 0
ind 3
add0 0
law 232
mp 230 231 233
s 9
+ 0 235
= 236 1
s 2
s 85
= 239 224
refl 238
law 241
subst 240 2 1 35 242
addS 0 1
law 244
subst 237 238 224 243 245
intro 246
gen 247
mp 228 234 248
mp 4 223 249"
run_cmd PeanisMeta.Checked.install ``target ``certificate `PellApproxQmodLinked.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 * n1) = 0) → (((n0 = 0) → False) → (n1 = 0))))) → (∀ n0 : Nat, (∀ n1 : Nat, (((n0 * n1) = 0) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + ((n0 + n1) * n2)) = (n1 + ((n0 + n1) * n3))) → False)) → False) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 * n1) = 0) → (((n0 = 0) → False) → (n1 = 0))))) → (∀ n0 : Nat, (∀ n1 : Nat, (((n0 * n1) = 0) → (∃ n2 : Nat, (∃ n3 : Nat, ((n0 + ((n0 + n1) * n2)) = (n1 + ((n0 + n1) * n3))))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms verified
#print axioms paProof
#print axioms paSound
#print axioms paConsistent
#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [ ``verified, ``paProof, ``paSound, ``paConsistent, ``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end PellApproxQmodLinked
