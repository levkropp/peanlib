import Replay

namespace EisensteinFLTThreeLinked
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n5
v n4
* 0 1
z
= 2 3
v n3
v n2
* 5 6
= 7 3
v n1
v n0
* 9 10
= 11 3
+ 0 1
= 13 3
bot
imp 14 15
v n7
v n6
+ 17 18
= 11 19
imp 20 15
all 21
imp 22 15
= 11 13
imp 24 15
all 25
imp 26 15
+ 5 6
= 11 28
imp 29 15
all 30
imp 31 15
s 3
= 10 33
imp 32 34
imp 27 35
imp 23 36
all 37
s 33
s 39
* 40 10
+ 18 0
= 41 42
imp 43 15
all 44
imp 45 15
+ 9 10
= 47 3
imp 48 15
imp 46 15
+ 1 5
= 41 51
imp 52 15
all 53
imp 54 15
imp 55 15
+ 6 9
= 41 57
imp 58 15
all 59
imp 60 15
imp 27 34
imp 23 62
all 63
* 0 0
* 1 1
+ 65 66
* 67 0
* 1 0
+ 69 2
* 70 1
+ 68 71
* 5 5
* 6 6
+ 73 74
* 75 5
* 6 5
+ 77 7
* 78 6
+ 76 79
+ 72 80
* 10 9
+ 82 11
* 83 9
* 9 9
* 10 10
+ 85 86
* 87 10
+ 84 88
+ 81 89
* 70 0
* 67 1
+ 91 92
* 78 5
* 75 6
+ 94 95
+ 93 96
* 87 9
* 83 10
+ 98 99
+ 97 100
= 90 101
imp 102 15
imp 64 103
imp 61 104
imp 56 105
imp 50 106
imp 49 107
imp 12 108
imp 8 109
imp 4 110
all 111
all 112
all 113
all 114
all 115
all 116
+ 81 100
+ 97 89
= 118 119
imp 120 55
imp 117 121
imp 46 122
imp 38 123
imp 16 124
imp 12 125
imp 8 126
imp 4 127
all 128
all 129
all 130
all 131
all 132
all 133
imp 120 15
imp 117 135
imp 46 136
imp 38 137
imp 16 138
imp 12 139
imp 8 140
imp 4 141
all 142
all 143
all 144
all 145
all 146
all 147
= 11 5
imp 149 15
all 150
imp 151 15
= 11 6
imp 153 15
all 154
imp 155 15
imp 156 34
imp 152 157
all 158
* 0 5
* 1 6
+ 160 161
* 0 9
* 1 10
+ 163 164
+ 165 33
= 162 166
imp 167 15
all 168
imp 169 15
imp 170 15
all 171
imp 172 15
imp 173 15
all 174
imp 175 15
imp 176 15
all 177
imp 178 15
imp 159 179
all 180
all 181
= 6 3
imp 183 15
= 9 3
imp 185 15
= 10 3
imp 187 15
* 74 6
* 85 9
+ 189 190
* 86 10
= 191 192
imp 193 15
imp 188 194
imp 186 195
imp 184 196
all 197
all 198
all 199
imp 117 200
imp 201 15
imp 182 202
imp 203 15
imp 204 15
imp 148 205
imp 206 15
imp 207 15
imp 134 208
imp 209 15
imp 210 201"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n5
v n4
* 0 1
z
= 2 3
v n3
v n2
* 5 6
= 7 3
v n1
v n0
* 9 10
= 11 3
+ 9 10
= 13 3
bot
imp 14 15
s 3
s 17
s 18
* 19 10
v n6
+ 21 0
= 20 22
imp 23 15
all 24
imp 25 15
imp 26 15
+ 1 5
= 20 28
imp 29 15
all 30
imp 31 15
imp 32 15
+ 6 9
= 20 34
imp 35 15
all 36
imp 37 15
v n7
+ 39 21
= 11 40
imp 41 15
all 42
imp 43 15
+ 0 1
= 11 45
imp 46 15
all 47
imp 48 15
= 10 17
imp 49 50
imp 44 51
all 52
* 0 0
* 1 1
+ 54 55
* 56 0
* 1 0
+ 58 2
* 59 1
+ 57 60
* 5 5
* 6 6
+ 62 63
* 64 5
* 6 5
+ 66 7
* 67 6
+ 65 68
+ 61 69
* 10 9
+ 71 11
* 72 9
* 9 9
* 10 10
+ 74 75
* 76 10
+ 73 77
+ 70 78
* 59 0
* 56 1
+ 80 81
* 67 5
* 64 6
+ 83 84
+ 82 85
* 76 9
* 72 10
+ 87 88
+ 86 89
= 79 90
imp 91 15
imp 53 92
imp 38 93
imp 33 94
imp 27 95
imp 16 96
imp 12 97
imp 8 98
imp 4 99
all 100
all 101
all 102
all 103
all 104
all 105
= 11 5
imp 107 15
all 108
imp 109 15
= 11 6
imp 111 15
all 112
imp 113 15
imp 114 50
imp 110 115
all 116
* 0 5
* 1 6
+ 118 119
* 0 9
* 1 10
+ 121 122
+ 123 17
= 120 124
imp 125 15
all 126
imp 127 15
imp 128 15
all 129
imp 130 15
imp 131 15
all 132
imp 133 15
imp 134 15
all 135
imp 136 15
imp 117 137
all 138
all 139
= 6 3
imp 141 15
= 9 3
imp 143 15
= 10 3
imp 145 15
* 63 6
* 74 9
+ 147 148
* 75 10
= 149 150
imp 151 15
imp 146 152
imp 144 153
imp 142 154
all 155
all 156
all 157
imp 106 158
imp 159 15
imp 140 160
= 45 3
imp 162 15
+ 5 6
= 11 164
imp 165 15
all 166
imp 167 15
imp 168 50
imp 49 169
imp 44 170
all 171
+ 70 89
+ 86 78
= 173 174
imp 175 15
imp 106 176
imp 26 177
imp 172 178
imp 163 179
imp 12 180
imp 8 181
imp 4 182
all 183
all 184
all 185
all 186
all 187
all 188
imp 161 15
imp 190 15
imp 189 191
imp 175 32
imp 106 193
imp 26 194
imp 172 195
imp 163 196
imp 12 197
imp 8 198
imp 4 199
all 200
all 201
all 202
all 203
all 204
all 205
imp 192 15
imp 207 15
imp 206 208
hyp
mp 207 210 210
intro 211
intro 212
mp 209 210 213
intro 214
dne 215
mp 190 210 210
intro 217
intro 218
mp 192 216 219
intro 220
dne 221
mp 159 210 210
intro 223
intro 224
mp 161 222 225
intro 226
dne 227
mp 106 228 210
intro 229
intro 230"
run_cmd PeanisMeta.Checked.install ``target ``certificate `EisensteinFLTThreeLinked.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((n0 + n1) = 0) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = (n0 + n1)) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = (n2 + n3)) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = (n4 + n5)) → False)) → False) → (n6 = (Nat.succ 0)))))) → (((∀ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * n6) = (n0 + n1)) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n6 * n7) = 0) → (((n8 * n9) = 0) → (((n10 * n11) = 0) → ((((n10 + n11) = 0) → False) → ((((∀ n12 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * n12) = (n6 + n7)) → False)) → False) → False) → ((((∀ n12 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * n12) = (n8 + n9)) → False)) → False) → False) → (((∀ n12 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * n12) = (n10 + n11)) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (n6 + n7)) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = (n8 + n9)) → False)) → False) → (n12 = (Nat.succ 0))))) → ((((((((n6 * n6) + (n7 * n7)) * n6) + (((n7 * n6) + (n6 * n7)) * n7)) + ((((n8 * n8) + (n9 * n9)) * n8) + (((n9 * n8) + (n8 * n9)) * n9))) + ((((n11 * n10) + (n10 * n11)) * n10) + (((n10 * n10) + (n11 * n11)) * n11))) = ((((((n7 * n6) + (n6 * n7)) * n6) + (((n6 * n6) + (n7 * n7)) * n7)) + ((((n9 * n8) + (n8 * n9)) * n8) + (((n8 * n8) + (n9 * n9)) * n9))) + ((((n10 * n10) + (n11 * n11)) * n10) + (((n11 * n10) + (n10 * n11)) * n11)))) → False))))))))))))))) → ((((((((n0 * n0) + (n1 * n1)) * n0) + (((n1 * n0) + (n0 * n1)) * n1)) + ((((n2 * n2) + (n3 * n3)) * n2) + (((n3 * n2) + (n2 * n3)) * n3))) + ((((n4 * n4) + (n5 * n5)) * n4) + (((n5 * n4) + (n4 * n5)) * n5))) = ((((((n1 * n0) + (n0 * n1)) * n0) + (((n0 * n0) + (n1 * n1)) * n1)) + ((((n3 * n2) + (n2 * n3)) * n2) + (((n2 * n2) + (n3 * n3)) * n3))) + ((((n5 * n4) + (n4 * n5)) * n4) + (((n4 * n4) + (n5 * n5)) * n5)))) → ((∀ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * n6) = (n2 + n3)) → False)) → False))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((n0 + n1) = 0) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = (n0 + n1)) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = (n2 + n3)) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = (n4 + n5)) → False)) → False) → (n6 = (Nat.succ 0)))))) → (((∀ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * n6) = (n0 + n1)) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n6 * n7) = 0) → (((n8 * n9) = 0) → (((n10 * n11) = 0) → ((((n10 + n11) = 0) → False) → ((((∀ n12 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * n12) = (n6 + n7)) → False)) → False) → False) → ((((∀ n12 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * n12) = (n8 + n9)) → False)) → False) → False) → (((∀ n12 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * n12) = (n10 + n11)) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (n6 + n7)) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = (n8 + n9)) → False)) → False) → (n12 = (Nat.succ 0))))) → ((((((((n6 * n6) + (n7 * n7)) * n6) + (((n7 * n6) + (n6 * n7)) * n7)) + ((((n8 * n8) + (n9 * n9)) * n8) + (((n9 * n8) + (n8 * n9)) * n9))) + ((((n11 * n10) + (n10 * n11)) * n10) + (((n10 * n10) + (n11 * n11)) * n11))) = ((((((n7 * n6) + (n6 * n7)) * n6) + (((n6 * n6) + (n7 * n7)) * n7)) + ((((n9 * n8) + (n8 * n9)) * n8) + (((n8 * n8) + (n9 * n9)) * n9))) + ((((n10 * n10) + (n11 * n11)) * n10) + (((n11 * n10) + (n10 * n11)) * n11)))) → False))))))))))))))) → ((((((((n0 * n0) + (n1 * n1)) * n0) + (((n1 * n0) + (n0 * n1)) * n1)) + ((((n2 * n2) + (n3 * n3)) * n2) + (((n3 * n2) + (n2 * n3)) * n3))) + ((((n4 * n4) + (n5 * n5)) * n4) + (((n5 * n4) + (n4 * n5)) * n5))) = ((((((n1 * n0) + (n0 * n1)) * n0) + (((n0 * n0) + (n1 * n1)) * n1)) + ((((n3 * n2) + (n2 * n3)) * n2) + (((n2 * n2) + (n3 * n3)) * n3))) + ((((n5 * n4) + (n4 * n5)) * n4) + (((n4 * n4) + (n5 * n5)) * n5)))) → False)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, ((((n0 * n2) + (n1 * n3)) = (((n0 * n4) + (n1 * n5)) + (Nat.succ 0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((n4 + n5) = 0) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * n6) = (n0 + n1)) → False)) → False) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * n6) = (n2 + n3)) → False)) → False) → False) → (((∀ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * n6) = (n4 + n5)) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = (n0 + n1)) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = (n2 + n3)) → False)) → False) → (n6 = (Nat.succ 0))))) → ((((((((n0 * n0) + (n1 * n1)) * n0) + (((n1 * n0) + (n0 * n1)) * n1)) + ((((n2 * n2) + (n3 * n3)) * n2) + (((n3 * n2) + (n2 * n3)) * n3))) + ((((n5 * n4) + (n4 * n5)) * n4) + (((n4 * n4) + (n5 * n5)) * n5))) = ((((((n1 * n0) + (n0 * n1)) * n0) + (((n0 * n0) + (n1 * n1)) * n1)) + ((((n3 * n2) + (n2 * n3)) * n2) + (((n2 * n2) + (n3 * n3)) * n3))) + ((((n4 * n4) + (n5 * n5)) * n4) + (((n5 * n4) + (n4 * n5)) * n5)))) → False))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = 0) → False) → (((n1 = 0) → False) → (((n2 = 0) → False) → (((((n0 * n0) * n0) + ((n1 * n1) * n1)) = ((n2 * n2) * n2)) → False)))))))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((n4 + n5) = 0) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * n6) = (n0 + n1)) → False)) → False) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * n6) = (n2 + n3)) → False)) → False) → False) → (((∀ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * n6) = (n4 + n5)) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = (n0 + n1)) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = (n2 + n3)) → False)) → False) → (n6 = (Nat.succ 0))))) → ((((((((n0 * n0) + (n1 * n1)) * n0) + (((n1 * n0) + (n0 * n1)) * n1)) + ((((n2 * n2) + (n3 * n3)) * n2) + (((n3 * n2) + (n2 * n3)) * n3))) + ((((n5 * n4) + (n4 * n5)) * n4) + (((n4 * n4) + (n5 * n5)) * n5))) = ((((((n1 * n0) + (n0 * n1)) * n0) + (((n0 * n0) + (n1 * n1)) * n1)) + ((((n3 * n2) + (n2 * n3)) * n2) + (((n2 * n2) + (n3 * n3)) * n3))) + ((((n4 * n4) + (n5 * n5)) * n4) + (((n5 * n4) + (n4 * n5)) * n5)))) → False))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = 0) → False) → (((n1 = 0) → False) → (((n2 = 0) → False) → (((((n0 * n0) * n0) + ((n1 * n1) * n1)) = ((n2 * n2) * n2)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((n0 + n1) = 0) → False) → ((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = (n0 + n1))) → ((∃ n7 : Nat, ((n6 * n7) = (n2 + n3))) → ((∃ n7 : Nat, ((n6 * n7) = (n4 + n5))) → (n6 = (Nat.succ 0)))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) * n6) = (n0 + n1))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n6 * n7) = 0) → (((n8 * n9) = 0) → (((n10 * n11) = 0) → ((((n10 + n11) = 0) → False) → (((∃ n12 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) * n12) = (n6 + n7))) → False) → (((∃ n12 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) * n12) = (n8 + n9))) → False) → ((∃ n12 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) * n12) = (n10 + n11))) → ((∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (n6 + n7))) → ((∃ n13 : Nat, ((n12 * n13) = (n8 + n9))) → (n12 = (Nat.succ 0))))) → ((((((((n6 * n6) + (n7 * n7)) * n6) + (((n7 * n6) + (n6 * n7)) * n7)) + ((((n8 * n8) + (n9 * n9)) * n8) + (((n9 * n8) + (n8 * n9)) * n9))) + ((((n11 * n10) + (n10 * n11)) * n10) + (((n10 * n10) + (n11 * n11)) * n11))) = ((((((n7 * n6) + (n6 * n7)) * n6) + (((n6 * n6) + (n7 * n7)) * n7)) + ((((n9 * n8) + (n8 * n9)) * n8) + (((n8 * n8) + (n9 * n9)) * n9))) + ((((n10 * n10) + (n11 * n11)) * n10) + (((n11 * n10) + (n10 * n11)) * n11)))) → False))))))))))))))) → ((((((((n0 * n0) + (n1 * n1)) * n0) + (((n1 * n0) + (n0 * n1)) * n1)) + ((((n2 * n2) + (n3 * n3)) * n2) + (((n3 * n2) + (n2 * n3)) * n3))) + ((((n4 * n4) + (n5 * n5)) * n4) + (((n5 * n4) + (n4 * n5)) * n5))) = ((((((n1 * n0) + (n0 * n1)) * n0) + (((n0 * n0) + (n1 * n1)) * n1)) + ((((n3 * n2) + (n2 * n3)) * n2) + (((n2 * n2) + (n3 * n3)) * n3))) + ((((n5 * n4) + (n4 * n5)) * n4) + (((n4 * n4) + (n5 * n5)) * n5)))) → (∃ n6 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) * n6) = (n2 + n3))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((n0 + n1) = 0) → False) → ((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = (n0 + n1))) → ((∃ n7 : Nat, ((n6 * n7) = (n2 + n3))) → ((∃ n7 : Nat, ((n6 * n7) = (n4 + n5))) → (n6 = (Nat.succ 0)))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) * n6) = (n0 + n1))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n6 * n7) = 0) → (((n8 * n9) = 0) → (((n10 * n11) = 0) → ((((n10 + n11) = 0) → False) → (((∃ n12 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) * n12) = (n6 + n7))) → False) → (((∃ n12 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) * n12) = (n8 + n9))) → False) → ((∃ n12 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) * n12) = (n10 + n11))) → ((∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (n6 + n7))) → ((∃ n13 : Nat, ((n12 * n13) = (n8 + n9))) → (n12 = (Nat.succ 0))))) → ((((((((n6 * n6) + (n7 * n7)) * n6) + (((n7 * n6) + (n6 * n7)) * n7)) + ((((n8 * n8) + (n9 * n9)) * n8) + (((n9 * n8) + (n8 * n9)) * n9))) + ((((n11 * n10) + (n10 * n11)) * n10) + (((n10 * n10) + (n11 * n11)) * n11))) = ((((((n7 * n6) + (n6 * n7)) * n6) + (((n6 * n6) + (n7 * n7)) * n7)) + ((((n9 * n8) + (n8 * n9)) * n8) + (((n8 * n8) + (n9 * n9)) * n9))) + ((((n10 * n10) + (n11 * n11)) * n10) + (((n11 * n10) + (n10 * n11)) * n11)))) → False))))))))))))))) → ((((((((n0 * n0) + (n1 * n1)) * n0) + (((n1 * n0) + (n0 * n1)) * n1)) + ((((n2 * n2) + (n3 * n3)) * n2) + (((n3 * n2) + (n2 * n3)) * n3))) + ((((n4 * n4) + (n5 * n5)) * n4) + (((n5 * n4) + (n4 * n5)) * n5))) = ((((((n1 * n0) + (n0 * n1)) * n0) + (((n0 * n0) + (n1 * n1)) * n1)) + ((((n3 * n2) + (n2 * n3)) * n2) + (((n2 * n2) + (n3 * n3)) * n3))) + ((((n5 * n4) + (n4 * n5)) * n4) + (((n4 * n4) + (n5 * n5)) * n5)))) → False)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((n0 * n2) + (n1 * n3)) = (((n0 * n4) + (n1 * n5)) + (Nat.succ 0)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((n4 + n5) = 0) → False) → (((∃ n6 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) * n6) = (n0 + n1))) → False) → (((∃ n6 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) * n6) = (n2 + n3))) → False) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) * n6) = (n4 + n5))) → ((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = (n0 + n1))) → ((∃ n7 : Nat, ((n6 * n7) = (n2 + n3))) → (n6 = (Nat.succ 0))))) → ((((((((n0 * n0) + (n1 * n1)) * n0) + (((n1 * n0) + (n0 * n1)) * n1)) + ((((n2 * n2) + (n3 * n3)) * n2) + (((n3 * n2) + (n2 * n3)) * n3))) + ((((n5 * n4) + (n4 * n5)) * n4) + (((n4 * n4) + (n5 * n5)) * n5))) = ((((((n1 * n0) + (n0 * n1)) * n0) + (((n0 * n0) + (n1 * n1)) * n1)) + ((((n3 * n2) + (n2 * n3)) * n2) + (((n2 * n2) + (n3 * n3)) * n3))) + ((((n4 * n4) + (n5 * n5)) * n4) + (((n5 * n4) + (n4 * n5)) * n5)))) → False))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = 0) → False) → (((n1 = 0) → False) → (((n2 = 0) → False) → (((((n0 * n0) * n0) + ((n1 * n1) * n1)) = ((n2 * n2) * n2)) → False))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((n4 + n5) = 0) → False) → (((∃ n6 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) * n6) = (n0 + n1))) → False) → (((∃ n6 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) * n6) = (n2 + n3))) → False) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) * n6) = (n4 + n5))) → ((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = (n0 + n1))) → ((∃ n7 : Nat, ((n6 * n7) = (n2 + n3))) → (n6 = (Nat.succ 0))))) → ((((((((n0 * n0) + (n1 * n1)) * n0) + (((n1 * n0) + (n0 * n1)) * n1)) + ((((n2 * n2) + (n3 * n3)) * n2) + (((n3 * n2) + (n2 * n3)) * n3))) + ((((n5 * n4) + (n4 * n5)) * n4) + (((n4 * n4) + (n5 * n5)) * n5))) = ((((((n1 * n0) + (n0 * n1)) * n0) + (((n0 * n0) + (n1 * n1)) * n1)) + ((((n3 * n2) + (n2 * n3)) * n2) + (((n2 * n2) + (n3 * n3)) * n3))) + ((((n4 * n4) + (n5 * n5)) * n4) + (((n5 * n4) + (n4 * n5)) * n5)))) → False))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = 0) → False) → (((n1 = 0) → False) → (((n2 = 0) → False) → (((((n0 * n0) * n0) + ((n1 * n1) * n1)) = ((n2 * n2) * n2)) → False))))))))) :=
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
end EisensteinFLTThreeLinked
