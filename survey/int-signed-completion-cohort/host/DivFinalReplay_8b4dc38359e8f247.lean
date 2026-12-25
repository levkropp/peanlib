import IntMoreReplays

namespace Replay_divfinal_auto_8b4dc38359e8f247
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
v n0
s 0
+ 1 2
+ 0 3
+ 0 0
+ 3 5
= 4 6
all 7"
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
+ 5 17
+ 0 18
= 19 1
+ 17 1
+ 1 17
+ 0 0
+ 22 23
+ 18 23
= 1 25
= 25 1
+ 21 0
add0 21
law 29
+ 21 23
+ 17 5
+ 32 23
+ 32 1
= 33 34
add0 0
law 36
refl 31
law 38
subst 35 23 0 37 39
+ 1 23
= 25 41
hyp
spec 15 1 43
spec 14 17 44
refl 24
law 46
subst 42 22 21 45 47
subst 27 31 28 40 48
subst 27 28 21 30 49
subst 26 24 21 50 47
+ 0 21
spec 3 21 43
= 19 2
+ 0 22
refl 55
law 56
subst 54 22 21 45 57
subst 20 52 21 53 58
subst 20 21 24 51 59
gen 60
intro 61
s 1
+ 5 63
+ 63 5
= 64 65
imp 14 66
all 67
+ 1 0
= 69 2
ind 14
+ 5 0
= 72 1
+ 0 5
= 1 74
spec 3 1 43
refl 2
law 77
subst 75 2 1 76 78
add0 1
law 80
subst 73 1 2 79 81
mp 70 71 82
v n2
+ 84 6
= 85 1
+ 84 5
s 87
= 88 1
s 13
+ 6 84
= 1 91
spec 11 1 43
spec 10 5 93
refl 65
law 95
subst 92 65 90 94 96
= 88 63
refl 9
law 99
subst 98 8 13 43 100
subst 89 90 65 97 101
addS 5 1
law 103
subst 86 9 65 102 104
intro 105
gen 106
mp 68 83 107
gen 108
mp 16 62 109
intro 110
+ 6 63
s 64
= 112 113
imp 10 114
all 115
+ 63 0
s 69
= 117 118
ind 10
+ 6 0
= 121 1
= 6 63
= 1 72
refl 69
law 125
subst 124 69 1 81 126
refl 63
law 128
subst 123 1 69 127 129
add0 63
law 131
subst 122 63 118 130 132
mp 119 120 133
s 84
+ 135 6
= 136 1
s 7
+ 135 5
s 139
= 140 1
s 9
s 88
= 143 63
= 1 85
refl 64
law 146
subst 145 64 9 104 147
refl 142
law 149
subst 144 9 64 148 150
= 140 63
refl 138
law 153
subst 152 7 9 43 154
subst 141 142 113 151 155
addS 6 1
law 157
subst 137 138 113 156 158
intro 159
gen 160
mp 116 134 161
gen 162
mp 12 111 163
intro 164
+ 0 63
= 166 63
imp 3 167
all 168
= 23 0
ind 3
mp 170 171 37
+ 0 6
= 173 1
s 2
s 74
= 176 63
refl 175
law 178
subst 177 2 1 43 179
addS 0 1
law 181
subst 174 175 63 180 182
intro 183
gen 184
mp 169 172 185
mp 4 165 186"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, ((0 + (n0 + (Nat.succ 0))) = ((n0 + (Nat.succ 0)) + (0 + 0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, ((0 + (n0 + (Nat.succ 0))) = ((n0 + (Nat.succ 0)) + (0 + 0)))) :=
  exportedNegative

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_divfinal_auto_8b4dc38359e8f247
