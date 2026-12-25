import IntMoreReplays

namespace Replay_enatl_succpos_c8bb78801581
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n1
s 0
v n0
+ 1 2
= 3 1
bot
imp 4 5
all 6
imp 7 5
all 8"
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
s 1
+ 17 0
= 18 17
= 7 6
bot
imp 20 21
hyp
spec 22 0 23
+ 6 0
= 25 1
s 0
+ 27 1
= 1 6
= 6 1
+ 1 27
spec 15 1 23
spec 14 27 32
+ 5 27
= 1 34
= 34 1
+ 1 0
s 37
+ 5 0
s 39
= 40 17
add0 1
law 42
refl 38
law 44
subst 41 37 1 43 45
addS 1 0
law 47
subst 36 38 17 46 48
refl 31
law 50
subst 35 31 17 49 51
subst 30 31 28 33 52
refl 17
law 54
subst 29 17 28 53 55
+ 28 0
add0 28
law 58
= 25 37
refl 18
law 61
subst 60 17 28 53 62
subst 26 57 28 59 63
subst 26 28 17 56 64
mp 19 24 65
intro 66
gen 67
intro 68
+ 5 17
+ 17 5
= 70 71
imp 14 72
all 73
= 37 2
ind 14
= 39 1
+ 0 5
= 1 78
spec 3 1 23
refl 2
law 81
subst 79 2 1 80 82
subst 77 1 2 83 43
mp 75 76 84
v n2
+ 86 6
= 87 1
+ 86 5
s 89
= 90 1
s 13
+ 6 86
= 1 93
spec 11 1 23
spec 10 5 95
refl 71
law 97
subst 94 71 92 96 98
= 90 17
refl 9
law 101
subst 100 8 13 23 102
subst 91 92 71 99 103
addS 5 1
law 105
subst 88 9 71 104 106
intro 107
gen 108
mp 74 85 109
gen 110
mp 16 69 111
intro 112
+ 6 17
s 70
= 114 115
imp 10 116
all 117
= 18 38
ind 10
= 6 17
= 1 39
refl 37
law 123
subst 122 37 1 43 124
subst 121 1 37 125 55
add0 17
law 127
subst 26 17 38 126 128
mp 119 120 129
s 86
+ 131 6
= 132 1
s 7
+ 131 5
s 135
= 136 1
s 9
s 90
= 139 17
= 1 87
refl 70
law 142
subst 141 70 9 106 143
refl 138
law 145
subst 140 9 70 144 146
= 136 17
refl 134
law 149
subst 148 7 9 23 150
subst 137 138 115 147 151
addS 6 1
law 153
subst 133 134 115 152 154
intro 155
gen 156
mp 118 130 157
gen 158
mp 12 113 159
intro 160
+ 0 17
= 162 17
imp 3 163
all 164
+ 0 0
= 166 0
ind 3
add0 0
law 169
mp 167 168 170
+ 0 6
= 172 1
s 2
s 78
= 175 17
refl 174
law 177
subst 176 2 1 23 178
addS 0 1
law 180
subst 173 174 17 179 181
intro 182
gen 183
mp 165 171 184
mp 4 161 185"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, ((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ n0)) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ n0)))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_enatl_succpos_c8bb78801581
