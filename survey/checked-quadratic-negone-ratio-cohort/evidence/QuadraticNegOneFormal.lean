import QuadraticFormalLinks
import QuadraticNegOneLinked
namespace Peanlib.QuadraticNegOneFormal
open Peanis
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
noncomputable def fullTarget : Form := Peanlib.QuadraticLinks.implicationBody QuadraticNegOneLinked.target
def expectedFullTarget : Form := peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n4
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n5
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
v n2
s 27
v n3
= 28 29
= 2 0
= 11 0
imp 31 32
+ 1 3
= 34 2
imp 35 7
all 36
imp 37 7
s 11
+ 39 3
= 40 2
imp 41 7
all 42
imp 43 7
* 2 27
+ 45 3
= 46 5
imp 47 7
imp 44 48
imp 49 7
imp 50 7
all 51
imp 52 7
imp 38 53
imp 54 7
imp 33 55
imp 56 7
* 1 11
s 58
= 4 59
imp 60 7
all 61
imp 62 7
* 3 59
+ 64 1
= 27 65
imp 66 7
all 67
imp 68 7
imp 69 7
imp 63 70
imp 71 7
+ 28 3
v n6
= 73 74
imp 75 7
all 76
imp 77 7
* 28 29
s 79
= 40 80
imp 81 7
all 82
imp 83 7
* 3 80
+ 85 11
= 5 86
imp 87 7
all 88
imp 89 7
imp 90 7
imp 84 91
imp 92 7
v n7
* 11 94
s 95
+ 96 3
s 28
* 98 29
s 99
= 97 100
imp 101 7
all 102
imp 103 7
* 3 100
+ 105 95
= 5 106
imp 107 7
all 108
imp 109 7
imp 110 7
imp 104 111
imp 112 7
imp 93 113
imp 78 114
all 115
all 116
s 29
+ 118 3
s 5
* 120 11
s 121
= 119 122
imp 123 7
all 124
imp 125 7
* 3 122
+ 127 29
= 27 128
imp 129 7
all 130
imp 131 7
imp 132 7
imp 126 133
imp 134 7
imp 135 7
imp 117 136
imp 137 7
imp 138 7
imp 72 139
imp 140 7
imp 141 7
all 142
imp 143 7
imp 144 7
all 145
imp 146 7
* 27 27
* 74 11
+ 148 149
* 74 3
+ 13 151
= 150 152
imp 153 7
all 154
imp 155 7
imp 156 7
all 157
imp 158 7
imp 159 7
all 160
imp 161 7
s 2
s 163
* 164 11
+ 13 165
* 164 3
+ 163 167
= 166 168
imp 169 7
all 170
imp 171 7
imp 172 7
all 173
imp 174 7
imp 175 7
imp 162 176
imp 176 162
imp 178 7
imp 177 179
imp 180 7
imp 147 181
imp 57 182
imp 30 183
imp 26 184
all 185
all 186
all 187
all 188"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app rfl QuadraticNegOneLinked.paProof.2.2 Peanlib.QuadraticLinks.fullDerivation
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget := ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0)))) → False)) → False) → (((Nat.succ n1) = n0) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n2) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n5))) → False)) → False) → False)) → False) → False)) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n5))) → False)) → False) → False)) → False) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))))) :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ m => nomatch m))
end Peanlib.QuadraticNegOneFormal
#print axioms Peanlib.QuadraticNegOneFormal.fullTargetExact
#print axioms Peanlib.QuadraticNegOneFormal.fullDerivation
#print axioms Peanlib.QuadraticNegOneFormal.fullPA
#print axioms Peanlib.QuadraticNegOneFormal.exportedNegative
