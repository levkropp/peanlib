import Replay
import PellApproxQsolutionLinked
import PellApproxQresLinked
import PellApproxQcrossFormal
import PellApproxQrawLinked
import PellApproxQnonzeroFormal
import PellApproxQrawboundsLinked
import PellApproxQquotientLinked
import PellApproxQdividedLinked
import PellApproxQboundFormal
import PellApproxQnzLinked
import PellApproxQmagnormFormal
namespace Peanlib.PellApproxQsolutionFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (PellApproxQsolutionLinked.target))))))))))
def expectedFullTarget : Form :=
  peanis_table% "v n11
s 0
v n0
+ 1 2
v n9
= 3 4
bot
imp 5 6
all 7
imp 8 6
+ 0 2
v n13
= 10 11
imp 12 6
all 13
imp 14 6
+ 4 2
= 16 11
imp 17 6
all 18
imp 19 6
v n12
+ 21 2
v n14
* 23 0
= 22 24
imp 25 6
all 26
imp 27 6
v n10
+ 29 2
* 23 4
= 30 31
imp 32 6
all 33
imp 34 6
v n7
v n6
* 36 37
z
= 38 39
* 0 0
+ 41 37
* 29 29
* 11 43
+ 44 36
= 42 45
s 39
+ 47 2
v n8
+ 49 36
= 48 50
imp 51 6
all 52
imp 53 6
s 50
+ 55 2
s 47
s 57
s 58
* 59 23
+ 60 57
= 56 61
imp 62 6
all 63
imp 64 6
imp 65 6
imp 54 66
imp 67 6
imp 68 6
imp 46 69
imp 70 6
imp 71 6
imp 40 72
imp 73 6
* 4 4
+ 75 37
* 49 49
* 11 77
+ 78 36
= 76 79
imp 80 69
imp 81 6
imp 82 6
imp 40 83
imp 84 6
s 37
+ 86 2
= 87 50
imp 88 6
all 89
imp 90 6
+ 36 37
v n3
* 92 93
v n5
+ 94 95
= 96 0
imp 97 6
imp 91 98
imp 99 6
s 95
+ 101 2
= 102 50
imp 103 6
all 104
imp 105 6
v n2
* 92 107
v n4
+ 108 109
= 110 29
imp 111 6
imp 106 112
imp 113 6
v n1
* 92 115
+ 116 95
= 117 4
imp 118 6
imp 91 119
imp 120 6
* 92 2
+ 122 109
= 123 49
imp 124 6
imp 106 125
imp 126 6
+ 107 2
v n16
* 129 129
* 57 129
+ 130 131
+ 132 57
v n15
* 134 134
* 133 135
= 128 136
imp 137 6
all 138
imp 139 6
+ 115 2
= 141 136
imp 142 6
all 143
imp 144 6
= 48 115
imp 146 6
all 147
imp 148 6
* 115 115
* 2 2
* 134 151
+ 152 47
= 150 153
imp 154 6
imp 149 155
imp 156 6
imp 157 6
imp 145 158
imp 159 6
imp 160 6
imp 140 161
imp 162 6
imp 163 6
all 164
imp 165 6
imp 166 6
all 167
imp 168 6
imp 127 169
imp 121 170
imp 114 171
imp 100 172
imp 85 173
imp 74 174
imp 35 175
imp 28 176
imp 20 177
imp 15 178
imp 9 179
all 180
all 181
all 182
all 183
all 184
all 185
all 186
all 187
all 188
all 189
all 190
all 191
all 192
all 193"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellApproxQsolutionLinked.target = (.imp PellApproxQresLinked.target (.imp Peanlib.PellApproxQcrossFormal.fullTarget (.imp PellApproxQrawLinked.target (.imp Peanlib.PellApproxQnonzeroFormal.fullTarget (.imp PellApproxQrawboundsLinked.target (.imp PellApproxQquotientLinked.target (.imp PellApproxQdividedLinked.target (.imp Peanlib.PellApproxQboundFormal.fullTarget (.imp PellApproxQnzLinked.target (.imp Peanlib.PellApproxQmagnormFormal.fullTarget fullTarget)))))))))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp PellApproxQresLinked.target (.imp Peanlib.PellApproxQcrossFormal.fullTarget (.imp PellApproxQrawLinked.target (.imp Peanlib.PellApproxQnonzeroFormal.fullTarget (.imp PellApproxQrawboundsLinked.target (.imp PellApproxQquotientLinked.target (.imp PellApproxQdividedLinked.target (.imp Peanlib.PellApproxQboundFormal.fullTarget (.imp PellApproxQnzLinked.target (.imp Peanlib.PellApproxQmagnormFormal.fullTarget fullTarget)))))))))) := terminalExact ▸ PellApproxQsolutionLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := PellApproxQresLinked.target)
    PellApproxQresLinked.paProof.2.1 h0 PellApproxQresLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := Peanlib.PellApproxQcrossFormal.fullTarget)
    Peanlib.PellApproxQcrossFormal.fullPA.2.1 h1 Peanlib.PellApproxQcrossFormal.fullDerivation
  have h3 := Derives.app (m := .pa) (a := PellApproxQrawLinked.target)
    PellApproxQrawLinked.paProof.2.1 h2 PellApproxQrawLinked.paProof.2.2
  have h4 := Derives.app (m := .pa) (a := Peanlib.PellApproxQnonzeroFormal.fullTarget)
    Peanlib.PellApproxQnonzeroFormal.fullPA.2.1 h3 Peanlib.PellApproxQnonzeroFormal.fullDerivation
  have h5 := Derives.app (m := .pa) (a := PellApproxQrawboundsLinked.target)
    PellApproxQrawboundsLinked.paProof.2.1 h4 PellApproxQrawboundsLinked.paProof.2.2
  have h6 := Derives.app (m := .pa) (a := PellApproxQquotientLinked.target)
    PellApproxQquotientLinked.paProof.2.1 h5 PellApproxQquotientLinked.paProof.2.2
  have h7 := Derives.app (m := .pa) (a := PellApproxQdividedLinked.target)
    PellApproxQdividedLinked.paProof.2.1 h6 PellApproxQdividedLinked.paProof.2.2
  have h8 := Derives.app (m := .pa) (a := Peanlib.PellApproxQboundFormal.fullTarget)
    Peanlib.PellApproxQboundFormal.fullPA.2.1 h7 Peanlib.PellApproxQboundFormal.fullDerivation
  have h9 := Derives.app (m := .pa) (a := PellApproxQnzLinked.target)
    PellApproxQnzLinked.paProof.2.1 h8 PellApproxQnzLinked.paProof.2.2
  have h10 := Derives.app (m := .pa) (a := Peanlib.PellApproxQmagnormFormal.fullTarget)
    Peanlib.PellApproxQmagnormFormal.fullPA.2.1 h9 Peanlib.PellApproxQmagnormFormal.fullDerivation
  exact h10
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellApproxQsolutionFormal
#print axioms Peanlib.PellApproxQsolutionFormal.fullTargetExact
#print axioms Peanlib.PellApproxQsolutionFormal.fullDerivation
#print axioms Peanlib.PellApproxQsolutionFormal.fullPA
#print axioms Peanlib.PellApproxQsolutionFormal.exportedNegative
