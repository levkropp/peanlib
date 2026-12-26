import Replay
import QuadraticFormalLinks
import QRGaussLinked
import QREisensteinLinked
import QRFloorClosedLinked
import QRTerminalLinked
open Peanis
namespace Peanlib.QRLinks
noncomputable section
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384

def implicationBody : Form → Form :=
  Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot)
    (fun _ b _ _ => b) (fun _ _ => .bot) (fun _ _ => .bot)
def discharge (n : Nat) : Form → Form :=
  Nat.rec (motive := fun _ => Form → Form) (fun p => p)
    (fun _ rec p => rec (implicationBody p)) n

def fullTarget : Form := discharge 4 QRTerminalLinked.target
def expectedFullTarget : Form := peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n3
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
= 4 11
imp 27 7
all 28
imp 29 7
= 12 5
imp 31 7
all 32
imp 33 7
= 3 11
imp 19 35
imp 34 36
all 37
imp 38 7
imp 30 39
imp 40 7
= 11 2
imp 42 7
= 3 2
imp 44 7
= 11 3
imp 46 7
= 2 0
= 11 0
imp 48 49
+ 1 3
= 51 2
imp 52 7
all 53
imp 54 7
s 11
+ 56 3
= 57 2
imp 58 7
all 59
imp 60 7
* 2 5
+ 62 3
v n4
= 63 64
imp 65 7
imp 61 66
imp 67 7
imp 68 7
all 69
imp 70 7
imp 55 71
imp 72 7
imp 50 73
imp 74 7
= 3 0
imp 48 76
* 2 11
+ 78 3
= 79 13
imp 80 7
imp 61 81
imp 82 7
imp 83 7
all 84
imp 85 7
imp 55 86
imp 87 7
imp 77 88
imp 89 7
* 5 11
+ 3 3
= 91 92
imp 93 7
all 94
imp 95 7
* 5 5
v n6
* 98 11
+ 97 99
v n5
* 98 3
+ 101 102
= 100 103
imp 104 7
all 105
imp 106 7
imp 107 7
all 108
imp 109 7
imp 110 7
all 111
imp 112 7
* 101 11
+ 97 114
* 101 3
+ 98 116
= 115 117
imp 118 7
all 119
imp 120 7
imp 121 7
all 122
imp 123 7
imp 124 7
all 125
imp 126 7
imp 113 127
imp 127 113
imp 129 7
imp 128 130
imp 131 7
imp 96 132
imp 132 96
imp 134 7
imp 133 135
imp 136 7
imp 137 7
imp 90 138
imp 139 7
imp 140 7
imp 75 141
imp 142 7
imp 143 7
all 144
imp 145 7
imp 146 7
all 147
imp 148 7
imp 47 149
imp 45 150
imp 43 151
imp 41 152
imp 26 153
all 154
all 155"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl

theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app (by rfl)
    (Derives.app (by rfl) (Derives.app (by rfl)
      (Derives.app (by rfl) QRTerminalLinked.paProof.2.2 QRGaussLinked.paProof.2.2)
       QREisensteinLinked.paProof.2.2) QRFloorClosedLinked.paProof.2.2)
    Peanlib.QuadraticLinks.fullDerivation
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ h => nomatch h))
end
end Peanlib.QRLinks
#print axioms Peanlib.QRLinks.fullTargetExact
#print axioms Peanlib.QRLinks.fullDerivation
#print axioms Peanlib.QRLinks.fullPA
#print axioms Peanlib.QRLinks.exportedNegative
