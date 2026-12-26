import Replay
import PellApproxLinjLinked
import PellApproxLdigitinjLinked
namespace Peanlib.PellApproxLinjFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (PellApproxLinjLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "v n8
s 0
v n0
+ 1 2
z
s 4
s 5
s 6
s 7
v n9
* 8 9
+ 10 6
= 3 11
bot
imp 12 13
all 14
imp 15 13
v n7
s 17
+ 18 2
= 19 11
imp 20 13
all 21
imp 22 13
v n6
s 24
+ 25 2
= 26 11
imp 27 13
all 28
imp 29 13
v n5
s 31
+ 32 2
= 33 11
imp 34 13
all 35
imp 36 13
v n4
s 38
+ 39 2
= 40 11
imp 41 13
all 42
imp 43 13
v n3
s 45
+ 46 2
= 47 11
imp 48 13
all 49
imp 50 13
v n2
s 52
+ 53 2
= 54 11
imp 55 13
all 56
imp 57 13
v n1
s 59
+ 60 2
= 61 11
imp 62 13
all 63
imp 64 13
* 8 0
+ 66 6
* 67 17
+ 68 24
* 67 69
+ 70 31
* 67 71
+ 72 38
* 67 45
+ 74 52
* 67 75
+ 76 59
* 67 77
+ 78 2
= 73 79
= 17 45
= 24 52
= 31 59
= 38 2
imp 84 13
imp 83 85
imp 86 13
imp 87 13
imp 82 88
imp 89 13
imp 90 13
imp 81 91
imp 92 13
imp 80 93
imp 65 94
imp 58 95
imp 51 96
imp 44 97
imp 37 98
imp 30 99
imp 23 100
imp 16 101
all 102
all 103
all 104
all 105
all 106
all 107
all 108
all 109
all 110"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellApproxLinjLinked.target = (.imp PellApproxLdigitinjLinked.target fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp PellApproxLdigitinjLinked.target fullTarget) := terminalExact ▸ PellApproxLinjLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := PellApproxLdigitinjLinked.target)
    PellApproxLdigitinjLinked.paProof.2.1 h0 PellApproxLdigitinjLinked.paProof.2.2
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellApproxLinjFormal
#print axioms Peanlib.PellApproxLinjFormal.fullTargetExact
#print axioms Peanlib.PellApproxLinjFormal.fullDerivation
#print axioms Peanlib.PellApproxLinjFormal.fullPA
#print axioms Peanlib.PellApproxLinjFormal.exportedNegative
