import Replay
import PellApproxDbucketDupLinked
import PellApproxDbucketLinked
import PellApproxDtableLinked
namespace Peanlib.PellApproxDbucketDupFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (PellApproxDbucketDupLinked.target)))
def expectedFullTarget : Form :=
  peanis_table% "z
s 0
v n0
+ 1 2
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n7
s 10
+ 11 2
v n6
= 12 13
imp 14 6
all 15
imp 16 6
s 13
+ 18 2
v n9
s 20
= 19 21
imp 22 6
all 23
imp 24 6
s 4
+ 26 2
= 27 20
imp 28 6
all 29
imp 30 6
v n1
s 32
+ 33 2
= 34 20
imp 35 6
all 36
imp 37 6
v n8
* 39 39
v n3
* 40 41
v n4
* 39 43
+ 42 44
+ 45 32
* 10 13
= 46 47
* 40 4
+ 49 44
+ 50 2
v n5
* 10 52
= 51 53
imp 54 6
imp 48 55
imp 56 6
imp 57 6
imp 38 58
imp 59 6
imp 60 6
imp 31 61
imp 62 6
imp 63 6
imp 25 64
imp 65 6
imp 66 6
imp 17 67
imp 68 6
imp 69 6
all 70
imp 71 6
imp 72 6
all 73
imp 74 6
imp 75 6
all 76
imp 77 6
imp 78 6
all 79
imp 80 6
imp 81 6
all 82
imp 83 6
imp 84 6
all 85
imp 86 6
imp 87 6
all 88
imp 89 6
imp 9 90
all 91
all 92"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellApproxDbucketDupLinked.target = (.imp Replay.target (.imp PellApproxDbucketLinked.target (.imp PellApproxDtableLinked.target fullTarget))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Replay.target (.imp PellApproxDbucketLinked.target (.imp PellApproxDtableLinked.target fullTarget))) := terminalExact ▸ PellApproxDbucketDupLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Replay.target)
    Replay.paProof.2.1 h0 Replay.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := PellApproxDbucketLinked.target)
    PellApproxDbucketLinked.paProof.2.1 h1 PellApproxDbucketLinked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := PellApproxDtableLinked.target)
    PellApproxDtableLinked.paProof.2.1 h2 PellApproxDtableLinked.paProof.2.2
  exact h3
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellApproxDbucketDupFormal
#print axioms Peanlib.PellApproxDbucketDupFormal.fullTargetExact
#print axioms Peanlib.PellApproxDbucketDupFormal.fullDerivation
#print axioms Peanlib.PellApproxDbucketDupFormal.fullPA
#print axioms Peanlib.PellApproxDbucketDupFormal.exportedNegative
