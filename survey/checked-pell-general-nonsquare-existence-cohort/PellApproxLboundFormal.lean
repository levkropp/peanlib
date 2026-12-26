import Replay
import PellApproxLboundLinked
import PellApproxLdigitLinked
namespace Peanlib.PellApproxLboundFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (PellApproxLboundLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "v n4
s 0
v n0
+ 1 2
z
s 4
s 5
s 6
s 7
v n5
* 8 9
+ 10 6
= 3 11
bot
imp 12 13
all 14
imp 15 13
v n3
s 17
+ 18 2
= 19 11
imp 20 13
all 21
imp 22 13
v n2
s 24
+ 25 2
= 26 11
imp 27 13
all 28
imp 29 13
v n1
s 31
+ 32 2
= 33 11
imp 34 13
all 35
imp 36 13
* 11 0
+ 38 17
* 11 39
+ 40 24
* 11 41
+ 42 31
s 43
+ 44 2
* 11 11
* 11 46
* 11 47
= 45 48
imp 49 13
all 50
imp 51 13
imp 37 52
imp 30 53
imp 23 54
imp 16 55
all 56
all 57
all 58
all 59
all 60"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellApproxLboundLinked.target = (.imp PellApproxLdigitLinked.target fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp PellApproxLdigitLinked.target fullTarget) := terminalExact ▸ PellApproxLboundLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := PellApproxLdigitLinked.target)
    PellApproxLdigitLinked.paProof.2.1 h0 PellApproxLdigitLinked.paProof.2.2
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellApproxLboundFormal
#print axioms Peanlib.PellApproxLboundFormal.fullTargetExact
#print axioms Peanlib.PellApproxLboundFormal.fullDerivation
#print axioms Peanlib.PellApproxLboundFormal.fullPA
#print axioms Peanlib.PellApproxLboundFormal.exportedNegative
