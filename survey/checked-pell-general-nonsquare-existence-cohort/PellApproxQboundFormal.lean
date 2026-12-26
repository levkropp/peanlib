import Replay
import PellApproxQboundLinked
import PellApproxQzeroLinked
namespace Peanlib.PellApproxQboundFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (PellApproxQboundLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "z
s 0
v n0
+ 1 2
v n6
v n5
+ 4 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n1
* 12 2
= 13 0
v n3
* 0 12
v n4
+ 5 17
* 18 2
+ 16 19
+ 15 20
v n2
* 18 12
* 0 2
+ 23 24
+ 22 25
= 21 26
+ 22 12
+ 28 2
+ 17 15
= 29 30
imp 31 8
all 32
imp 33 8
imp 27 34
imp 14 35
imp 11 36
all 37
all 38
all 39
all 40
all 41
all 42"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellApproxQboundLinked.target = (.imp PellApproxQzeroLinked.target fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp PellApproxQzeroLinked.target fullTarget) := terminalExact ▸ PellApproxQboundLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := PellApproxQzeroLinked.target)
    PellApproxQzeroLinked.paProof.2.1 h0 PellApproxQzeroLinked.paProof.2.2
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellApproxQboundFormal
#print axioms Peanlib.PellApproxQboundFormal.fullTargetExact
#print axioms Peanlib.PellApproxQboundFormal.fullDerivation
#print axioms Peanlib.PellApproxQboundFormal.fullPA
#print axioms Peanlib.PellApproxQboundFormal.exportedNegative
