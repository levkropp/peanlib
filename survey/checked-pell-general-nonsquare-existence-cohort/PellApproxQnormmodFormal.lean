import Replay
import PellApproxQnormmodLinked
import PellApproxQmodFormal
namespace Peanlib.PellApproxQnormmodFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (PellApproxQnormmodLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "v n1
v n0
* 0 1
z
= 2 3
v n3
* 5 5
+ 6 1
v n4
v n2
* 9 9
* 8 10
+ 11 0
= 7 12
v n5
* 14 14
+ 5 9
* 16 0
+ 15 17
v n6
* 8 8
* 19 20
* 16 1
+ 21 22
= 18 23
bot
imp 24 25
all 26
imp 27 25
imp 28 25
all 29
imp 30 25
imp 13 31
imp 4 32
all 33
all 34
all 35
all 36
all 37"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellApproxQnormmodLinked.target = (.imp Peanlib.PellApproxQmodFormal.fullTarget fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.PellApproxQmodFormal.fullTarget fullTarget) := terminalExact ▸ PellApproxQnormmodLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.PellApproxQmodFormal.fullTarget)
    Peanlib.PellApproxQmodFormal.fullPA.2.1 h0 Peanlib.PellApproxQmodFormal.fullDerivation
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellApproxQnormmodFormal
#print axioms Peanlib.PellApproxQnormmodFormal.fullTargetExact
#print axioms Peanlib.PellApproxQnormmodFormal.fullDerivation
#print axioms Peanlib.PellApproxQnormmodFormal.fullPA
#print axioms Peanlib.PellApproxQnormmodFormal.exportedNegative
