import Replay
import PellApproxMdecodeLinked
import PellApproxQmagnormFormal
namespace Peanlib.PellApproxMdecodeFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (PellApproxMdecodeLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "v n3
v n2
* 0 1
z
= 2 3
v n1
v n0
* 5 6
= 7 3
* 0 0
* 1 1
+ 9 10
v n4
* 12 6
* 3 5
+ 13 14
* 15 5
* 3 6
* 12 5
+ 17 18
* 19 6
+ 16 20
+ 11 21
+ 22 3
* 1 0
+ 24 2
* 19 5
* 15 6
+ 26 27
+ 25 28
s 3
+ 29 30
= 23 31
+ 0 1
* 33 33
+ 5 6
* 35 35
* 12 36
+ 37 30
= 34 38
imp 32 39
imp 8 40
imp 4 41
all 42
all 43
all 44
all 45
all 46"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellApproxMdecodeLinked.target = (.imp Peanlib.PellApproxQmagnormFormal.fullTarget fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.PellApproxQmagnormFormal.fullTarget fullTarget) := terminalExact ▸ PellApproxMdecodeLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.PellApproxQmagnormFormal.fullTarget)
    Peanlib.PellApproxQmagnormFormal.fullPA.2.1 h0 Peanlib.PellApproxQmagnormFormal.fullDerivation
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellApproxMdecodeFormal
#print axioms Peanlib.PellApproxMdecodeFormal.fullTargetExact
#print axioms Peanlib.PellApproxMdecodeFormal.fullDerivation
#print axioms Peanlib.PellApproxMdecodeFormal.fullPA
#print axioms Peanlib.PellApproxMdecodeFormal.exportedNegative
