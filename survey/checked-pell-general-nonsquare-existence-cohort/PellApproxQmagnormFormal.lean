import Replay
import PellApproxQmagnormLinked
import PellApproxQsquareLinked
namespace Peanlib.PellApproxQmagnormFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (PellApproxQmagnormLinked.target)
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
* 5 5
* 6 6
+ 12 13
* 3 14
v n4
* 6 5
+ 17 7
* 16 18
+ 15 19
+ 11 20
+ 21 3
* 1 0
+ 23 2
* 16 14
* 3 18
+ 25 26
+ 24 27
s 3
+ 28 29
= 22 30
+ 0 1
* 32 32
+ 5 6
* 34 34
* 16 35
+ 36 29
= 33 37
imp 31 38
imp 8 39
imp 4 40
all 41
all 42
all 43
all 44
all 45"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellApproxQmagnormLinked.target = (.imp PellApproxQsquareLinked.target fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp PellApproxQsquareLinked.target fullTarget) := terminalExact ▸ PellApproxQmagnormLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := PellApproxQsquareLinked.target)
    PellApproxQsquareLinked.paProof.2.1 h0 PellApproxQsquareLinked.paProof.2.2
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellApproxQmagnormFormal
#print axioms Peanlib.PellApproxQmagnormFormal.fullTargetExact
#print axioms Peanlib.PellApproxQmagnormFormal.fullDerivation
#print axioms Peanlib.PellApproxQmagnormFormal.fullPA
#print axioms Peanlib.PellApproxQmagnormFormal.exportedNegative
