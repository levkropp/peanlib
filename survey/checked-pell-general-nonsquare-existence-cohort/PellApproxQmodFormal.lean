import Replay
import PellApproxQmodLinked
import PellApproxQzeroLinked
namespace Peanlib.PellApproxQmodFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (PellApproxQmodLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "v n1
v n0
* 0 1
z
= 2 3
v n3
v n2
+ 5 6
* 7 0
+ 5 8
* 7 1
+ 6 10
= 9 11
bot
imp 12 13
all 14
imp 15 13
imp 16 13
all 17
imp 18 13
imp 4 19
all 20
all 21"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellApproxQmodLinked.target = (.imp PellApproxQzeroLinked.target fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp PellApproxQzeroLinked.target fullTarget) := terminalExact ▸ PellApproxQmodLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := PellApproxQzeroLinked.target)
    PellApproxQzeroLinked.paProof.2.1 h0 PellApproxQzeroLinked.paProof.2.2
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellApproxQmodFormal
#print axioms Peanlib.PellApproxQmodFormal.fullTargetExact
#print axioms Peanlib.PellApproxQmodFormal.fullDerivation
#print axioms Peanlib.PellApproxQmodFormal.fullPA
#print axioms Peanlib.PellApproxQmodFormal.exportedNegative
