import Replay
import PellApproxQcancelLinked
import PellApproxQzeroLinked
namespace Peanlib.PellApproxQcancelFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (PellApproxQcancelLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "v n3
v n2
* 0 1
z
= 2 3
s 3
v n0
+ 5 6
v n4
+ 8 0
= 7 9
bot
imp 10 11
all 12
imp 13 11
v n1
* 0 15
* 1 3
+ 16 17
* 1 6
* 0 3
+ 19 20
+ 18 21
* 1 15
+ 23 20
* 0 6
+ 25 17
+ 24 26
= 22 27
= 15 6
imp 28 29
imp 14 30
imp 4 31
all 32
all 33
all 34
all 35"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellApproxQcancelLinked.target = (.imp PellApproxQzeroLinked.target fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp PellApproxQzeroLinked.target fullTarget) := terminalExact ▸ PellApproxQcancelLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := PellApproxQzeroLinked.target)
    PellApproxQzeroLinked.paProof.2.1 h0 PellApproxQzeroLinked.paProof.2.2
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellApproxQcancelFormal
#print axioms Peanlib.PellApproxQcancelFormal.fullTargetExact
#print axioms Peanlib.PellApproxQcancelFormal.fullDerivation
#print axioms Peanlib.PellApproxQcancelFormal.fullPA
#print axioms Peanlib.PellApproxQcancelFormal.exportedNegative
