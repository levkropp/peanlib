import Replay
import EisensteinFLTThreeLinked
import EisensteinOldReductionLinked
import EisensteinHBridgeFormal
namespace Peanlib.EisensteinFLTThreeFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (EisensteinFLTThreeLinked.target))
def expectedFullTarget : Form :=
  peanis_table% "v n2
z
= 0 1
bot
imp 2 3
v n1
= 5 1
imp 6 3
v n0
= 8 1
imp 9 3
* 0 0
* 11 0
* 5 5
* 13 5
+ 12 14
* 8 8
* 16 8
= 15 17
imp 18 3
imp 10 19
imp 7 20
imp 4 21
all 22
all 23
all 24"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : EisensteinFLTThreeLinked.target = (.imp EisensteinOldReductionLinked.target (.imp Peanlib.EisensteinHBridgeFormal.fullTarget fullTarget)) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp EisensteinOldReductionLinked.target (.imp Peanlib.EisensteinHBridgeFormal.fullTarget fullTarget)) := terminalExact ▸ EisensteinFLTThreeLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := EisensteinOldReductionLinked.target)
    EisensteinOldReductionLinked.paProof.2.1 h0 EisensteinOldReductionLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := Peanlib.EisensteinHBridgeFormal.fullTarget)
    Peanlib.EisensteinHBridgeFormal.fullPA.2.1 h1 Peanlib.EisensteinHBridgeFormal.fullDerivation
  exact h2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.EisensteinFLTThreeFormal

#print axioms Peanlib.EisensteinFLTThreeFormal.fullTargetExact
#print axioms Peanlib.EisensteinFLTThreeFormal.fullDerivation
#print axioms Peanlib.EisensteinFLTThreeFormal.fullPA
#print axioms Peanlib.EisensteinFLTThreeFormal.exportedNegative
