import Replay
import PellApproxRratioLinked
import PellApproxRinductFormal
namespace Peanlib.PellApproxRratioFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (PellApproxRratioLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "v n3
v n0
* 1 1
= 0 2
bot
imp 3 4
all 5
z
s 7
+ 8 1
v n1
= 9 10
imp 11 4
all 12
imp 13 4
* 10 10
v n2
* 16 2
= 15 17
imp 18 4
imp 14 19
imp 6 20
all 21
all 22
all 23"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellApproxRratioLinked.target = (.imp Peanlib.PellApproxRinductFormal.fullTarget fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.PellApproxRinductFormal.fullTarget fullTarget) := terminalExact ▸ PellApproxRratioLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.PellApproxRinductFormal.fullTarget)
    Peanlib.PellApproxRinductFormal.fullPA.2.1 h0 Peanlib.PellApproxRinductFormal.fullDerivation
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellApproxRratioFormal
#print axioms Peanlib.PellApproxRratioFormal.fullTargetExact
#print axioms Peanlib.PellApproxRratioFormal.fullDerivation
#print axioms Peanlib.PellApproxRratioFormal.fullPA
#print axioms Peanlib.PellApproxRratioFormal.exportedNegative
