import Replay
import PellApproxRinductLinked
import PellApproxRdescentFormal
namespace Peanlib.PellApproxRinductFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (PellApproxRinductLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "v n1
* 0 0
s 1
v n0
+ 2 3
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
s 5
+ 11 3
s 0
* 13 13
= 12 14
imp 15 7
all 16
imp 17 7
z
s 19
+ 20 3
= 21 5
imp 22 7
all 23
imp 24 7
* 3 3
v n3
* 27 1
= 26 28
imp 29 7
imp 25 30
all 31
all 32
imp 18 33
imp 10 34
all 35
all 36"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellApproxRinductLinked.target = (.imp Peanlib.PellApproxRdescentFormal.fullTarget fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.PellApproxRdescentFormal.fullTarget fullTarget) := terminalExact ▸ PellApproxRinductLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.PellApproxRdescentFormal.fullTarget)
    Peanlib.PellApproxRdescentFormal.fullPA.2.1 h0 Peanlib.PellApproxRdescentFormal.fullDerivation
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellApproxRinductFormal
#print axioms Peanlib.PellApproxRinductFormal.fullTargetExact
#print axioms Peanlib.PellApproxRinductFormal.fullDerivation
#print axioms Peanlib.PellApproxRinductFormal.fullPA
#print axioms Peanlib.PellApproxRinductFormal.exportedNegative
