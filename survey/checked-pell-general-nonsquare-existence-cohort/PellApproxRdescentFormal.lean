import Replay
import PellApproxRdescentLinked
import PellApproxRcancelLinked
namespace Peanlib.PellApproxRdescentFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (PellApproxRdescentLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "v n3
* 0 0
s 1
v n0
+ 2 3
v n4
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
v n1
= 21 22
imp 23 7
all 24
imp 25 7
* 22 22
* 3 3
* 0 28
= 27 29
s 22
+ 31 3
= 32 0
imp 33 7
all 34
imp 35 7
v n5
* 37 28
= 27 38
imp 39 7
imp 36 40
imp 41 7
imp 42 7
imp 26 43
imp 44 7
imp 45 7
all 46
imp 47 7
imp 48 7
all 49
imp 50 7
imp 30 51
imp 26 52
imp 18 53
imp 10 54
all 55
all 56
all 57
all 58"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellApproxRdescentLinked.target = (.imp PellApproxRcancelLinked.target fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp PellApproxRcancelLinked.target fullTarget) := terminalExact ▸ PellApproxRdescentLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := PellApproxRcancelLinked.target)
    PellApproxRcancelLinked.paProof.2.1 h0 PellApproxRcancelLinked.paProof.2.2
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellApproxRdescentFormal
#print axioms Peanlib.PellApproxRdescentFormal.fullTargetExact
#print axioms Peanlib.PellApproxRdescentFormal.fullDerivation
#print axioms Peanlib.PellApproxRdescentFormal.fullPA
#print axioms Peanlib.PellApproxRdescentFormal.exportedNegative
