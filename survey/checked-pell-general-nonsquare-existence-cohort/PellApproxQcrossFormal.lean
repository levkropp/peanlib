import Replay
import PellApproxQcrossLinked
import PellApproxQnormmodFormal
namespace Peanlib.PellApproxQcrossFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (PellApproxQcrossLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "v n1
v n0
* 0 1
z
= 2 3
v n5
* 5 5
+ 6 1
v n6
v n4
* 9 9
* 8 10
+ 11 0
= 7 12
v n7
v n3
v n2
+ 15 16
* 17 0
+ 14 18
* 17 1
+ 5 20
= 19 21
bot
imp 22 23
all 24
imp 25 23
imp 26 23
all 27
imp 28 23
+ 8 18
+ 9 20
= 30 31
imp 32 23
all 33
imp 34 23
imp 35 23
all 36
imp 37 23
* 14 5
+ 39 18
v n8
* 8 9
* 41 42
+ 43 20
= 40 44
imp 45 23
all 46
imp 47 23
imp 48 23
all 49
imp 50 23
* 14 9
+ 52 18
* 5 8
+ 54 20
= 53 55
imp 56 23
all 57
imp 58 23
imp 59 23
all 60
imp 61 23
imp 62 23
imp 51 63
imp 64 23
imp 38 65
imp 29 66
imp 13 67
imp 4 68
all 69
all 70
all 71
all 72
all 73
all 74
all 75"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellApproxQcrossLinked.target = (.imp Peanlib.PellApproxQnormmodFormal.fullTarget fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.PellApproxQnormmodFormal.fullTarget fullTarget) := terminalExact ▸ PellApproxQcrossLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.PellApproxQnormmodFormal.fullTarget)
    Peanlib.PellApproxQnormmodFormal.fullPA.2.1 h0 Peanlib.PellApproxQnormmodFormal.fullDerivation
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellApproxQcrossFormal
#print axioms Peanlib.PellApproxQcrossFormal.fullTargetExact
#print axioms Peanlib.PellApproxQcrossFormal.fullDerivation
#print axioms Peanlib.PellApproxQcrossFormal.fullPA
#print axioms Peanlib.PellApproxQcrossFormal.exportedNegative
