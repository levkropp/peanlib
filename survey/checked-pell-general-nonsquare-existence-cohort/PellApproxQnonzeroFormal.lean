import Replay
import PellApproxQnonzeroLinked
import PellApproxQcrosszeroLinked
import PellApproxQcancelFormal
namespace Peanlib.PellApproxQnonzeroFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (PellApproxQnonzeroLinked.target))
def expectedFullTarget : Form :=
  peanis_table% "v n5
s 0
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
* 10 2
z
= 11 12
s 12
+ 14 2
v n2
+ 16 10
= 15 17
imp 18 6
all 19
imp 20 6
* 0 0
+ 22 2
v n6
v n4
* 25 25
* 24 26
+ 27 10
= 23 28
* 4 4
+ 30 2
* 16 16
* 24 32
+ 33 10
= 31 34
* 0 16
* 4 25
= 36 37
imp 38 6
imp 35 39
imp 29 40
imp 21 41
imp 13 42
imp 9 43
all 44
all 45
all 46
all 47
all 48
all 49
all 50"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellApproxQnonzeroLinked.target = (.imp PellApproxQcrosszeroLinked.target (.imp Peanlib.PellApproxQcancelFormal.fullTarget fullTarget)) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp PellApproxQcrosszeroLinked.target (.imp Peanlib.PellApproxQcancelFormal.fullTarget fullTarget)) := terminalExact ▸ PellApproxQnonzeroLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := PellApproxQcrosszeroLinked.target)
    PellApproxQcrosszeroLinked.paProof.2.1 h0 PellApproxQcrosszeroLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := Peanlib.PellApproxQcancelFormal.fullTarget)
    Peanlib.PellApproxQcancelFormal.fullPA.2.1 h1 Peanlib.PellApproxQcancelFormal.fullDerivation
  exact h2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellApproxQnonzeroFormal
#print axioms Peanlib.PellApproxQnonzeroFormal.fullTargetExact
#print axioms Peanlib.PellApproxQnonzeroFormal.fullDerivation
#print axioms Peanlib.PellApproxQnonzeroFormal.fullPA
#print axioms Peanlib.PellApproxQnonzeroFormal.exportedNegative
