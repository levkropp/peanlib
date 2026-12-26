import Replay
import PellApproxDapproxLinked
import PellApproxDbucketDupFormal
namespace Peanlib.PellApproxDapproxFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (PellApproxDapproxLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "z
s 0
v n0
+ 1 2
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n3
= 3 10
imp 11 6
all 12
imp 13 6
+ 10 2
v n6
= 15 16
imp 17 6
all 18
imp 19 6
s 4
+ 21 2
= 22 16
imp 23 6
all 24
imp 25 6
v n1
s 27
+ 28 2
= 29 16
imp 30 6
all 31
imp 32 6
v n5
* 34 34
* 35 10
+ 36 27
v n4
* 38 4
+ 39 2
= 37 40
imp 41 6
imp 33 42
imp 43 6
imp 44 6
imp 26 45
imp 46 6
imp 47 6
imp 20 48
imp 49 6
imp 50 6
imp 14 51
imp 52 6
imp 53 6
all 54
imp 55 6
imp 56 6
all 57
imp 58 6
imp 59 6
all 60
imp 61 6
imp 62 6
all 63
imp 64 6
imp 9 65
all 66
all 67"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellApproxDapproxLinked.target = (.imp Peanlib.PellApproxDbucketDupFormal.fullTarget fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.PellApproxDbucketDupFormal.fullTarget fullTarget) := terminalExact ▸ PellApproxDapproxLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.PellApproxDbucketDupFormal.fullTarget)
    Peanlib.PellApproxDbucketDupFormal.fullPA.2.1 h0 Peanlib.PellApproxDbucketDupFormal.fullDerivation
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellApproxDapproxFormal
#print axioms Peanlib.PellApproxDapproxFormal.fullTargetExact
#print axioms Peanlib.PellApproxDapproxFormal.fullDerivation
#print axioms Peanlib.PellApproxDapproxFormal.fullPA
#print axioms Peanlib.PellApproxDapproxFormal.exportedNegative
