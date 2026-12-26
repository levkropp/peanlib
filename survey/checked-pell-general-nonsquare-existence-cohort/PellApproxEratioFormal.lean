import Replay
import PellApproxEratioLinked
import PellApproxEsmallFormal
namespace Peanlib.PellApproxEratioFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (PellApproxEratioLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "z
s 0
v n0
+ 1 2
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
+ 10 2
v n1
= 11 12
imp 13 6
all 14
imp 15 6
s 1
v n5
* 17 18
* 19 12
+ 19 1
* 12 12
* 21 22
+ 1 23
+ 20 24
s 25
+ 26 2
= 27 4
imp 28 6
all 29
imp 30 6
* 4 4
* 32 32
v n3
* 34 34
* 33 35
s 36
+ 37 2
* 10 10
* 18 39
* 33 40
* 18 32
* 42 10
* 43 4
* 17 44
+ 45 32
+ 41 46
= 38 47
imp 48 6
all 49
imp 50 6
s 41
+ 52 2
* 17 42
+ 54 1
* 55 39
+ 46 56
+ 36 57
= 53 58
imp 59 6
all 60
imp 61 6
* 4 22
= 39 63
imp 62 64
imp 51 65
imp 31 66
imp 16 67
imp 9 68
all 69
all 70
all 71
all 72
all 73"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellApproxEratioLinked.target = (.imp Peanlib.PellApproxEsmallFormal.fullTarget fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.PellApproxEsmallFormal.fullTarget fullTarget) := terminalExact ▸ PellApproxEratioLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.PellApproxEsmallFormal.fullTarget)
    Peanlib.PellApproxEsmallFormal.fullPA.2.1 h0 Peanlib.PellApproxEsmallFormal.fullDerivation
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellApproxEratioFormal
#print axioms Peanlib.PellApproxEratioFormal.fullTargetExact
#print axioms Peanlib.PellApproxEratioFormal.fullDerivation
#print axioms Peanlib.PellApproxEratioFormal.fullPA
#print axioms Peanlib.PellApproxEratioFormal.exportedNegative
