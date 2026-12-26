import Replay
import PellApproxEsmallLinked
import PellApproxEerrLinked
import PellApproxEerrstrictLinked
namespace Peanlib.PellApproxEsmallFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (PellApproxEsmallLinked.target))
def expectedFullTarget : Form :=
  peanis_table% "z
s 0
v n0
+ 1 2
v n3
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
v n4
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
* 18 32
* 33 10
* 34 4
* 17 35
+ 36 32
s 37
+ 38 2
* 32 32
= 39 40
imp 41 6
all 42
imp 43 6
* 17 33
+ 45 1
* 10 10
* 46 47
+ 37 48
s 49
+ 50 2
= 51 40
imp 52 6
all 53
imp 54 6
imp 55 6
imp 44 56
imp 57 6
imp 31 58
imp 16 59
imp 9 60
all 61
all 62
all 63
all 64"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellApproxEsmallLinked.target = (.imp PellApproxEerrLinked.target (.imp PellApproxEerrstrictLinked.target fullTarget)) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp PellApproxEerrLinked.target (.imp PellApproxEerrstrictLinked.target fullTarget)) := terminalExact ▸ PellApproxEsmallLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := PellApproxEerrLinked.target)
    PellApproxEerrLinked.paProof.2.1 h0 PellApproxEerrLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := PellApproxEerrstrictLinked.target)
    PellApproxEerrstrictLinked.paProof.2.1 h1 PellApproxEerrstrictLinked.paProof.2.2
  exact h2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellApproxEsmallFormal
#print axioms Peanlib.PellApproxEsmallFormal.fullTargetExact
#print axioms Peanlib.PellApproxEsmallFormal.fullDerivation
#print axioms Peanlib.PellApproxEsmallFormal.fullPA
#print axioms Peanlib.PellApproxEsmallFormal.exportedNegative
