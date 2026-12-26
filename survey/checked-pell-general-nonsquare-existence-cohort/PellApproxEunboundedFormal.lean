import Replay
import PellApproxEunboundedLinked
import PellApproxErootLinked
import PellApproxEnearLinked
import PellApproxExLinked
import PellApproxEforwardLinked
import PellApproxEreverseLinked
import PellApproxEuniformLinked
import PellApproxEratioFormal
import PellApproxDapproxFormal
import PellApproxRratioFormal
namespace Peanlib.PellApproxEunboundedFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (PellApproxEunboundedLinked.target)))))))))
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
* 2 2
= 4 10
imp 11 6
all 12
v n3
s 14
+ 15 2
v n1
= 16 17
imp 18 6
all 19
imp 20 6
+ 17 2
s 1
v n4
* 23 24
* 25 14
+ 25 1
* 14 14
* 27 28
+ 1 29
+ 26 30
s 31
= 22 32
imp 33 6
all 34
imp 35 6
+ 4 2
* 24 17
= 37 38
imp 39 6
all 40
imp 41 6
* 4 4
s 43
+ 44 2
* 17 17
* 24 46
s 23
s 48
* 49 24
+ 50 23
+ 47 51
= 45 52
imp 53 6
all 54
imp 55 6
s 47
+ 57 2
+ 43 51
= 58 59
imp 60 6
all 61
imp 62 6
* 14 10
= 46 64
imp 65 6
imp 66 6
imp 63 67
imp 68 6
imp 69 6
imp 56 70
imp 71 6
imp 72 6
imp 42 73
imp 74 6
imp 75 6
imp 36 76
imp 77 6
imp 78 6
imp 21 79
imp 80 6
imp 81 6
all 82
imp 83 6
imp 84 6
all 85
imp 86 6
imp 13 87
imp 9 88
all 89
all 90"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellApproxEunboundedLinked.target = (.imp PellApproxErootLinked.target (.imp PellApproxEnearLinked.target (.imp PellApproxExLinked.target (.imp PellApproxEforwardLinked.target (.imp PellApproxEreverseLinked.target (.imp PellApproxEuniformLinked.target (.imp Peanlib.PellApproxEratioFormal.fullTarget (.imp Peanlib.PellApproxDapproxFormal.fullTarget (.imp Peanlib.PellApproxRratioFormal.fullTarget fullTarget))))))))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp PellApproxErootLinked.target (.imp PellApproxEnearLinked.target (.imp PellApproxExLinked.target (.imp PellApproxEforwardLinked.target (.imp PellApproxEreverseLinked.target (.imp PellApproxEuniformLinked.target (.imp Peanlib.PellApproxEratioFormal.fullTarget (.imp Peanlib.PellApproxDapproxFormal.fullTarget (.imp Peanlib.PellApproxRratioFormal.fullTarget fullTarget))))))))) := terminalExact ▸ PellApproxEunboundedLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := PellApproxErootLinked.target)
    PellApproxErootLinked.paProof.2.1 h0 PellApproxErootLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := PellApproxEnearLinked.target)
    PellApproxEnearLinked.paProof.2.1 h1 PellApproxEnearLinked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := PellApproxExLinked.target)
    PellApproxExLinked.paProof.2.1 h2 PellApproxExLinked.paProof.2.2
  have h4 := Derives.app (m := .pa) (a := PellApproxEforwardLinked.target)
    PellApproxEforwardLinked.paProof.2.1 h3 PellApproxEforwardLinked.paProof.2.2
  have h5 := Derives.app (m := .pa) (a := PellApproxEreverseLinked.target)
    PellApproxEreverseLinked.paProof.2.1 h4 PellApproxEreverseLinked.paProof.2.2
  have h6 := Derives.app (m := .pa) (a := PellApproxEuniformLinked.target)
    PellApproxEuniformLinked.paProof.2.1 h5 PellApproxEuniformLinked.paProof.2.2
  have h7 := Derives.app (m := .pa) (a := Peanlib.PellApproxEratioFormal.fullTarget)
    Peanlib.PellApproxEratioFormal.fullPA.2.1 h6 Peanlib.PellApproxEratioFormal.fullDerivation
  have h8 := Derives.app (m := .pa) (a := Peanlib.PellApproxDapproxFormal.fullTarget)
    Peanlib.PellApproxDapproxFormal.fullPA.2.1 h7 Peanlib.PellApproxDapproxFormal.fullDerivation
  have h9 := Derives.app (m := .pa) (a := Peanlib.PellApproxRratioFormal.fullTarget)
    Peanlib.PellApproxRratioFormal.fullPA.2.1 h8 Peanlib.PellApproxRratioFormal.fullDerivation
  exact h9
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellApproxEunboundedFormal
#print axioms Peanlib.PellApproxEunboundedFormal.fullTargetExact
#print axioms Peanlib.PellApproxEunboundedFormal.fullDerivation
#print axioms Peanlib.PellApproxEunboundedFormal.fullPA
#print axioms Peanlib.PellApproxEunboundedFormal.exportedNegative
