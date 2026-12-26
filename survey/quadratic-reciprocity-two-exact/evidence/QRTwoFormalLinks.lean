import Replay
import QuadraticFormalLinks
import QRGaussLinked
import QRTwoLinked
open Peanis
namespace Peanlib.QRTwoLinks
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 128000000
def universalBody : Form → Form :=
  Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot)
    (fun _ _ _ _ => .bot) (fun a _ => a) (fun _ _ => .bot)
def implicationBody : Form → Form :=
  Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot)
    (fun _ b _ _ => b) (fun _ _ => .bot) (fun _ _ => .bot)
def discharge (n : Nat) : Form → Form :=
  Nat.rec (motive := fun _ => Form → Form) (fun p=>p) (fun _ rec p=>rec (implicationBody p)) n
def fullTarget : Form := .allN (discharge 2 (universalBody QRTwoLinked.target))
def expectedFullTarget : Form := peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n1
= 4 5
bot
imp 6 7
all 8
imp 9 7
* 5 3
v n2
= 11 12
imp 13 7
all 14
imp 15 7
= 3 1
imp 17 7
= 3 5
imp 18 19
imp 16 20
all 21
imp 22 7
imp 10 23
imp 24 7
= 3 2
imp 26 7
* 12 12
v n3
* 29 5
+ 28 30
* 29 3
+ 2 32
= 31 33
imp 34 7
all 35
imp 36 7
imp 37 7
all 38
imp 39 7
imp 40 7
all 41
imp 42 7
s 2
s 44
s 45
s 46
s 47
s 48
= 49 0
= 1 3
imp 50 51
+ 1 3
= 53 49
imp 54 7
all 55
imp 56 7
= 4 49
imp 58 7
all 59
imp 60 7
* 49 3
+ 62 1
= 63 5
imp 64 7
all 65
imp 66 7
imp 67 7
imp 61 68
imp 69 7
imp 57 70
imp 71 7
imp 52 72
imp 73 7
imp 74 7
= 48 3
imp 50 76
+ 49 3
= 78 49
imp 79 7
all 80
imp 81 7
+ 62 48
= 83 5
imp 84 7
all 85
imp 86 7
imp 87 7
imp 82 88
imp 89 7
imp 57 90
imp 91 7
imp 77 92
imp 93 7
imp 75 94
imp 43 95
imp 95 43
imp 97 7
imp 96 98
imp 99 7
imp 27 100
imp 25 101
all 102"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.genN (Derives.app (by rfl)
    (Derives.app (by rfl) (Derives.specN (.var 0) (by rfl) QRTwoLinked.paProof.2.2) QRGaussLinked.paProof.2.2)
    Peanlib.QuadraticLinks.fullDerivation)
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ h=>nomatch h))
end
end Peanlib.QRTwoLinks
#print axioms Peanlib.QRTwoLinks.fullTargetExact
#print axioms Peanlib.QRTwoLinks.fullDerivation
#print axioms Peanlib.QRTwoLinks.fullPA
#print axioms Peanlib.QRTwoLinks.exportedNegative
