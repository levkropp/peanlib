import Replay
import QuadraticFormalLinks
import QRGaussLinked
import QRNegTwoLinked
open Peanis
namespace Peanlib.QRNegTwoLinks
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
def fullTarget : Form := discharge 2 QRNegTwoLinked.target
def expectedFullTarget : Form := peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n3
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
= 11 2
imp 27 7
s 3
s 29
= 11 30
* 5 5
v n4
* 33 11
+ 32 34
* 33 3
+ 13 36
= 35 37
imp 38 7
all 39
imp 40 7
imp 41 7
all 42
imp 43 7
imp 44 7
all 45
imp 46 7
s 2
s 48
s 49
s 50
s 51
s 52
= 53 0
= 1 11
imp 54 55
+ 1 3
= 57 53
imp 58 7
all 59
imp 60 7
= 4 53
imp 62 7
all 63
imp 64 7
* 53 3
+ 66 1
= 67 5
imp 68 7
all 69
imp 70 7
imp 71 7
imp 65 72
imp 73 7
imp 61 74
imp 75 7
imp 56 76
imp 77 7
imp 78 7
= 48 11
imp 54 80
+ 49 3
= 82 53
imp 83 7
all 84
imp 85 7
+ 66 48
= 87 5
imp 88 7
all 89
imp 90 7
imp 91 7
imp 86 92
imp 93 7
imp 61 94
imp 95 7
imp 81 96
imp 97 7
imp 79 98
imp 47 99
imp 99 47
imp 101 7
imp 100 102
imp 103 7
imp 31 104
imp 28 105
imp 26 106
all 107
all 108"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app (by rfl)
    (Derives.app (by rfl) QRNegTwoLinked.paProof.2.2 QRGaussLinked.paProof.2.2)
    Peanlib.QuadraticLinks.fullDerivation
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ h=>nomatch h))
end
end Peanlib.QRNegTwoLinks
#print axioms Peanlib.QRNegTwoLinks.fullTargetExact
#print axioms Peanlib.QRNegTwoLinks.fullDerivation
#print axioms Peanlib.QRNegTwoLinks.fullPA
#print axioms Peanlib.QRNegTwoLinks.exportedNegative
