import Replay
open Peanis
namespace M34Probe
theorem termOrdinary (v : Nat → Nat) (z : Nat) (s : Term → Nat → Nat)
    (a b : Term → Term → Nat → Nat → Nat) :
    Term.rec (motive := fun _ => Nat) v z s a b (.add .zero (.succ .zero)) =
      a .zero (.succ .zero) z (s .zero z) := Eq.refl _

theorem formOrdinary (bot : Nat) (eq : Term → Term → Nat) (mem : Term → Nat → Nat)
    (imp : Form → Form → Nat → Nat → Nat) (allN allS : Form → Nat → Nat) :
    Form.rec (motive := fun _ => Nat) bot eq mem imp allN allS
      (.imp .bot (.allN (.eq .zero (.var Nat.zero)))) =
      imp .bot (.allN (.eq .zero (.var Nat.zero))) bot
        (allN (.eq .zero (.var Nat.zero)) (eq .zero (.var Nat.zero))) := Eq.refl _
end M34Probe
#print axioms M34Probe.termOrdinary
#print axioms M34Probe.formOrdinary