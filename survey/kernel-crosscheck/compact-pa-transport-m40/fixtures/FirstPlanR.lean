import CompactPAReplay
open Peanis CompactPA
namespace FirstPlan
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
def rows : List Row := [
  ⟨[], [Peanis.Form.eq (Peanis.Term.var 0) (Peanis.Term.zero),
 Peanis.Form.imp
   (Peanis.Form.eq (Peanis.Term.mul (Peanis.Term.var 1) (Peanis.Term.var 0)) (Peanis.Term.zero))
   (Peanis.Form.bot)], Peanis.Form.imp
  (Peanis.Form.eq (Peanis.Term.mul (Peanis.Term.var 1) (Peanis.Term.var 0)) (Peanis.Term.zero))
  (Peanis.Form.bot), CompactPA.Hint.hyp⟩,
  ⟨[true], [Peanis.Form.eq (Peanis.Term.var 0) (Peanis.Term.zero),
 Peanis.Form.imp
   (Peanis.Form.eq (Peanis.Term.mul (Peanis.Term.var 1) (Peanis.Term.var 0)) (Peanis.Term.zero))
   (Peanis.Form.bot)], Peanis.Form.eq (Peanis.Term.var 0) (Peanis.Term.zero), CompactPA.Hint.hyp⟩,
  ⟨[false, true], [Peanis.Form.eq (Peanis.Term.var 0) (Peanis.Term.zero),
 Peanis.Form.imp
   (Peanis.Form.eq (Peanis.Term.mul (Peanis.Term.var 1) (Peanis.Term.var 0)) (Peanis.Term.zero))
   (Peanis.Form.bot)], Peanis.Form.eq (Peanis.Term.var 0) (Peanis.Term.var 0), CompactPA.Hint.law (Peanis.Law.refl (Peanis.Term.var 0))⟩,
  ⟨[true, true], [Peanis.Form.eq (Peanis.Term.var 0) (Peanis.Term.zero),
 Peanis.Form.imp
   (Peanis.Form.eq (Peanis.Term.mul (Peanis.Term.var 1) (Peanis.Term.var 0)) (Peanis.Term.zero))
   (Peanis.Form.bot)], Peanis.Form.eq (Peanis.Term.zero) (Peanis.Term.var 0), CompactPA.Hint.subst
  (Peanis.Form.eq (Peanis.Term.var 0) (Peanis.Term.var 1))
  (Peanis.Term.var 0)
  (Peanis.Term.zero)
  [true]
  [false, true]⟩,
  ⟨[false, false, true], [Peanis.Form.eq (Peanis.Term.var 0) (Peanis.Term.zero),
 Peanis.Form.imp
   (Peanis.Form.eq (Peanis.Term.mul (Peanis.Term.var 1) (Peanis.Term.var 0)) (Peanis.Term.zero))
   (Peanis.Form.bot)], Peanis.Form.eq (Peanis.Term.mul (Peanis.Term.var 1) (Peanis.Term.zero)) (Peanis.Term.zero), CompactPA.Hint.law (Peanis.Law.mulZero (Peanis.Term.var 1))⟩,
  ⟨[true, false, true], [Peanis.Form.eq (Peanis.Term.var 0) (Peanis.Term.zero),
 Peanis.Form.imp
   (Peanis.Form.eq (Peanis.Term.mul (Peanis.Term.var 1) (Peanis.Term.var 0)) (Peanis.Term.zero))
   (Peanis.Form.bot)], Peanis.Form.eq (Peanis.Term.mul (Peanis.Term.var 1) (Peanis.Term.var 0)) (Peanis.Term.zero), CompactPA.Hint.subst
  (Peanis.Form.eq (Peanis.Term.mul (Peanis.Term.var 2) (Peanis.Term.var 0)) (Peanis.Term.zero))
  (Peanis.Term.zero)
  (Peanis.Term.var 0)
  [true, true]
  [false, false, true]⟩,
  ⟨[false, true, true], [Peanis.Form.eq (Peanis.Term.var 0) (Peanis.Term.zero),
 Peanis.Form.imp
   (Peanis.Form.eq (Peanis.Term.mul (Peanis.Term.var 1) (Peanis.Term.var 0)) (Peanis.Term.zero))
   (Peanis.Form.bot)], Peanis.Form.bot, CompactPA.Hint.app
  (Peanis.Form.eq (Peanis.Term.mul (Peanis.Term.var 1) (Peanis.Term.var 0)) (Peanis.Term.zero))
  []
  [true, false, true]⟩,
  ⟨[true, true, true], [Peanis.Form.imp
   (Peanis.Form.eq (Peanis.Term.mul (Peanis.Term.var 1) (Peanis.Term.var 0)) (Peanis.Term.zero))
   (Peanis.Form.bot)], Peanis.Form.imp (Peanis.Form.eq (Peanis.Term.var 0) (Peanis.Term.zero)) (Peanis.Form.bot), CompactPA.Hint.intro [false, true, true]⟩,
  ⟨[false, false, false, true], [], Peanis.Form.imp
  (Peanis.Form.imp
    (Peanis.Form.eq (Peanis.Term.mul (Peanis.Term.var 1) (Peanis.Term.var 0)) (Peanis.Term.zero))
    (Peanis.Form.bot))
  (Peanis.Form.imp (Peanis.Form.eq (Peanis.Term.var 0) (Peanis.Term.zero)) (Peanis.Form.bot)), CompactPA.Hint.intro [true, true, true]⟩,
  ⟨[true, false, false, true], [], Peanis.Form.allN
  (Peanis.Form.imp
    (Peanis.Form.imp
      (Peanis.Form.eq (Peanis.Term.mul (Peanis.Term.var 1) (Peanis.Term.var 0)) (Peanis.Term.zero))
      (Peanis.Form.bot))
    (Peanis.Form.imp (Peanis.Form.eq (Peanis.Term.var 0) (Peanis.Term.zero)) (Peanis.Form.bot))), CompactPA.Hint.genN [false, false, false, true]⟩,
  ⟨[false, true, false, true], [], Peanis.Form.allN
  (Peanis.Form.allN
    (Peanis.Form.imp
      (Peanis.Form.imp
        (Peanis.Form.eq (Peanis.Term.mul (Peanis.Term.var 1) (Peanis.Term.var 0)) (Peanis.Term.zero))
        (Peanis.Form.bot))
      (Peanis.Form.imp (Peanis.Form.eq (Peanis.Term.var 0) (Peanis.Term.zero)) (Peanis.Form.bot)))), CompactPA.Hint.genN [true, false, false, true]⟩
]
def root : Key := [false, true, false, true]
end FirstPlan
