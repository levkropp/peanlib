import CompactPAReplay
open Peanis CompactPA
namespace SecondPlan
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
def rows : List Row := [
  ⟨[], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.allN
       (Peanis.Form.eq
         (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
         (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.allN
  (Peanis.Form.allN
    (Peanis.Form.allN
      (Peanis.Form.eq
        (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
        (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))))), CompactPA.Hint.hyp⟩,
  ⟨[true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.allN
       (Peanis.Form.eq
         (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
         (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.allN
  (Peanis.Form.allN
    (Peanis.Form.eq
      (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
      (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))), CompactPA.Hint.specN
  (Peanis.Form.allN
    (Peanis.Form.allN
      (Peanis.Form.eq
        (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
        (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))))
  (Peanis.Term.var 0)
  []⟩,
  ⟨[false, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.allN
       (Peanis.Form.eq
         (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
         (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.allN
  (Peanis.Form.eq
    (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 2)) (Peanis.Term.var 0))
    (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 0)))), CompactPA.Hint.specN
  (Peanis.Form.allN
    (Peanis.Form.eq
      (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
      (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))))
  (Peanis.Term.var 1)
  [true]⟩,
  ⟨[true, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.allN
       (Peanis.Form.eq
         (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
         (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)) (Peanis.Term.var 2))
  (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 2))), CompactPA.Hint.specN
  (Peanis.Form.eq
    (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 2)) (Peanis.Term.var 0))
    (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 0))))
  (Peanis.Term.var 2)
  [false, true]⟩,
  ⟨[false, false, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.allN
       (Peanis.Form.eq
         (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
         (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.allN
  (Peanis.Form.allN
    (Peanis.Form.eq
      (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
      (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))), CompactPA.Hint.hyp⟩,
  ⟨[true, false, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.allN
       (Peanis.Form.eq
         (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
         (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.allN
  (Peanis.Form.eq
    (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 0))
    (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 2))), CompactPA.Hint.specN
  (Peanis.Form.allN
    (Peanis.Form.eq
      (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
      (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1))))
  (Peanis.Term.var 1)
  [false, false, true]⟩,
  ⟨[false, true, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.allN
       (Peanis.Form.eq
         (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
         (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
  (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)), CompactPA.Hint.specN
  (Peanis.Form.eq
    (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 0))
    (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 2)))
  (Peanis.Term.var 0)
  [true, false, true]⟩,
  ⟨[true, true, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.allN
       (Peanis.Form.eq
         (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
         (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)) (Peanis.Term.var 2))
  (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)) (Peanis.Term.var 2)), CompactPA.Hint.law
  (Peanis.Law.refl (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)) (Peanis.Term.var 2)))⟩,
  ⟨[false, false, false, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.allN
       (Peanis.Form.eq
         (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
         (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)) (Peanis.Term.var 2))
  (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)) (Peanis.Term.var 2)), CompactPA.Hint.subst
  (Peanis.Form.eq
    (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 3))
    (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 3)))
  (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
  (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1))
  [false, true, true]
  [true, true, true]⟩,
  ⟨[true, false, false, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.allN
       (Peanis.Form.eq
         (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
         (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)) (Peanis.Term.var 2))
  (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 2))), CompactPA.Hint.subst
  (Peanis.Form.eq
    (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 3))
    (Peanis.Term.var 0))
  (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)) (Peanis.Term.var 2))
  (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 2)))
  [true, true]
  [false, false, false, true]⟩,
  ⟨[false, true, false, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.allN
       (Peanis.Form.eq
         (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
         (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)) (Peanis.Term.var 2))
  (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)) (Peanis.Term.var 2)), CompactPA.Hint.law
  (Peanis.Law.refl (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)) (Peanis.Term.var 2)))⟩,
  ⟨[true, true, false, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.allN
       (Peanis.Form.eq
         (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
         (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 2)))
  (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)) (Peanis.Term.var 2)), CompactPA.Hint.subst
  (Peanis.Form.eq
    (Peanis.Term.var 0)
    (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 3)))
  (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)) (Peanis.Term.var 2))
  (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 2)))
  [true, false, false, true]
  [false, true, false, true]⟩,
  ⟨[false, false, true, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.allN
       (Peanis.Form.eq
         (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
         (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.allN
  (Peanis.Form.allN
    (Peanis.Form.eq
      (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
      (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))), CompactPA.Hint.hyp⟩,
  ⟨[true, false, true, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.allN
       (Peanis.Form.eq
         (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
         (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.allN
  (Peanis.Form.eq
    (Peanis.Term.add (Peanis.Term.var 3) (Peanis.Term.var 0))
    (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 3))), CompactPA.Hint.specN
  (Peanis.Form.allN
    (Peanis.Form.eq
      (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
      (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1))))
  (Peanis.Term.var 2)
  [false, false, true, true]⟩,
  ⟨[false, true, true, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.allN
       (Peanis.Form.eq
         (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
         (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1))
  (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 2)), CompactPA.Hint.specN
  (Peanis.Form.eq
    (Peanis.Term.add (Peanis.Term.var 3) (Peanis.Term.var 0))
    (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 3)))
  (Peanis.Term.var 1)
  [true, false, true, true]⟩,
  ⟨[true, true, true, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.allN
       (Peanis.Form.eq
         (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
         (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)))
  (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1))), CompactPA.Hint.law
  (Peanis.Law.refl (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1))))⟩,
  ⟨[false, false, false, false, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.allN
       (Peanis.Form.eq
         (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
         (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)))
  (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 2))), CompactPA.Hint.subst
  (Peanis.Form.eq
    (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.add (Peanis.Term.var 3) (Peanis.Term.var 2)))
    (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))
  (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1))
  (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 2))
  [false, true, true, true]
  [true, true, true, true]⟩,
  ⟨[true, false, false, false, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.allN
       (Peanis.Form.eq
         (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
         (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.allN
  (Peanis.Form.allN
    (Peanis.Form.allN
      (Peanis.Form.eq
        (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
        (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))))), CompactPA.Hint.hyp⟩,
  ⟨[false, true, false, false, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.allN
       (Peanis.Form.eq
         (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
         (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.allN
  (Peanis.Form.allN
    (Peanis.Form.eq
      (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
      (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))), CompactPA.Hint.specN
  (Peanis.Form.allN
    (Peanis.Form.allN
      (Peanis.Form.eq
        (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
        (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))))
  (Peanis.Term.var 0)
  [true, false, false, false, true]⟩,
  ⟨[true, true, false, false, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.allN
       (Peanis.Form.eq
         (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
         (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.allN
  (Peanis.Form.eq
    (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 3)) (Peanis.Term.var 0))
    (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.add (Peanis.Term.var 3) (Peanis.Term.var 0)))), CompactPA.Hint.specN
  (Peanis.Form.allN
    (Peanis.Form.eq
      (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
      (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))))
  (Peanis.Term.var 2)
  [false, true, false, false, true]⟩,
  ⟨[false, false, true, false, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.allN
       (Peanis.Form.eq
         (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
         (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 2)) (Peanis.Term.var 1))
  (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1))), CompactPA.Hint.specN
  (Peanis.Form.eq
    (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 3)) (Peanis.Term.var 0))
    (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.add (Peanis.Term.var 3) (Peanis.Term.var 0))))
  (Peanis.Term.var 1)
  [true, true, false, false, true]⟩,
  ⟨[true, false, true, false, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.allN
       (Peanis.Form.eq
         (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
         (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 2)) (Peanis.Term.var 1))
  (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 2))), CompactPA.Hint.subst
  (Peanis.Form.eq
    (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 3)) (Peanis.Term.var 2))
    (Peanis.Term.var 0))
  (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)))
  (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 2)))
  [false, false, false, false, true]
  [false, false, true, false, true]⟩,
  ⟨[false, true, true, false, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.allN
       (Peanis.Form.eq
         (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
         (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.allN
  (Peanis.Form.allN
    (Peanis.Form.eq
      (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
      (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))), CompactPA.Hint.hyp⟩,
  ⟨[true, true, true, false, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.allN
       (Peanis.Form.eq
         (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
         (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.allN
  (Peanis.Form.eq
    (Peanis.Term.add (Peanis.Term.var 3) (Peanis.Term.var 0))
    (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 3))), CompactPA.Hint.specN
  (Peanis.Form.allN
    (Peanis.Form.eq
      (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
      (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1))))
  (Peanis.Term.var 2)
  [false, true, true, false, true]⟩,
  ⟨[false, false, false, true, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.allN
       (Peanis.Form.eq
         (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
         (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 0))
  (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 2)), CompactPA.Hint.specN
  (Peanis.Form.eq
    (Peanis.Term.add (Peanis.Term.var 3) (Peanis.Term.var 0))
    (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 3)))
  (Peanis.Term.var 0)
  [true, true, true, false, true]⟩,
  ⟨[true, false, false, true, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.allN
       (Peanis.Form.eq
         (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
         (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 0)) (Peanis.Term.var 1))
  (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 0)) (Peanis.Term.var 1)), CompactPA.Hint.law
  (Peanis.Law.refl (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 0)) (Peanis.Term.var 1)))⟩,
  ⟨[false, true, false, true, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.allN
       (Peanis.Form.eq
         (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
         (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 0)) (Peanis.Term.var 1))
  (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 2)) (Peanis.Term.var 1)), CompactPA.Hint.subst
  (Peanis.Form.eq
    (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 3) (Peanis.Term.var 1)) (Peanis.Term.var 2))
    (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 2)))
  (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 0))
  (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 2))
  [false, false, false, true, true]
  [true, false, false, true, true]⟩,
  ⟨[true, true, false, true, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.allN
       (Peanis.Form.eq
         (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
         (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 0)) (Peanis.Term.var 1))
  (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 2))), CompactPA.Hint.subst
  (Peanis.Form.eq
    (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 3) (Peanis.Term.var 1)) (Peanis.Term.var 2))
    (Peanis.Term.var 0))
  (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 2)) (Peanis.Term.var 1))
  (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 2)))
  [true, false, true, false, true]
  [false, true, false, true, true]⟩,
  ⟨[false, false, true, true, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.allN
       (Peanis.Form.eq
         (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
         (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 0)) (Peanis.Term.var 1))
  (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)) (Peanis.Term.var 2)), CompactPA.Hint.subst
  (Peanis.Form.eq
    (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 3) (Peanis.Term.var 1)) (Peanis.Term.var 2))
    (Peanis.Term.var 0))
  (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 2)))
  (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)) (Peanis.Term.var 2))
  [true, true, false, true]
  [true, true, false, true, true]⟩,
  ⟨[true, false, true, true, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.allN
       (Peanis.Form.eq
         (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
         (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.allN
  (Peanis.Form.eq
    (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 0)) (Peanis.Term.var 1))
    (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)) (Peanis.Term.var 2))), CompactPA.Hint.genN [false, false, true, true, true]⟩,
  ⟨[false, true, true, true, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.allN
       (Peanis.Form.eq
         (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
         (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.allN
  (Peanis.Form.allN
    (Peanis.Form.eq
      (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 0)) (Peanis.Term.var 1))
      (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)) (Peanis.Term.var 2)))), CompactPA.Hint.genN [true, false, true, true, true]⟩,
  ⟨[true, true, true, true, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.allN
       (Peanis.Form.eq
         (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
         (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.allN
  (Peanis.Form.allN
    (Peanis.Form.allN
      (Peanis.Form.eq
        (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 0)) (Peanis.Term.var 1))
        (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)) (Peanis.Term.var 2))))), CompactPA.Hint.genN [false, true, true, true, true]⟩,
  ⟨[false, false, false, false, false, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.imp
  (Peanis.Form.allN
    (Peanis.Form.allN
      (Peanis.Form.allN
        (Peanis.Form.eq
          (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
          (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))))))
  (Peanis.Form.allN
    (Peanis.Form.allN
      (Peanis.Form.allN
        (Peanis.Form.eq
          (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 0)) (Peanis.Term.var 1))
          (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)) (Peanis.Term.var 2)))))), CompactPA.Hint.intro [true, true, true, true, true]⟩,
  ⟨[true, false, false, false, false, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.imp
  (Peanis.Form.eq
    (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)) (Peanis.Term.zero))
    (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.zero))))
  (Peanis.Form.imp
    (Peanis.Form.allN
      (Peanis.Form.imp
        (Peanis.Form.eq
          (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
          (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))
        (Peanis.Form.eq
          (Peanis.Term.add
            (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1))
            (Peanis.Term.succ (Peanis.Term.var 0)))
          (Peanis.Term.add
            (Peanis.Term.var 2)
            (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.succ (Peanis.Term.var 0)))))))
    (Peanis.Form.allN
      (Peanis.Form.eq
        (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
        (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))))), CompactPA.Hint.ind
  (Peanis.Form.eq
    (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
    (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))⟩,
  ⟨[false, true, false, false, false, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.zero)) (Peanis.Term.var 0), CompactPA.Hint.law (Peanis.Law.addZero (Peanis.Term.var 0))⟩,
  ⟨[true, true, false, false, false, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.zero))
  (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.zero)), CompactPA.Hint.law (Peanis.Law.refl (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.zero)))⟩,
  ⟨[false, false, true, false, false, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq (Peanis.Term.var 0) (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.zero)), CompactPA.Hint.subst
  (Peanis.Form.eq (Peanis.Term.var 0) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.zero)))
  (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.zero))
  (Peanis.Term.var 0)
  [false, true, false, false, false, true]
  [true, true, false, false, false, true]⟩,
  ⟨[true, false, true, false, false, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
  (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)), CompactPA.Hint.law (Peanis.Law.refl (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))⟩,
  ⟨[false, true, true, false, false, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
  (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.zero))), CompactPA.Hint.subst
  (Peanis.Form.eq
    (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1))
    (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 0)))
  (Peanis.Term.var 0)
  (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.zero))
  [false, false, true, false, false, true]
  [true, false, true, false, false, true]⟩,
  ⟨[true, true, true, false, false, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)) (Peanis.Term.zero))
  (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)), CompactPA.Hint.law (Peanis.Law.addZero (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))⟩,
  ⟨[false, false, false, true, false, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)) (Peanis.Term.zero))
  (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.zero))), CompactPA.Hint.subst
  (Peanis.Form.eq
    (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.zero))
    (Peanis.Term.var 0))
  (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
  (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.zero)))
  [false, true, true, false, false, true]
  [true, true, true, false, false, true]⟩,
  ⟨[true, false, false, true, false, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.imp
  (Peanis.Form.allN
    (Peanis.Form.imp
      (Peanis.Form.eq
        (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
        (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))
      (Peanis.Form.eq
        (Peanis.Term.add
          (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1))
          (Peanis.Term.succ (Peanis.Term.var 0)))
        (Peanis.Term.add
          (Peanis.Term.var 2)
          (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.succ (Peanis.Term.var 0)))))))
  (Peanis.Form.allN
    (Peanis.Form.eq
      (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
      (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))), CompactPA.Hint.app
  (Peanis.Form.eq
    (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)) (Peanis.Term.zero))
    (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.zero))))
  [true, false, false, false, false, true]
  [false, false, false, true, false, true]⟩,
  ⟨[false, true, false, true, false, true], [Peanis.Form.eq
   (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
   (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.succ (Peanis.Term.var 0)))
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))), CompactPA.Hint.law (Peanis.Law.addSucc (Peanis.Term.var 1) (Peanis.Term.var 0))⟩,
  ⟨[true, true, false, true, false, true], [Peanis.Form.eq
   (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
   (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.succ (Peanis.Term.var 0)))
  (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.succ (Peanis.Term.var 0))), CompactPA.Hint.law (Peanis.Law.refl (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.succ (Peanis.Term.var 0))))⟩,
  ⟨[false, false, true, true, false, true], [Peanis.Form.eq
   (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
   (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))
  (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.succ (Peanis.Term.var 0))), CompactPA.Hint.subst
  (Peanis.Form.eq (Peanis.Term.var 0) (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.succ (Peanis.Term.var 1))))
  (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.succ (Peanis.Term.var 0)))
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))
  [false, true, false, true, false, true]
  [true, true, false, true, false, true]⟩,
  ⟨[true, false, true, true, false, true], [Peanis.Form.eq
   (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
   (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))
  (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))), CompactPA.Hint.law
  (Peanis.Law.refl
    (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))))⟩,
  ⟨[false, true, true, true, false, true], [Peanis.Form.eq
   (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
   (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))
  (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.succ (Peanis.Term.var 0)))), CompactPA.Hint.subst
  (Peanis.Form.eq
    (Peanis.Term.add (Peanis.Term.var 3) (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1))))
    (Peanis.Term.add (Peanis.Term.var 3) (Peanis.Term.var 0)))
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))
  (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.succ (Peanis.Term.var 0)))
  [false, false, true, true, false, true]
  [true, false, true, true, false, true]⟩,
  ⟨[true, true, true, true, false, true], [Peanis.Form.eq
   (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
   (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))), CompactPA.Hint.law (Peanis.Law.addSucc (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))⟩,
  ⟨[false, false, false, false, true, true], [Peanis.Form.eq
   (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
   (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))
  (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))), CompactPA.Hint.law
  (Peanis.Law.refl
    (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))))⟩,
  ⟨[true, false, false, false, true, true], [Peanis.Form.eq
   (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
   (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))
  (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))), CompactPA.Hint.subst
  (Peanis.Form.eq
    (Peanis.Term.var 0)
    (Peanis.Term.add (Peanis.Term.var 3) (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)))))
  (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))
  [true, true, true, true, false, true]
  [false, false, false, false, true, true]⟩,
  ⟨[false, true, false, false, true, true], [Peanis.Form.eq
   (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
   (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))
  (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.succ (Peanis.Term.var 0)))), CompactPA.Hint.subst
  (Peanis.Form.eq
    (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 3) (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1))))
    (Peanis.Term.var 0))
  (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))
  (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.succ (Peanis.Term.var 0))))
  [false, true, true, true, false, true]
  [true, false, false, false, true, true]⟩,
  ⟨[true, true, false, false, true, true], [Peanis.Form.eq
   (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
   (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
  (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))), CompactPA.Hint.hyp⟩,
  ⟨[false, false, true, false, true, true], [Peanis.Form.eq
   (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
   (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0)))
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))), CompactPA.Hint.law
  (Peanis.Law.refl
    (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))))⟩,
  ⟨[true, false, true, false, true, true], [Peanis.Form.eq
   (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
   (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0)))
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))), CompactPA.Hint.subst
  (Peanis.Form.eq
    (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 3) (Peanis.Term.var 2)) (Peanis.Term.var 1)))
    (Peanis.Term.succ (Peanis.Term.var 0)))
  (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
  (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))
  [true, true, false, false, true, true]
  [false, false, true, false, true, true]⟩,
  ⟨[false, true, true, false, true, true], [Peanis.Form.eq
   (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
   (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0)))
  (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.succ (Peanis.Term.var 0)))), CompactPA.Hint.subst
  (Peanis.Form.eq
    (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 3) (Peanis.Term.var 2)) (Peanis.Term.var 1)))
    (Peanis.Term.var 0))
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))
  (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.succ (Peanis.Term.var 0))))
  [false, true, false, false, true, true]
  [true, false, true, false, true, true]⟩,
  ⟨[true, true, true, false, true, true], [Peanis.Form.eq
   (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
   (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.succ (Peanis.Term.var 0)))
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))), CompactPA.Hint.law (Peanis.Law.addSucc (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))⟩,
  ⟨[false, false, false, true, true, true], [Peanis.Form.eq
   (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
   (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.succ (Peanis.Term.var 0)))
  (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.succ (Peanis.Term.var 0)))), CompactPA.Hint.subst
  (Peanis.Form.eq
    (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 3) (Peanis.Term.var 2)) (Peanis.Term.succ (Peanis.Term.var 1)))
    (Peanis.Term.var 0))
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0)))
  (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.succ (Peanis.Term.var 0))))
  [false, true, true, false, true, true]
  [true, true, true, false, true, true]⟩,
  ⟨[true, false, false, true, true, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.imp
  (Peanis.Form.eq
    (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
    (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))
  (Peanis.Form.eq
    (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.succ (Peanis.Term.var 0)))
    (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.succ (Peanis.Term.var 0))))), CompactPA.Hint.intro [false, false, false, true, true, true]⟩,
  ⟨[false, true, false, true, true, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.allN
  (Peanis.Form.imp
    (Peanis.Form.eq
      (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
      (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))
    (Peanis.Form.eq
      (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.succ (Peanis.Term.var 0)))
      (Peanis.Term.add
        (Peanis.Term.var 2)
        (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.succ (Peanis.Term.var 0)))))), CompactPA.Hint.genN [true, false, false, true, true, true]⟩,
  ⟨[true, true, false, true, true, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.allN
  (Peanis.Form.eq
    (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
    (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))), CompactPA.Hint.app
  (Peanis.Form.allN
    (Peanis.Form.imp
      (Peanis.Form.eq
        (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
        (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))
      (Peanis.Form.eq
        (Peanis.Term.add
          (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1))
          (Peanis.Term.succ (Peanis.Term.var 0)))
        (Peanis.Term.add
          (Peanis.Term.var 2)
          (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.succ (Peanis.Term.var 0)))))))
  [true, false, false, true, false, true]
  [false, true, false, true, true, true]⟩,
  ⟨[false, false, true, true, true, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.allN
  (Peanis.Form.allN
    (Peanis.Form.eq
      (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
      (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))), CompactPA.Hint.genN [true, true, false, true, true, true]⟩,
  ⟨[true, false, true, true, true, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.allN
  (Peanis.Form.allN
    (Peanis.Form.allN
      (Peanis.Form.eq
        (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
        (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))))), CompactPA.Hint.genN [false, false, true, true, true, true]⟩,
  ⟨[false, true, true, true, true, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
       (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.allN
  (Peanis.Form.allN
    (Peanis.Form.allN
      (Peanis.Form.eq
        (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 0)) (Peanis.Term.var 1))
        (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)) (Peanis.Term.var 2))))), CompactPA.Hint.app
  (Peanis.Form.allN
    (Peanis.Form.allN
      (Peanis.Form.allN
        (Peanis.Form.eq
          (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)) (Peanis.Term.var 0))
          (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))))))
  [false, false, false, false, false, true]
  [true, false, true, true, true, true]⟩,
  ⟨[true, true, true, true, true, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.imp
  (Peanis.Form.allN
    (Peanis.Form.allN
      (Peanis.Form.eq
        (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
        (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))))
  (Peanis.Form.allN
    (Peanis.Form.allN
      (Peanis.Form.allN
        (Peanis.Form.eq
          (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 0)) (Peanis.Term.var 1))
          (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)) (Peanis.Term.var 2)))))), CompactPA.Hint.intro [false, true, true, true, true, true]⟩,
  ⟨[false, false, false, false, false, false, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.imp
  (Peanis.Form.eq
    (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.zero))
    (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)))
  (Peanis.Form.imp
    (Peanis.Form.allN
      (Peanis.Form.imp
        (Peanis.Form.eq
          (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
          (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))
        (Peanis.Form.eq
          (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.succ (Peanis.Term.var 0)))
          (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 0)) (Peanis.Term.var 1)))))
    (Peanis.Form.allN
      (Peanis.Form.eq
        (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
        (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1))))), CompactPA.Hint.ind
  (Peanis.Form.eq
    (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
    (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))⟩,
  ⟨[true, false, false, false, false, false, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0)), CompactPA.Hint.hyp⟩,
  ⟨[false, true, false, false, false, false, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0), CompactPA.Hint.specN
  (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))
  (Peanis.Term.var 0)
  [true, false, false, false, false, false, true]⟩,
  ⟨[true, true, false, false, false, false, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0))
  (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)), CompactPA.Hint.law (Peanis.Law.refl (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)))⟩,
  ⟨[false, false, true, false, false, false, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq (Peanis.Term.var 0) (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)), CompactPA.Hint.subst
  (Peanis.Form.eq (Peanis.Term.var 0) (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 1)))
  (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0))
  (Peanis.Term.var 0)
  [false, true, false, false, false, false, true]
  [true, true, false, false, false, false, true]⟩,
  ⟨[true, false, true, false, false, false, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.zero)) (Peanis.Term.var 0), CompactPA.Hint.law (Peanis.Law.addZero (Peanis.Term.var 0))⟩,
  ⟨[false, true, true, false, false, false, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.zero))
  (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)), CompactPA.Hint.subst
  (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.zero)) (Peanis.Term.var 0))
  (Peanis.Term.var 0)
  (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0))
  [false, false, true, false, false, false, true]
  [true, false, true, false, false, false, true]⟩,
  ⟨[true, true, true, false, false, false, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.imp
  (Peanis.Form.allN
    (Peanis.Form.imp
      (Peanis.Form.eq
        (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
        (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))
      (Peanis.Form.eq
        (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.succ (Peanis.Term.var 0)))
        (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 0)) (Peanis.Term.var 1)))))
  (Peanis.Form.allN
    (Peanis.Form.eq
      (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
      (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))), CompactPA.Hint.app
  (Peanis.Form.eq
    (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.zero))
    (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)))
  [false, false, false, false, false, false, true]
  [false, true, true, false, false, false, true]⟩,
  ⟨[false, false, false, true, false, false, true], [Peanis.Form.eq
   (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
   (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.allN
  (Peanis.Form.allN
    (Peanis.Form.eq
      (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
      (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))), CompactPA.Hint.hyp⟩,
  ⟨[true, false, false, true, false, false, true], [Peanis.Form.eq
   (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
   (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.allN
  (Peanis.Form.eq
    (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
    (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))), CompactPA.Hint.specN
  (Peanis.Form.allN
    (Peanis.Form.eq
      (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
      (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))))
  (Peanis.Term.var 0)
  [false, false, false, true, false, false, true]⟩,
  ⟨[false, true, false, true, false, false, true], [Peanis.Form.eq
   (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
   (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 0)) (Peanis.Term.var 1))
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1))), CompactPA.Hint.specN
  (Peanis.Form.eq
    (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
    (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))
  (Peanis.Term.var 1)
  [true, false, false, true, false, false, true]⟩,
  ⟨[true, true, false, true, false, false, true], [Peanis.Form.eq
   (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
   (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 0)) (Peanis.Term.var 1))
  (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 0)) (Peanis.Term.var 1)), CompactPA.Hint.law (Peanis.Law.refl (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 0)) (Peanis.Term.var 1)))⟩,
  ⟨[false, false, true, true, false, false, true], [Peanis.Form.eq
   (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
   (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))
  (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 0)) (Peanis.Term.var 1)), CompactPA.Hint.subst
  (Peanis.Form.eq (Peanis.Term.var 0) (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 2)))
  (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 0)) (Peanis.Term.var 1))
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))
  [false, true, false, true, false, false, true]
  [true, true, false, true, false, false, true]⟩,
  ⟨[true, false, true, true, false, false, true], [Peanis.Form.eq
   (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
   (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
  (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)), CompactPA.Hint.hyp⟩,
  ⟨[false, true, true, true, false, false, true], [Peanis.Form.eq
   (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
   (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))), CompactPA.Hint.law (Peanis.Law.refl (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))⟩,
  ⟨[true, true, true, true, false, false, true], [Peanis.Form.eq
   (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
   (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1))), CompactPA.Hint.subst
  (Peanis.Form.eq
    (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1)))
    (Peanis.Term.succ (Peanis.Term.var 0)))
  (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
  (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1))
  [true, false, true, true, false, false, true]
  [false, true, true, true, false, false, true]⟩,
  ⟨[false, false, false, false, true, false, true], [Peanis.Form.eq
   (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
   (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))
  (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 0)) (Peanis.Term.var 1)), CompactPA.Hint.subst
  (Peanis.Form.eq (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1))) (Peanis.Term.var 0))
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))
  (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 0)) (Peanis.Term.var 1))
  [false, false, true, true, false, false, true]
  [true, true, true, true, false, false, true]⟩,
  ⟨[true, false, false, false, true, false, true], [Peanis.Form.eq
   (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
   (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.succ (Peanis.Term.var 0)))
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))), CompactPA.Hint.law (Peanis.Law.addSucc (Peanis.Term.var 1) (Peanis.Term.var 0))⟩,
  ⟨[false, true, false, false, true, false, true], [Peanis.Form.eq
   (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
   (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)),
 Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.succ (Peanis.Term.var 0)))
  (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 0)) (Peanis.Term.var 1)), CompactPA.Hint.subst
  (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.succ (Peanis.Term.var 1))) (Peanis.Term.var 0))
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))
  (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 0)) (Peanis.Term.var 1))
  [false, false, false, false, true, false, true]
  [true, false, false, false, true, false, true]⟩,
  ⟨[true, true, false, false, true, false, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.imp
  (Peanis.Form.eq
    (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
    (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))
  (Peanis.Form.eq
    (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.succ (Peanis.Term.var 0)))
    (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 0)) (Peanis.Term.var 1))), CompactPA.Hint.intro [false, true, false, false, true, false, true]⟩,
  ⟨[false, false, true, false, true, false, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.allN
  (Peanis.Form.imp
    (Peanis.Form.eq
      (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
      (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))
    (Peanis.Form.eq
      (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.succ (Peanis.Term.var 0)))
      (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 0)) (Peanis.Term.var 1)))), CompactPA.Hint.genN [true, true, false, false, true, false, true]⟩,
  ⟨[true, false, true, false, true, false, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.allN
  (Peanis.Form.eq
    (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
    (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1))), CompactPA.Hint.app
  (Peanis.Form.allN
    (Peanis.Form.imp
      (Peanis.Form.eq
        (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
        (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))
      (Peanis.Form.eq
        (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.succ (Peanis.Term.var 0)))
        (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 0)) (Peanis.Term.var 1)))))
  [true, true, true, false, false, false, true]
  [false, false, true, false, true, false, true]⟩,
  ⟨[false, true, true, false, true, false, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.allN
  (Peanis.Form.allN
    (Peanis.Form.eq
      (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
      (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))), CompactPA.Hint.genN [true, false, true, false, true, false, true]⟩,
  ⟨[true, true, true, false, true, false, true], [Peanis.Form.allN
   (Peanis.Form.allN
     (Peanis.Form.eq
       (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
       (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.allN
  (Peanis.Form.allN
    (Peanis.Form.allN
      (Peanis.Form.eq
        (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 0)) (Peanis.Term.var 1))
        (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)) (Peanis.Term.var 2))))), CompactPA.Hint.app
  (Peanis.Form.allN
    (Peanis.Form.allN
      (Peanis.Form.eq
        (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))
        (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.var 1)))))
  [true, true, true, true, true, true]
  [false, true, true, false, true, false, true]⟩,
  ⟨[false, false, false, true, true, false, true], [Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.imp
  (Peanis.Form.allN
    (Peanis.Form.allN
      (Peanis.Form.eq
        (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
        (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))))
  (Peanis.Form.allN
    (Peanis.Form.allN
      (Peanis.Form.allN
        (Peanis.Form.eq
          (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 0)) (Peanis.Term.var 1))
          (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)) (Peanis.Term.var 2)))))), CompactPA.Hint.intro [true, true, true, false, true, false, true]⟩,
  ⟨[true, false, false, true, true, false, true], [Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.imp
  (Peanis.Form.eq
    (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 0)) (Peanis.Term.zero))
    (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.zero))))
  (Peanis.Form.imp
    (Peanis.Form.allN
      (Peanis.Form.imp
        (Peanis.Form.eq
          (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
          (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))
        (Peanis.Form.eq
          (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.succ (Peanis.Term.var 0)))
          (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.succ (Peanis.Term.var 0)))))))
    (Peanis.Form.allN
      (Peanis.Form.eq
        (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
        (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))))), CompactPA.Hint.ind
  (Peanis.Form.eq
    (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
    (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))⟩,
  ⟨[false, true, false, true, true, false, true], [Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.zero)) (Peanis.Term.var 0), CompactPA.Hint.law (Peanis.Law.addZero (Peanis.Term.var 0))⟩,
  ⟨[true, true, false, true, true, false, true], [Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.zero))
  (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.zero)), CompactPA.Hint.law (Peanis.Law.refl (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.zero)))⟩,
  ⟨[false, false, true, true, true, false, true], [Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq (Peanis.Term.var 0) (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.zero)), CompactPA.Hint.subst
  (Peanis.Form.eq (Peanis.Term.var 0) (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.zero)))
  (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.zero))
  (Peanis.Term.var 0)
  [false, true, false, true, true, false, true]
  [true, true, false, true, true, false, true]⟩,
  ⟨[true, false, true, true, true, false, true], [Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq (Peanis.Term.succ (Peanis.Term.var 0)) (Peanis.Term.succ (Peanis.Term.var 0)), CompactPA.Hint.law (Peanis.Law.refl (Peanis.Term.succ (Peanis.Term.var 0)))⟩,
  ⟨[false, true, true, true, true, false, true], [Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.succ (Peanis.Term.var 0))
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.zero))), CompactPA.Hint.subst
  (Peanis.Form.eq (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.succ (Peanis.Term.var 0)))
  (Peanis.Term.var 0)
  (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.zero))
  [false, false, true, true, true, false, true]
  [true, false, true, true, true, false, true]⟩,
  ⟨[true, true, true, true, true, false, true], [Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 0)) (Peanis.Term.zero))
  (Peanis.Term.succ (Peanis.Term.var 0)), CompactPA.Hint.law (Peanis.Law.addZero (Peanis.Term.succ (Peanis.Term.var 0)))⟩,
  ⟨[false, false, false, false, false, true, true], [Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 0)) (Peanis.Term.zero))
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.zero))), CompactPA.Hint.subst
  (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.zero)) (Peanis.Term.var 0))
  (Peanis.Term.succ (Peanis.Term.var 0))
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.zero)))
  [false, true, true, true, true, false, true]
  [true, true, true, true, true, false, true]⟩,
  ⟨[true, false, false, false, false, true, true], [Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.imp
  (Peanis.Form.allN
    (Peanis.Form.imp
      (Peanis.Form.eq
        (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
        (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))
      (Peanis.Form.eq
        (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.succ (Peanis.Term.var 0)))
        (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.succ (Peanis.Term.var 0)))))))
  (Peanis.Form.allN
    (Peanis.Form.eq
      (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
      (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))), CompactPA.Hint.app
  (Peanis.Form.eq
    (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 0)) (Peanis.Term.zero))
    (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 0) (Peanis.Term.zero))))
  [true, false, false, true, true, false, true]
  [false, false, false, false, false, true, true]⟩,
  ⟨[false, true, false, false, false, true, true], [Peanis.Form.eq
   (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
   (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.succ (Peanis.Term.var 0)))
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))), CompactPA.Hint.law (Peanis.Law.addSucc (Peanis.Term.var 1) (Peanis.Term.var 0))⟩,
  ⟨[true, true, false, false, false, true, true], [Peanis.Form.eq
   (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
   (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.succ (Peanis.Term.var 0)))
  (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.succ (Peanis.Term.var 0))), CompactPA.Hint.law (Peanis.Law.refl (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.succ (Peanis.Term.var 0))))⟩,
  ⟨[false, false, true, false, false, true, true], [Peanis.Form.eq
   (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
   (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))
  (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.succ (Peanis.Term.var 0))), CompactPA.Hint.subst
  (Peanis.Form.eq (Peanis.Term.var 0) (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.succ (Peanis.Term.var 1))))
  (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.succ (Peanis.Term.var 0)))
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))
  [false, true, false, false, false, true, true]
  [true, true, false, false, false, true, true]⟩,
  ⟨[true, false, true, false, false, true, true], [Peanis.Form.eq
   (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
   (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.succ (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))
  (Peanis.Term.succ (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))), CompactPA.Hint.law
  (Peanis.Law.refl (Peanis.Term.succ (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))))⟩,
  ⟨[false, true, true, false, false, true, true], [Peanis.Form.eq
   (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
   (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.succ (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.succ (Peanis.Term.var 0)))), CompactPA.Hint.subst
  (Peanis.Form.eq
    (Peanis.Term.succ (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 1))))
    (Peanis.Term.succ (Peanis.Term.var 0)))
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))
  (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.succ (Peanis.Term.var 0)))
  [false, false, true, false, false, true, true]
  [true, false, true, false, false, true, true]⟩,
  ⟨[true, true, true, false, false, true, true], [Peanis.Form.eq
   (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
   (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))), CompactPA.Hint.hyp⟩,
  ⟨[false, false, false, true, false, true, true], [Peanis.Form.eq
   (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
   (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0)))
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))), CompactPA.Hint.law
  (Peanis.Law.refl (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))))⟩,
  ⟨[true, false, false, true, false, true, true], [Peanis.Form.eq
   (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
   (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0)))
  (Peanis.Term.succ (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))), CompactPA.Hint.subst
  (Peanis.Form.eq
    (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 2)) (Peanis.Term.var 1)))
    (Peanis.Term.succ (Peanis.Term.var 0)))
  (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))
  [true, true, true, false, false, true, true]
  [false, false, false, true, false, true, true]⟩,
  ⟨[false, true, false, true, false, true, true], [Peanis.Form.eq
   (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
   (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0)))
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.succ (Peanis.Term.var 0)))), CompactPA.Hint.subst
  (Peanis.Form.eq
    (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 2)) (Peanis.Term.var 1)))
    (Peanis.Term.var 0))
  (Peanis.Term.succ (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.succ (Peanis.Term.var 0))))
  [false, true, true, false, false, true, true]
  [true, false, false, true, false, true, true]⟩,
  ⟨[true, true, false, true, false, true, true], [Peanis.Form.eq
   (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
   (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.succ (Peanis.Term.var 0)))
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))), CompactPA.Hint.law (Peanis.Law.addSucc (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))⟩,
  ⟨[false, false, true, true, false, true, true], [Peanis.Form.eq
   (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
   (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))),
 Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.succ (Peanis.Term.var 0)))
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.succ (Peanis.Term.var 0)))), CompactPA.Hint.subst
  (Peanis.Form.eq
    (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 2)) (Peanis.Term.succ (Peanis.Term.var 1)))
    (Peanis.Term.var 0))
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0)))
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.succ (Peanis.Term.var 0))))
  [false, true, false, true, false, true, true]
  [true, true, false, true, false, true, true]⟩,
  ⟨[true, false, true, true, false, true, true], [Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.imp
  (Peanis.Form.eq
    (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
    (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))
  (Peanis.Form.eq
    (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.succ (Peanis.Term.var 0)))
    (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.succ (Peanis.Term.var 0))))), CompactPA.Hint.intro [false, false, true, true, false, true, true]⟩,
  ⟨[false, true, true, true, false, true, true], [Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.allN
  (Peanis.Form.imp
    (Peanis.Form.eq
      (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
      (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))
    (Peanis.Form.eq
      (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.succ (Peanis.Term.var 0)))
      (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.succ (Peanis.Term.var 0)))))), CompactPA.Hint.genN [true, false, true, true, false, true, true]⟩,
  ⟨[true, true, true, true, false, true, true], [Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.allN
  (Peanis.Form.eq
    (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
    (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)))), CompactPA.Hint.app
  (Peanis.Form.allN
    (Peanis.Form.imp
      (Peanis.Form.eq
        (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
        (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))
      (Peanis.Form.eq
        (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.succ (Peanis.Term.var 0)))
        (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.succ (Peanis.Term.var 0)))))))
  [true, false, false, false, false, true, true]
  [false, true, true, true, false, true, true]⟩,
  ⟨[false, false, false, false, true, true, true], [Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.allN
  (Peanis.Form.allN
    (Peanis.Form.eq
      (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
      (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))), CompactPA.Hint.genN [true, true, true, true, false, true, true]⟩,
  ⟨[true, false, false, false, true, true, true], [Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))], Peanis.Form.allN
  (Peanis.Form.allN
    (Peanis.Form.allN
      (Peanis.Form.eq
        (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 0)) (Peanis.Term.var 1))
        (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)) (Peanis.Term.var 2))))), CompactPA.Hint.app
  (Peanis.Form.allN
    (Peanis.Form.allN
      (Peanis.Form.eq
        (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0))
        (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0))))))
  [false, false, false, true, true, false, true]
  [false, false, false, false, true, true, true]⟩,
  ⟨[false, true, false, false, true, true, true], [], Peanis.Form.imp
  (Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0)))
  (Peanis.Form.allN
    (Peanis.Form.allN
      (Peanis.Form.allN
        (Peanis.Form.eq
          (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 0)) (Peanis.Term.var 1))
          (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)) (Peanis.Term.var 2)))))), CompactPA.Hint.intro [true, false, false, false, true, true, true]⟩,
  ⟨[true, true, false, false, true, true, true], [], Peanis.Form.imp
  (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.zero)) (Peanis.Term.zero))
  (Peanis.Form.imp
    (Peanis.Form.allN
      (Peanis.Form.imp
        (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))
        (Peanis.Form.eq
          (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.succ (Peanis.Term.var 0)))
          (Peanis.Term.succ (Peanis.Term.var 0)))))
    (Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0)))), CompactPA.Hint.ind (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))⟩,
  ⟨[false, false, true, false, true, true, true], [], Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.zero)) (Peanis.Term.zero), CompactPA.Hint.law (Peanis.Law.addZero (Peanis.Term.zero))⟩,
  ⟨[true, false, true, false, true, true, true], [], Peanis.Form.imp
  (Peanis.Form.allN
    (Peanis.Form.imp
      (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))
      (Peanis.Form.eq
        (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.succ (Peanis.Term.var 0)))
        (Peanis.Term.succ (Peanis.Term.var 0)))))
  (Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))), CompactPA.Hint.app
  (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.zero)) (Peanis.Term.zero))
  [true, true, false, false, true, true, true]
  [false, false, true, false, true, true, true]⟩,
  ⟨[false, true, true, false, true, true, true], [Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0)], Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0), CompactPA.Hint.hyp⟩,
  ⟨[true, true, true, false, true, true, true], [Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0)], Peanis.Form.eq
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)))
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0))), CompactPA.Hint.law (Peanis.Law.refl (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0))))⟩,
  ⟨[false, false, false, true, true, true, true], [Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0)], Peanis.Form.eq
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)))
  (Peanis.Term.succ (Peanis.Term.var 0)), CompactPA.Hint.subst
  (Peanis.Form.eq
    (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 1)))
    (Peanis.Term.succ (Peanis.Term.var 0)))
  (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0))
  (Peanis.Term.var 0)
  [false, true, true, false, true, true, true]
  [true, true, true, false, true, true, true]⟩,
  ⟨[true, false, false, true, true, true, true], [Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0)], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.succ (Peanis.Term.var 0)))
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0))), CompactPA.Hint.law (Peanis.Law.addSucc (Peanis.Term.zero) (Peanis.Term.var 0))⟩,
  ⟨[false, true, false, true, true, true, true], [Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0)], Peanis.Form.eq
  (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.succ (Peanis.Term.var 0)))
  (Peanis.Term.succ (Peanis.Term.var 0)), CompactPA.Hint.subst
  (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.succ (Peanis.Term.var 1))) (Peanis.Term.var 0))
  (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)))
  (Peanis.Term.succ (Peanis.Term.var 0))
  [false, false, false, true, true, true, true]
  [true, false, false, true, true, true, true]⟩,
  ⟨[true, true, false, true, true, true, true], [], Peanis.Form.imp
  (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))
  (Peanis.Form.eq
    (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.succ (Peanis.Term.var 0)))
    (Peanis.Term.succ (Peanis.Term.var 0))), CompactPA.Hint.intro [false, true, false, true, true, true, true]⟩,
  ⟨[false, false, true, true, true, true, true], [], Peanis.Form.allN
  (Peanis.Form.imp
    (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))
    (Peanis.Form.eq
      (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.succ (Peanis.Term.var 0)))
      (Peanis.Term.succ (Peanis.Term.var 0)))), CompactPA.Hint.genN [true, true, false, true, true, true, true]⟩,
  ⟨[true, false, true, true, true, true, true], [], Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0)), CompactPA.Hint.app
  (Peanis.Form.allN
    (Peanis.Form.imp
      (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0))
      (Peanis.Form.eq
        (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.succ (Peanis.Term.var 0)))
        (Peanis.Term.succ (Peanis.Term.var 0)))))
  [true, false, true, false, true, true, true]
  [false, false, true, true, true, true, true]⟩,
  ⟨[false, true, true, true, true, true, true], [], Peanis.Form.allN
  (Peanis.Form.allN
    (Peanis.Form.allN
      (Peanis.Form.eq
        (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 0)) (Peanis.Term.var 1))
        (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)) (Peanis.Term.var 2))))), CompactPA.Hint.app
  (Peanis.Form.allN (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 0)))
  [false, true, false, false, true, true, true]
  [true, false, true, true, true, true, true]⟩
]
def root : Key := [false, true, true, true, true, true, true]
end SecondPlan
