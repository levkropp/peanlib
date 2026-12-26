import Replay
open Peanis
namespace SecondTask
def formula : Form :=
  Peanis.Form.allN
  (Peanis.Form.allN
    (Peanis.Form.allN
      (Peanis.Form.eq
        (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 2) (Peanis.Term.var 0)) (Peanis.Term.var 1))
        (Peanis.Term.add (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)) (Peanis.Term.var 2)))))
end SecondTask
