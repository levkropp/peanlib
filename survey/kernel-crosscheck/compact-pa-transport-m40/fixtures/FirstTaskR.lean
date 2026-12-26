import Replay
open Peanis
namespace FirstTask
def formula : Form :=
  Peanis.Form.allN
  (Peanis.Form.allN
    (Peanis.Form.imp
      (Peanis.Form.imp
        (Peanis.Form.eq (Peanis.Term.mul (Peanis.Term.var 1) (Peanis.Term.var 0)) (Peanis.Term.zero))
        (Peanis.Form.bot))
      (Peanis.Form.imp (Peanis.Form.eq (Peanis.Term.var 0) (Peanis.Term.zero)) (Peanis.Form.bot))))
end FirstTask
