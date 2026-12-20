-- Import the general result from any Peanlib module.
import Peanlib

-- The proof interpolates an arbitrary implication context, with a free
-- variable in the leaf equivalence. Closure is checked after the binder.
open Peanis Peanlib.Rewriting in
example {p q a : Form} {e d : Proof} (hp : p.firstOrder) (hq : q.firstOrder)
    (ha : a.firstOrder) (eqv : check .pa [] (p.iff q) e)
    (closed : (q.imp a).allN.scoped 0 0) (source : accept .pa (p.imp a).allN d) :
    ∃ result, accept .pa (q.imp a).allN result :=
  let r := ((Conversion.ofIff hp hq e eqv).imp (Conversion.refl ha)).allN
  ⟨r.convert d, r.accept_convert closed source⟩


-- The same proof pattern used to close a rewritten task.
open Peanis Peanlib.Rewriting in
example {p q a : Form} {e d : Proof} (hp : p.firstOrder) (hq : q.firstOrder)
    (ha : a.firstOrder) (eqv : check .pa [] (p.iff q) e)
    (closed : (p.imp a).allN.scoped 0 0) (solved : accept .pa (q.imp a).allN d) :
    ∃ result, accept .pa (p.imp a).allN result :=
  let k := Context.allN (Context.impL .hole a ha)
  let r := Conversion.ofIff hp hq e eqv
  ⟨k.back r d, k.accept_back r closed solved⟩

#print axioms Peanlib.Rewriting.Conversion.accept_convert
#print axioms Peanlib.Rewriting.Context.accept_back
#print axioms Peanlib.Rewriting.Context.accepted_iff
