import Peanlib

open Peanlib.Checked

theorem treeBound (a b c : Nat) (h : 2 * (b+c) ≤ 9*a+3) (k : b < 2*c) :
    b < 3*a+1 :=
  submission.arithmetic a b c h k

theorem certifiedTreeBound :
    Peanlib.Arithmetic.Sentence.denote Peanlib.Arithmetic.closed submission.arithmeticForm :=
  submission.arithmeticForm.fromPA rfl submission.verified Peanlib.Arithmetic.closed

#print axioms treeBound
#print axioms certifiedTreeBound
