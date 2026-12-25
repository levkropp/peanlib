import Peanis.Notation
namespace IndependentTaskModel
open Peanis

/- Exact restricted task AST used by authorized carry proposition.
The constructors below are the actual pinned Peanis readTerm/readForm syntax cases.
No submitted proof or emitted Replay module is imported. -/
inductive InputTerm where
  | lit (n : Nat) | var (i : Nat) | succ (a : InputTerm)
  | add (a b : InputTerm) | mul (a b : InputTerm)

inductive InputForm where
  | bot | eq (a b : InputTerm) | le (a b : InputTerm) | lt (a b : InputTerm)
  | imp (a b : InputForm) | allN (p : InputForm) | exN (p : InputForm)
  | conj (a b : InputForm)

def evalTerm : InputTerm → Term
  | .lit n => Nat.repeat Term.succ n .zero
  | .var i => .var i
  | .succ a => .succ (evalTerm a)
  | .add a b => .add (evalTerm a) (evalTerm b)
  | .mul a b => .mul (evalTerm a) (evalTerm b)

def evalForm : InputForm → Form
  | .bot => .bot
  | .eq a b => .eq (evalTerm a) (evalTerm b)
  | .le a b => Analysis.le (evalTerm a) (evalTerm b)
  | .lt a b => Analysis.lt (evalTerm a) (evalTerm b)
  | .imp a b => .imp (evalForm a) (evalForm b)
  | .allN p => .allN (evalForm p)
  | .exN p => .exN (evalForm p)
  | .conj a b => .conj (evalForm a) (evalForm b)

def sourceTask : InputForm := (InputForm.allN (InputForm.allN (InputForm.allN (InputForm.allN (InputForm.allN (InputForm.allN (InputForm.allN (InputForm.imp (InputForm.lt (InputTerm.lit 0) (InputTerm.var 6)) (InputForm.imp (InputForm.le (InputTerm.var 5) (InputTerm.succ (InputTerm.add (InputTerm.var 4) (InputTerm.var 3)))) (InputForm.imp (InputForm.conj (InputForm.imp (InputForm.eq (InputTerm.var 6) (InputTerm.lit 0)) (InputForm.eq (InputTerm.var 2) (InputTerm.lit 0))) (InputForm.imp (InputForm.lt (InputTerm.lit 0) (InputTerm.var 6)) (InputForm.exN (InputForm.conj (InputForm.lt (InputTerm.var 0) (InputTerm.var 7)) (InputForm.eq (InputTerm.add (InputTerm.mul (InputTerm.var 7) (InputTerm.var 3)) (InputTerm.var 0)) (InputTerm.var 5)))))) (InputForm.imp (InputForm.conj (InputForm.imp (InputForm.eq (InputTerm.var 6) (InputTerm.lit 0)) (InputForm.eq (InputTerm.var 1) (InputTerm.lit 0))) (InputForm.imp (InputForm.lt (InputTerm.lit 0) (InputTerm.var 6)) (InputForm.exN (InputForm.conj (InputForm.lt (InputTerm.var 0) (InputTerm.var 7)) (InputForm.eq (InputTerm.add (InputTerm.mul (InputTerm.var 7) (InputTerm.var 2)) (InputTerm.var 0)) (InputTerm.var 4)))))) (InputForm.imp (InputForm.conj (InputForm.imp (InputForm.eq (InputTerm.var 6) (InputTerm.lit 0)) (InputForm.eq (InputTerm.var 0) (InputTerm.lit 0))) (InputForm.imp (InputForm.lt (InputTerm.lit 0) (InputTerm.var 6)) (InputForm.exN (InputForm.conj (InputForm.lt (InputTerm.var 0) (InputTerm.var 7)) (InputForm.eq (InputTerm.add (InputTerm.mul (InputTerm.var 7) (InputTerm.var 1)) (InputTerm.var 0)) (InputTerm.var 6)))))) (InputForm.le (InputTerm.var 0) (InputTerm.succ (InputTerm.add (InputTerm.var 2) (InputTerm.var 1))))))))))))))))
def authorizedFormula : Form := (Peanis.Form.allN (Peanis.Form.allN (Peanis.Form.allN (Peanis.Form.allN (Peanis.Form.allN (Peanis.Form.allN (Peanis.Form.allN (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.allN (Peanis.Form.imp (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.succ Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 7)) Peanis.Form.bot)) Peanis.Form.bot) (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.allN (Peanis.Form.imp (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.var 6) (Peanis.Term.var 0)) (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 5) (Peanis.Term.var 4)))) Peanis.Form.bot)) Peanis.Form.bot) (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.eq (Peanis.Term.var 6) Peanis.Term.zero) (Peanis.Form.eq (Peanis.Term.var 2) Peanis.Term.zero)) (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.allN (Peanis.Form.imp (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.succ Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 7)) Peanis.Form.bot)) Peanis.Form.bot) (Peanis.Form.imp (Peanis.Form.allN (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.allN (Peanis.Form.imp (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0)) (Peanis.Term.var 8)) Peanis.Form.bot)) Peanis.Form.bot) (Peanis.Form.imp (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.mul (Peanis.Term.var 7) (Peanis.Term.var 3)) (Peanis.Term.var 0)) (Peanis.Term.var 5)) Peanis.Form.bot)) Peanis.Form.bot) Peanis.Form.bot)) Peanis.Form.bot)) Peanis.Form.bot)) Peanis.Form.bot) (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.eq (Peanis.Term.var 6) Peanis.Term.zero) (Peanis.Form.eq (Peanis.Term.var 1) Peanis.Term.zero)) (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.allN (Peanis.Form.imp (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.succ Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 7)) Peanis.Form.bot)) Peanis.Form.bot) (Peanis.Form.imp (Peanis.Form.allN (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.allN (Peanis.Form.imp (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0)) (Peanis.Term.var 8)) Peanis.Form.bot)) Peanis.Form.bot) (Peanis.Form.imp (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.mul (Peanis.Term.var 7) (Peanis.Term.var 2)) (Peanis.Term.var 0)) (Peanis.Term.var 4)) Peanis.Form.bot)) Peanis.Form.bot) Peanis.Form.bot)) Peanis.Form.bot)) Peanis.Form.bot)) Peanis.Form.bot) (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.eq (Peanis.Term.var 6) Peanis.Term.zero) (Peanis.Form.eq (Peanis.Term.var 0) Peanis.Term.zero)) (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.allN (Peanis.Form.imp (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.succ Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 7)) Peanis.Form.bot)) Peanis.Form.bot) (Peanis.Form.imp (Peanis.Form.allN (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.allN (Peanis.Form.imp (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0)) (Peanis.Term.var 8)) Peanis.Form.bot)) Peanis.Form.bot) (Peanis.Form.imp (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.mul (Peanis.Term.var 7) (Peanis.Term.var 1)) (Peanis.Term.var 0)) (Peanis.Term.var 6)) Peanis.Form.bot)) Peanis.Form.bot) Peanis.Form.bot)) Peanis.Form.bot)) Peanis.Form.bot)) Peanis.Form.bot) (Peanis.Form.imp (Peanis.Form.allN (Peanis.Form.imp (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)) (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 3) (Peanis.Term.var 2)))) Peanis.Form.bot)) Peanis.Form.bot)))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem task_formula_exact : evalForm sourceTask = authorizedFormula := by decide
theorem task_closed : (evalForm sourceTask).scoped 0 0 = true := by decide
theorem task_first_order : (evalForm sourceTask).firstOrder = true := by decide
#print axioms task_formula_exact
#print axioms task_closed
#print axioms task_first_order
end IndependentTaskModel
