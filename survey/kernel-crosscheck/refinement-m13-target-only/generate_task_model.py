import json,hashlib
from pathlib import Path
p=Path(r'C:\Users\Med\AppData\Local\Temp\peanis-target-only-m13')
raw=(p/'task.json').read_bytes();assert hashlib.sha256(raw).hexdigest()=='f3092fd8da7e2fd72f22c50e50510bf027d5e7c1add85612f1c9882ac3e37027'
mode,goal,hole=json.loads(raw);assert mode=='pa' and hole=='?'
def term(x):
 if isinstance(x,int):return f'(InputTerm.lit {x})'
 k,*xs=x
 if k=='v':return f'(InputTerm.var {xs[0]})'
 n={'s':'succ','+':'add','*':'mul'}[k]
 return '(InputTerm.'+n+' '+' '.join(term(v) for v in xs)+')'
def form(x):
 if x=='bot':return 'InputForm.bot'
 k,*xs=x
 if k in ('=','le','lt'):
  return '(InputForm.'+{'=':'eq','le':'le','lt':'lt'}[k]+' '+' '.join(term(v) for v in xs)+')'
 if k in ('all','ex','imp','and'):
  return '(InputForm.'+{'all':'allN','ex':'exN','imp':'imp','and':'conj'}[k]+' '+' '.join(form(v) for v in xs)+')'
 raise ValueError(k)
auth=(p/'AuthorizedCarryTarget.lean').read_text('utf8')
expr=auth.split('def authorizedFormula : Form := ',1)[1].split('\nset_option maxRecDepth',1)[0]
code='''import Peanis.Notation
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

def sourceTask : InputForm := '''+form(goal)+'\n'
code+='def authorizedFormula : Form := '+expr+'\n'
code+='''set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem task_formula_exact : evalForm sourceTask = authorizedFormula := by decide
theorem task_closed : (evalForm sourceTask).scoped 0 0 = true := by decide
theorem task_first_order : (evalForm sourceTask).firstOrder = true := by decide
#print axioms task_formula_exact
#print axioms task_closed
#print axioms task_first_order
end IndependentTaskModel
'''
(p/'TaskModel.lean').write_text(code,'utf8')

