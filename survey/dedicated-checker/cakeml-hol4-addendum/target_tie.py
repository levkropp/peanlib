from pathlib import Path
import hashlib,re,json
root=Path(__file__).parent.resolve()
auth_source=root/'../m14-slean-bench/source/AuthorizedCarryTarget.lean'
raw=auth_source.read_bytes()
assert hashlib.sha256(raw).hexdigest()=='c55be795563a4577495fc7bda7692569cdc80fa19beb9e22f8c94679eee52413'
src=auth_source.read_text()
expr=src.split('def authorizedFormula : Form := ')[1].split('\nset_option ')[0]
# parse only explicit constructor applications, no variables/functions or certificate bytes.
tokens=re.findall(r'\(|\)|Peanis\.(?:Form|Term)\.\w+|\d+',expr)
assert re.sub(r'\s+','',expr)==''.join(tokens)
items={'Term.var':('Var',1),'Term.zero':('Zero',0),'Term.succ':('Succ',1),'Term.add':('Add',2),'Term.mul':('Mul',2),'Form.bot':('Bot',0),'Form.eq':('Eq',2),'Form.mem':('Mem',2),'Form.imp':('Imp',2),'Form.allN':('AllN',1),'Form.allS':('AllS',1)}
pos=0
def parse():
 global pos
 x=tokens[pos];pos+=1
 if x=='(':
  y=parse()
  assert tokens[pos]==')';pos+=1;return y
 if x.isdigit():return int(x)
 assert x.startswith('Peanis.')
 tag,k=items[x[7:]]
 return (tag,*[parse() for _ in range(k)])
tree=parse();assert pos==len(tokens)
def render(t,kind):
 if isinstance(t,int):return str(t)
 tag,*args=t
 if kind=='hol':return 'P'+tag+(' '+' '.join('('+render(x,kind)+')' if not isinstance(x,int) else str(x) for x in args) if args else '')
 if len(args)==0:return tag
 if len(args)==1:return tag+' ('+render(args[0],kind)+')'
 return tag+' ('+', '.join(render(x,kind) for x in args)+')'
# target-only DAG rows from the authorization source, not candidate stream.
ordered=[x['tag'] for x in json.loads((root/'constructor-tie.json').read_text())['tags']]
rows=[]
for s in src.split('def rows : List DataNode := [')[1].split('\n]')[0].splitlines():
 s=s.strip().rstrip(',')
 if not s:continue
 if s.startswith('.constant .'):rows.append(('C',ordered.index(s[11:])))
 elif s.startswith('.app '):rows.append(('A',*map(int,s[5:].split())))
 elif s.startswith('.nat '):rows.append(('N',int(s[5:])))
 else:raise AssertionError(s)
assert len(rows)==168 and 'def root : Nat := 167' in src
rows_hol=';'.join({'C':lambda r:f'ConstTag {r[1]}','N':lambda r:f'LitN {r[1]}','A':lambda r:f'ApplyNode {r[1]} {r[2]}'}[r[0]](r) for r in rows)
model='''Theory peanisTarget
Ancestors
  peanisEnd peanisBytes peanisWire peanisPa peanisSem
Libs
  bossLib

Definition verify_against_def:
  verify_against expected bytes =
    case parse_stream bytes of
      NONE => F
    | SOME (nodes,ti,pi) =>
      case select nodes ti pi of NONE=>F | SOME (p,d)=> (p=expected /\\ accept p d)
End
Theorem against_sound:
  !expected bytes. verify_against expected bytes ==>
    ?nodes ti pi d. parse_stream bytes = SOME (nodes,ti,pi) /\\
      select nodes ti pi = SOME (expected,d) /\\ fscoped expected 0 0 /\\
      first expected /\\ pa_derives [] expected /\\ !r w. holds expected r w
Proof
  rw [verify_against_def] >>
  Cases_on `parse_stream bytes` >> fs [] >> PairCases_on `x` >> fs [] >>
  Cases_on `select x0 x1 x2` >> fs [] >> PairCases_on `x` >> fs [] >>
  qpat_x_assum `_ = expected` SUBST_ALL_TAC >>
  qpat_x_assum `accept _ _` (fn th => ASSUME_TAC (MATCH_MP accept_sound th) >> ASSUME_TAC (MATCH_MP accepted_nat_valid th)) >> fs []
QED
Theorem wrong_target_rejected:
  !expected bytes nodes ti pi p d.
    parse_stream bytes = SOME (nodes,ti,pi) /\\
    select nodes ti pi = SOME (p,d) /\\ p <> expected ==>
    ~verify_against expected bytes
Proof
  rw [verify_against_def] >> fs []
QED

Definition authorized_formula_def:
  authorized_formula = '''+render(tree,'hol')+'''
End
Definition authorized_rows_def:
  authorized_rows = ['''+rows_hol+''']
End
Theorem exact_authorized_rows:
  (case decode authorized_rows [] of NONE=>NONE | SOME vals=>fetch vals 167) =
    SOME (VForm authorized_formula)
Proof
  EVAL_TAC
QED
''';
(root/'hol-pa/peanisTargetScript.sml').write_text(model)
cake=(root/'checker.cml').read_text()
cake=cake.replace('val input=TextIO.openStdIn();','val authorized_target = '+render(tree,'cake')+';\nval input=TextIO.openStdIn();')
cake=cake.replace('(Some(VForm p),Some(VProof d)) => accept p d','(Some(VForm p),Some(VProof d)) => p=authorized_target andalso accept p d')
(root/'checker-bound.cml').write_text(cake)
lean=(root/'lean-lite/Main.lean').read_text().replace('def main (args', 'def authorizedTarget : Form := '+expr+'\n\ndef main (args').replace('if accept .pa r.target r.certificate then','if r.target == authorizedTarget && accept .pa r.target r.certificate then')
(root/'lean-lite/MainBound.lean').write_text(lean)
# Produce independent stock Lean row definitions directly as typed constructor applications.
literal=['import AuthorizedCarryTarget','open Peanis','namespace TargetLiteral']
for i,row in enumerate(rows):
    if row[0]=='N':rhs=f'({row[1]} : Nat)'
    elif row[0]=='A':rhs=f'r{row[1]} r{row[2]}'
    else:
        tag=ordered[row[1]]
        if tag.startswith('term'): prefix='Term'; name=tag[4:]
        elif tag.startswith('form'): prefix='Form'; name=tag[4:]
        else:raise AssertionError('non-target constructor: '+tag)
        rhs='Peanis.'+prefix+'.'+name[0].lower()+name[1:]
    literal.append(f'abbrev r{i} := {rhs}')
literal += ['set_option maxRecDepth 100000 in','set_option maxHeartbeats 0 in','theorem exact_target_from_rows : r167 = AuthorizedCarryTarget.authorizedFormula := rfl','#print axioms exact_target_from_rows','end TargetLiteral']
(root/'lean-native/TargetLiteral.lean').write_text('\n'.join(literal)+'\n')
print('Fixed authority source SHA',hashlib.sha256(raw).hexdigest(),'is 168 target-only constructor rows and literal form; generated proof-independent target gate')
