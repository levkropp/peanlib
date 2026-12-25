import json,re,hashlib
from pathlib import Path
p=Path(r'C:\Users\Med\AppData\Local\Temp\peanis-target-only-m13')
ops=['v','z','s','+','*','bot','=','in','imp','all','allS','refl','inj','nz','add0','addS','mul0','mulS','?','hyp','law','intro','mp','dne','gen','genS','spec','specS','subst','ind','comp']
tag_names=['termVar','termZero','termSucc','termAdd','termMul','formBot','formEq','formMem','formImp','formAllN','formAllS','lawRefl','lawInjective','lawNonzero','lawAddZero','lawAddSucc','lawMulZero','lawMulSucc','proofHole','proofHyp','proofLaw','proofIntro','proofApp','proofDne','proofGenN','proofGenS','proofSpecN','proofSpecS','proofSubst','proofInd','proofComp']
arities=[1,0,1,2,2,0,2,2,2,1,1,1,2,1,1,2,1,2,0,0,1,1,3,1,1,1,3,3,5,1,1]
class DAG:
 def __init__(self):self.rows=[];self.map={}
 def intern(self,k):
  if k not in self.map:self.map[k]=len(self.rows);self.rows.append(k)
  return self.map[k]
 def nat(self,n):assert isinstance(n,int) and n>=0;return self.intern(('N',n))
 def call(self,op,args):
  i=ops.index(op);assert len(args)==arities[i]
  t=self.intern(('C',i))
  for a in args:t=self.intern(('A',t,a))
  return t
 def term(self,x):
  if x==0:return self.call('z',[])
  op,*xs=x
  if op=='v':return self.call(op,[self.nat(xs[0])])
  assert op in ('s','+','*')
  return self.call(op,[self.term(a) for a in xs])
 def form(self,x):
  if x=='bot':return self.call('bot',[])
  op,*xs=x
  if op=='=':return self.call(op,[self.term(a) for a in xs])
  if op=='in':return self.call(op,[self.term(xs[0]),self.nat(xs[1])])
  assert op in ('imp','all','allS')
  return self.call(op,[self.form(a) for a in xs])
 def fromtable(self,text):
  refs=[]
  for row in text.splitlines():
   op,*args=row.split()
   refs.append(self.call(op,[self.nat(int(a[1:])) if a.startswith('n') else refs[int(a)] for a in args]))
  return refs[-1]
 def stream(self,kind,root):
  return ('M13-'+kind+'-1 '+str(len(self.rows))+'\n'+'\n'.join(' '.join(map(str,r)) for r in self.rows)+'\n'+('T' if kind=='TARGET' else 'P')+' '+str(root)+'\n').encode()
norm=json.loads((p/'authorized-form.json').read_text('utf-8-sig'))
src=(p/'UncompiledReplay.lean.txt').read_text('utf8')
goal_table=re.search(r'def target\s*:\s*Peanis\.Form\s*:=\s*peanis_table% "([^"]*)"',src).group(1)
cert_table=re.search(r'def certificate\s*:\s*Peanis\.Proof\s*:=\s*peanis_table% "([^"]*)"',src).group(1)
a=DAG();root=a.form(norm);before=len(a.rows)
other=a.fromtable(goal_table)
assert root==other and len(a.rows)==before, 'candidate emitter formula differs from task authorization'
auth=a.stream('TARGET',root);(p/'authorized-target.txt').write_bytes(auth)
b=DAG();cert=b.fromtable(cert_table);signed=b.stream('CERT',cert);(p/'untrusted-certificate.txt').write_bytes(signed)
def leanTerm(x):
 if x==0:return 'Peanis.Term.zero'
 op,*xs=x;name={'v':'var','s':'succ','+':'add','*':'mul'}[op]
 return '(Peanis.Term.'+name+' '+' '.join(str(y) for y in xs)+')' if op=='v' else '(Peanis.Term.'+name+' '+' '.join(leanTerm(y) for y in xs)+')'
def leanForm(x):
 if x=='bot':return 'Peanis.Form.bot'
 op,*xs=x;name={'=':'eq','in':'mem','imp':'imp','all':'allN','allS':'allS'}[op]
 ys=[leanTerm(y) for y in xs] if op=='=' else [leanTerm(xs[0]),str(xs[1])] if op=='in' else [leanForm(y) for y in xs]
 return '(Peanis.Form.'+name+' '+' '.join(ys)+')'
code='import BoundStream\nnamespace AuthorizedCarryTarget\nopen PAData Peanis\n\ndef rows : List DataNode := [\n'
code+=',\n'.join('  .nat '+str(r[1]) if r[0]=='N' else '  .constant .'+tag_names[r[1]] if r[0]=='C' else '  .app '+str(r[1])+' '+str(r[2]) for r in a.rows)+'\n]\n'
code+='def root : Nat := '+str(root)+'\n'
code+='def expectedTarget : Option Form :=\n  match (runData rows #[])[root]?.join with\n  | some (.form f) => some f\n  | _ => none\n'
code+='def authorizedFormula : Form := '+leanForm(norm)+'\n'
code+='''set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exact_target : expectedTarget = some authorizedFormula := by decide
#print axioms exact_target
end AuthorizedCarryTarget
'''
(p/'AuthorizedCarryTarget.lean').write_text(code,'utf8')
print('independent target matches emitted target tree')
for name,data in [('authorized-target',auth),('untrusted-certificate',signed)]:print(name,len(data),hashlib.sha256(data).hexdigest())
print('target rows',len(a.rows),'root',root,'proof rows',len(b.rows),'root',cert)

