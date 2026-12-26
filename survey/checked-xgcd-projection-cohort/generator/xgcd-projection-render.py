from pathlib import Path
import json,re,hashlib
b=Path('.work');p=b/'xgcd-trace-exact';s=(b/'xgcd-projection-checked'/'Replay.lean').read_text();base=(b/'xgcd-trace-checked'/'Replay.lean').read_text();cut=s.index('namespace Replay');small=s[:cut];large=base[:base.index('namespace Replay')];assert large.startswith(small);suffix=large[len(small):];official=Path('../peanis-pinned/Peanis/Replay.lean').read_text();inline='\n'.join(l for l in official.split('\n') if not l.startswith('import '));assert inline.strip()==suffix.strip();audit=Path('.work/xgcd-projection-prefix-audit');audit.mkdir(exist_ok=True);(audit/'ReplayBlockSuffix.raw.txt').write_text(suffix);(audit/'ReplayBlockOfficial.lean.txt').write_text(official);(audit/'ReplayBlockSuffix.lean').write_text('import Replay\n'+suffix+'\n#print axioms Peanis.ReplayBlock.exactness\n#print axioms Peanis.ReplayBlock.link\n#print axioms Peanis.ReplayBlock.finish\n');mod='XgcdProjectionLinked';(p/(mod+'.lean')).write_text('import Replay\n\n'+re.sub(r'\bReplay\b',mod,s[cut:]));task=json.loads((b/'xgcd-projection-checked'/'task.json').read_text())[1];assert task[0]=='imp' and task[1]==json.loads((b/'xgcd-trace-checked'/'task.json').read_text())[1];raw=task[2];nodes=[];ids={}
def node(op,*args):
 k=' '.join(map(str,(op,*args)));i=ids.get(k)
 if i is None:i=len(nodes);nodes.append(k);ids[k]=i
 return i
def sh(t):
 if isinstance(t,int):return t
 if t[0]=='v':return ['v',t[1]+1]
 return [t[0],*[sh(x) for x in t[1:]]]
def tm(t):
 if isinstance(t,int):
  i=node('z')
  for _ in range(t):i=node('s',i)
  return i
 op,*a=t
 if op=='v':return node('v','n'+str(a[0]))
 if op=='pair':
  x,y=map(tm,a);add=node('+',x,y);return node('+',node('*',add,add),x)
 return node(op,*[tm(x) for x in a])
def fm(f):
 if f=='bot':return node('bot')
 op,*a=f
 if op=='=':return node('=',tm(a[0]),tm(a[1]))
 if op=='imp':return node('imp',fm(a[0]),fm(a[1]))
 if op=='all':return node('all',fm(a[0]))
 if op=='not':return fm(['imp',a[0],'bot'])
 if op=='and':return fm(['not',['imp',a[0],['not',a[1]]]])
 if op=='iff':return fm(['and',['imp',a[0],a[1]],['imp',a[1],a[0]]])
 if op=='ex':return fm(['not',['all',['not',a[0]]]])
 if op in ['le','lt']:
  l=sh(a[0]);r=sh(a[1]);l=['s',l] if op=='lt' else l;return fm(['ex',['=',['+',l,['v',0]],r]])
 raise ValueError(f)
assert fm(raw)==len(nodes)-1
# Independent human-readable negative formula from the same actual discharged task.
def tr(x,d,env):
 if isinstance(x,int):return '(Nat.succ '*x+'0'+')'*x
 op,*a=x
 if op=='v':return env[a[0]]
 if op=='s':return '(Nat.succ '+tr(a[0],d,env)+')'
 if op=='pair':
  l,r=[tr(t,d,env) for t in a];q='('+l+' + '+r+')';return '('+'('+q+' * '+q+') + '+l+')'
 if op in ['+','*']:return '('+tr(a[0],d,env)+' '+op+' '+tr(a[1],d,env)+')'
 raise ValueError(x)
def imp(a,b):return '('+a+' → '+b+')'
def neg(a):return imp(a,'False')
def q(d,a):return '(∀ n'+str(d)+' : Nat, '+a+')'
def f(x,d=0,env=[]):
 if x=='bot':return 'False'
 op,*a=x; F=lambda y:f(y,d,env);T=lambda y:tr(y,d,env)
 if op=='=':return '('+T(a[0])+' = '+T(a[1])+')'
 if op=='imp':return imp(F(a[0]),F(a[1]))
 if op=='not':return neg(F(a[0]))
 if op=='and':return neg(imp(F(a[0]),neg(F(a[1]))))
 if op=='iff':return neg(imp(imp(F(a[0]),F(a[1])),neg(imp(F(a[1]),F(a[0])))))
 if op in ['all','ex']:
  b=f(a[0],d+1,['n'+str(d)]+env);return q(d,b) if op=='all' else neg(q(d,neg(b)))
 if op in ['lt','le']:
  l=T(a[0]);r=T(a[1]);l='(Nat.succ '+l+')' if op=='lt' else l;return neg(q(d,neg('(('+l+' + n'+str(d)+') = '+r+')')))
 raise ValueError(x)
formal='''import Replay
import XgcdProjectionLinked
namespace Peanlib.XgcdProjectionFormal
open Peanis
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
noncomputable def implicationBody : Form → Form := Form.rec (motive:=fun _=>Form) .bot
  (fun _ _=>.bot) (fun _ _=>.bot) (fun _ b _ _=>b) (fun _ _=>.bot) (fun _ _=>.bot)
noncomputable def fullTarget : Form := implicationBody XgcdProjectionLinked.target
def expectedFullTarget : Form := peanis_table% "'''+ '\n'.join(nodes)+'''"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget := Derives.app rfl XgcdProjectionLinked.paProof.2.2 Replay.paProof.2.2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget := ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : '''+f(raw)+''' := (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ m=>nomatch m))
end Peanlib.XgcdProjectionFormal
#print axioms Peanlib.XgcdProjectionFormal.fullTargetExact
#print axioms Peanlib.XgcdProjectionFormal.fullDerivation
#print axioms Peanlib.XgcdProjectionFormal.fullPA
#print axioms Peanlib.XgcdProjectionFormal.exportedNegative
''';(p/'XgcdProjectionFormal.lean').write_text(formal);print('shared prelude',hashlib.sha256(s[:cut].encode()).hexdigest(),'expected target rows',len(nodes))
