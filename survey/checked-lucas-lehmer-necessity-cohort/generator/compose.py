from pathlib import Path
import json,re,hashlib
b=Path('.work/lucas-lehmer-necessity152');out=b/'composed';read=lambda p:p.read_text(encoding='utf8');sha=lambda s:hashlib.sha256(s.encode()).hexdigest()
def goal(p):return json.loads(read(p))[1]
terminal=goal(b/'terminal-task-candidate.json');target=terminal
for _ in range(8):target=target[2]
nodes=[];ids={}
def node(op,*args):
 x=' '.join(map(str,(op,*args)))
 if x not in ids:ids[x]=len(nodes);nodes.append(x)
 return ids[x]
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
  l=sh(a[0]);r=sh(a[1]);l=['s',l] if op=='lt' else l
  return fm(['ex',['=',['+',l,['v',0]],r]])
 raise ValueError(f)
assert fm(target)==len(nodes)-1

imp=lambda base,n:('implicationBody ('*n+base+')'*n)
full=imp('LLNecTerminalLinked.target',8)
s='''import QuadraticFormalLinks
import QRFormalLinks
import QRTwoFormalLinks
import LLNecGeneralLinked
import LLNecPowerRelationsLinked
import LLNecShapesLinked
import LLNecEulerLinked
import LLNecBinomialLinked
import LLNecFrobeniusLinked
import LLNecTraceBridgeLinked
import LLNecOldPowerLinked
import LLNecOldLucasLinked
import LLNecTerminalLinked
namespace Peanlib.LucasLehmerNecessityFormal
open Peanis
noncomputable section
set_option maxHeartbeats 768000000
set_option maxRecDepth 65536
def implicationBody : Form → Form :=
  Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot)
    (fun _ b _ _ => b) (fun _ _ => .bot) (fun _ _ => .bot)
'''+f'def fullTarget : Form := {full}\n'+'''def expectedFullTarget : Form := peanis_table% "'''+ '\n'.join(nodes)+'"\n'+'''theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
private theorem eulerBoth : Derives .pa [] (implicationBody (implicationBody (implicationBody LLNecEulerLinked.target))) :=
  Derives.app rfl (Derives.app rfl (Derives.app rfl LLNecEulerLinked.paProof.2.2 Peanlib.QRLinks.fullDerivation)
    Peanlib.QRTwoLinks.fullDerivation) Peanlib.QuadraticLinks.fullDerivation
private theorem frobenius : Derives .pa [] (implicationBody LLNecFrobeniusLinked.target) :=
  Derives.app rfl LLNecFrobeniusLinked.paProof.2.2 LLNecBinomialLinked.paProof.2.2
theorem fullDerivation : Derives .pa [] fullTarget :=
'''
p='LLNecTerminalLinked.paProof.2.2'
for dependency in ['LLNecGeneralLinked.paProof.2.2','LLNecPowerRelationsLinked.paProof.2.2','LLNecShapesLinked.paProof.2.2','eulerBoth','frobenius','LLNecTraceBridgeLinked.paProof.2.2','LLNecOldPowerLinked.paProof.2.2','LLNecOldLucasLinked.paProof.2.2']:
 p=f'(Derives.app rfl {p} {dependency})'
s+='  '+p[1:-1]+'\n'+'''theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : (Peanis.negative fullTarget).denote Peanis.emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ mem => nomatch mem))
end
end Peanlib.LucasLehmerNecessityFormal
#print axioms Peanlib.LucasLehmerNecessityFormal.fullTargetExact
#print axioms Peanlib.LucasLehmerNecessityFormal.fullDerivation
#print axioms Peanlib.LucasLehmerNecessityFormal.fullPA
#print axioms Peanlib.LucasLehmerNecessityFormal.exportedNegative
'''
(out/'LucasLehmerNecessityFormal.lean').write_text(s,encoding='utf8');(out/'full-target.json').write_text(json.dumps(target,separators=(',',':'))+'\n',encoding='utf8')
for module,folder in [('LLNecFrobeniusLinked',b/'frobenius-prime'),('LLNecTerminalLinked',b/'terminal')]:
 if not (folder/'Replay.lean').exists():continue
 raw=read(folder/'Replay.lean');p,body=raw.split('namespace Replay',1);h=sha(p);assert h in ['327e70ff0b5136e6e25e7fb6dddd26b71215a1aa94d513629d00dcbb83f2fb15','515a1eaf23d830c3068c330903da576d8e0df7ec1a00f46a533b558d19373e19']
 (out/(module+'.lean')).write_text('import Replay\n'+('import LegacyBlockSupport\n' if h.startswith('515a1eaf') else '')+'\n'+re.sub(r'\bReplay\b',module,'namespace Replay'+body),encoding='utf8')
print('Canonical expected complete LL necessity target generated')
