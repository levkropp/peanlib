import pathlib,json,hashlib,re,shutil
D=pathlib.Path('.work/eisenstein-gcd-formal')
read=lambda p:p.read_text()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
F=lambda name:json.loads(read(D/name/'task.json'))[1]
euclid,norm,terminal=map(F,['euclid','norm','terminal'])
assert terminal[0]=='imp' and terminal[1]==euclid
assert terminal[2][0]=='imp' and terminal[2][1]==norm
target=terminal[2][2]
source=lambda name:read(D/name/'Replay.lean')
prefix=lambda s:s[:s.index('namespace Replay')]
assert prefix(source('euclid'))==prefix(source('norm'))==prefix(source('terminal'))
shutil.copyfile(D/'euclid'/'Replay.lean',D/'Replay.lean')
for part,module in [('norm','EisensteinNormLinked'),('terminal','EisensteinGcdLinked')]:
 text=source(part)
 text='import Replay\n\n'+re.sub(r'\bReplay\b',module,text[text.index('namespace Replay'):])
 (D/(module+'.lean')).write_text(text)
rows=[]; seen={}
def node(*a):
 if a not in seen: seen[a]=len(rows); rows.append(' '.join(map(str,a)))
 return seen[a]
def tm(t):
 if isinstance(t,int):
  x=node('z')
  for _ in range(t):x=node('s',x)
  return x
 op,*v=t
 if op=='v':return node('v','n'+str(v[0]))
 if op=='s':return node('s',tm(v[0]))
 if op in ('+','*'):return node(op,tm(v[0]),tm(v[1]))
 raise ValueError(t)
def shift(t):
 if isinstance(t,int):return t
 if t[0]=='v':return ['v',t[1]+1]
 return [t[0],*(shift(x) for x in t[1:])]
def fm(f):
 if f=='bot':return node('bot')
 op,*v=f
 if op=='=': return node('=',tm(v[0]),tm(v[1]))
 if op=='imp':return node('imp',fm(v[0]),fm(v[1]))
 if op=='all':return node('all',fm(v[0]))
 if op=='not':return fm(['imp',v[0],'bot'])
 if op=='and':return fm(['not',['imp',v[0],['not',v[1]]]])
 if op=='ex':return fm(['not',['all',['not',v[0]]]])
 if op in ('lt','le'):return fm(['ex',['=',['+',['s',shift(v[0])] if op=='lt' else shift(v[0]),['v',0]],shift(v[1])]])
 raise ValueError(f)
assert fm(target)==len(rows)-1
table='\n'.join(rows)
formal='''import Replay
import EisensteinNormLinked
import EisensteinGcdLinked

namespace Peanlib.EisensteinGcdFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail EisensteinGcdLinked.target)

def expectedFullTarget : Form :=
  peanis_table% "TABLE"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl

theorem terminalExact : EisensteinGcdLinked.target =
    .imp Replay.target (.imp EisensteinNormLinked.target fullTarget) := rfl

theorem fullDerivation : Derives .pa [] fullTarget := by
  have h : Derives .pa [] (.imp Replay.target (.imp EisensteinNormLinked.target fullTarget)) :=
    terminalExact ▸ EisensteinGcdLinked.paProof.2.2
  have first : Derives .pa [] (.imp EisensteinNormLinked.target fullTarget) :=
    Derives.app (a := Replay.target) Replay.paProof.2.1 h Replay.paProof.2.2
  exact Derives.app (a := EisensteinNormLinked.target) EisensteinNormLinked.paProof.2.1 first EisensteinNormLinked.paProof.2.2

theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩

theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.EisensteinGcdFormal

#print axioms Peanlib.EisensteinGcdFormal.fullTargetExact
#print axioms Peanlib.EisensteinGcdFormal.fullDerivation
#print axioms Peanlib.EisensteinGcdFormal.fullPA
#print axioms Peanlib.EisensteinGcdFormal.exportedNegative
'''.replace('TABLE',table)
(D/'EisensteinGcdFormal.lean').write_text(formal)
(D/'full-target.json').write_text(json.dumps(target,separators=(',',':'))+'\n')
print('target table rows',len(rows),'exact raw premises matched',sha(D/'terminal'/'task.json'))
