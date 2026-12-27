import pathlib,json,hashlib,re
W=pathlib.Path('.work')
D=W/'pell-special-signed-recovered-host'
anchor=W/'pell-special-signed-recovered-checked'
natural=W/'pell-special-signed-natural-receipt'
def sha(x): return hashlib.sha256(x).hexdigest()
def read_receipt(p):
 e=json.loads((p/'evidence.json').read_text())
 for k,f in [('task','task.json'),('proof','proof.json'),('replay','Replay.lean')]:assert sha((p/f).read_bytes())==e['sha256'][k]
 assert len(e['zeroAxiomDeclarations'])==6
 return e,json.loads((p/'task.json').read_text())[1],(p/'Replay.lean').read_text()
er,terminal,term=read_receipt(anchor)
nr,prior,nat=read_receipt(natural)
assert er['receiptSchema']=='peanis/checked-pa/v1' and er['peanis']=='0635186e36a48abecdb8b6631ecef31db10b353a'
assert nr['peanis']=='eeb77c79c5cb80abfa709301af9cc02f0c346081' and 'receiptSchema' not in nr
assert terminal[0]=='imp' and terminal[1]==prior
target=terminal[2]
ni=nat.index('namespace Replay');ti=term.index('namespace Replay');own=nat[:ni];pre=term[:ti]
assert sha(own.encode())=='515a1eaf23d830c3068c330903da576d8e0df7ec1a00f46a533b558d19373e19'
assert sha(pre.encode())=='327e70ff0b5136e6e25e7fb6dddd26b71215a1aa94d513629d00dcbb83f2fb15'
def core(a):return a[a.index('/- Two independent de Bruijn indices.'):a.index('end Peanis.Export\n')+len('end Peanis.Export\n')]
assert core(own)==core(pre) and sha(core(pre).encode())=='b346ecd4fee5fb0135b2b53a899c42d7b95799ab23938b42dd4b5115538da71e'
suffix=own[own.index('end Peanis.Export\n')+len('end Peanis.Export\n'):]
assert sha(suffix.encode())=='760402b1f7411caef8176c7314ab80e9ada4f74b1b2f25fc5456223512c1f186'
official=pathlib.Path('../peanis-pinned/Peanis/Replay.lean')
assert sha(official.read_bytes())=='03e3379c04b0ab1b14dbce6705eb627713b33499bd933fdcf3072075b5b3eb21'
assert suffix.strip()==official.read_text().removeprefix('import Peanis.Kernel\n').strip()
(D/'OfficialPinnedReplayBlock.lean').write_bytes(official.read_bytes())
(D/'LegacyBlockSupport.lean').write_text('import Replay\n\n'+suffix+''.join('#print axioms Peanis.ReplayBlock.'+n+'\n' for n in ['exactness','link','finish']))
(D/'PellNaturalLinked.lean').write_text('import Replay\nimport LegacyBlockSupport\n\n'+re.sub(r'\bReplay\b','PellNaturalLinked',nat[ni:]))
(D/'Replay.lean').write_text(term)
def render_table(target):
 rows=[];seen={}
 def node(*a):
  if a not in seen:seen[a]=len(rows);rows.append(' '.join(map(str,a)))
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
  if op=='pair':
   x=tm(v[0]);y=tm(v[1]);u=node('+',x,y);return node('+',node('*',u,u),x)
  raise ValueError(t)
 def shift(t):
  if isinstance(t,int):return t
  if t[0]=='v':return ['v',t[1]+1]
  return [t[0],*(shift(x) for x in t[1:])]
 def fm(f):
  if f=='bot':return node('bot')
  op,*v=f
  if op=='=':return node('=',tm(v[0]),tm(v[1]))
  if op=='imp':return node('imp',fm(v[0]),fm(v[1]))
  if op=='all':return node('all',fm(v[0]))
  if op=='not':return fm(['imp',v[0],'bot'])
  if op=='and':return fm(['not',['imp',v[0],['not',v[1]]]])
  if op=='ex':return fm(['not',['all',['not',v[0]]]])
  if op in ('lt','le'):return fm(['ex',['=',['+',['s',shift(v[0])] if op=='lt' else shift(v[0]),['v',0]],shift(v[1])]])
  raise ValueError(f)
 assert fm(target)==len(rows)-1
 return '\n'.join(rows)
text='''import Replay
import PellNaturalLinked
namespace Peanlib.PellSpecialSignedFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail Replay.target
def expectedFullTarget : Form :=
  peanis_table% "'''+render_table(target)+'''"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : Replay.target = (.imp PellNaturalLinked.target fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp PellNaturalLinked.target fullTarget) := terminalExact ▸ Replay.paProof.2.2
  exact Derives.app (m := .pa) (a := PellNaturalLinked.target) PellNaturalLinked.paProof.2.1 h0 PellNaturalLinked.paProof.2.2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellSpecialSignedFormal
#print axioms Peanlib.PellSpecialSignedFormal.fullTargetExact
#print axioms Peanlib.PellSpecialSignedFormal.fullDerivation
#print axioms Peanlib.PellSpecialSignedFormal.fullPA
#print axioms Peanlib.PellSpecialSignedFormal.exportedNegative
'''
(D/'PellSpecialSignedFormal.lean').write_text(text)
print('actual complete prior antecedent matches',sha(json.dumps(prior,separators=(',',':')).encode()),'target',sha(json.dumps(target,separators=(',',':')).encode()))
