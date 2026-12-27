"""Mechanical source-only linker for a future independently verified official exponent receipt."""
from pathlib import Path
import hashlib,json,re
root=Path('exponent-receipt')
r=json.loads((root/'evidence.json').read_text())
assert r.get('lean')=='4.33.1'
assert r.get('theory')=='pa'
assert r.get('zeroAxiomDeclarations')==['Replay.exportedNegative','Replay.exported','Replay.verified','Replay.paProof','Replay.paSound','Replay.paConsistent']
assert r.get('peanis')=='0635186e36a48abecdb8b6631ecef31db10b353a'
for n,k in [('task.json','task'),('proof.json','proof'),('Replay.lean','replay')]:
 p=root/n; assert hashlib.sha256(p.read_bytes()).hexdigest()==r['sha256'][k]
s=(root/'Replay.lean').read_text()
# Distinct complete namespace avoids conflicting imported old check model.
# The exact certificate/formula text remains; no rule or proof modified.
renames={'Peanis':'PeanisExponent','PeanisMeta':'PeanisMetaExponent','Replay':'ReplayExponent'}
pat=re.compile(r'\b(?:PeanisMeta|Peanis|Replay)\b')
out=pat.sub(lambda m:renames[m.group()],s)
assert out.count('namespace ReplayExponent')>0
assert 'ReplayExponent.exportedNegative' in out or 'theorem exportedNegative' in out or 'def exportedNegative' in out
Path('ReplayExponent.lean').write_text(out)
print('SOURCE LINK',r['sha256']['replay'],hashlib.sha256(out.encode()).hexdigest())
