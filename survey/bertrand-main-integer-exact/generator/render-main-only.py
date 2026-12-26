"""Bind the six independently checked integer branches into their own ordinary
(single identical stock v3 prelude) exact composed PA source theorem."""
from pathlib import Path
import argparse,json,hashlib,re
from importlib.machinery import SourceFileLoader
script=SourceFileLoader('bertrand_render',str(Path(__file__).parent/'render-composed.py')).load_module()
def sha(b):return hashlib.sha256(b).hexdigest()
def main():
 p=argparse.ArgumentParser();p.add_argument('full',type=Path);p.add_argument('out',type=Path);p.add_argument('--prefix',default='survey/bertrand-main-integer-exact/evidence');a=p.parse_args()
 full=a.full.resolve();out=a.out.resolve();out.mkdir(parents=True,exist_ok=True)
 idx=json.loads((full/'component-index.json').read_text());keys=['num_bound','case32','case33','case_mid','case_big','terminal'];index={};mods={k:'BertrandInteger'+''.join(v.capitalize() for v in k.split('_')) for k in keys};mods['num_bound']='Replay'
 expected=None;prelude=None;proofs={}
 lines=['import '+mods[k] for k in keys]+['open Peanis','namespace BertrandIntegerFormal','set_option maxHeartbeats 128000000','set_option maxRecDepth 16384','noncomputable def implicationBody : Form → Form :=\n  Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot)\n    (fun _ b _ _ => b) (fun _ _ => .bot) (fun _ _ => .bot)\nnoncomputable def discharge (n : Nat) : Form → Form :=\n  Nat.rec (motive := fun _ => Form → Form) (fun p => p)\n    (fun _ rec p => rec (implicationBody p)) n']
 for k in keys:
  orig='main' if k=='terminal' else k;d=dict(idx[orig])
  d.pop('sharedCoreSha256',None);d.pop('receiptPreludeSha256',None)
  deps=d['dependencyKeys'];assert all(x in index for x in deps)
  raw=(full/orig/'Replay.lean').read_bytes();off=raw.index(b'namespace Replay')
  assert sha(raw)==d['replay_sha256'] and sha(raw[:off])==d['sharedPreludeSha256']
  if prelude is None:prelude=raw[:off]
  else:assert prelude==raw[:off]
  assert sha(prelude)=='327e70ff0b5136e6e25e7fb6dddd26b71215a1aa94d513629d00dcbb83f2fb15'
  assert d['checkerRevision']=='0635186e36a48abecdb8b6631ecef31db10b353a' and d['receiptSchema']=='peanis/checked-pa/v1'
  if k=='num_bound':d['linked_path']=d['replay_path'];d['linked_sha256']=d['replay_sha256']
  else:
   link=b'import Replay\n\n'+re.sub(rb'\bReplay\b',mods[k].encode(),raw[off:]);path=out/(mods[k]+'.lean');path.write_bytes(link)
   d['linked_path']=a.prefix+'/'+path.name;d['linked_sha256']=sha(link)
  index[k]=d
  if not deps:proofs[k]=mods[k]+'.paProof.2.2';continue
  tag='full' if k=='terminal' else 'case32'
  lines.append(f'noncomputable def {tag}Target : Form := discharge {len(deps)} {mods[k]}.target')
  pf=mods[k]+'.paProof.2.2'
  for c in deps:pf=f'Derives.app (by rfl) ({pf}) ({proofs[c]})'
  lines.append(f'theorem {tag}Derivation : Derives .pa [] {tag}Target :=\n  {pf}')
  proofs[k]=tag+'Derivation'
  if k=='terminal':
   lines.append('def expectedFullTarget : Form :=\n  peanis_table% "'+script.Rows().table(d['dischargedFormula'])+'"')
   lines+=['theorem fullTargetExact : fullTarget = expectedFullTarget := rfl','theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=\n  ⟨by decide, by decide, fullDerivation⟩','theorem exportedNegative : (negative fullTarget).denote emptyEnv :=\n  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ h => nomatch h))']
 lines+=['end BertrandIntegerFormal']+['#print axioms BertrandIntegerFormal.'+n for n in ['case32Derivation','fullDerivation','fullTargetExact','fullPA','exportedNegative']]
 (out/'BertrandIntegerFormal.lean').write_text('\n'.join(lines)+'\n',encoding='utf8',newline='\n')
 (out/'component-index.json').write_text(json.dumps(index,indent=2)+'\n',encoding='utf8',newline='\n')
 print('Main exact PA graph',sha((out/'BertrandIntegerFormal.lean').read_bytes()),'index',sha((out/'component-index.json').read_bytes()))
if __name__=='__main__':main()
