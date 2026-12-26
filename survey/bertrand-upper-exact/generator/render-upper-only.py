"""Reuse the exact already checked full composition components, adding one
independently checked terminal for central-binomial upper bound."""
from pathlib import Path
import argparse,json,hashlib,re,shutil
from importlib.machinery import SourceFileLoader
r=SourceFileLoader('bertrand_render',str(Path(__file__).parent/'render-composed.py')).load_module()
def sha(b):return hashlib.sha256(b).hexdigest()
def main():
 p=argparse.ArgumentParser();p.add_argument('full',type=Path);p.add_argument('terminal',type=Path);p.add_argument('out',type=Path);p.add_argument('target',type=Path);p.add_argument('--prefix',default='survey/bertrand-upper-exact/evidence');a=p.parse_args()
 full=a.full.resolve();out=a.out.resolve();out.mkdir(parents=True,exist_ok=True);td=out/'terminal';td.mkdir(exist_ok=True)
 old=json.loads((full/'component-index.json').read_text());prelude=json.loads((full/'composition-prelude.json').read_text());keys=['trace','support','product','primorial'];idx={k:old[k] for k in keys}
 for fn in ['task.json','proof.json','Replay.lean','evidence.json']:shutil.copyfile(a.terminal/fn,td/fn)
 task=json.loads((td/'task.json').read_text());proof=json.loads((td/'proof.json').read_text());receipt=json.loads((td/'evidence.json').read_text());assert task[:2]==proof[:2] and task[0]=='pa'
 assert all(receipt['sha256'][n]==sha((td/fn).read_bytes()) for n,fn in [('task','task.json'),('proof','proof.json'),('replay','Replay.lean')])
 raw=(td/'Replay.lean').read_bytes();off=raw.index(b'namespace Replay');pre=raw[:off];kind=r.PRELUDES[sha(pre)]
 start=pre.index(r.CORE_START);end=pre.index(r.CORE_END)+len(r.CORE_END);assert sha(pre[start:end])==r.CORE_SHA
 imports=b'import Replay\n'+(b'import LegacyBlockSupport\n' if kind=='legacy-block' else b'')+b'\n'
 linked=imports+re.sub(rb'\bReplay\b',b'BertrandUpperTerminal',raw[off:]);(out/'BertrandUpperTerminal.lean').write_bytes(linked)
 goal=task[1]
 for k in keys:assert goal[0]=='imp' and goal[1]==idx[k]['dischargedFormula'];goal=goal[2]
 assert goal==json.loads(a.target.read_text())
 path=lambda f:a.prefix+'/terminal/'+f
 d={'task_path':path('task.json'),'proof_path':path('proof.json'),'replay_path':path('Replay.lean'),'evidence_path':path('evidence.json'),'task_sha256':receipt['sha256']['task'],'proof_sha256':receipt['sha256']['proof'],'replay_sha256':receipt['sha256']['replay'],'checkerRevision':receipt['peanis'],'zero_axiom_declarations':receipt['zeroAxiomDeclarations'],'dependencyKeys':keys,'leadingUniversalsBeforePremises':0,'conditionalFormula':task[1],'dischargedFormula':goal,'sharedPreludeSha256':sha(pre),'sharedCoreSha256':r.CORE_SHA,'receiptPreludeSha256':sha(pre),'linked_path':a.prefix+'/BertrandUpperTerminal.lean','linked_sha256':sha(linked)}
 if 'receiptSchema' in receipt:d['receiptSchema']=receipt['receiptSchema']
 if 'producerCommand' in receipt['verification']:d['producerCommand']=receipt['verification']['producerCommand']
 idx['terminal']=d
 (out/'component-index.json').write_text(json.dumps(idx,indent=2)+'\n',encoding='utf8',newline='\n')
 (out/'composition-prelude.json').write_text(json.dumps(prelude,indent=2)+'\n',encoding='utf8',newline='\n')
 mods=[Path(idx[k]['linked_path']).stem for k in keys]
 lines=['import '+m for m in mods]+['import BertrandUpperTerminal','open Peanis','namespace BertrandUpperFormal','set_option maxHeartbeats 128000000','set_option maxRecDepth 16384','',
 '''noncomputable def implicationBody : Form → Form :=
  Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot)
    (fun _ b _ _ => b) (fun _ _ => .bot) (fun _ _ => .bot)
noncomputable def discharge (n : Nat) : Form → Form :=
  Nat.rec (motive := fun _ => Form → Form) (fun p => p)
    (fun _ rec p => rec (implicationBody p)) n''','',
 'noncomputable def fullTarget : Form := discharge 4 BertrandUpperTerminal.target']
 pf='BertrandUpperTerminal.paProof.2.2'
 for m in mods:pf=f'Derives.app (by rfl) ({pf}) ({m}.paProof.2.2)'
 lines+=['theorem fullDerivation : Derives .pa [] fullTarget :=\n  '+pf,
 'def expectedFullTarget : Form :=\n  peanis_table% "'+r.Rows().table(goal)+'"',
 'theorem fullTargetExact : fullTarget = expectedFullTarget := rfl',
 'theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=\n  ⟨by decide, by decide, fullDerivation⟩',
 'theorem exportedNegative : (negative fullTarget).denote emptyEnv :=\n  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ h => nomatch h))',
 'end BertrandUpperFormal']+['#print axioms BertrandUpperFormal.'+n for n in ['fullDerivation','fullTargetExact','fullPA','exportedNegative']]
 (out/'BertrandUpperFormal.lean').write_text('\n'.join(lines)+'\n',encoding='utf8',newline='\n')
 print('Upper complete formal source',sha((out/'BertrandUpperFormal.lean').read_bytes()))
if __name__=='__main__':main()
