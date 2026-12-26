import fs from 'fs';import {validateTargetRendering} from '../../tools/composed-certificate.mjs';import {sha} from '../../tools/environment.mjs';const dir=new URL('./evidence/scope_fermat_strengthened_conditional/',import.meta.url),task=JSON.parse(fs.readFileSync(new URL('task.json',dir),'utf8'));const f=task[1][2],rows=[];let m=new Map();const add=(op,...args)=>{let k=[op,...args].join(' ');if(!m.has(k)){m.set(k,rows.length);rows.push(k)}return m.get(k)};const tm=t=>{if(typeof t==='number'){let n=add('z');for(let i=0;i<t;i++)n=add('s',n);return n}let [o,...a]=t;if(o==='v')return add(o,'n'+a[0]);if(o==='s')return add(o,tm(a[0]));if(o==='pair'){let x=tm(a[0]),y=tm(a[1]),s=add('+',x,y);return add('+',add('*',s,s),x)}return add(o,...a.map(tm))};const sh=t=>typeof t==='number'?t:t[0]==='v'?['v',t[1]+1]:[t[0],...t.slice(1).map(sh)];const fm=f=>{if(f==='bot')return add('bot');let [o,...a]=f;if(o==='=')return add(o,...a.map(tm));if(o==='imp'||o==='all')return add(o,...a.map(fm));if(o==='not')return fm(['imp',a[0],'bot']);if(o==='and')return fm(['not',['imp',a[0],['not',a[1]]]]);if(o==='iff')return fm(['and',['imp',a[0],a[1]],['imp',a[1],a[0]]]);if(o==='ex')return fm(['not',['all',['not',a[0]]]]);if(o==='lt'||o==='le')return fm(['ex',['=',['+',o==='lt'?['s',sh(a[0])]:sh(a[0]),['v',0]],sh(a[1])]]);throw Error(o)};if(fm(f)!==rows.length-1)throw Error('final row');const s=`import Replay
import FermatBaseLinked
namespace Peanlib.FermatFormal
open Peanis
noncomputable section
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
def implicationBody : Form → Form := Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b _ _ => b) (fun _ _ => .bot) (fun _ _ => .bot)
def fullTarget : Form := implicationBody Replay.target

def expectedFullTarget : Form := peanis_table% "${rows.join('\n')}"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget := Derives.app rfl Replay.paProof.2.2 FermatBaseLinked.paProof.2.2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget := ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv := (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ mem => nomatch mem))
end
end Peanlib.FermatFormal
#print axioms Peanlib.FermatFormal.fullTargetExact
#print axioms Peanlib.FermatFormal.fullDerivation
#print axioms Peanlib.FermatFormal.fullPA
#print axioms Peanlib.FermatFormal.exportedNegative
`;validateTargetRendering(s,f);fs.writeFileSync(new URL('FermatFormal.lean',dir),s);console.log(rows.length);
