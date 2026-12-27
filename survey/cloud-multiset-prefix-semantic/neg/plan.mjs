import '../../tools/proofs.mjs'
import {vars,add,eq,le,and,both,lemma,request} from '../../tools/calculus.mjs'
import {zero,refl,plus,convert} from '../../tools/order.mjs'
import {prover,saveResult,installReplayArtifacts} from '../../tools/prover.mjs'
import {resolve} from 'node:path'
const [n,b]=vars('tailCount headBit')
lemma('ms_prefix_scalar',[n,b],[],and(eq(add(b,n),add(n,b)),le(n,add(b,n))),both('ring',convert(n,add(b,n),add(0,n),add(b,n),plus(0,b,n,n,zero(b),refl(n)))))
const proof=request('ms_prefix_scalar'),task=['pa',proof[1],'?']
const worker=prover([])
try{const r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a',retainArtifacts:true});if(!r.ok)throw Error(JSON.stringify(r.trial?.issues));const p=resolve('.work/multiset-prefix/receipt');saveResult(r,p);console.log(installReplayArtifacts(r,p));console.log('PASS',r.evidence.sha256,r.evidence.zeroAxiomDeclarations)}finally{await worker.close()}
