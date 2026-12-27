import '../../tools/proofs.mjs'
import {vars,s,lt,le,and,imp,both,intro,lemma,request} from '../../tools/calculus.mjs'
import {unsucc} from '../../tools/order.mjs'
import {prover,saveResult,installReplayArtifacts} from '../../tools/prover.mjs'
import {resolve} from 'node:path'
const [x,y]=vars('leftPredecessor rightPredecessor')
lemma('fin_pred_order_pair',[x,y],[],and(imp(lt(s(x),s(y)),lt(x,y)),imp(le(s(x),s(y)),le(x,y))),both(intro(unsucc(s(x),y,'hyp')),intro(unsucc(x,y,'hyp'))))
const p=request('fin_pred_order_pair'),task=['pa',p[1],'?'];const w=prover([])
try{const r=await w.verify(task,p,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a',retainArtifacts:true});if(!r.ok)throw Error(JSON.stringify(r.trial?.issues));const dst=resolve('.work/fin-pred-order');saveResult(r,dst);console.log(installReplayArtifacts(r,dst));console.log('PASS',r.evidence.sha256,r.evidence.zeroAxiomDeclarations)}finally{await w.close()}
