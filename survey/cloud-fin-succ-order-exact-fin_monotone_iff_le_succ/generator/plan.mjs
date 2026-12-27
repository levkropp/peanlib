import '../../tools/proofs.mjs'
import {vars,s,lt,lemma,request} from '../../tools/calculus.mjs'
import {unsucc} from '../../tools/order.mjs'
import {prover,saveResult,installReplayArtifacts} from '../../tools/prover.mjs'
import {resolve} from 'node:path'
const [n,j]=vars('bound predecessor')
lemma('fin_succ_partition_pred',[n,j],[lt(s(j),s(n))],lt(j,n),unsucc(s(j),n,'hyp'))
const proof=request('fin_succ_partition_pred'),task=['pa',proof[1],'?']
const worker=prover([])
try{const r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a',retainArtifacts:true});if(!r.ok)throw Error(JSON.stringify(r.trial?.issues));const p=resolve('.work/fin-succ-partition');saveResult(r,p);console.log(installReplayArtifacts(r,p));console.log('PASS',r.evidence.sha256,r.evidence.zeroAxiomDeclarations)}finally{await worker.close()}
