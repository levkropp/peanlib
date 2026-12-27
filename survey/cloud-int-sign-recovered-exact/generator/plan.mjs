import '../../tools/proofs.mjs'
import {entries,request,vars,eq,lt,le,neg,imp,conj,pack,both,left,right,via,sym,lemma,apply,use,mp,cases,intro} from '../../tools/calculus.mjs'
import {notLt,strict} from '../../tools/order.mjs'
import {prover,saveResult,installReplayArtifacts} from '../../tools/prover.mjs'
import {resolve} from 'node:path'
const [p,q,u,v]=vars('positive negative left right');
const G=(p,q,t)=>conj(imp(lt(p,q),eq(t,0)),imp(eq(p,q),eq(t,1)),imp(lt(q,p),eq(t,2)))
const minus=t=>mp(lt(p,q),left(conj(imp(eq(p,q),eq(t,1)),imp(lt(q,p),eq(t,2)))))
const zero=t=>mp(eq(p,q),left(imp(lt(q,p),eq(t,2)),right(imp(lt(p,q),eq(t,0)))))
const plus=t=>mp(lt(q,p),right(imp(eq(p,q),eq(t,1)),right(imp(lt(p,q),eq(t,0)))))
lemma('signed_sign_unique',[p,q,u,v],[G(p,q,u),G(p,q,v)],eq(u,v),
 cases(eq(u,v),eq(p,q),via(1,zero(u),sym(zero(v))),
   cases(eq(u,v),lt(p,q),via(0,minus(u),sym(minus(v))),
    havePos())))
function havePos(){return ['have',lt(q,p),strict(q,p,notLt(p,q,'hyp'),intro(mp(eq(p,q),'hyp',sym()))),via(2,plus(u),sym(plus(v)))]}
const draft=request('signed_sign_unique'),task=['pa',draft[1],'?'];console.log('signed_sign_unique',JSON.stringify(draft).length)
if(process.argv.includes('--dry'))process.exit(0)
const w=prover([]);try{const r=await w.verify(task,draft,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a',retainArtifacts:true});if(!r.ok){console.log(JSON.stringify(r.trial.issues));process.exitCode=1}else{const p=resolve(process.argv[2]);saveResult(r,p);console.log('RETAIN',installReplayArtifacts(r,p));console.log('PASS',r.evidence.sha256,r.evidence.zeroAxiomDeclarations)}}finally{await w.close()}
