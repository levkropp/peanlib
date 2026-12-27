import '../../tools/proofs.mjs'
import {entries,request,vars,v,eq,lt,neg,imp,and,conj,every,impl,both,left,right,via,sym,lemma,apply,use,mp,cases,intro,have,invoke,replace} from '../../tools/calculus.mjs'
import {pos} from '../../tools/divisibility.mjs'
import {remainder as R,sub as S} from '../../tools/graphs.mjs'
import {readR} from '../../tools/mod-order.mjs'
import {readSub} from '../../tools/log-division.mjs'
import {prover,saveResult,installReplayArtifacts} from '../../tools/prover.mjs'
import {resolve} from 'node:path'
const [n,p,q,r,s,t,w,u,vv]=vars('modulus positive negative residue outNeg otherResidue otherNeg firstRem complement')
const branch=(a)=>every([u,vv],impl(R(q,n,u),S(n,u,vv),R(vv,n,a)))
const low=(r,s)=>imp(eq(n,0),and(eq(r,p),eq(s,q)))
const high=(r,s)=>imp(lt(0,n),conj(eq(s,0),imp(eq(q,0),R(p,n,r)),imp(neg(eq(q,0)),branch(r))))
const G=(r,s)=>and(low(r,s),high(r,s))
const atZero=(r,s)=>mp(eq(n,0),left(high(r,s)))
const atPos=(r,s)=>mp(lt(0,n),right(low(r,s)),pos(n))
const hg=(r,s)=>conj(eq(s,0),imp(eq(q,0),R(p,n,r)),imp(neg(eq(q,0)),branch(r)))
const p0=(r,s)=>mp(eq(q,0),left(imp(neg(eq(q,0)),branch(r)),right(eq(s,0),'hyp')))
const pn=(r,s)=>mp(neg(eq(q,0)),right(imp(eq(q,0),R(p,n,r)),right(eq(s,0),'hyp')))
const getRem=(r,s)=>{const x=v('rem formal'),y=v('compl formal');return invoke([x,y],[R(q,n,x),S(n,x,y)],R(y,n,r),[u,vv],['hyp','hyp'],pn(r,s))}
const sameR=(a,m,r,t,d='hyp',e='hyp')=>apply('remainder_unique',[a,m,r,t],[d,e])
const goal=and(eq(r,t),eq(s,w))
const zeroCase=have(and(eq(r,p),eq(s,q)),atZero(r,s),
 have(and(eq(t,p),eq(w,q)),atZero(t,w),
 both(via(p,left(eq(s,q)),sym(left(eq(w,q)))),via(q,right(eq(r,p)),sym(right(eq(t,p)))))))
const posCase=have(hg(r,s),atPos(r,s),have(hg(t,w),atPos(t,w),
 both(cases(eq(r,t),eq(q,0),sameR(p,n,r,t,p0(r,s),p0(t,w)),
   readR(q,n,u,readSub(n,u,vv,sameR(vv,n,r,t,getRem(r,s),getRem(t,w))))),
 via(0,left(and(imp(eq(q,0),R(p,n,r)),imp(neg(eq(q,0)),branch(r)))),sym(left(and(imp(eq(q,0),R(p,n,t)),imp(neg(eq(q,0)),branch(t)))))))))
lemma('zmod_signed_cast_graph_unique',[n,p,q,r,s,t,w],[G(r,s),G(t,w)],goal,cases(goal,eq(n,0),zeroCase,posCase))
const draft=request('zmod_signed_cast_graph_unique'),task=['pa',draft[1],'?'];console.log('zmod_signed_cast_graph_unique',JSON.stringify(draft).length)
if(process.argv.includes('--dry'))process.exit(0)
const worker=prover([]);try{const r=await worker.verify(task,draft,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a',retainArtifacts:true});if(!r.ok){console.log(JSON.stringify(r.trial.issues.map(i=>({reason:i.reason,path:i.path,claim:i.claim,goal:i.goal}))));process.exitCode=1}else{const p=resolve(process.argv[2]);saveResult(r,p);console.log('RETAIN',installReplayArtifacts(r,p));console.log('PASS',r.evidence.sha256,r.evidence.zeroAxiomDeclarations)}}finally{await worker.close()}
