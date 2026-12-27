import '../../tools/proofs.mjs'
import '../../tools/signed-codes.mjs'
import {signedNormal as N,signedEq as E} from '../../tools/signed-codes.mjs'
import {entries,request,vars,add,eq,and,conj,pack,both,left,right,lemma,apply,use,congr,via,have,every,impl} from '../../tools/calculus.mjs'
import {prover,saveResult,installReplayArtifacts} from '../../tools/prover.mjs'
import {resolve} from 'node:path'
const [m,n,l,p,q,r,s,u,v,c,d,h]=vars('m n l positive negative nextPositive nextNegative thirdPositive thirdNegative directPositive directNegative temporary')
const magnitude=eq(add(p,q),add(r,s))
lemma('zmod_transport_magnitude',[m,n,p,q,r,s],[eq(m,n),N(p,q),N(r,s),E(p,q,r,s)],magnitude,
 have(and(eq(p,r),eq(q,s)),apply('signed_normalize_unique',[p,q,r,s]),
 via(add(r,q),congr(h,add(h,q),p,r,left(eq(q,s))),congr(h,add(r,h),q,s,right(eq(p,r))))))
const composition=and(eq(u,c),eq(v,d))
const hb=[eq(m,n),eq(n,l),N(p,q),N(r,s),N(u,v),N(c,d),E(p,q,r,s),E(r,s,u,v),E(p,q,c,d)]
lemma('zmod_transport_compose',[m,n,l,p,q,r,s,u,v,c,d],hb,composition,
 apply('signed_normalize_graph_functional',[p,q,u,v,c,d],['hyp','hyp',apply('signed_eq_trans',[p,q,r,s,u,v]),'hyp']))
const names=['zmod_transport_magnitude','zmod_transport_compose'];const goals=names.map(n=>{const r=entries.get(n);return every(r.xs,impl(...r.hs,r.goal))})
lemma('zmod_transport_bundle',[],[],conj(...goals),pack(...names.map(n=>use(n))))
const draft=request('zmod_transport_bundle'),task=['pa',draft[1],'?'];console.log('zmod_transport_bundle',JSON.stringify(draft).length)
if(process.argv.includes('--dry'))process.exit(0)
const w=prover([]);try{const r=await w.verify(task,draft,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a',retainArtifacts:true});if(!r.ok){console.log(JSON.stringify(r.trial.issues));process.exitCode=1}else{const p=resolve(process.argv[2]);saveResult(r,p);console.log('RETAIN',installReplayArtifacts(r,p));console.log('PASS',r.evidence.sha256,r.evidence.zeroAxiomDeclarations)}}finally{await w.close()}
