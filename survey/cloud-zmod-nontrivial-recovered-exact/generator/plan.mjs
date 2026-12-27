import '../../tools/proofs.mjs'
import {entries,request,vars,eq,lt,le,neg,imp,conj,every,impl,pack,both,lemma,use,witness} from '../../tools/calculus.mjs'
import {zero,leLt,ne,posSucc} from '../../tools/order.mjs'
import {pos} from '../../tools/divisibility.mjs'
import {prover,saveResult,installReplayArtifacts} from '../../tools/prover.mjs'
import {resolve} from 'node:path'
const [n]=vars('modulus')
lemma('nontrivial_residue',[n],[lt(1,n)],conj(lt(0,n),lt(1,n),neg(eq(0,1))),
 pack(leLt(0,1,n,zero(1),'hyp'),'hyp',ne(0,1,posSucc(0))))
lemma('nontrivial_signed_zero_modulus',[],[],neg(eq(0,1)),ne(0,1,posSucc(0)))
lemma('nonzero_one_le',[n],[neg(eq(n,0))],le(1,n),pos(n))
const names=['nontrivial_residue','nontrivial_signed_zero_modulus','nonzero_one_le']; const goals=names.map(n=>{const r=entries.get(n);return every(r.xs,impl(...r.hs,r.goal))})
lemma('zmod_nontrivial_bundle',[],[],conj(...goals),pack(...names.map(n=>use(n))))
const draft=request('zmod_nontrivial_bundle'),task=['pa',draft[1],'?']; console.log('zmod_nontrivial_bundle',JSON.stringify(draft).length)
if(process.argv.includes('--dry'))process.exit(0)
const w=prover([]);try{const r=await w.verify(task,draft,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a',retainArtifacts:true});if(!r.ok){console.log(JSON.stringify(r.trial.issues));process.exitCode=1}else{const p=resolve(process.argv[2]);saveResult(r,p);console.log('RETAIN',installReplayArtifacts(r,p));console.log('PASS',r.evidence.sha256,r.evidence.zeroAxiomDeclarations)}}finally{await w.close()}
