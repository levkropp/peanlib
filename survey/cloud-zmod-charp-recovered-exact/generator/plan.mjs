import '../../tools/proofs.mjs'
import {request} from '../../tools/calculus.mjs'
import {prover,saveResult,installReplayArtifacts} from '../../tools/prover.mjs'
import {resolve} from 'node:path'
const draft=request('nat_mod_eq_zero_iff_dvd'),task=['pa',draft[1],'?'];console.log('nat_mod_eq_zero_iff_dvd',JSON.stringify(draft).length)
if(process.argv.includes('--dry'))process.exit(0)
const w=prover([]);try{const r=await w.verify(task,draft,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a',retainArtifacts:true});if(!r.ok){console.log(JSON.stringify(r.trial.issues));process.exitCode=1}else{const p=resolve(process.argv[2]);saveResult(r,p);console.log('RETAIN',installReplayArtifacts(r,p));console.log('PASS',r.evidence.sha256,r.evidence.zeroAxiomDeclarations)}}finally{await w.close()}
