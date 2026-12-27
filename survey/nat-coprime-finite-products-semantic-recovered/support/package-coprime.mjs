import fs from 'node:fs';import path from 'node:path';import assert from 'node:assert/strict';
import {sha} from '../../peanlib-release-cloud/tools/environment.mjs';
const root='../peanlib-release-cloud',release='release-recovered-coprime',base='survey/nat-coprime-finite-products-semantic-recovered/',support=base+'support/';
const read=p=>fs.readFileSync(p,'utf8').replaceAll('\r\n','\n'),out=p=>path.join(release,p),write=(p,s)=>{fs.mkdirSync(path.dirname(out(p)),{recursive:true});fs.writeFileSync(out(p),s)},copy=(p,s)=>write(p,read(s)),hf=p=>sha(read(out(p)));
assert.ok(!fs.existsSync(out('semantic-entries.json')));
const receipt=JSON.parse(read('coprime-law-result/evidence.json'));
for(const [n,k] of [['task.json','task'],['proof.json','proof'],['Replay.lean','replay']])assert.equal(sha(read('coprime-law-result/'+n)),receipt.sha256[k]);
assert.equal(sha(read('Replay.lean')),receipt.sha256.replay);
const prior='survey/nat-coprime-list-product-exact/evidence/scope_cop_list_bundle/',old=JSON.parse(read(path.join(root,prior,'evidence.json')));
for(const [n,k] of [['task.json','task'],['proof.json','proof'],['Replay.lean','replay']])assert.equal(sha(read(path.join(root,prior,n))),old.sha256[k]);
const oldReplay=read(path.join(root,prior,'Replay.lean')),newReplay=read('Replay.lean'),off=oldReplay.indexOf('namespace Replay'),newOff=newReplay.indexOf('namespace Replay');
assert.ok(off>0);assert.equal(oldReplay.slice(0,off),newReplay.slice(0,newOff));assert.equal(read('CopAux.lean'),'import Replay\n\n'+oldReplay.slice(off).replaceAll('Replay','CopAux'));
for(const m of ['Replay','CopAux','GraphHost','ListSupport','CopListAux','CopSemanticBase','CopSemanticAll']){
 copy(support+m+'.lean',m+'.lean');copy(support+m+'.log',m+'.log');
}
copy(support+'project-law.mjs','recovery-coprime/project-law.mjs');copy(support+'package-coprime.mjs','recovery-coprime/package-coprime.mjs');copy(support+'verify-reconstructed.mjs','verify-reconstructed.mjs');copy(support+'verify-reconstructed.sh','verify-reconstructed.sh');
write(support+'README.md','Common source-only native interpretation of the full closed first-order finite coprime product Law. Replay is the new exact checked PA law receipt, CopAux is the literal source-linked old actual PA beta-append/symmetry bundle with exact shared prelude and renamed namespace. Original immutable auxiliary evidence: '+prior+'evidence.json. Build sequentially using stock Lean 4.33.1 and pinned Mathlib: Replay, CopAux, GraphHost, ListSupport, CopListAux, CopSemanticBase, CopSemanticAll; then each raw and fresh source-specific gate. All file hashes preserved; no compiled artifacts.\n');
const modules=['Replay','CopAux','GraphHost','ListSupport','CopListAux','CopSemanticBase','CopSemanticAll'];
const bridge=modules.map(m=>({path:support+m+'.lean',sha256:hf(support+m+'.lean')}));
const supportFiles=modules.flatMap(m=>['.lean','.log'].map(ext=>({path:support+m+ext,sha256:hf(support+m+ext)})));
const oldReceipt={evidence_path:prior+'evidence.json',task_path:prior+'task.json',proof_path:prior+'proof.json',replay_path:prior+'Replay.lean',evidence_sha256:sha(read(path.join(root,prior,'evidence.json'))),task_sha256:old.sha256.task,proof_sha256:old.sha256.proof,replay_sha256:old.sha256.replay,checkerRevision:old.peanis,zero_axiom_declarations:old.zeroAxiomDeclarations,linked_source_path:support+'CopAux.lean',linked_source_sha256:hf(support+'CopAux.lean'),linked_zero_axiom_log_sha256:hf(support+'CopAux.log'),sharedPreludeSha256:sha(oldReplay.slice(0,off))};
const rows=[['ML','coprime_multiset_prod_left_iff'],['MR','coprime_multiset_prod_right_iff'],['FL','coprime_prod_left_iff'],['FR','coprime_prod_right_iff'],['TL','coprime_fintype_prod_left_iff'],['TR','coprime_fintype_prod_right_iff']];
const entries=[];
for(const [key,n] of rows){
 const source='Nat.'+n,d=base+key.toLowerCase()+'/',ns='Peanlib.CopSemanticAll';
 const rawName='RawCop'+key,freshName='FreshCop'+key;
 const rawAudit=read(rawName+'.log'),fresh=read(freshName+'.log');
 assert.ok(rawAudit.includes(source+' :'));assert.ok(fresh.includes('fresh raw-to-coded typed assignment accepted; source theorem absent transitively'));
 const audit=JSON.parse(fresh.split('\n').find(x=>x.startsWith('[[')));const [raw,[eq,coded]]=audit;assert.deepEqual(coded,[]);
 for(const f of ['task.json','proof.json','Replay.lean','evidence.json'])copy(d+f,'coprime-law-result/'+f);
 copy(d+'RawTypeAudit.lean',rawName+'.lean');copy(d+'FreshSemantic.lean',freshName+'.lean');
 write(d+'validation.log',rawAudit+fresh);
 write(d+'README.md','Complete original '+source+' theorem, including arbitrary native finite carriers/universe (where present), equivalent both directions to the full closed PA finite input and prefix-product Law. Every list occurrence is represented separately, including repetitions, by ULift(Fin length) when interpreting arbitrary source universe. Both product and membership projections are checked, not merely a specialization. See ../support/README.md for the exact stock source compile order and immutable auxiliary certificate. Source theorem proof excluded transitively including opaque values and types. No exact coverage.\n');
 const files=Object.fromEntries(fs.readdirSync(out(d)).map(n=>[n,hf(d+n)]));
 const m={tier:'semantic_equivalence_only',countsTowardExactCoverage:false,source,sourceModule:'Mathlib.Data.Nat.GCD.BigOperators',mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',paTaskId:receipt.id,paSha256:receipt.sha256,paZeroAxiomDeclarations:receipt.zeroAxiomDeclarations,paWholeFormula:JSON.parse(read(out(d+'task.json')))[1],codedTargetProjection:'Peanlib.CopSemanticBase.codedTarget',rawTypeExactKernelChecked:true,rawTypeAxioms:raw,semanticEquivalence:ns+'.eq'+key,semanticEquivalenceAxioms:eq,rawToCoded:ns+'.raw'+key+'ToCoded',codedToRaw:ns+'.codedToRaw'+key,sourceProofOccursTransitively:false,codedTargetAxioms:[],file_sha256:files,validationLogPath:'validation.log',validationLogSha256:files['validation.log'],freshRawTypeAudit:raw,freshTypedAssignmentAccepted:true,opaqueInclusiveSourceProofTraversal:true,transitiveTraversalIncludesTypes:true,semanticBridgeFiles:bridge,semanticSupportFiles:supportFiles,auxiliaryPaLineage:oldReceipt};
 write(d+'semantic-evidence.json',JSON.stringify(m,null,2)+'\n');entries.push({path:d+'semantic-evidence.json',sha256:hf(d+'semantic-evidence.json')});
}
write('semantic-entries.json',JSON.stringify(entries,null,2)+'\n');
console.log('PASS',entries.length,hf('semantic-entries.json'),entries);
