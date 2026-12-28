import fs from 'node:fs';import path from 'node:path';import assert from 'node:assert/strict';import {createHash} from 'node:crypto';import {pathToFileURL} from 'node:url';
const [root,outRoot]=process.argv.slice(2),base='survey/cloud-nat-floor-transport-exact/',prev='survey/int-order-eliminators-exact/';
const {auditExactMode,normalizedTypeForDeclaration}=await import(pathToFileURL(path.join(root,'tools/scope-coverage.mjs')).href);
const {loadStorage}=await import(pathToFileURL(path.join(root,'tools/artifact-storage.mjs')).href);
const sha=x=>createHash('sha256').update(x).digest('hex'),norm=b=>b.toString('utf8').replaceAll('\r\n','\n'),bytes=p=>fs.readFileSync(path.join(root,p)),out=p=>fs.readFileSync(path.join(outRoot,p)),json=b=>JSON.parse(b.toString('utf8')),write=(p,d)=>fs.writeFileSync(path.join(outRoot,p),d);
const r=json(bytes(prev+'evidence.json'));
assert.equal(sha(norm(bytes(prev+'task.json'))),r.sha256.task);assert.equal(sha(loadStorage(root).bytes(prev+'proof.json',r.sha256.proof)),r.sha256.proof);assert.equal(sha(norm(bytes(prev+'Replay.lean'))),r.sha256.replay);
const exact=new Set(json(bytes('sources/comparisons.json')).declarations.map(x=>x.name));
const ledger=json(bytes('sources/scope-evidence.json'));for(const s of ledger.shards)for(const e of json(bytes(s.path)))if(e.sourceKind==='theorem'&&e.paCertificate?.exact_import)exact.add(e.source);
const candidates=json(out(base+'generator/normalized-candidates.json')).candidates;
assert.equal(candidates.length,37);
const bridge=base+'host/NatFloorTransport.lean',fresh=base+'host/FreshNormalizedFloor.lean',cmp=norm(out(bridge));
const depPaths=[...['Replay.lean','GraphHost.lean','QuadDifference.lean','Exact.lean'].map(n=>prev+n),'survey/cloud-monotone-gap-exact/host/IntArchPreorder.lean','survey/cloud-monotone-gap-exact/host/MonotoneGap.lean','survey/cloud-monotone-residual-exact/host/MonotoneResidual.lean'];
const deps=depPaths.map(path=>({path,sha256:sha(norm(bytes(path))),axioms:[]}));
const log=norm(out(base+'host/FreshNormalizedFloor.log'));const entries=[];
for(const [i,x] of candidates.entries()){
 assert.ok(!exact.has(x.source));const report=log.split('\n').slice(2*i,2*i+2).join('\n')+'\n';assert.equal(report,'["propext"]\n\''+x.plannedBridge+'\' does not depend on any axioms\n');const ty=normalizedTypeForDeclaration(cmp,x.plannedBridge),reportPath=base+'host/ExactImport-'+x.source+'.log';write(reportPath,report);
 const c={evidence_path:prev+'evidence.json',task_path:prev+'task.json',proof_path:prev+'proof.json',replay_path:prev+'Replay.lean',task_sha256:r.sha256.task,proof_sha256:r.sha256.proof,replay_sha256:r.sha256.replay,zero_axiom_declarations:r.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:{theorem:x.plannedBridge,comparison_path:bridge,comparison_sha256:sha(cmp),fresh_import_path:fresh,fresh_import_sha256:sha(norm(out(fresh))),kernel:true,fresh_import:true,axioms:[],additional_premises:[],source_type_axioms:['propext'],normalized:true,normalized_type:ty,fresh_check_kind:'kernel_defeq_typed_let',fresh_import_report_path:reportPath,fresh_import_report_sha256:sha(report)}};
 const e={source:x.source,sourceKind:'theorem',normalized:true,normalizedType:ty,mathlibTypeAxioms:['propext'],encodingRoute:'PA-signed-gap-Nat-cast-floor-adjunction',arithmeticStatement:'Full original supplied FloorSemiring carrier and order; PA-certified finite Nat gap and successive step transport, finite cast-collapse impossible under floor bound. No carrier specialization.',bridge:x.plannedBridge,bridgeFile:bridge,bridgeSHA256:sha(cmp),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:deps,paCertificate:c};
 auditExactMode(e,cmp,norm(out(fresh)),report);entries.push(e);
}
assert.equal(log.trimEnd().split('\n').length,74);
write(base+'entries.json',JSON.stringify(entries,null,2)+'\n');write(base+'ledger.json',JSON.stringify({mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n');
write(base+'generator/support-digest-domains.json',JSON.stringify(depPaths.map(path=>({path,logicalSHA256:sha(norm(bytes(path))),rawSHA256:sha(bytes(path))})),null,2)+'\n');
console.log('strict exact37 PASS',sha(out(base+'entries.json')));
