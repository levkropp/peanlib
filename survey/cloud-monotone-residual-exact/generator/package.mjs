import fs from 'node:fs';import path from 'node:path';import assert from 'node:assert/strict';import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
const [root,outRoot]=process.argv.slice(2),base='survey/cloud-monotone-residual-exact/',prev='survey/int-order-eliminators-exact/';
const {auditExactMode,normalizedTypeForDeclaration}=await import(pathToFileURL(path.join(root,'tools/scope-coverage.mjs')).href);
const {loadStorage}=await import(pathToFileURL(path.join(root,'tools/artifact-storage.mjs')).href);
const sha=x=>createHash('sha256').update(x).digest('hex'),bytes=p=>fs.readFileSync(path.join(root,p)),out=p=>fs.readFileSync(path.join(outRoot,p)),json=b=>JSON.parse(b.toString('utf8')),write=(p,d)=>fs.writeFileSync(path.join(outRoot,p),d);
const r=json(bytes(prev+'evidence.json'));
assert.equal(sha(bytes(prev+'task.json')),r.sha256.task);assert.equal(sha(loadStorage(root).bytes(prev+'proof.json',r.sha256.proof)),r.sha256.proof);assert.equal(sha(bytes(prev+'Replay.lean')),r.sha256.replay);
const exact=new Set(json(bytes('sources/comparisons.json')).declarations.map(x=>x.name));
const ledger=json(bytes('sources/scope-evidence.json'));for(const s of ledger.shards)for(const e of json(bytes(s.path)))if(e.sourceKind==='theorem'&&e.paCertificate?.exact_import)exact.add(e.source);
const candidates=json(out(base+'generator/residual-candidates.json')).candidates.filter(x=>x.plannedBridge.startsWith("Peanlib."));
const probes=out(base+'host/TypeProbe.log').toString().trimEnd().split('\n').map(JSON.parse);
assert.equal(probes.length,7);assert.equal(candidates.length,7);
const bridge=base+'host/MonotoneResidual.lean',cmp=out(bridge).toString(),deps=[...['Replay.lean','GraphHost.lean','QuadDifference.lean','Exact.lean'].map(n=>({path:prev+n,sha256:sha(bytes(prev+n)),axioms:[]})),{path:"survey/cloud-monotone-gap-exact/host/IntArchPreorder.lean",sha256:sha(bytes("survey/cloud-monotone-gap-exact/host/IntArchPreorder.lean")),axioms:[]},{path:"survey/cloud-monotone-gap-exact/host/MonotoneGap.lean",sha256:sha(bytes("survey/cloud-monotone-gap-exact/host/MonotoneGap.lean")),axioms:[]}];
const logs={direct:out(base+'host/Fresh-direct.log').toString().trimEnd().split('\n'),normalized:out(base+'host/Fresh-normalized.log').toString().trimEnd().split('\n')};let ix={direct:0,normalized:0};const entries=[];
for(const [i,x] of candidates.entries()){
 const pr=probes[i];assert.equal(x.source,pr.source);assert.ok(pr.defeq&&pr.pa&&!pr.circular&&!pr.saved.length&&!exact.has(x.source));
 const normalized=!!pr.raw.length,mode=normalized?'normalized':'direct',fresh=base+'host/Fresh-'+mode+'.lean',report=logs[mode].slice(ix[mode],ix[mode]+2).join('\n')+'\n';ix[mode]+=2;
 assert.equal(report,JSON.stringify(pr.raw)+'\n\''+x.plannedBridge+'\' does not depend on any axioms\n');
 const c={evidence_path:prev+'evidence.json',task_path:prev+'task.json',proof_path:prev+'proof.json',replay_path:prev+'Replay.lean',task_sha256:r.sha256.task,proof_sha256:r.sha256.proof,replay_sha256:r.sha256.replay,zero_axiom_declarations:r.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:{theorem:x.plannedBridge,comparison_path:bridge,comparison_sha256:sha(out(bridge)),fresh_import_path:fresh,fresh_import_sha256:sha(out(fresh)),kernel:true,fresh_import:true,axioms:[],additional_premises:[],source_type_axioms:pr.raw,fresh_check_kind:normalized?'kernel_defeq_typed_let':'raw_source_declaration'}};
 const e={source:x.source,sourceKind:'theorem',mathlibTypeAxioms:pr.raw,encodingRoute:'PA-signed-order-gap-finite-discrete-exclusion-and-plateau',arithmeticStatement:'Full original discrete-gap exclusion, strict step growth or bounded plateau/stabilization via actual PA-certified signed cross-sum gap witness, with original arbitrary supplied preorder/function where applicable and complete hypotheses retained.',bridge:x.plannedBridge,bridgeFile:bridge,bridgeSHA256:sha(out(bridge)),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:deps,paCertificate:c};
 if(normalized){const ty=normalizedTypeForDeclaration(cmp,x.plannedBridge),reportPath=base+'host/ExactImport-'+x.source+'.log';write(reportPath,report);Object.assign(e,{normalized:true,normalizedType:ty});Object.assign(c.exact_import,{normalized:true,normalized_type:ty,fresh_import_report_path:reportPath,fresh_import_report_sha256:sha(report)});}
 auditExactMode(e,cmp,out(fresh).toString(),normalized?report:undefined);entries.push(e);
}
assert.equal(ix.direct,logs.direct.length);assert.equal(ix.normalized,logs.normalized.length);
write(base+'entries.json',JSON.stringify(entries,null,2)+'\n');write(base+'ledger.json',JSON.stringify({mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n');console.log('strict exact7 PASS',sha(out(base+'entries.json')));
