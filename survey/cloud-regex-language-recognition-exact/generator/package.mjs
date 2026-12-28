import fs from 'node:fs';import path from 'node:path';import assert from 'node:assert/strict';import {createHash} from 'node:crypto';import {pathToFileURL} from 'node:url';
const [root,outRoot]=process.argv.slice(2),base='survey/cloud-regex-language-recognition-exact/',prev='survey/cloud-int-cast-order-exact-int_cast_lt/evidence/';
const {auditExactMode,normalizedTypeForDeclaration}=await import(pathToFileURL(path.join(root,'tools/scope-coverage.mjs')).href);
const {loadStorage}=await import(pathToFileURL(path.join(root,'tools/artifact-storage.mjs')).href);
const {readScopeSnapshot}=await import(pathToFileURL(path.join(root,'tools/scope-ledger-storage.mjs')).href);
const sha=x=>createHash('sha256').update(x).digest('hex'),norm=b=>b.toString('utf8').replaceAll('\r\n','\n'),bytes=p=>fs.readFileSync(path.join(root,p)),out=p=>fs.readFileSync(path.join(outRoot,p)),json=b=>JSON.parse(b.toString('utf8')),write=(p,d)=>fs.writeFileSync(path.join(outRoot,p),d);
const r=json(bytes(prev+'evidence.json')),snapshot=readScopeSnapshot(root).ledger.entries;
assert.equal(sha(norm(bytes(prev+'task.json'))),r.sha256.task);assert.equal(sha(loadStorage(root).bytes(prev+'proof.json',r.sha256.proof)),r.sha256.proof);assert.equal(sha(norm(bytes(prev+'Replay.lean'))),r.sha256.replay);
const exact=new Set([...json(bytes('sources/comparisons.json')).declarations.map(x=>x.name),...snapshot.filter(e=>e.sourceKind==='theorem'&&e.paCertificate?.exact_import).map(e=>e.source)]);
const candidates=json(out(base+'generator/verified-candidates.json'));assert.equal(candidates.length,2);
const bridge=base+'host/RegexLanguageStandalone.lean',cmp=norm(out(bridge)),depPaths=[prev+'Replay.lean',prev+'GroupedPort.lean',prev+'CastMapPrimePort.lean'],deps=depPaths.map(path=>({path,sha256:sha(norm(bytes(path))),axioms:[]}));
const entries=[];let i=0,j=0;
for(const x of candidates){
 assert.ok(!exact.has(x.source));const normalized=x.rawAxioms.length>0,mode=normalized?'Normalized':'Raw',fresh=base+'host/FreshLanguage'+mode+'.lean';
 const log=norm(out(base+'host/FreshLanguage'+mode+'.log'));const k=normalized?j++:i++;
 const report=log.split('\n').slice(2*k,2*k+2).join('\n')+'\n';
 assert.equal(report,JSON.stringify(x.rawAxioms)+'\n\''+x.bridge+'\' does not depend on any axioms\n');
 const c={evidence_path:prev+'evidence.json',task_path:prev+'task.json',proof_path:prev+'proof.json',replay_path:prev+'Replay.lean',task_sha256:r.sha256.task,proof_sha256:r.sha256.proof,replay_sha256:r.sha256.replay,zero_axiom_declarations:r.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:{theorem:x.bridge,comparison_path:bridge,comparison_sha256:sha(cmp),fresh_import_path:fresh,fresh_import_sha256:sha(norm(out(fresh))),kernel:true,fresh_import:true,axioms:[],additional_premises:[],source_type_axioms:x.rawAxioms,fresh_check_kind:normalized?'kernel_defeq_typed_let':'raw_source_declaration'}};
 const e={source:x.source,sourceKind:'theorem',mathlibTypeAxioms:x.rawAxioms,encodingRoute:'checked-PA-finite-language-regex-recognition',arithmeticStatement:'PA checked finite propagation over segment counts and word lengths proves nonempty segmentation of any original finite language star witness, then complete recognition equivalence of the original finite regular-expression derivative algorithm through structural syntax recursion, actual checked concatenation and star segmentation. No global language equality; full supplied alphabet and decidable equality retained.',bridge:x.bridge,bridgeFile:bridge,bridgeSHA256:sha(cmp),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:deps,paCertificate:c};
 if(normalized){const ty=normalizedTypeForDeclaration(cmp,x.bridge),reportPath=base+'host/ExactImport-'+x.source+'.log';write(reportPath,report);e.normalized=true;e.normalizedType=ty;Object.assign(c.exact_import,{normalized:true,normalized_type:ty,fresh_import_report_path:reportPath,fresh_import_report_sha256:sha(report)});}
 auditExactMode(e,cmp,norm(out(fresh)),normalized?report:undefined);entries.push(e);
}
assert.equal(i,2);assert.equal(j,0);
write(base+'entries.json',JSON.stringify(entries,null,2)+'\n');write(base+'ledger.json',JSON.stringify({mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n');
write(base+'generator/support-digest-domains.json',JSON.stringify(depPaths.map(path=>({path,logicalSHA256:sha(norm(bytes(path))),rawSHA256:sha(bytes(path))})),null,2)+'\n');
console.log('strict exact2 PASS',sha(out(base+'entries.json')));
