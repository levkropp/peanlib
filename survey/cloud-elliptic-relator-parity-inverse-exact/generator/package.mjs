import fs from 'node:fs';import path from 'node:path';import assert from 'node:assert/strict';import {createHash} from 'node:crypto';import {fileURLToPath,pathToFileURL} from 'node:url';
const root=process.cwd(),packet=fileURLToPath(new URL('../',import.meta.url)),base='survey/cloud-elliptic-relator-parity-inverse-exact/';
const read=p=>fs.readFileSync(path.join(root,p),'utf8').replaceAll('\r\n','\n'),local=p=>fs.readFileSync(path.join(packet,p),'utf8').replaceAll('\r\n','\n'),sha=b=>createHash('sha256').update(b).digest('hex'),json=p=>JSON.parse(read(p));
const {loadStorage}=await import(pathToFileURL(path.join(root,'tools/artifact-storage.mjs'))),{auditExactMode,normalizedTypeForDeclaration}=await import(pathToFileURL(path.join(root,'tools/scope-coverage.mjs'))),{loadCatalog}=await import(pathToFileURL(path.join(root,'survey/catalog.mjs')));
const s=JSON.parse(local('spec.json')),store=loadStorage(root);
function loadReceipt(base){
 const c={evidence_path:base+'/evidence.json',task_path:base+'/task.json',proof_path:base+'/proof.json',replay_path:base+'/Replay.lean'};
 const receipt=json(c.evidence_path);
 assert.equal(receipt.theory,'pa');assert.ok(receipt.verification.ok&&receipt.verification.kernel);
 for(const k of ['task','proof','replay']) c[k+'_sha256']=receipt.sha256[k];
 assert.equal(sha(read(c.task_path)),c.task_sha256);assert.equal(sha(store.bytes(c.proof_path,c.proof_sha256)),c.proof_sha256);assert.equal(sha(read(c.replay_path)),c.replay_sha256);
 const logs={'survey/cloud-elliptic-atom-exact/evidence/index-receipt':'AtomIndexReplay','survey/cloud-elliptic-atom-exact/evidence/half-receipt':'HalfReplay','survey/cloud-zsqrtd-domain-exact/evidence/add-receipt':'Replay','survey/cloud-zsqrtd-domain-exact/evidence/mul-core-receipt':'MulReplay'};
 for(const n of receipt.zeroAxiomDeclarations)assert.ok(local(logs[base]+'.log').includes("'"+n.replace('Replay.',logs[base]+'.')+"' does not depend on any axioms\n"));
 return {c,receipt};
}
const names=new Set();for(const f of loadCatalog().files.values())for(const d of f.decls)if(d[2]==='t')names.add(d[0]);
const can=new Set(json('sources/comparisons.json').declarations.map(e=>e.name));for(const sh of json('sources/scope-evidence.json').shards)for(const e of json(sh.path))if(e.paCertificate?.exact_import)can.add(e.source);
const deps=s.dependencies.map(d=>({path:d,sha256:sha(read(d)),axioms:[]}));
const out=s.rows.map(row=>{
 assert.ok(names.has(row.source)&&!can.has(row.source),row.source);
 const {c,receipt}=loadReceipt(row.receiptBase);const supports=row.supports.map(b=>{const {c,receipt}=loadReceipt(b);return {...c,sha256:receipt.sha256}});
 const dst=row.bridge,raw=row.rawTypeAxioms,src=local(s.host),gate=local(row.gate),log=local(row.log),srcPath=base+s.host;
 assert.equal(log,JSON.stringify(raw)+"\n'"+dst+"' does not depend on any axioms\n"+(raw.length?"":"'"+dst+"FreshRaw' does not depend on any axioms\n"));
 assert.ok(gate.includes('`'+row.source)&&gate.includes('`'+dst));
 const normalized=raw.length>0,normalizedType=normalized?normalizedTypeForDeclaration(src,dst):undefined;
 const exact_import={theorem:dst,comparison_path:srcPath,comparison_sha256:sha(src),fresh_import_path:base+row.gate,fresh_import_sha256:sha(gate),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized,source_type_axioms:raw,fresh_check_kind:normalized?'kernel_defeq_typed_let':'raw_source_declaration',...(normalized?{normalized_type:normalizedType,fresh_import_report_path:base+row.log,fresh_import_report_sha256:sha(log)}:{})};
 const e={source:row.source,sourceKind:'theorem',encodingRoute:s.encodingRoute,arithmeticStatement:s.arithmeticStatement,mathlibTypeAxioms:raw,normalized,...(normalized?{normalizedType}:{}),bridge:dst,bridgeFile:srcPath,bridgeSHA256:sha(src),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:deps,paCertificate:{...c,supporting_pa_certificates:supports,zero_axiom_declarations:receipt.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import}};
 auditExactMode(e,src,gate,normalized?log:undefined);return e;
});
assert.equal(out.length,new Set(out.map(e=>e.source)).size);assert.equal(out.length,2);
if(process.argv.includes('--write'))fs.writeFileSync(path.join(packet,'entries.json'),JSON.stringify(out,null,2)+'\n');else assert.deepEqual(JSON.parse(local('entries.json')),out);
console.log('Two exact inverse/average elliptic relator source records reproduced; no coverage mutation.');
