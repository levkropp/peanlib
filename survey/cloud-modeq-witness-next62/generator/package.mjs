import fs from 'node:fs';
import path from 'node:path';
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {fileURLToPath} from 'node:url';
import {auditExactMode} from '../../../tools/scope-coverage.mjs';
import {loadStorage} from '../../../tools/artifact-storage.mjs';
const root=fileURLToPath(new URL('../../../',import.meta.url)),base='survey/cloud-modeq-witness-next62/',old='survey/cloud-modeq-scalar-exact/';
const bytes=p=>fs.readFileSync(path.join(root,p)),read=p=>bytes(p).toString('utf8'),sha=x=>createHash('sha256').update(x).digest('hex'),json=p=>JSON.parse(read(p)),host=p=>base+'host/'+p;
const prior=json(old+'entries-GroupedFreshRaw.json').entries[0],c=prior.paCertificate;
for(const d of prior.bridgeDependencies)assert.equal(sha(bytes(d.path)),d.sha256);
assert.equal(sha(bytes(prior.bridgeFile)),prior.bridgeSHA256);
assert.equal(sha(bytes(c.task_path)),c.task_sha256);
assert.equal(sha(loadStorage(root).bytes(c.proof_path,c.proof_sha256)),c.proof_sha256);
assert.equal(sha(bytes(c.replay_path)),c.replay_sha256);
const deps=[...prior.bridgeDependencies,{path:prior.bridgeFile,sha256:prior.bridgeSHA256,axioms:[]}],stems=['ModEqCancel','ModEqMap','ModEqSigned','ModEqSignedTransforms','ModEqSignedTail'];
const result=[],newDeps={},needed={ModEqCancel:[],ModEqMap:['ModEqCancel'],ModEqSigned:['ModEqCancel'],ModEqSignedTransforms:['ModEqCancel','ModEqSigned'],ModEqSignedTail:['ModEqCancel','ModEqSigned','ModEqSignedTransforms']};
for(const stem of stems){
 const b=host(stem==='ModEqSignedTransforms'||stem==='ModEqSignedTail'?stem+'.lean':stem+'Draft.lean');
 const f=host(stem+'Fresh.lean'),rep=host(stem+'Fresh.stock.log'),cmp=read(b),check=read(f),rpt=read(rep);
 const rows=[...check.matchAll(/let source := `([^\n]+)\n  let proof := `([^\n]+)\n/g)].map(m=>[m[1],m[2]]);
 assert.equal(rpt.trim().split('\n').length,rows.length*2,stem+' incomplete grouped report');
 for(const [i,[source,dst]] of rows.entries()){
  assert.equal(rpt.trim().split('\n')[2*i],'[]');
  assert.equal(rpt.trim().split('\n')[2*i+1],"'"+dst+"' does not depend on any axioms");
  const exact_import={theorem:dst,comparison_path:b,comparison_sha256:sha(bytes(b)),fresh_import_path:f,fresh_import_sha256:sha(bytes(f)),kernel:true,fresh_import:true,axioms:[],additional_premises:[],source_type_axioms:[],fresh_check_kind:'raw_source_declaration'};
  const e={source,sourceKind:'theorem',encodingRoute:'pa-finite-natural-signed-scalar-modeq-witness-transport',mathlibTypeAxioms:[],arithmeticStatement:prior.arithmeticStatement,bridge:dst,bridgeFile:b,bridgeSHA256:sha(bytes(b)),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:[...deps,...needed[stem].map(k=>newDeps[k])],paCertificate:{...c,exact_import}};
  auditExactMode(e,cmp,check);result.push(e);
 }
 // Record precisely the transitive source import chain, not unrelated modules.
 newDeps[stem]={path:b,sha256:sha(bytes(b)),axioms:[]};
}
assert.equal(result.length,44);assert.equal(new Set(result.map(e=>e.source)).size,44);
const out={schemaVersion:1,mathlibRevision:json(old+'entries-GroupedFreshRaw.json').mathlibRevision,leanVersion:'4.33.1',entries:result};
if(process.argv.includes('--write'))fs.writeFileSync(path.join(root,base+'entries.json'),JSON.stringify(out,null,2)+'\n');else assert.deepEqual(json(base+'entries.json'),out);
console.log(result.length+' exact modular witness source records independently reproduced.');
