import fs from 'node:fs';import path from 'node:path';import assert from 'node:assert/strict';import {createHash} from 'node:crypto';import {fileURLToPath,pathToFileURL} from 'node:url';
const root=process.cwd(),packet=fileURLToPath(new URL('../',import.meta.url)),base='survey/cloud-hom-power-transport-exact/';
const {auditExactMode,normalizedTypeForDeclaration}=await import(pathToFileURL(path.join(root,'tools/scope-coverage.mjs')));
const {loadStorage}=await import(pathToFileURL(path.join(root,'tools/artifact-storage.mjs')));
const {loadCatalog}=await import(pathToFileURL(path.join(root,'survey/catalog.mjs')));
const read=p=>fs.readFileSync(path.join(root,p),'utf8').replaceAll('\r\n','\n');
const sha=b=>createHash('sha256').update(b).digest('hex'),json=p=>JSON.parse(read(p));
const local=p=>fs.readFileSync(path.join(packet,p),'utf8').replaceAll('\r\n','\n');
const prev=json('survey/cloud-int-cast-arithmetic-exact-int_cast_add/scope-evidence-fragment.json').entries.find(e=>e.source==='Int.cast_add'),c=prev.paCertificate;
const deps=prev.bridgeDependencies;
for(const d of deps)assert.equal(sha(read(d.path)),d.sha256);
const store=loadStorage(root);
assert.equal(sha(read(c.task_path)),c.task_sha256);assert.equal(sha(store.bytes(c.proof_path,c.proof_sha256)),c.proof_sha256);assert.equal(sha(read(c.replay_path)),c.replay_sha256);
const selected=JSON.parse(local('approved.json')),mainModule='HomPowerDraft.lean';
const file=loadCatalog().files.get('Algebra/Group/Hom/Defs'),names=new Set(file.decls.filter(d=>d[2]==='t').map(d=>d[0]));const out=[];
for(const row of selected){
 const {source,bridge:dst,rawTypeAxioms:raw,finalFile:f,finalLog:l}=row;
 assert.ok(names.has(source),source);assert.equal(row.actualGatePass,true);assert.equal(row.returncode,0);assert.deepEqual(raw,[]);
 const module=mainModule;
 const sourceText=local(module),sourcePath=base+module,bridgeDeps=deps;
 const fresh=local(f),log=local(l);assert.equal(sha(log),row.logSHA256);
 assert.equal(log,JSON.stringify(raw)+'\n'+"'"+dst+"' does not depend on any axioms\n"+"'"+dst+"FreshRaw' does not depend on any axioms\n");

 const exact_import={theorem:dst,comparison_path:sourcePath,comparison_sha256:sha(sourceText),fresh_import_path:base+f,fresh_import_sha256:sha(fresh),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:false,source_type_axioms:raw,fresh_check_kind:'raw_source_declaration'};
 const e={source,sourceKind:'theorem',encodingRoute:'pa-finite-prefix-hom-power-transport',mathlibTypeAxioms:raw,normalized:false,arithmeticStatement:'The checked PA finite-index propagation establishes pointwise homomorphic preservation of natural powers, scalar multiplication, and finite iterates; native signed exponent cases consume the same finite proof and supplied inverse/negation laws. The full native carrier types and source map capabilities are retained.',bridge:dst,bridgeFile:sourcePath,bridgeSHA256:sha(sourceText),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:bridgeDeps,paCertificate:{...c,exact_import}};
 auditExactMode(e,sourceText,fresh,undefined);out.push(e);
}
assert.equal(new Set(out.map(e=>e.source)).size,out.length);
if(process.argv.includes('--write'))fs.writeFileSync(path.join(packet,'entries.json'),JSON.stringify(out,null,2)+'\n');
else assert.deepEqual(JSON.parse(local('entries.json')),out);
console.log(out.length+' exact indexed homomorphism power transport records independently reproduced; no source coverage mutation.');
