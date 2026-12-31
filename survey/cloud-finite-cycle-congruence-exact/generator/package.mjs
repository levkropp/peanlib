import fs from 'node:fs';import path from 'node:path';import assert from 'node:assert/strict';import {createHash} from 'node:crypto';import {fileURLToPath,pathToFileURL} from 'node:url';
const root=process.cwd(),packet=fileURLToPath(new URL('../',import.meta.url)),base='survey/cloud-finite-cycle-congruence-exact/';
const {auditExactMode,normalizedTypeForDeclaration}=await import(pathToFileURL(path.join(root,'tools/scope-coverage.mjs')));
const {loadStorage}=await import(pathToFileURL(path.join(root,'tools/artifact-storage.mjs')));
const {loadCatalog}=await import(pathToFileURL(path.join(root,'survey/catalog.mjs')));
const read=p=>fs.readFileSync(path.join(root,p),'utf8').replaceAll('\r\n','\n');
const sha=b=>createHash('sha256').update(b).digest('hex'),json=p=>JSON.parse(read(p));
const local=p=>fs.readFileSync(path.join(packet,p),'utf8').replaceAll('\r\n','\n');
const prev=json('survey/cloud-pow-order-exact/entries.json').find(e=>e.source==='Left.one_le_pow_of_le'),c=prev.paCertificate;
const support=[{"path":"survey/cloud-finite-order-witness-exact/FiniteOrderPort.lean","sha256":"679680bc2b2b8d501d4e372d4133440c6db6c6b483d09c979831c4d5f1bf55f5","axioms":[]},{"path":"survey/cloud-finite-order-transport-exact/FiniteTransportPort.lean","sha256":"868f69ebd400406bb7ca9cdfa656c7c4a9ce2fdf813cdee961d425c603e1b47d","axioms":[]}];
const deps=[...prev.bridgeDependencies,...support];
for(const d of deps){const b=fs.existsSync(path.join(root,d.path))?read(d.path):support.some(s=>s.path===d.path)?local("../"+d.path.slice("survey/".length)):read(d.path);assert.equal(sha(b),d.sha256);}
const store=loadStorage(root);
assert.equal(sha(read(c.task_path)),c.task_sha256);assert.equal(sha(store.bytes(c.proof_path,c.proof_sha256)),c.proof_sha256);assert.equal(sha(read(c.replay_path)),c.replay_sha256);
const selected=JSON.parse(local('approved.json')),mainModule='CyclePort.lean';
const names=new Set();for(const file of loadCatalog().files.values())for(const d of file.decls)if(d[2]==='t')names.add(d[0]);
const out=[];
for(const row of selected){
 const {source,bridge:dst,rawTypeAxioms:raw,finalFile:f,finalLog:l}=row;
 assert.ok(names.has(source),source);assert.equal(row.actualGatePass,true);assert.equal(row.returncode,0);
 const sourceText=local(mainModule),sourcePath=base+mainModule;
 const fresh=local(f),log=local(l),normalized=raw.length>0;
 assert.equal(sha(log),row.logSHA256);
 if(normalized)assert.ok(raw.every(a=>a==='propext'||a==='Quot.sound'));else assert.deepEqual(raw,[]);
 assert.equal(log,JSON.stringify(raw)+'\n'+"'"+dst+"' does not depend on any axioms\n"+(normalized?'':"'"+dst+"FreshRaw' does not depend on any axioms\n"));
 const normalizedType=normalized?normalizedTypeForDeclaration(sourceText,dst):undefined;
 const exact_import={theorem:dst,comparison_path:sourcePath,comparison_sha256:sha(sourceText),fresh_import_path:base+f,fresh_import_sha256:sha(fresh),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized,source_type_axioms:raw,fresh_check_kind:normalized?'kernel_defeq_typed_let':'raw_source_declaration',...(normalized?{normalized_type:normalizedType,fresh_import_report_path:base+l,fresh_import_report_sha256:sha(log)}:{})};
 const e={source,sourceKind:'theorem',encodingRoute:'pa-finite-cycle-division-remainder',mathlibTypeAxioms:raw,normalized,...(normalized?{normalizedType}:{}),arithmeticStatement:'PA finite predecessor propagation establishes natural exponent recurrences and positive difference witnesses. Native bounded Euclidean division/modulo fuel recursion gives the exact remainder identity and zero-modulus case; powers or additive scalar multiples with equal remainders agree when the period is a true identity. Left and right cancellation give injectivity exactly when no positive period exists. Inverses and negatives transport finite-order witnesses using direct group scalar/one projections without axiom-bearing nominal division-class transport. Full source hypotheses retained, no classical orderOf minimum.',bridge:dst,bridgeFile:sourcePath,bridgeSHA256:sha(sourceText),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:deps,paCertificate:{...c,exact_import}};
 auditExactMode(e,sourceText,fresh,normalized?log:undefined);out.push(e);
}
assert.equal(new Set(out.map(e=>e.source)).size,out.length);assert.equal(out.length,11);
if(process.argv.includes('--write'))fs.writeFileSync(path.join(packet,'entries.json'),JSON.stringify(out,null,2)+'\n');
else assert.deepEqual(JSON.parse(local('entries.json')),out);
console.log(out.length+' exact indexed finite-cycle congruence records independently reproduced; no source coverage mutation.');
