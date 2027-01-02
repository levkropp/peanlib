import fs from 'node:fs';import path from 'node:path';import assert from 'node:assert/strict';import {createHash} from 'node:crypto';import {fileURLToPath,pathToFileURL} from 'node:url';
const root=process.cwd(),packet=fileURLToPath(new URL('../',import.meta.url)),base='survey/cloud-native-pell-diophantine-exact/';
const {auditExactMode,normalizedTypeForDeclaration}=await import(pathToFileURL(path.join(root,'tools/scope-coverage.mjs')));
const {loadStorage}=await import(pathToFileURL(path.join(root,'tools/artifact-storage.mjs')));
const {loadCatalog}=await import(pathToFileURL(path.join(root,'survey/catalog.mjs')));
const read=p=>fs.readFileSync(path.join(root,p),'utf8').replaceAll('\r\n','\n');
const sha=b=>createHash('sha256').update(b).digest('hex'),json=p=>JSON.parse(read(p));
const local=p=>fs.readFileSync(path.join(packet,p),'utf8').replaceAll('\r\n','\n');
const get=n=>{for(const sh of json('sources/scope-evidence.json').shards)for(const e of json(sh.path))if(e.source===n)return e;throw Error(n)};
const square=get('Int.natAbs_eq_iff_mul_self_eq').paCertificate,
  mat=get('Pell.matiyasevic').paCertificate,pow=get('Pell.eq_pow_of_pell').paCertificate,
  signed=get('Int.cast_npow').paCertificate;
const store=loadStorage(root);
function ref(c){
 const r=json(c.evidence_path);
 assert.equal(sha(read(c.task_path)),r.sha256.task);
 assert.equal(sha(store.bytes(c.proof_path,r.sha256.proof)),r.sha256.proof);
 assert.equal(sha(read(c.replay_path)),r.sha256.replay);
 return {evidence_path:c.evidence_path,task_path:c.task_path,proof_path:c.proof_path,replay_path:c.replay_path,sha256:r.sha256}
}
const sqRef=ref(square),matRef=ref(mat),powRef=ref(pow),splitRef=ref(signed);
for(const x of JSON.parse(local('namespace-isolation.json'))){
 assert.equal(sha(read(x.canonical_path)),x.canonical_sha256);
 assert.equal(sha(local(x.isolated_name)),x.isolated_sha256);
 const rename=x.namespace_substitution;
 const re=new RegExp('\\b(?:'+Object.keys(rename).sort((a,b)=>b.length-a.length).join('|')+')\\b','g');
 assert.equal(read(x.canonical_path).replace(re,k=>rename[k]),local(x.isolated_name));
}
const logcheck=(c,mod)=>{const r=json(c.evidence_path);for(const n of r.zeroAxiomDeclarations)assert.ok(local(mod+'.log').includes("'"+n.replace(/^Replay\./,mod+'.')+"' does not depend on any axioms"))};
logcheck(mat,'PellMatReplay');logcheck(pow,'PellPowReplay');
const deps=[
 {path:square.replay_path,sha256:square.replay_sha256,axioms:[]},
 ...['survey/cloud-native-diophantine-quotrem-exact/QuotRemReplay.lean','survey/cloud-signed-power-exact-int_cast_npow/evidence/GraphHost.lean'].map(path=>({path,sha256:sha(read(path)),axioms:[]})),
 ...JSON.parse(local('namespace-isolation.json')).map(x=>({path:base+x.isolated_name,sha256:x.isolated_sha256,axioms:[]}))
];
const selected=JSON.parse(local('approved.json')),mainModule='PellPowerDiophPort.lean';
const names=new Set();for(const file of loadCatalog().files.values())for(const d of file.decls)if(d[2]==='t')names.add(d[0]);
const canonical=new Set(json('sources/comparisons.json').declarations.map(e=>e.name));
for(const sh of json('sources/scope-evidence.json').shards)for(const e of json(sh.path))if(e.paCertificate?.exact_import)canonical.add(e.source);
const out=[];
for(const row of selected){
 const {source,bridge:dst,rawTypeAxioms:raw,finalFile:f,finalLog:l}=row;
 assert.ok(names.has(source)&&!canonical.has(source),source);assert.equal(row.actualGatePass,true);assert.equal(row.returncode,0);
 const sourceText=local(mainModule),sourcePath=base+mainModule;
 const fresh=local(f),log=local(l),normalized=raw.length>0;
 assert.equal(sha(log),row.logSHA256);
 if(normalized)assert.ok(raw.every(a=>a==='propext'||a==='Quot.sound'));else assert.deepEqual(raw,[]);
 assert.equal(log,JSON.stringify(raw)+'\n'+"'"+dst+"' does not depend on any axioms\n"+(normalized?'':"'"+dst+"FreshRaw' does not depend on any axioms\n"));
 const normalizedType=normalized?normalizedTypeForDeclaration(sourceText,dst):undefined;
 const exact_import={theorem:dst,comparison_path:sourcePath,comparison_sha256:sha(sourceText),fresh_import_path:base+f,fresh_import_sha256:sha(fresh),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized,source_type_axioms:raw,fresh_check_kind:normalized?'kernel_defeq_typed_let':'raw_source_declaration',...(normalized?{normalized_type:normalizedType,fresh_import_report_path:base+l,fresh_import_report_sha256:sha(log)}:{})};
 const c={...(source==='Dioph.pow_dioph'?pow:mat)};
 delete c.exact_import;delete c.supporting_pa_certificates;
 c.supporting_pa_certificates=[sqRef,splitRef,...(source==='Dioph.pow_dioph'?[matRef]:[])];
 const e={source,sourceKind:'theorem',encodingRoute:'pa-pell-native-diophantine-powers',mathlibTypeAxioms:raw,normalized,...(normalized?{normalizedType}:{}),arithmeticStatement:'Existing independently checked ordinary PA Matiyasevich Pell-characterization and power-characterization proof roots are composed with the certified polynomial square equality, quotient/remainder uniqueness and structural Diophantine witness constructions. Explicit finite witness tuples establish the native Pell relation, partial Pell coordinate function, and general exponentiation closure without any original Mathlib source proof or host axioms.',bridge:dst,bridgeFile:sourcePath,bridgeSHA256:sha(sourceText),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:deps,paCertificate:{...c,exact_import}};
 auditExactMode(e,sourceText,fresh,normalized?log:undefined);out.push(e);
}
assert.equal(new Set(out.map(e=>e.source)).size,out.length);assert.equal(out.length,3);
if(process.argv.includes('--write'))fs.writeFileSync(path.join(packet,'entries.json'),JSON.stringify(out,null,2)+'\n');
else assert.deepEqual(JSON.parse(local('entries.json')),out);
console.log(out.length+' exact native Pell/Diophantine power records independently reproduced; no source coverage mutation.');
