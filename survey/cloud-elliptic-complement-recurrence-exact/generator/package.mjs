import fs from 'node:fs';import path from 'node:path';import assert from 'node:assert/strict';import {createHash} from 'node:crypto';import {fileURLToPath,pathToFileURL} from 'node:url';
const root=process.cwd(),packet=fileURLToPath(new URL('../',import.meta.url)),base='survey/cloud-elliptic-complement-recurrence-exact/',mapBase='survey/cloud-elliptic-map-recurrence-exact/',mapLocal=path.join(packet,'../cloud-elliptic-map-recurrence-exact/'),prior='survey/cloud-elliptic-prenorm-recurrence-exact/',priorLocal=path.join(packet,'../cloud-elliptic-prenorm-recurrence-exact/');
const read=p=>fs.readFileSync(path.join(root,p),'utf8').replaceAll('\r\n','\n'),local=p=>fs.readFileSync(path.join(packet,p),'utf8').replaceAll('\r\n','\n'),sha=b=>createHash('sha256').update(b).digest('hex'),json=p=>JSON.parse(read(p));
const {loadStorage}=await import(pathToFileURL(path.join(root,'tools/artifact-storage.mjs'))),{auditExactMode,normalizedTypeForDeclaration}=await import(pathToFileURL(path.join(root,'tools/scope-coverage.mjs'))),{loadCatalog}=await import(pathToFileURL(path.join(root,'survey/catalog.mjs')));
const store=loadStorage(root);const mlocal=p=>fs.readFileSync(path.join(mapLocal,p),'utf8').replaceAll('\r\n','\n');const plocal=p=>fs.readFileSync(path.join(priorLocal,p),'utf8').replaceAll('\r\n','\n');
function receipt(id){return {evidence_path:'evidence/'+id+'.json',task_path:'tasks/'+id+'.json',proof_path:'proofs/'+id+'.json',replay_path:'replays/'+id+'.lean'}}
function validate(p){const r=json(p.evidence_path);assert.equal(r.theory,'pa');assert.ok(r.verification.ok&&r.verification.kernel);assert.equal(sha(read(p.task_path)),r.sha256.task);assert.equal(sha(store.bytes(p.proof_path,r.sha256.proof)),r.sha256.proof);assert.equal(sha(read(p.replay_path)),r.sha256.replay);return r}
const c=receipt('nat_two_mul_div_two_of_even'),o=receipt('nat_two_mul_div_two_add_one_of_odd'),r=validate(c),or=validate(o);for(const k of ['task','proof','replay'])c[k+'_sha256']=r.sha256[k];
const ax=n=>"'"+n+"' does not depend on any axioms\n";let clone=read(o.replay_path);
for(const [a,b] of [['Replay','OddHalfReplay'],['Peanis','OddHalfKernel'],['PeanisMeta','OddHalfMeta']])clone=clone.replace(new RegExp('\\b'+a+'\\b','g'),b);
assert.equal(clone,plocal('OddHalfReplay.lean'));
for(const n of r.zeroAxiomDeclarations)assert.ok(plocal('Replay.log').includes(ax(n)));
for(const n of or.zeroAxiomDeclarations){assert.ok(plocal('CanonicalOddReplay.log').includes(ax(n)));assert.ok(plocal('OddHalfReplay.log').includes(ax(n.replace('Replay.','OddHalfReplay.'))))}
for(const n of ['evenModClean','cleanEvenDec','halfSplit','halfLe','halfLt','halfLift','stepCF','preNormCF','stepCongr','goCongr','fixStep'])assert.ok(plocal('CleanRec.log').includes(ax('Peanlib.EDSRec.'+n)));
assert.ok(plocal('CleanRec.log').includes("literal native preNormEDS' definition kernel equal\n"));
const names=new Set();for(const f of loadCatalog().files.values())for(const d of f.decls)if(d[2]==='t')names.add(d[0]);
const can=new Set(json('sources/comparisons.json').declarations.map(e=>e.name));for(const sh of json('sources/scope-evidence.json').shards)for(const e of json(sh.path))if(e.paCertificate?.exact_import)can.add(e.source);
const depPaths=[c.replay_path,o.replay_path,'survey/rat-padic-norm-basic-exact/prior/RatValReplay.lean','survey/rat-padic-norm-basic-exact/prior/GraphBridge.lean'];
const deps=[...depPaths.map(d=>({path:d,sha256:sha(read(d)),axioms:[]})),...['CleanRec.lean','OddHalfReplay.lean','RecurrencePort.lean'].map(d=>({path:prior+d,sha256:sha(plocal(d)),axioms:[]}))];
const axes=['propext','Classical.choice','Quot.sound'];
const rows=[["complEDS'_even",'exactComplEven','ComplRecPort.lean'],["complEDS'_odd",'exactComplOdd','ComplRecPort.lean'],["map_complEDS'",'exactMapComplRec','MapComplPort.lean'],["map_complEDS",'exactMapComplInt','MapComplPort.lean']];
const out=rows.map(([source,name,host],i)=>{
 assert.ok(names.has(source)&&!can.has(source),source);
 const dst='Peanlib.EDSRec.'+name,src=local(host),gateName='Final-Gate-0'+i+'.lean',logName='Final-Gate-0'+i+'.stock.log',gate=local(gateName),log=local(logName),srcPath=base+host,normalizedType=normalizedTypeForDeclaration(src,dst);
 assert.equal(log,JSON.stringify(axes)+'\n'+ax(dst));assert.ok(gate.includes('`'+source)&&gate.includes('`'+dst));
 const exact_import={theorem:dst,comparison_path:srcPath,comparison_sha256:sha(src),fresh_import_path:base+gateName,fresh_import_sha256:sha(gate),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:true,source_type_axioms:axes,fresh_check_kind:'kernel_defeq_typed_let',normalized_type:normalizedType,fresh_import_report_path:base+logName,fresh_import_report_sha256:sha(log)};
 const e={source,sourceKind:'theorem',encodingRoute:'pa-half-quotient-native-elliptic-complement-recursion',arithmeticStatement:'Complete original native complement recurrence and map laws, retaining arbitrary provided ring and where applicable homomorphism. Actual PA even and odd quotient receipts give original finite branch indices, finite pointwise fuel congruence and strong induction avoid function extensionality, exact signed parity and sign transport extend native definitions. No original recurrence or map proof or added premise.',mathlibTypeAxioms:axes,normalized:true,normalizedType,bridge:dst,bridgeFile:srcPath,bridgeSHA256:sha(src),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:[...deps,...['MapRecurrencePort.lean','MapIntPilot.lean','MapNormPort.lean'].map(d=>({path:mapBase+d,sha256:sha(mlocal(d)),axioms:[]})),...(host==='MapComplPort.lean'?[{path:base+'ComplRecPort.lean',sha256:sha(local('ComplRecPort.lean')),axioms:[]}]:[])],paCertificate:{...c,zero_axiom_declarations:r.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],supporting_pa_certificates:[{...o,sha256:or.sha256}],exact_import}};
 auditExactMode(e,src,gate,log);return e;
});
assert.equal(out.length,4);
if(process.argv.includes('--write'))fs.writeFileSync(path.join(packet,'entries.json'),JSON.stringify(out,null,2)+'\n');else assert.deepEqual(JSON.parse(local('entries.json')),out);
console.log('Four exact native complementary EDS source records independently reproduced; no coverage mutation.');
