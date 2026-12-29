import fs from 'node:fs';
import path from 'node:path';
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {fileURLToPath} from 'node:url';
import {auditExactMode,normalizedTypeForDeclaration} from '../../../tools/scope-coverage.mjs';
import {loadStorage} from '../../../tools/artifact-storage.mjs';
import {loadCatalog} from '../../catalog.mjs';
const root=fileURLToPath(new URL('../../../',import.meta.url)),base='survey/cloud-signed-scalar-relseries-next64/';
const bytes=p=>fs.readFileSync(path.join(root,p)),read=p=>bytes(p).toString('utf8').replaceAll('\r\n','\n'),sha=x=>createHash('sha256').update(x).digest('hex'),json=p=>JSON.parse(read(p)),local=p=>base+p;
const first=p=>{const x=json(p);return Array.isArray(x)?x[0]:x.entries[0]};
const scalar=first('survey/cloud-modeq-scalar-exact/entries-GroupedFreshRaw.json');
const order=first('survey/cloud-monotone-residual-exact/entries.json');
const dep=p=>({path:p,sha256:sha(read(p)),axioms:[]});
const scalarDeps=scalar.bridgeDependencies;
const cast=dep('survey/cloud-signed-power-exact-int_cast_npow/evidence/IntCastArithmeticPort.lean');
const orderDeps=order.bridgeDependencies;
const orderFull=[...orderDeps,dep(order.bridgeFile)];
for(const [prior,deps] of [[scalar,scalarDeps],[order,orderFull]]){
 for(const d of deps)assert.equal(sha(read(d.path)),d.sha256);
 const c=prior.paCertificate;
 assert.equal(sha(read(c.task_path)),c.task_sha256);
 assert.equal(sha(loadStorage(root).bytes(c.proof_path,c.proof_sha256)),c.proof_sha256);
 assert.equal(sha(read(c.replay_path)),c.replay_sha256);
}
const p=stem=>local('power/'+stem+'.lean'),s=stem=>local('series/'+stem+'.lean');
const D0=scalarDeps,D1=[...D0,cast,dep(p('GroupPowerBasicDraft'))],
 D2=[...D1,dep(p('GroupPowerSignedAddPort'))],
 D3=[...D2,dep(p('GroupPowerFiniteTail'))],
 D4=[...D3,dep(p('GroupPowerAdditiveDual')),dep(scalar.bridgeFile),
   dep('survey/cloud-modeq-witness-next62/host/ModEqCancelDraft.lean'),
   dep('survey/cloud-modeq-witness-next62/host/ModEqSignedDraft.lean')],
 D5=[...D4,dep(p('SignedModEqScalePort'))];
const result=[];
function add({source,dst,bridge,check,report,raw,deps,prior,route}){
 const cmp=read(bridge),fresh=read(check),log=read(report),normalized=raw.length>0;
 const line="'"+dst+"' does not depend on any axioms\n";
 assert.ok(log.includes(JSON.stringify(raw)+'\n'+line),source+' missing actual fresh report');
 if(normalized)assert.equal(log,JSON.stringify(raw)+'\n'+line,source+' individual fresh report mismatch');
 const normalizedType=normalized?normalizedTypeForDeclaration(cmp,dst):undefined;
 const exact_import={theorem:dst,comparison_path:bridge,comparison_sha256:sha(cmp),fresh_import_path:check,fresh_import_sha256:sha(fresh),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized,source_type_axioms:raw,fresh_check_kind:normalized?'kernel_defeq_typed_let':'raw_source_declaration',...(normalized?{normalized_type:normalizedType,fresh_import_report_path:report,fresh_import_report_sha256:sha(log)}:{})};
 const entry={source,sourceKind:'theorem',encodingRoute:route,mathlibTypeAxioms:raw,normalized,...(normalized?{normalizedType}:{}),arithmeticStatement:prior.arithmeticStatement,bridge:dst,bridgeFile:bridge,bridgeSHA256:sha(cmp),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:deps,paCertificate:{...prior.paCertificate,exact_import}};
 auditExactMode(entry,cmp,fresh,normalized?log:undefined);
 result.push(entry);
}
const groups=[
 ['GroupPowerBasic','GroupPowerBasicDraft','CloudGroupPowerBasic',[0,1,2,3,4,5],'direct',D0,'pa-finite-natural-and-signed-power-structural-transport'],
 ['GroupPowerSignedAdd','GroupPowerSignedAddPort','CloudGroupPowerSignedAdd',[0,1,3,9],'SignedAdd-direct',D1,'pa-natural-gap-and-signed-power-add-sub'],
 ['GroupPowerFiniteTail','GroupPowerFiniteTail','CloudGroupPowerFiniteTail',[0,2,3,4,6,7],'FiniteTail-direct',D2,'pa-finite-signed-power-and-scalar-induction'],
 ['GroupPowerAdditiveDual','GroupPowerAdditiveDual','CloudGroupPowerAdditiveDual',[0,1,2,7,10,11,12],'AdditiveDual-direct',D3,'pa-signed-scalar-operation-preserving-clean-native-tag'],
 ['SignedModEqScale','SignedModEqScalePort','CloudSignedModEqScale',[],'SignedModEqScale-direct',D4,'pa-signed-scalar-witness-congruence-and-cancellation'],
 ['SignedModEqCases','SignedModEqCasesPort','CloudSignedModEqCases',[],'SignedModEqCases-direct',D5,'pa-quotient-remainder-signed-modulus-witness-cases']
];
for(const [map,bridge,ns,norm,direct,deps,route] of groups){
 for(const [i,[source,d]] of json(local('power/'+map+'Map.json')).entries()){
   const raw=norm.includes(i)?['propext']:[],stem=raw.length?'Fresh-'+d:'Fresh-'+direct;
   add({source,dst:'Peanlib.'+ns+'.'+d,bridge:p(bridge),check:p(stem),report:local('power/'+stem+'.stock.log'),raw,deps,prior:scalar,route});
 }
}
for(const [i,[source,d]] of json(local('series/RelSeriesIndexMap.json')).entries()){
 const raw=i?['propext','Classical.choice','Quot.sound']:[];
 add({source,dst:'Peanlib.CloudRelSeriesIndex.'+d,bridge:s('RelSeriesIndexPort'),check:s('Fresh-'+d),report:local('series/Fresh-'+d+'.stock.log'),raw,deps:orderDeps,prior:order,route:'pa-finite-index-predecessor-and-drop-boundary-offset'});
}
for(const [i,[source,d]] of json(local('series/LTSeriesGapMap.json')).entries()){
 add({source,dst:'Peanlib.CloudLTSeriesGap.'+d,bridge:s('LTSeriesGapPort'),check:s('Fresh-'+d),report:local('series/Fresh-'+d+'.stock.log'),raw:i?['propext']:[],deps:[...orderFull,dep(s('RelSeriesIndexPort'))],prior:order,route:'pa-finite-increasing-series-natural-and-signed-gap'});
}
assert.equal(result.length,63);assert.equal(new Set(result.map(e=>e.source)).size,63);
const indexedNames=new Set();for(const f of loadCatalog().files.values())for(const d of f.decls)if(d[2]==='t')indexedNames.add(d[0]);
const indexed=result.filter(e=>indexedNames.has(e.source)),unindexed=result.filter(e=>!indexedNames.has(e.source));
assert.equal(indexed.length,45);assert.equal(unindexed.length,18);
const unindexedOut={status:'checked_original_source_type_not_in_pinned_v2_inventory_no_coverage_credit',count:unindexed.length,entries:unindexed};
if(process.argv.includes('--write')){
 fs.writeFileSync(path.join(root,base+'entries.json'),JSON.stringify(indexed,null,2)+'\n');
 fs.writeFileSync(path.join(root,base+'unindexed-exact.json'),JSON.stringify(unindexedOut,null,2)+'\n');
}else{
 assert.deepEqual(json(base+'entries.json'),indexed);
 assert.deepEqual(json(base+'unindexed-exact.json'),unindexedOut);
}
console.log(indexed.length+' indexed exact and '+unindexed.length+' separately verified unindexed exact source records independently reproduced.');
