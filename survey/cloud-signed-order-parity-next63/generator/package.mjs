import fs from 'node:fs';
import path from 'node:path';
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {fileURLToPath} from 'node:url';
import {auditExactMode,normalizedTypeForDeclaration} from '../../../tools/scope-coverage.mjs';
import {loadStorage} from '../../../tools/artifact-storage.mjs';
const root=fileURLToPath(new URL('../../../',import.meta.url)),base='survey/cloud-signed-order-parity-next63/';
const bytes=p=>fs.readFileSync(path.join(root,p)),read=p=>bytes(p).toString('utf8').replaceAll('\r\n','\n'),sha=x=>createHash('sha256').update(x).digest('hex'),json=p=>JSON.parse(read(p)),local=p=>base+p;
const first=p=>{const x=json(p);return Array.isArray(x)?x[0]:x.entries[0]};
const order=first('survey/cloud-monotone-residual-exact/entries.json');
const scalar=first('survey/cloud-modeq-scalar-exact/entries-GroupedFreshRaw.json');
const parity=first('survey/cloud-parity-transport-exact/entries-GroupedFreshRaw.json');
const dep=p=>({path:p,sha256:sha(read(p)),axioms:[]});
const od=[...order.bridgeDependencies,dep(order.bridgeFile)];
const pd=[...scalar.bridgeDependencies,dep('survey/cloud-signed-power-exact-int_cast_npow/evidence/IntCastArithmeticPort.lean')];
assert.equal(pd.at(-1).sha256,parity.bridgeDependencies.find(d=>d.path===pd.at(-1).path).sha256);
for(const [rootRec,deps] of [[order,od],[parity,pd]]){
 for(const d of deps) assert.equal(sha(read(d.path)),d.sha256);
 const c=rootRec.paCertificate;
 assert.equal(sha(read(c.task_path)),c.task_sha256);
 assert.equal(sha(loadStorage(root).bytes(c.proof_path,c.proof_sha256)),c.proof_sha256);
 assert.equal(sha(read(c.replay_path)),c.replay_sha256);
}
const result=[];
function add({source,dst,bridge,check,report,raw,deps,prior,route}){
 const cmp=read(bridge),fresh=read(check),log=read(report),normalized=raw.length>0;
 const line="'"+dst+"' does not depend on any axioms\n";
 assert.ok(log.includes(JSON.stringify(raw)+'\n'+line));
 if(normalized)assert.equal(log,JSON.stringify(raw)+'\n'+line);
 const normalizedType=normalized?normalizedTypeForDeclaration(cmp,dst):undefined;
 const exact_import={theorem:dst,comparison_path:bridge,comparison_sha256:sha(cmp),fresh_import_path:check,fresh_import_sha256:sha(fresh),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized,source_type_axioms:raw,fresh_check_kind:normalized?'kernel_defeq_typed_let':'raw_source_declaration',...(normalized?{normalized_type:normalizedType,fresh_import_report_path:report,fresh_import_report_sha256:sha(log)}:{})};
 const entry={source,sourceKind:'theorem',encodingRoute:route,mathlibTypeAxioms:raw,normalized,...(normalized?{normalizedType}:{}),arithmeticStatement:prior.arithmeticStatement,bridge:dst,bridgeFile:bridge,bridgeSHA256:sha(cmp),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:deps,paCertificate:{...prior.paCertificate,exact_import}};
 auditExactMode(entry,cmp,fresh,normalized?log:undefined);
 result.push(entry);
}
for(const [i,[s,d]] of json(local('group/GroupZPowMap.json')).entries()){
 const raw=(i<8||i>=12)?['propext']:[],stem=raw.length?'Fresh-'+d:'Fresh-direct';
 add({source:s,dst:'Peanlib.CloudOrderedZPow.'+d,bridge:local('group/GroupZPowPort.lean'),check:local('group/'+stem+'.lean'),report:local('group/'+stem+'.stock.log'),raw,deps:od,prior:order,route:'pa-signed-gap-finite-successor-power-order'});
}
for(const [i,[s,d]] of json(local('parity/SignedParityMap.json')).entries()){
 add({source:s,dst:'Peanlib.CloudSignedParity.'+d,bridge:local('parity/SignedParityPort.lean'),check:local('parity/Fresh-'+d+'.lean'),report:local('parity/Fresh-'+d+'.stock.log'),raw:i?['propext']:[],deps:pd,prior:parity,route:'pa-natural-doubling-and-signed-exponent-parity'});
}
for(const [i,[s,d]] of json(local('parity/NatParityExponentMap.json')).entries()){
 add({source:s,dst:'Peanlib.CloudNatParityExponent.'+d,bridge:local('parity/NatParityExponentPort.lean'),check:local('parity/Fresh-'+d+'.lean'),report:local('parity/Fresh-'+d+'.stock.log'),raw:i?['propext']:[],deps:[...pd,dep(local('parity/SignedParityPort.lean'))],prior:parity,route:'pa-finite-exponent-and-natural-parity-witness-induction'});
}
assert.equal(result.length,22);assert.equal(new Set(result.map(e=>e.source)).size,22);
if(process.argv.includes('--write'))fs.writeFileSync(path.join(root,base+'entries.json'),JSON.stringify(result,null,2)+'\n');else assert.deepEqual(json(base+'entries.json'),result);
console.log(result.length+' exact signed power order/parity source records independently reproduced.');
