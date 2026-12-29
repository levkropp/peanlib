import fs from 'node:fs';
import path from 'node:path';
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {fileURLToPath} from 'node:url';
import {auditExactMode,normalizedTypeForDeclaration} from '../../../tools/scope-coverage.mjs';
import {loadStorage} from '../../../tools/artifact-storage.mjs';
import {loadCatalog} from '../../catalog.mjs';
const root=fileURLToPath(new URL('../../../',import.meta.url)),base='survey/cloud-finite-witness-next68/';
const read=p=>fs.readFileSync(path.join(root,p),'utf8').replaceAll('\r\n','\n'),sha=x=>createHash('sha256').update(x).digest('hex'),json=p=>JSON.parse(read(p)),local=p=>base+p;
const dep=p=>({path:p,sha256:sha(read(p)),axioms:[]});
const storage=loadStorage(root);
const prev=json('survey/cloud-option-order-next67/entries.json');
const left=prev.find(e=>e.bridgeFile.endsWith('OptionExtendedMonotoneDraft.lean'));
const right=prev.find(e=>e.bridgeFile.endsWith('OptionExtendedOrderInstancesDraft.lean'));
const prod=json('survey/finite-data/prod-pair-graph/evidence-fragment.json').entries[0];
const baseDeps=[...left.bridgeDependencies,dep(left.bridgeFile),dep(right.bridgeFile)];
const groups={
 CloudENatFinitePayload:{module:'ENatFinitePayloadDraft',folder:'host/',deps:baseDeps,c:left.paCertificate,route:'pa-finite-option-tag-enat-payload-quantifiers',statement:'The PA-checked finite binary tag representation establishes finite-or-top classification and the native finite payload witnesses, preserving the original Mathlib quantifiers and supplied homomorphism hypotheses.'},
 CloudProdGroupFinitePair:{module:'ProdGroupFinitePairDraft',folder:'prod/',deps:[...prod.bridgeDependencies,dep(prod.bridgeFile)],c:prod.paCertificate,route:'finite-data-prod-pair-graph',statement:'The PA finite two-cell tag representation gives both projections, equality and recomposition. The supplied original component algebra and cancellation hypotheses are preserved, with no finite-carrier specialization.'}
};
for(const g of Object.values(groups)){
 const c=g.c;
 for(const d of g.deps)assert.equal(sha(read(d.path)),d.sha256);
 assert.equal(sha(read(c.task_path)),c.task_sha256);
 assert.equal(sha(storage.bytes(c.proof_path,c.proof_sha256)),c.proof_sha256);
 assert.equal(sha(read(c.replay_path)),c.replay_sha256);
}
const selected=json(local('approved.json'));
const names=new Set();for(const file of loadCatalog().files.values())for(const d of file.decls)if(d[2]==='t')names.add(d[0]);
const result=[];
for(const row of selected){
 const {source,bridge:dst,rawTypeAxioms:raw,finalFile:f,finalLog:l}=row,g=groups[dst.split('.')[1]];
 assert.ok(g&&names.has(source),source);
 assert.equal(row.actualGatePass,true,source);assert.equal(row.returncode,0,source);
 for(const d of g.deps)assert.equal(sha(read(d.path)),d.sha256);
 const b=local(g.folder+g.module+'.lean'),check=local(g.folder+f),report=local(g.folder+l),cmp=read(b),fresh=read(check),log=read(report),normalized=raw.length>0;
 assert.equal(log,JSON.stringify(raw)+'\n'+"'"+dst+"' does not depend on any axioms\n",source);
 assert.equal(sha(log),row.logSHA256);
 const normalizedType=normalized?normalizedTypeForDeclaration(cmp,dst):undefined;
 const exact_import={theorem:dst,comparison_path:b,comparison_sha256:sha(cmp),fresh_import_path:check,fresh_import_sha256:sha(fresh),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized,source_type_axioms:raw,fresh_check_kind:normalized?'kernel_defeq_typed_let':'raw_source_declaration',...(normalized?{normalized_type:normalizedType,fresh_import_report_path:report,fresh_import_report_sha256:sha(log)}:{})};
 const entry={source,sourceKind:'theorem',encodingRoute:g.route,mathlibTypeAxioms:raw,normalized,...(normalized?{normalizedType}:{}),arithmeticStatement:g.statement,bridge:dst,bridgeFile:b,bridgeSHA256:sha(cmp),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:g.deps,paCertificate:{...g.c,exact_import}};
 auditExactMode(entry,cmp,fresh,normalized?log:undefined);
 result.push(entry);
}
assert.equal(new Set(result.map(e=>e.source)).size,result.length);
if(process.argv.includes('--write'))fs.writeFileSync(path.join(root,base+'entries.json'),JSON.stringify(result,null,2)+'\n');
else assert.deepEqual(json(base+'entries.json'),result);
console.log(result.length+' indexed exact records independently reproduced');
