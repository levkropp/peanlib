import fs from 'node:fs';
import path from 'node:path';
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {fileURLToPath} from 'node:url';
import {auditExactMode,normalizedTypeForDeclaration} from '../../../tools/scope-coverage.mjs';
import {loadStorage} from '../../../tools/artifact-storage.mjs';
import {loadCatalog} from '../../catalog.mjs';
const root=fileURLToPath(new URL('../../../',import.meta.url)),base='survey/cloud-option-lifting-next66/';
const read=p=>fs.readFileSync(path.join(root,p),'utf8').replaceAll('\r\n','\n'),sha=x=>createHash('sha256').update(x).digest('hex'),json=p=>JSON.parse(read(p)),local=p=>base+p;
const dep=p=>({path:p,sha256:sha(read(p)),axioms:[]});
const prior=json('survey/part-observer-finite-exact/entries.json')[0];
const c=prior.paCertificate;
const rootDeps=prior.bridgeDependencies;
for(const d of rootDeps)assert.equal(sha(read(d.path)),d.sha256);
const storage=loadStorage(root);
assert.equal(sha(read(c.task_path)),c.task_sha256);
assert.equal(sha(storage.bytes(c.proof_path,c.proof_sha256)),c.proof_sha256);
assert.equal(sha(read(c.replay_path)),c.replay_sha256);
const mod=n=>local('host/'+n+'.lean');
const scalar='OptionExtendedScalarDraft',order='OptionExtendedOrderDraft',obs='OptionExtendedObserversDraft',rel='OptionExtendedRelationDraft',cancel='OptionExtendedCancelDraft',rep='OptionExtendedRepairs',last='OptionExtendedLastRepairs';
const S=[...rootDeps,dep(mod(scalar))],O=[...S,dep(mod(order))],V=[...S,dep(mod(obs))],R=[...V,dep(mod(rel))],C=[...O,...R.filter(d=>!O.some(x=>x.path===d.path)),dep(mod(cancel))],P=[...C,dep(mod(rep))];
const groups={
 CloudExtendedScalar:{module:scalar,deps:rootDeps,route:'pa-finite-option-tag-addition-cancellation-map-payload'},
 CloudExtendedOrder:{module:order,deps:S,route:'pa-finite-option-tag-native-order-reflection-and-transport'},
 CloudExtendedObservers:{module:obs,deps:S,route:'pa-finite-option-tag-domain-payload-map-observers'},
 CloudExtendedRelation:{module:rel,deps:V,route:'pa-finite-option-tag-native-relation-public-observers'},
 CloudExtendedCancel:{module:cancel,deps:C.filter(d=>d.path!==mod(cancel)),route:'pa-finite-option-tag-cancellation-and-nested-guard-witnesses'},
 CloudExtendedRepairs:{module:rep,deps:C,route:'pa-finite-option-tag-choice-free-exact-source-normalization'},
 CloudExtendedLastRepairs:{module:last,deps:P,route:'pa-finite-option-tag-exact-original-binder-payload-order'},
};
const selected=json(local('approved.json'));
const names=new Set();for(const file of loadCatalog().files.values())for(const d of file.decls)if(d[2]==='t')names.add(d[0]);
const arithmeticStatement='The reused PA certificate proves the finite binary tag bound, zero/nonzero separation and branch witnesses. The exact native Option/WithTop/WithBot observation is classified by this checked PA tag theorem; when present, the original supplied payload, functions, operations, relation, order and cancellation assumptions remain intact. Nested observers preserve the actual outer and inner tags. No claim that arbitrary native carriers or relations themselves are PA-coded.';
const result=[];
for(const row of selected){
 const {source,bridge:dst,rawTypeAxioms:raw,finalFile:f,finalLog:l}=row,g=groups[dst.split('.')[1]];
 assert.ok(g&&names.has(source),source);
 assert.equal(row.actualGatePass,true,source);assert.equal(row.returncode,0,source);
 for(const d of g.deps)assert.equal(sha(read(d.path)),d.sha256);
 const b=mod(g.module),check=local('host/'+f),report=local('host/'+l),cmp=read(b),fresh=read(check),log=read(report),normalized=raw.length>0;
 assert.equal(log,JSON.stringify(raw)+'\n'+"'"+dst+"' does not depend on any axioms\n",source);
 assert.equal(sha(log),row.logSHA256);
 const normalizedType=normalized?normalizedTypeForDeclaration(cmp,dst):undefined;
 const exact_import={theorem:dst,comparison_path:b,comparison_sha256:sha(cmp),fresh_import_path:check,fresh_import_sha256:sha(fresh),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized,source_type_axioms:raw,fresh_check_kind:normalized?'kernel_defeq_typed_let':'raw_source_declaration',...(normalized?{normalized_type:normalizedType,fresh_import_report_path:report,fresh_import_report_sha256:sha(log)}:{})};
 const entry={source,sourceKind:'theorem',encodingRoute:g.route,mathlibTypeAxioms:raw,normalized,...(normalized?{normalizedType}:{}),arithmeticStatement,bridge:dst,bridgeFile:b,bridgeSHA256:sha(cmp),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:g.deps,paCertificate:{...c,exact_import}};
 auditExactMode(entry,cmp,fresh,normalized?log:undefined);
 result.push(entry);
}
assert.equal(new Set(result.map(e=>e.source)).size,result.length);
if(process.argv.includes('--write'))fs.writeFileSync(path.join(root,base+'entries.json'),JSON.stringify(result,null,2)+'\n');
else assert.deepEqual(json(base+'entries.json'),result);
console.log(result.length+' indexed exact records independently reproduced');
