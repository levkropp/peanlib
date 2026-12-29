import fs from 'node:fs';
import path from 'node:path';
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {fileURLToPath} from 'node:url';
import {auditExactMode,normalizedTypeForDeclaration} from '../../../tools/scope-coverage.mjs';
import {loadStorage} from '../../../tools/artifact-storage.mjs';
import {loadCatalog} from '../../catalog.mjs';
const root=fileURLToPath(new URL('../../../',import.meta.url)),base='survey/cloud-finite-iteration-next65/';
const read=p=>fs.readFileSync(path.join(root,p),'utf8').replaceAll('\r\n','\n'),sha=x=>createHash('sha256').update(x).digest('hex'),json=p=>JSON.parse(read(p)),local=p=>base+p;
const dep=p=>({path:p,sha256:sha(read(p)),axioms:[]});
const trajectory=json('survey/cloud-succpred-finite-trajectory-exact/entries.json')[0];
const gap=json('survey/cloud-monotone-residual-exact/entries.json')[0];
const positive=json('survey/finite-data/list-sums/evidence-fragment-length_sum.json');
const posDir='survey/finite-data/list-sums/scope_list_length_sum/';
positive.paCertificate={...positive.paCertificate,task_path:posDir+'task.json',proof_path:posDir+'proof.json',replay_path:posDir+'Replay.lean'};
const T=[...trajectory.bridgeDependencies,dep(trajectory.bridgeFile)];
const P=[dep(posDir+'Replay.lean'),dep(posDir+'FiniteExact.lean')];
const R=gap.bridgeDependencies;
const groups={
 SuccPredStabilityDraft:{dir:'trajectory',prior:trajectory,deps:T,route:'pa-finite-trajectory-successor-predecessor-stability'},
 OrderIterateDraft:{dir:'trajectory',prior:trajectory,deps:T,route:'pa-finite-trajectory-iteration-and-sequence-propagation'},
 OrderIterateLinearDraft:{dir:'trajectory',prior:trajectory,deps:[...T,dep(local('trajectory/OrderIterateDraft.lean'))],route:'pa-finite-trajectory-commuting-map-linear-order-equivalences'},
 CompositionPositiveDraft:{dir:'positive',prior:positive,deps:P,route:'pa-positive-list-beta-sum-length-and-marked-block-rigidity'},
 RelSeriesTransitiveDraft:{dir:'relseries',prior:gap,deps:R,route:'pa-finite-index-gap-transitive-adjacency'},
};
const storage=loadStorage(root);
const selected=json(local('approved.json'));
const names=new Set();for(const file of loadCatalog().files.values())for(const d of file.decls)if(d[2]==='t')names.add(d[0]);
const entries=[];
for(const row of selected){
 const {source,bridge:dst,module:mod,rawTypeAxioms:raw}=row;
 const g=groups[mod];assert.ok(g);
 const c=g.prior.paCertificate;
 for(const d of g.deps)assert.equal(sha(read(d.path)),d.sha256);
 assert.equal(sha(read(c.task_path)),c.task_sha256);
 assert.equal(sha(storage.bytes(c.proof_path,c.proof_sha256)),c.proof_sha256);
 assert.equal(sha(read(c.replay_path)),c.replay_sha256);
 assert.ok(names.has(source),source+' is not indexed');
 const f='Final-Gate-'+source.replace(/[^a-zA-Z0-9_]/g,'_'),b=local(g.dir+'/'+mod+'.lean'),check=local(g.dir+'/'+f+'.lean'),report=local(g.dir+'/'+f+'.stock.log');
 const cmp=read(b),fresh=read(check),log=read(report),normalized=raw.length>0;
 assert.equal(log,JSON.stringify(raw)+'\n'+"'"+dst+"' does not depend on any axioms\n",source);
 const normalizedType=normalized?normalizedTypeForDeclaration(cmp,dst):undefined;
 const exact_import={theorem:dst,comparison_path:b,comparison_sha256:sha(cmp),fresh_import_path:check,fresh_import_sha256:sha(fresh),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized,source_type_axioms:raw,fresh_check_kind:normalized?'kernel_defeq_typed_let':'raw_source_declaration',...(normalized?{normalized_type:normalizedType,fresh_import_report_path:report,fresh_import_report_sha256:sha(log)}:{})};
 const entry={source,sourceKind:'theorem',encodingRoute:g.route,mathlibTypeAxioms:raw,normalized,...(normalized?{normalizedType}:{}),arithmeticStatement:g.prior.arithmeticStatement,bridge:dst,bridgeFile:b,bridgeSHA256:sha(cmp),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:g.deps,paCertificate:{...c,exact_import}};
 auditExactMode(entry,cmp,fresh,normalized?log:undefined);
 entries.push(entry);
}
assert.equal(new Set(entries.map(e=>e.source)).size,entries.length);
if(process.argv.includes('--write'))fs.writeFileSync(path.join(root,base+'entries.json'),JSON.stringify(entries,null,2)+'\n');
else assert.deepEqual(json(base+'entries.json'),entries);
console.log(entries.length+' indexed exact records independently reproduced');
