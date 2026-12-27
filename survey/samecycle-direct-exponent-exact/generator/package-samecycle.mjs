import fs from 'node:fs';import path from 'node:path';import assert from 'node:assert/strict';
import {sha} from '../peanlib-release-cloud/tools/environment.mjs';
import {auditExactMode,normalizedTypeForDeclaration} from '../peanlib-release-cloud/tools/scope-coverage.mjs';
const root=path.resolve('../peanlib-release-cloud'),own=process.cwd(),module='SameCycleTransport',base='survey/samecycle-direct-exponent-exact/',host=base+'host/',release=path.join(own,'release-samecycle');
const read=p=>fs.readFileSync(p,'utf8').replaceAll('\r\n','\n'),json=p=>JSON.parse(read(p)),out=p=>path.join(release,p),write=(p,data)=>{fs.mkdirSync(path.dirname(out(p)),{recursive:true});fs.writeFileSync(out(p),data)},copy=(p,src)=>write(p,read(src)),hf=p=>sha(read(out(p))),pr=p=>path.join(root,p);
assert.ok(!fs.existsSync(out('ledger.json')));
const getReceipt=d=>{
 const e=json(pr(d[3]));for(let i=0;i<3;i++)assert.equal(sha(read(pr(d[i]))),e.sha256[['task','proof','replay'][i]]);
 return {task_path:d[0],proof_path:d[1],replay_path:d[2],evidence_path:d[3],sha256:e.sha256,zeroAxiomDeclarations:e.zeroAxiomDeclarations};
};
const index=getReceipt(['task.json','proof.json','Replay.lean','evidence.json'].map(n=>'survey/finite-data/list-sort-insert-core/receipt/'+n));
const modulo=getReceipt(['task.json','proof.json','Replay.lean','evidence.json'].map(n=>'survey/finite-data/fin-rotate-mod/receipt/'+n));
const direct=json('exponent-receipt/evidence.json');assert.equal(direct.peanis,'0635186e36a48abecdb8b6631ecef31db10b353a');assert.equal(direct.receiptSchema,'peanis/checked-pa/v1');
for(const [f,k] of [['task.json','task'],['proof.json','proof'],['Replay.lean','replay']])assert.equal(sha(read('exponent-receipt/'+f)),direct.sha256[k]);
const re=base+'receipt/';for(const f of ['task.json','proof.json','Replay.lean','evidence.json','Arithmetic.lean','arithmetic.json'])copy(re+f,'exponent-receipt/'+f);
const expected=read('exponent-receipt/Replay.lean').replace(/\b(?:PeanisMeta|Peanis|Replay)\b/g,n=>({Peanis:'PeanisExponent',PeanisMeta:'PeanisMetaExponent',Replay:'ReplayExponent'})[n]);
assert.equal(expected,read('prefix/ReplayExponent.lean'));
assert.equal(sha(read('prefix/Replay.lean')),index.sha256.replay);
assert.equal(sha(read('standalone-modulo/Replay.lean')),modulo.sha256.replay);
const p1='survey/list-formperm-pointwise-exact/host/',p2='survey/list-formperm-modulo-exact/host/',refs=[];
for(const [n,p] of [['CanonicalSupport',p1],['ListFormPermNative',p1],['ReplayModulo',p2],['ModuloSupport',p2]]){
 const f=p+n+'.lean';assert.equal(sha(read('prefix/'+n+'.lean')),sha(read(pr(f))));refs.push({path:f,sha256:sha(read(pr(f))),axioms:[]});copy(host+n+'.log','prefix/'+n+'.log');
}
copy(host+'Replay.log','prefix/Replay.log');
for(const n of ['ReplayExponent','SameCycleExponentLink','SameCycleCore',module,module+'-probe',module+'-normalized']){
 copy(host+n+'.lean','prefix/'+n+'.lean');copy(host+n+'.log','prefix/'+n+'.log');
}
for(const n of ['ReplayExponent','SameCycleExponentLink','SameCycleCore'])refs.push({path:host+n+'.lean',sha256:hf(host+n+'.lean'),axioms:[]});
const fresh=host+module+'-normalized.lean',bridge=host+module+'.lean';
const obs=json('observed.json'),cand=json('candidates.json'),names=cand.groups[module].filter(n=>obs[n]);assert.equal(names.length,22);
const lines=read('prefix/'+module+'-normalized.log').trimEnd().split('\n');assert.equal(lines.length,2*names.length);
const old=new Set([...json(pr('sources/scope-evidence.json')).entries.filter(e=>e.sourceKind==='theorem'&&e.paCertificate?.exact_import).map(e=>e.source),...json(pr('sources/comparisons.json')).declarations.map(e=>e.name)]);
const entries=[];
for(const [i,n] of names.entries()){
 const source=cand.sourceMap[n],theorem='Peanlib.'+module+'.exact_'+n;assert.ok(!old.has(source),'duplicate '+source);
 const raw=JSON.parse(lines[i*2]);assert.deepEqual(raw,obs[n]);assert.ok(raw.length);assert.equal(lines[i*2+1],"'"+theorem+"' does not depend on any axioms");
 const normalized=true,ty=normalizedTypeForDeclaration(read(out(bridge)),theorem),log=lines.slice(i*2,i*2+2).join('\n')+'\n';
 // Keep distinct report basenames on case-insensitive filesystems.
 const report=host+'ExactImport-'+(n==='SameCycle_conj'?'SameCycle_upper_conj':n)+'.log';write(report,log);
 const exact={theorem,comparison_path:bridge,comparison_sha256:hf(bridge),fresh_import_path:fresh,fresh_import_sha256:hf(fresh),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized,fresh_check_kind:'kernel_defeq_typed_let',source_type_axioms:raw,normalized_type:ty,fresh_import_report_path:report,fresh_import_report_sha256:hf(report)};
 const {zeroAxiomDeclarations,...m}=modulo;
 const paCertificate={task_path:re+'task.json',proof_path:re+'proof.json',replay_path:re+'Replay.lean',evidence_path:re+'evidence.json',task_sha256:direct.sha256.task,proof_sha256:direct.sha256.proof,replay_sha256:direct.sha256.replay,zero_axiom_declarations:direct.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:exact,supporting_pa_certificates:[m]};
 const e={source,sourceKind:'theorem',normalized,mathlibTypeAxioms:raw,normalizedType:ty,encodingRoute:'PA-direct-additive-exponent-arithmetic-native-signed-finite-iteration',arithmeticStatement:'Full original arbitrary native permutation/carrier theorem about finite signed exponent witnesses. Constructive balanced nonnegative forward counts provide exact signed exponent representation via the actual direct PA additive gap and independently checked finite-index cancellation. Composition and conjugation preserve actual finite iterate witnesses, without any global finite orbit hypothesis or arbitrary function equality. Both PA proof roots genuinely referenced; the original source proof excluded transitively including opaque values.',bridge:theorem,bridgeFile:bridge,bridgeSHA256:hf(bridge),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:[{path:index.replay_path,sha256:index.sha256.replay,axioms:[]},...refs],paCertificate};
 auditExactMode(e,read(out(bridge)),read(out(fresh)),log);entries.push(e);
}
for(const n of ['prepare-gates.mjs','package-samecycle.mjs','build-guarded.sh','candidates.json','observed.json','exponent-pa-draft.mjs','exponent-pa-request.json','verify-exponent.mjs','verify-exponent-guarded.sh','link-exponent.py'])copy(base+'generator/'+n,n);
write(base+'entries.json',JSON.stringify(entries,null,2)+'\n');write('ledger.json',JSON.stringify({mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n');
write(base+'README.md','# Exact signed finite-orbit witness transport\n\n22 complete original Mathlib declarations independently match stock Lean 4.33.1. Actual raw type dependencies [propext, Classical.choice, Quot.sound] are disclosed and each saved proof is zero axioms; no original theorem proof in the full transitive opaque-inclusive proof graph. The arbitrary supplied permutation and carrier remain unchanged. A signed finite orbit witness is normalized to two meeting forward-iterate counts; an actual independent new official V3 checked direct PA additive exponent bundle proves ordered witness gap, commutation, associativity and cancellation, then native finite-index proof interprets the canonical positive or negative difference. Both PA roots checked in proof dependency traversal. Native power and inverse definitions use pointwise iteration, no extensionality or arbitrary infinite orbit cardinality claim. The exact new receipt is retained, plus mechanical namespace-renamed linked source whose source bytes are checked against the original, and independently fresh original raw typed-let reports.\n');
console.log('PASS',entries.length,hf(base+'entries.json'),hf('ledger.json'));
