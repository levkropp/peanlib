import fs from 'node:fs';import path from 'node:path';import assert from 'node:assert/strict';
import {sha} from 'file:///C:/Users/Med/peanlib/tools/environment.mjs';
import {normalizedTypeForDeclaration,auditExactMode} from 'file:///C:/Users/Med/peanlib/tools/scope-coverage.mjs';
const root='C:/Users/Med/peanlib',build='.work/fin-bigops-build/',release='.work/fin-functions-release-v176/',base='survey/fin-functions-v176/',receipt='survey/finite-data/list-sort-insert-core/receipt/';
const read=p=>fs.readFileSync(p,'utf8').replaceAll('\r\n','\n'),json=p=>JSON.parse(read(p)),out=p=>path.join(release,p),write=(p,data)=>{fs.mkdirSync(path.dirname(out(p)),{recursive:true});fs.writeFileSync(out(p),data)},copy=(p,src)=>write(p,read(src)),hf=p=>sha(read(out(p))),pr=p=>path.join(root,p);
const r=json(pr(receipt+'evidence.json'));
for(const [field,file] of [['task','task.json'],['proof','proof.json'],['replay','Replay.lean']]) assert.equal(sha(read(pr(receipt+file))),r.sha256[field]);
assert.equal(sha(read(build+'Replay.lean')),r.sha256.replay);
assert.equal(sha(read(build+'MatrixSupport.lean')),sha(read(pr('survey/finite-data/matrix-dot-finite/receipt/GroupedPort.lean'))));
const old=new Set([...json(root+'/sources/scope-evidence.json').entries.filter(e=>e.sourceKind==='theorem'&&e.paCertificate?.exact_import).map(e=>e.source),...json(root+'/sources/comparisons.json').declarations.map(e=>e.name)]);
const names=['prod_Ioi_zero','sum_Ioi_zero'],logs=read(build+'FreshIoi.log').split('\n').filter(Boolean);assert.equal(logs.length,names.length*2);
const bridge=base+'host/FinIoiFold.lean',fresh=base+'host/FreshIoi.lean';
for(const file of ['FinIoiFold.lean','FreshIoi.lean','FreshIoi.log']) copy(base+'host/'+file,build+file);
const deps=[{path:receipt+'Replay.lean',sha256:r.sha256.replay,axioms:[]},...['MatrixSupport.lean','ReflectionSupport.lean','FinBigOps.lean','FinIntervalFold.lean'].map(n=>{const p=(n==='FinIntervalFold.lean'?'survey/fin-functions-v165/host/':'survey/fin-functions-v163/host/')+n;assert.equal(sha(read(build+n)),sha(read(pr(p))));return {path:p,sha256:sha(read(pr(p))),axioms:[]}})];
const cmp=read(out(bridge)),ft=read(out(fresh)),entries=[];
for(const [i,n] of names.entries()){
 const source='Fin.'+n,theorem='Peanlib.FinIoiFold.exact_'+n;
 assert.ok(!old.has(source),'duplicate '+source);const raw=JSON.parse(logs[2*i]),report=logs[2*i]+'\n'+logs[2*i+1]+'\n';assert.equal(logs[2*i+1],`'${theorem}' does not depend on any axioms`);
 const log=base+'host/ExactImport-'+n+'.log';write(log,report);const ty=normalizedTypeForDeclaration(cmp,theorem);
 const c={evidence_path:receipt+'evidence.json',task_path:receipt+'task.json',proof_path:receipt+'proof.json',replay_path:receipt+'Replay.lean',task_sha256:r.sha256.task,proof_sha256:r.sha256.proof,replay_sha256:r.sha256.replay,zero_axiom_declarations:r.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:{theorem,comparison_path:bridge,comparison_sha256:hf(bridge),fresh_import_path:fresh,fresh_import_sha256:hf(fresh),fresh_import_report_path:log,fresh_import_report_sha256:hf(log),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:true,fresh_check_kind:'kernel_defeq_typed_let',source_type_axioms:raw,normalized_type:ty}};
 const e={source,sourceKind:'theorem',normalized:true,mathlibTypeAxioms:raw,normalizedType:ty,encodingRoute:'PA-finite-index-graph-native-generic-fold',arithmeticStatement:'Complete checked PA finite index and shift graph (immutable prior verified receipt), actual native Finset.univ Fin n list-backed fold realization, and full original arbitrary finite-domain function and supplied additive/multiplicative carrier hypotheses. No arbitrary carrier itself PA-coded.',bridge:theorem,bridgeFile:bridge,bridgeSHA256:hf(bridge),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:deps,paCertificate:c};auditExactMode(e,cmp,ft,report);entries.push(e)
}
copy(base+'generator/fin-ioi-package.mjs','survey/fin-functions/fin-ioi-package.mjs');
write(base+'entries.json',JSON.stringify(entries,null,2)+'\n');write('ledger.json',JSON.stringify({mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n');
write(base+'README.md','# Exact finite upper intervals at zero\n\nBoth source-exact full arbitrary supplied commutative additive/multiplicative carrier Fin folds for all n including zero. The native Fin (n+1) locally finite top instance reduces to actual List.range prime 1 n mapped into the dependent Fin domain, and full interval fold is identified with the original finite tail function through PA-certified native index transport and dependent proof-irrelevant constructors. Both actual original raw type dependencies propext, Quot.sound and Classical.choice disclosed; normalized host proofs no axioms, full fresh kernel typed-let and opaque-inclusive source exclusion, PA replay reach. Not a PA encoding of an arbitrary monoid.\n');
console.log('PASS',entries.length,hf(base+'entries.json'));

