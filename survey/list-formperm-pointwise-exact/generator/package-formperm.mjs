import fs from 'node:fs';import path from 'node:path';import assert from 'node:assert/strict';
import {sha} from '../peanlib-release-cloud/tools/environment.mjs';
import {auditExactMode,normalizedTypeForDeclaration} from '../peanlib-release-cloud/tools/scope-coverage.mjs';
const root=path.resolve('../peanlib-release-cloud'),own=process.cwd();
const module='ListFormPermNative',base='survey/list-formperm-pointwise-exact/',host=base+'host/',release=path.join(own,'release-formperm');
const read=p=>fs.readFileSync(p,'utf8').replaceAll('\r\n','\n'),json=p=>JSON.parse(read(p)),out=p=>path.join(release,p),write=(p,data)=>{fs.mkdirSync(path.dirname(out(p)),{recursive:true});fs.writeFileSync(out(p),data)},copy=(p,src)=>write(p,read(src)),hf=p=>sha(read(out(p))),pr=p=>path.join(root,p);
assert.ok(!fs.existsSync(out('ledger.json')));
const d=['task.json','proof.json','Replay.lean','evidence.json'].map(n=>'survey/finite-data/list-sort-insert-core/receipt/'+n);
const r=json(pr(d[3]));for(let i=0;i<3;i++)assert.equal(sha(read(pr(d[i]))),r.sha256[['task','proof','replay'][i]]);
assert.equal(sha(read('prefix/Replay.lean')),r.sha256.replay);
const support=host+'CanonicalSupport.lean',bridge=host+module+'.lean';
for(const name of ['CanonicalSupport',module]){copy(host+name+'.lean','prefix/'+name+'.lean');copy(host+name+'.log','prefix/'+name+'.log');}
copy(host+'Replay.log','prefix/Replay.log');
for(const n of ['Diagnose','ListFormPermNative-probe','ListFormPermNative-normalized']){
 copy(host+n+'.lean','prefix/'+n+'.lean');copy(host+n+'.log','prefix/'+n+'.log');
}
const freshName=module+'-normalized',fresh=host+freshName+'.lean';
const lines=read('prefix/'+freshName+'.log').trimEnd().split('\n');
const names=json('candidates.json').groups[module],obs=json('observed.json');assert.equal(names.length,13);assert.equal(lines.length,names.length*2);
const old=new Set([...json(pr('sources/scope-evidence.json')).entries.filter(e=>e.sourceKind==='theorem'&&e.paCertificate?.exact_import).map(e=>e.source),...json(pr('sources/comparisons.json')).declarations.map(e=>e.name)]);
const entries=[];
for(const [i,n] of names.entries()){
 const source='List.'+n,theorem='Peanlib.'+module+'.exact_'+n;assert.ok(!old.has(source),'duplicate '+source);
 const raw=JSON.parse(lines[i*2]);assert.deepEqual(raw,obs[n]);assert.ok(raw.length);assert.equal(lines[i*2+1],"'"+theorem+"' does not depend on any axioms");
 const normalized=true,ty=normalizedTypeForDeclaration(read(out(bridge)),theorem),log=lines.slice(i*2,i*2+2).join('\n')+'\n';
 const report=host+'ExactImport-'+n+'.log';write(report,log);
 const exact={theorem,comparison_path:bridge,comparison_sha256:hf(bridge),fresh_import_path:fresh,fresh_import_sha256:hf(fresh),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized,fresh_check_kind:'kernel_defeq_typed_let',source_type_axioms:raw,normalized_type:ty,fresh_import_report_path:report,fresh_import_report_sha256:hf(report)};
 const paCertificate={task_path:d[0],proof_path:d[1],replay_path:d[2],evidence_path:d[3],task_sha256:r.sha256.task,proof_sha256:r.sha256.proof,replay_sha256:r.sha256.replay,zero_axiom_declarations:r.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:exact};
 const e={source,sourceKind:'theorem',normalized,mathlibTypeAxioms:raw,normalizedType:ty,encodingRoute:'PA-finite-index-graph-native-pointwise-permutation',arithmeticStatement:'Actual full original finite swap-product and cyclic list permutation pointwise source theorem, with arbitrary carrier and supplied DecidableEq. PA finite index shift and zero witness transport membership, nonempty terminal index, and successive index selection. The original Equiv fold and choice-free constructor fold are kernel definitionally equal, including dependent proof fields; no original theorem proof is used.',bridge:theorem,bridgeFile:bridge,bridgeSHA256:hf(bridge),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:[{path:d[2],sha256:r.sha256.replay,axioms:[]},{path:support,sha256:hf(support),axioms:[]}],paCertificate};
 auditExactMode(e,read(out(bridge)),read(out(fresh)),log);entries.push(e);
}
for(const name of ['prepare-gates.mjs','package-formperm.mjs','build-guarded.sh','candidates.json','observed.json'])copy(base+'generator/'+name,name);
write(base+'entries.json',JSON.stringify(entries,null,2)+'\n');write('ledger.json',JSON.stringify({mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n');
write(base+'README.md','# Exact choice-free native pointwise finite list permutation proofs\n\nAll thirteen full original theorem types match in stock Lean 4.33.1. Raw source type dependencies are Quot.sound, propext, Classical.choice; the saved proof of each is zero-axiom with no original theorem proof transitively, including opaque constants. Explicit Equiv constructor composition avoids the raw Equiv.trans (Quot.sound) coercion bundle; proof fields match by kernel proof irrelevance. A supplied DecidableEq constructive finite membership decider replaces implicit dependencies. The carrier and all original inputs remain arbitrary. PA receipt is public immutable list-sort-insert-core and was freshly stock-replayed; the finite head/terminal/successor index transport uses actual PA certificate projections. No arbitrary function equality or nominal Finset carrier claim. CanonicalSupport copies necessary unchanged theorem bodies from public survey/fin-functions-v163/host/MatrixSupport.lean.\n');
console.log('PASS',entries.length,hf(base+'entries.json'),hf('ledger.json'));
