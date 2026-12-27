import fs from 'node:fs';import path from 'node:path';import assert from 'node:assert/strict';
import {sha} from '../peanlib-release-cloud/tools/environment.mjs';
import {auditExactMode,normalizedTypeForDeclaration} from '../peanlib-release-cloud/tools/scope-coverage.mjs';
import {readScopeSnapshot} from '../peanlib-release-cloud/tools/scope-ledger-storage.mjs';
const module='QuiverWeightOrdered',root=path.resolve('../peanlib-release-cloud'),base='survey/quiver-weight-ordered-exact/',host=base+'host/',release=path.resolve('release-quiver-ordered');
const read=p=>fs.readFileSync(p,'utf8').replaceAll('\r\n','\n'),json=p=>JSON.parse(read(p)),out=p=>path.join(release,p),write=(p,data)=>{fs.mkdirSync(path.dirname(out(p)),{recursive:true});fs.writeFileSync(out(p),data)},copy=(p,src)=>write(p,read(src)),hf=p=>sha(read(out(p))),pr=p=>path.join(root,p);
assert.ok(!fs.existsSync(out('ledger.json')));
const prior='survey/finite-data/list-sort-insert-core/receipt/',ev=json(pr(prior+'evidence.json'));
for(const [f,k] of [['task.json','task'],['proof.json','proof'],['Replay.lean','replay']])assert.equal(sha(read(pr(prior+f))),ev.sha256[k]);
const canonical='survey/list-formperm-pointwise-exact/host/CanonicalSupport.lean';
assert.equal(sha(read('prefix/Replay.lean')),ev.sha256.replay);
assert.equal(sha(read('prefix/CanonicalSupport.lean')),sha(read(pr(canonical))));
const refs=[{path:prior+'Replay.lean',sha256:ev.sha256.replay,axioms:[]},{path:canonical,sha256:sha(read(pr(canonical))),axioms:[]}];
const publishedWeight='survey/quiver-weight-finite-exact/host/';
for(const n of ['QuiverFoldSupport','QuiverWeightFinite']){assert.equal(sha(read('prefix/'+n+'.lean')),sha(read(pr(publishedWeight+n+'.lean'))));refs.push({path:publishedWeight+n+'.lean',sha256:sha(read(pr(publishedWeight+n+'.lean'))),axioms:[]});}
for(const n of [module,module+'-probe',module+'-normalized']){copy(host+n+'.lean','prefix/'+n+'.lean');copy(host+n+'.log','prefix/'+n+'.log');}
const cand=json('candidates.json'),obs=json('observed.json'),names=cand.groups[module],lines=read('prefix/'+module+'-normalized.log').trimEnd().split('\n');
assert.equal(names.length,4);assert.equal(lines.length,names.length*2);
const old=new Set([...readScopeSnapshot(root).ledger.entries.filter(e=>e.sourceKind==='theorem'&&e.paCertificate?.exact_import).map(e=>e.source),...json(pr('sources/comparisons.json')).declarations.map(e=>e.name)]);
const bridge=host+module+'.lean',fresh=host+module+'-normalized.lean',entries=[];
for(const [i,n] of names.entries()){
 const source=cand.sourceMap[n],theorem='Peanlib.'+module+'.exact_'+n;assert.ok(!old.has(source),'duplicate '+source);
 const raw=JSON.parse(lines[2*i]);assert.deepEqual(raw,['propext']);assert.deepEqual(obs[n],raw);assert.equal(lines[2*i+1],"'"+theorem+"' does not depend on any axioms");
 const ty=normalizedTypeForDeclaration(read(out(bridge)),theorem),report=host+'ExactImport-'+n+'.log',log=lines.slice(2*i,2*i+2).join('\n')+'\n';write(report,log);
 const exact={theorem,comparison_path:bridge,comparison_sha256:hf(bridge),fresh_import_path:fresh,fresh_import_sha256:hf(fresh),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:true,fresh_check_kind:'kernel_defeq_typed_let',source_type_axioms:raw,normalized_type:ty,fresh_import_report_path:report,fresh_import_report_sha256:hf(report)};
 const paCertificate={task_path:prior+'task.json',proof_path:prior+'proof.json',replay_path:prior+'Replay.lean',evidence_path:prior+'evidence.json',task_sha256:ev.sha256.task,proof_sha256:ev.sha256.proof,replay_sha256:ev.sha256.replay,zero_axiom_declarations:ev.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:exact};
 const e={source,sourceKind:'theorem',normalized:true,mathlibTypeAxioms:raw,normalizedType:ty,encodingRoute:'PA-finite-directed-path-ordered-weight-fold',arithmeticStatement:'Complete original generic directed path weight positivity/nonnegativity under the exact supplied ordered-semiring hypotheses. Actual finite edge label list is read through the checked PA finite index and folded predicate law (shift/unshift); direct order and strict multiplication fields avoid synthesized lattice/CharZero axioms, and original supplied nontriviality proves zero≠one. Native weight exact compiler representation and zero-axiom fuel semantics reused unchanged from published composition. Full original type kernel defeq and independently fresh raw typed-let, source raw propext disclosed, saved zero and opaque original proof exclusion.',bridge:theorem,bridgeFile:bridge,bridgeSHA256:hf(bridge),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:refs,paCertificate};
 auditExactMode(e,read(out(bridge)),read(out(fresh)),log);entries.push(e);
}
for(const n of ['prepare-gates.mjs','package-ordered.mjs','build-guarded.sh','candidates.json','observed.json'])copy(base+'generator/'+n,n);
write(base+'entries.json',JSON.stringify(entries,null,2)+'\n');write('ledger.json',JSON.stringify({mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n');
write(base+'README.md','# Exact finite directed path ordered weights\n\nAll four complete original Mathlib weight positivity and nonnegativity statements pass official stock Lean 4.33.1 full raw source defeq, saved zero, actual PA finite index and fold root, independent fresh raw typed-let and opaque original proof exclusion. The raw propext dependency is explicitly disclosed. Direct supplied LinearOrder/PartialOrder/IsStrictOrderedRing fields replace synthesized lattice/CharZero instances. The native finite label list and exact raw weight compiler representation and fuel proof are reused unchanged from published survey/quiver-weight-finite-exact, including original pinned source overlay build provenance.\n');
console.log('PASS',entries.length,hf(base+'entries.json'),hf('ledger.json'));
