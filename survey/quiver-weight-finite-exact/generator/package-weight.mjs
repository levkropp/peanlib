import fs from 'node:fs';import path from 'node:path';import assert from 'node:assert/strict';
import {sha} from '../peanlib-release-cloud/tools/environment.mjs';
import {auditExactMode,normalizedTypeForDeclaration} from '../peanlib-release-cloud/tools/scope-coverage.mjs';
import {readScopeSnapshot} from '../peanlib-release-cloud/tools/scope-ledger-storage.mjs';
const module='QuiverWeightFinite',root=path.resolve('../peanlib-release-cloud'),base='survey/quiver-weight-finite-exact/',host=base+'host/',release=path.resolve('release-quiver-weight');
const read=p=>fs.readFileSync(p,'utf8').replaceAll('\r\n','\n'),json=p=>JSON.parse(read(p)),out=p=>path.join(release,p),write=(p,data)=>{fs.mkdirSync(path.dirname(out(p)),{recursive:true});fs.writeFileSync(out(p),data)},copy=(p,src)=>write(p,read(src)),hf=p=>sha(read(out(p))),pr=p=>path.join(root,p);
assert.ok(!fs.existsSync(out('ledger.json')));
const prior='survey/finite-data/list-sort-insert-core/receipt/',ev=json(pr(prior+'evidence.json'));
for(const [f,k] of [['task.json','task'],['proof.json','proof'],['Replay.lean','replay']])assert.equal(sha(read(pr(prior+f))),ev.sha256[k]);
const canonical='survey/list-formperm-pointwise-exact/host/CanonicalSupport.lean';
assert.equal(sha(read('prefix/Replay.lean')),ev.sha256.replay);
assert.equal(sha(read('prefix/CanonicalSupport.lean')),sha(read(pr(canonical))));
const refs=[{path:prior+'Replay.lean',sha256:ev.sha256.replay,axioms:[]},{path:canonical,sha256:sha(read(pr(canonical))),axioms:[]}];
for(const n of ['Replay','CanonicalSupport','QuiverFoldSupport',module,module+'-probe',module+'-normalized'])copy(host+n+'.log','prefix/'+n+'.log');
for(const n of ['QuiverFoldSupport',module,module+'-probe',module+'-normalized'])copy(host+n+'.lean','prefix/'+n+'.lean');
refs.push({path:host+'QuiverFoldSupport.lean',sha256:hf(host+'QuiverFoldSupport.lean'),axioms:[]});
copy(host+'overlay-manifest.txt','overlay-manifest.txt');
for(const l of read('overlay-manifest.txt').trim().split('\n')){const [module]=l.split(' ');copy(host+module.replaceAll('/','-')+'.log','prefix/'+module+'.olean.log');}
const cand=json('candidates.json'),obs=json('observed.json'),names=cand.groups[module],lines=read('prefix/'+module+'-normalized.log').trimEnd().split('\n');
assert.equal(names.length,2);assert.equal(lines.length,names.length*2);
const old=new Set([...readScopeSnapshot(root).ledger.entries.filter(e=>e.sourceKind==='theorem'&&e.paCertificate?.exact_import).map(e=>e.source),...json(pr('sources/comparisons.json')).declarations.map(e=>e.name)]);
const bridge=host+module+'.lean',fresh=host+module+'-normalized.lean',entries=[];
for(const [i,n] of names.entries()){
 const source=cand.sourceMap[n],theorem='Peanlib.'+module+'.exact_'+n;assert.ok(!old.has(source),'duplicate '+source);
 const raw=JSON.parse(lines[2*i]);assert.deepEqual(raw,['propext']);assert.deepEqual(obs[n],raw);assert.equal(lines[2*i+1],"'"+theorem+"' does not depend on any axioms");
 const ty=normalizedTypeForDeclaration(read(out(bridge)),theorem),report=host+'ExactImport-'+n+'.log',log=lines.slice(2*i,2*i+2).join('\n')+'\n';write(report,log);
 const exact={theorem,comparison_path:bridge,comparison_sha256:hf(bridge),fresh_import_path:fresh,fresh_import_sha256:hf(fresh),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:true,fresh_check_kind:'kernel_defeq_typed_let',source_type_axioms:raw,normalized_type:ty,fresh_import_report_path:report,fresh_import_report_sha256:hf(report)};
 const paCertificate={task_path:prior+'task.json',proof_path:prior+'proof.json',replay_path:prior+'Replay.lean',evidence_path:prior+'evidence.json',task_sha256:ev.sha256.task,proof_sha256:ev.sha256.proof,replay_sha256:ev.sha256.replay,zero_axiom_declarations:ev.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:exact};
 const e={source,sourceKind:'theorem',normalized:true,mathlibTypeAxioms:raw,normalizedType:ty,encodingRoute:'PA-finite-directed-path-weight-fold',arithmeticStatement:'Full original generic directed path weight composition in arbitrary supplied monoid. Actual finite path payload list gives a reversed fold preserving noncommutative order; composition uses the checked PA finite index split. A clean proof-irrelevant termination clone matches the actual well-founded compiler representation definitionally; direct bounded fuel induction proves the fold without generated funext equation lemmas. Entire original arbitrary carrier and hypotheses retained, original proof excluded even through opaque values; raw source propext disclosed, saved zero proof and fresh raw typed-let.',bridge:theorem,bridgeFile:bridge,bridgeSHA256:hf(bridge),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:refs,paCertificate};
 auditExactMode(e,read(out(bridge)),read(out(fresh)),log);entries.push(e);
}
for(const n of ['prepare-gates.mjs','package-weight.mjs','build-guarded.sh','build-weight-overlay.sh','candidates.json','observed.json'])copy(base+'generator/'+n,n);
write(base+'entries.json',JSON.stringify(entries,null,2)+'\n');write('ledger.json',JSON.stringify({mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n');
write(base+'README.md','# Exact finite directed path weights\n\nTwo whole original generic Quiver.Path weight composition theorems pass stock Lean 4.33.1, full raw kernel comparison, saved zero axioms, opaque original exclusion, actual PA finite index root and independent fresh raw typed-let. Raw source propext disclosed. The compiler native weight has axiom-bearing termination proof, cloned with identical proof-irrelevant equation compiler structure and explicit zero-axiom decrease. Direct bounded fuel induction proves native finite fold semantics without generated well-founded extensional equation lemmas. Finite list split uses actual PA index shift/unshift proof, preserving noncommutative monoid ordering and all original supplied assumptions. Six original pinned overlay source and olean hashes and stock compile logs retained in host; exact build script uses a read-only shared cache symlink overlay.\n');
console.log('PASS',entries.length,hf(base+'entries.json'),hf('ledger.json'));
