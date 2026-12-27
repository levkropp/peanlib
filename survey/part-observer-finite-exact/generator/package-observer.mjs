import fs from 'node:fs';import path from 'node:path';import assert from 'node:assert/strict';
import {sha} from '../peanlib-release-cloud/tools/environment.mjs';
import {auditExactMode} from '../peanlib-release-cloud/tools/scope-coverage.mjs';
import {readScopeSnapshot} from '../peanlib-release-cloud/tools/scope-ledger-storage.mjs';
const module='PartObserver',root=path.resolve('../peanlib-release-cloud'),base='survey/part-observer-finite-exact/',host=base+'host/',release=path.resolve('release-part-observer');
const read=p=>fs.readFileSync(p,'utf8').replaceAll('\r\n','\n'),json=p=>JSON.parse(read(p)),out=p=>path.join(release,p),write=(p,data)=>{fs.mkdirSync(path.dirname(out(p)),{recursive:true});fs.writeFileSync(out(p),data)},copy=(p,src)=>write(p,read(src)),hf=p=>sha(read(out(p))),pr=p=>path.join(root,p);
assert.ok(!fs.existsSync(out('ledger.json')));
const prior='survey/fin-functions-v108/evidence/optionbasic_9d294fa979c1021b/',ev=json(pr(prior+'evidence.json'));
for(const [f,k] of [['task.json','task'],['proof.json','proof'],['Replay.lean','replay']])assert.equal(sha(read(pr(prior+f))),ev.sha256[k]);
for(const n of ['Replay','FinTableBase','OptionBasicExact'])assert.equal(sha(read('prefix/'+n+'.lean')),sha(read(pr(prior+n+'.lean'))));
const refs=['Replay','FinTableBase','OptionBasicExact'].map(n=>({path:prior+n+'.lean',sha256:sha(read(pr(prior+n+'.lean'))),axioms:[]}));
for(const n of ['Replay','FinTableBase','OptionBasicExact',module,module+'-probe',module+'-raw'])copy(host+n+'.log','prefix/'+n+'.log');
for(const n of [module,module+'-probe',module+'-raw'])copy(host+n+'.lean','prefix/'+n+'.lean');
const cand=json('candidates.json'),obs=json('observed.json'),names=cand.groups[module],lines=read('prefix/'+module+'-raw.log').trimEnd().split('\n');
assert.equal(names.length,14);assert.equal(lines.length,names.length*2);
const old=new Set([...readScopeSnapshot(root).ledger.entries.filter(e=>e.sourceKind==='theorem'&&e.paCertificate?.exact_import).map(e=>e.source),...json(pr('sources/comparisons.json')).declarations.map(e=>e.name)]);
const bridge=host+module+'.lean',fresh=host+module+'-raw.lean',entries=[];
for(const [i,n] of names.entries()){
 const source=cand.sourceMap[n],theorem='Peanlib.'+module+'.exact_'+n;assert.ok(!old.has(source),'duplicate '+source);
 assert.deepEqual(JSON.parse(lines[2*i]),[]);assert.deepEqual(obs[n],[]);assert.equal(lines[2*i+1],"'"+theorem+"' does not depend on any axioms");
 const exact={theorem,comparison_path:bridge,comparison_sha256:hf(bridge),fresh_import_path:fresh,fresh_import_sha256:hf(fresh),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:false,fresh_check_kind:'raw_source_declaration',source_type_axioms:[]};
 const paCertificate={task_path:prior+'task.json',proof_path:prior+'proof.json',replay_path:prior+'Replay.lean',evidence_path:prior+'evidence.json',task_sha256:ev.sha256.task,proof_sha256:ev.sha256.proof,replay_sha256:ev.sha256.replay,zero_axiom_declarations:ev.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:exact};
 const e={source,sourceKind:'theorem',normalized:false,mathlibTypeAxioms:[],encodingRoute:'PA-finite-option-tag-observer-partial-value',arithmeticStatement:'Complete original native arbitrary partial value observable with its original supplied domain decider whenever needed. The actual Option-valued observer is classified through the checked PA finite binary tag bound and zero/nonzero separation; the payload and domain proof are transported through the original dependent-if. Bind uses both observed tags and precise continuation payload. No claim arbitrary Part domain is decidable, no arbitrary Part record equality, and no original proof used transitively including opaque values. Entire original source type raw stock defeq and fresh raw declaration zero axioms.',bridge:theorem,bridgeFile:bridge,bridgeSHA256:hf(bridge),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:refs,paCertificate};
 auditExactMode(e,read(out(bridge)),read(out(fresh)));entries.push(e);
}
for(const n of ['prepare-gates.mjs','package-observer.mjs','build-guarded.sh','candidates.json','observed.json'])copy(base+'generator/'+n,n);
write(base+'entries.json',JSON.stringify(entries,null,2)+'\n');write('ledger.json',JSON.stringify({mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n');
write(base+'README.md','# Exact finite observable partial value tag transport\n\nAll fourteen complete original Mathlib.Data.Part declarations passed official stock Lean 4.33.1: full original raw type definitional equality, no raw type dependencies, saved zero axioms, independent fresh raw addDecl with zero axioms, actual checked PA binary observer tag root, and complete opaque-inclusive original proof exclusion. The original supplied Decidable domain is preserved; arbitrary propositions are not required to be PA decidable. Raw observer and payload correspondence, both finite bind tags, and default read branch use the native finite classifier rather than arbitrary Part extensional equality. See immutable PA receipt and actual standalone Replay log.\n');
console.log('PASS',entries.length,hf(base+'entries.json'),hf('ledger.json'));
