import fs from 'node:fs';import path from 'node:path';import assert from 'node:assert/strict';
import {sha} from '../peanlib-release-cloud/tools/environment.mjs';
import {auditExactMode,normalizedTypeForDeclaration} from '../peanlib-release-cloud/tools/scope-coverage.mjs';
const root=path.resolve('../peanlib-release-cloud'),own=process.cwd();
const module='ListFormPermModulo',base='survey/list-formperm-modulo-exact/',host=base+'host/',release=path.join(own,'release-formperm-modulo');
const read=p=>fs.readFileSync(p,'utf8').replaceAll('\r\n','\n'),json=p=>JSON.parse(read(p)),out=p=>path.join(release,p),write=(p,data)=>{fs.mkdirSync(path.dirname(out(p)),{recursive:true});fs.writeFileSync(out(p),data)},copy=(p,src)=>write(p,read(src)),hf=p=>sha(read(out(p))),pr=p=>path.join(root,p);
assert.ok(!fs.existsSync(out('ledger.json')));
const d=['task.json','proof.json','Replay.lean','evidence.json'].map(n=>'survey/finite-data/list-sort-insert-core/receipt/'+n);
const r=json(pr(d[3]));for(let i=0;i<3;i++)assert.equal(sha(read(pr(d[i]))),r.sha256[['task','proof','replay'][i]]);
assert.equal(sha(read('prefix/Replay.lean')),r.sha256.replay);
const prior='survey/list-formperm-pointwise-exact/host/',support=prior+'CanonicalSupport.lean',native=prior+'ListFormPermNative.lean',bridge=host+module+'.lean';
for(const name of ['CanonicalSupport','ListFormPermNative'])assert.equal(sha(read('prefix/'+name+'.lean')),sha(read(pr(prior+name+'.lean'))));
const md=['task.json','proof.json','Replay.lean','evidence.json'].map(n=>'survey/finite-data/fin-rotate-mod/receipt/'+n);
const mr=json(pr(md[3]));for(let i=0;i<3;i++)assert.equal(sha(read(pr(md[i]))),mr.sha256[['task','proof','replay'][i]]);
assert.equal(sha(read('modulo-standalone/Replay.lean')),mr.sha256.replay);
const aa=read('prefix/Replay.lean'),bb=read('modulo-standalone/Replay.lean'),ai=aa.indexOf('namespace Replay'),bi=bb.indexOf('namespace Replay');assert.equal(aa.slice(0,ai),bb.slice(0,bi));assert.equal(read('prefix/ReplayModulo.lean'),'import Replay\n'+bb.slice(bi).replaceAll('namespace Replay','namespace ReplayModulo').replaceAll('end Replay','end ReplayModulo'));
for(const n of ['ReplayModulo','ModuloSupport',module,module+'-probe',module+'-normalized']){
 copy(host+n+'.lean','prefix/'+n+'.lean');copy(host+n+'.log','prefix/'+n+'.log');
}
for(const n of ['Replay','CanonicalSupport','ListFormPermNative'])copy(host+n+'.log','prefix/'+n+'.log');
copy(host+'StandaloneModuloReplay.log','modulo-standalone/Replay.log');
const freshName=module+'-normalized',fresh=host+freshName+'.lean';
const lines=read('prefix/'+freshName+'.log').trimEnd().split('\n');
const names=json('candidates.json').groups[module],obs=json('observed-modulo.json');assert.equal(names.length,4);assert.equal(lines.length,names.length*2);
const old=new Set([...json(pr('sources/scope-evidence.json')).entries.filter(e=>e.sourceKind==='theorem'&&e.paCertificate?.exact_import).map(e=>e.source),...json(pr('sources/comparisons.json')).declarations.map(e=>e.name)]);
const entries=[];
for(const [i,n] of names.entries()){
 const source='List.'+n,theorem='Peanlib.'+module+'.exact_'+n;assert.ok(!old.has(source),'duplicate '+source);
 const raw=JSON.parse(lines[i*2]);assert.deepEqual(raw,obs[n]);assert.ok(raw.length);assert.equal(lines[i*2+1],"'"+theorem+"' does not depend on any axioms");
 const normalized=true,ty=normalizedTypeForDeclaration(read(out(bridge)),theorem),log=lines.slice(i*2,i*2+2).join('\n')+'\n';
 const report=host+'ExactImport-'+n+'.log';write(report,log);
 const exact={theorem,comparison_path:bridge,comparison_sha256:hf(bridge),fresh_import_path:fresh,fresh_import_sha256:hf(fresh),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized,fresh_check_kind:'kernel_defeq_typed_let',source_type_axioms:raw,normalized_type:ty,fresh_import_report_path:report,fresh_import_report_sha256:hf(report)};
 const paCertificate={task_path:d[0],proof_path:d[1],replay_path:d[2],evidence_path:d[3],task_sha256:r.sha256.task,proof_sha256:r.sha256.proof,replay_sha256:r.sha256.replay,zero_axiom_declarations:r.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:exact,supporting_pa_certificates:[{task_path:md[0],proof_path:md[1],replay_path:md[2],evidence_path:md[3],sha256:mr.sha256}]};
 const e={source,sourceKind:'theorem',normalized,mathlibTypeAxioms:raw,normalizedType:ty,encodingRoute:'PA-finite-index-and-modular-residue-native-permutation',arithmeticStatement:'Actual full original finite list permutation cycle, fixed-point characterization and identity consequence, with arbitrary carrier and supplied DecidableEq. Both immutable PA finite-index and residue certificates are used; actual small or self modular residues give cyclic wrap and the full native fixed-point/identity result. No arbitrary function equality axiom or original theorem proof is used.',bridge:theorem,bridgeFile:bridge,bridgeSHA256:hf(bridge),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:[{path:d[2],sha256:r.sha256.replay,axioms:[]},{path:support,sha256:sha(read(pr(support))),axioms:[]},{path:native,sha256:sha(read(pr(native))),axioms:[]},{path:host+'ReplayModulo.lean',sha256:hf(host+'ReplayModulo.lean'),axioms:[]},{path:host+'ModuloSupport.lean',sha256:hf(host+'ModuloSupport.lean'),axioms:[]}],paCertificate};
 auditExactMode(e,read(out(bridge)),read(out(fresh)),log);entries.push(e);
}
for(const name of ['prepare-gates.mjs','package-modulo.mjs','build-guarded.sh','candidates.json','observed-modulo.json','NEXT-MODULAR-STATUS.md'])copy(base+'generator/'+name,name);
write(base+'entries.json',JSON.stringify(entries,null,2)+'\n');write('ledger.json',JSON.stringify({mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n');
write(base+'README.md','# Exact native finite cycle and fixed-point PA proofs\n\nAll four actual full originals match by kernel definitional equality, fresh stock raw typed-let, and saved zero axioms. Both public immutable PA roots are checked, including separately fresh native standalone Replay files and mechanically linked ReplayModulo from verified identical shared prelude, replacing only the two namespace markers. All six audited standalone and linked declarations zero. All original binders including arbitrary carrier and DecidableEq retained. The original permutation equality to identity is proved through finite nil/singleton cases and arithmetic fixed-point obstruction, not extensionality. Source proof dependencies checked through opaque values.\n');
console.log('PASS',entries.length,hf(base+'entries.json'),hf('ledger.json'));
