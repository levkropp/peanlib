import fs from 'node:fs';import path from 'node:path';import assert from 'node:assert/strict';
import {sha} from '../peanlib-release-cloud/tools/environment.mjs';
import {auditExactMode,normalizedTypeForDeclaration} from '../peanlib-release-cloud/tools/scope-coverage.mjs';
import {readScopeSnapshot} from '../peanlib-release-cloud/tools/scope-ledger-storage.mjs';
const module='SignObserver',root=path.resolve('../peanlib-release-cloud'),base='survey/sign-observer-ternary-exact/',host=base+'host/',release=path.resolve('release-sign-observer');
const read=p=>fs.readFileSync(p,'utf8').replaceAll('\r\n','\n'),json=p=>JSON.parse(read(p)),out=p=>path.join(release,p),write=(p,data)=>{fs.mkdirSync(path.dirname(out(p)),{recursive:true});fs.writeFileSync(out(p),data)},copy=(p,src)=>write(p,read(src)),hf=p=>sha(read(out(p))),pr=p=>path.join(root,p);
assert.ok(!fs.existsSync(out('ledger.json')));
const prior='survey/cloud-sign-order-recovered-exact/evidence/',ev=json(pr(prior+'evidence.json'));
for(const [f,k] of [['task.json','task'],['proof.json','proof'],['Replay.lean','replay']])assert.equal(sha(read(pr(prior+f))),ev.sha256[k]);
const refs=['Replay','Arithmetic','GroupedPort'].map(n=>{const p=prior+n+'.lean',h=sha(read(pr(p)));assert.equal(h,sha(read('prefix/'+n+'.lean')));return {path:p,sha256:h,axioms:[]}});
for(const n of ['Replay','Arithmetic','GroupedPort','SignOriginalProbe',module,module+'-probe',module+'-raw',module+'-normalized'])copy(host+n+'.log','prefix/'+n+'.log');
for(const n of [module,module+'-probe',module+'-raw',module+'-normalized','SignOriginalProbe'])copy(host+n+'.lean','prefix/'+n+'.lean');
for(const n of ['official-cache-manifest.txt','cache-lookup.log','cache-ProxyType.log','cache-DeriveFintype.log'])copy(host+n,n);
const cand=json('candidates.json'),obs=json('observed.json'),names=cand.groups[module];assert.equal(names.length,10);
const lines={raw:read('prefix/'+module+'-raw.log').trimEnd().split('\n'),normalized:read('prefix/'+module+'-normalized.log').trimEnd().split('\n')};
assert.equal(lines.raw.length,2);assert.equal(lines.normalized.length,18);
const old=new Set([...readScopeSnapshot(root).ledger.entries.filter(e=>e.sourceKind==='theorem'&&e.paCertificate?.exact_import).map(e=>e.source),...json(pr('sources/comparisons.json')).declarations.map(e=>e.name)]);
const bridge=host+module+'.lean',entries=[],i={raw:0,normalized:0};
for(const n of names){
 const source=cand.sourceMap[n],theorem='Peanlib.'+module+'.exact_'+n;assert.ok(!old.has(source),'duplicate '+source);
 const normalized=obs[n].length>0,mode=normalized?'normalized':'raw',fresh=host+module+'-'+mode+'.lean',p=i[mode]*2;i[mode]++;
 const raw=JSON.parse(lines[mode][p]);assert.deepEqual(raw,obs[n]);assert.equal(lines[mode][p+1],"'"+theorem+"' does not depend on any axioms");
 const exact={theorem,comparison_path:bridge,comparison_sha256:hf(bridge),fresh_import_path:fresh,fresh_import_sha256:hf(fresh),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized,fresh_check_kind:normalized?'kernel_defeq_typed_let':'raw_source_declaration',source_type_axioms:raw};
 let ty,log;if(normalized){ty=normalizedTypeForDeclaration(read(out(bridge)),theorem);const report=host+'ExactImport-'+n+'.log';log=lines[mode].slice(p,p+2).join('\n')+'\n';write(report,log);Object.assign(exact,{normalized_type:ty,fresh_import_report_path:report,fresh_import_report_sha256:hf(report)});}
 const paCertificate={task_path:prior+'task.json',proof_path:prior+'proof.json',replay_path:prior+'Replay.lean',evidence_path:prior+'evidence.json',task_sha256:ev.sha256.task,proof_sha256:ev.sha256.proof,replay_sha256:ev.sha256.replay,zero_axiom_declarations:ev.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:exact};
 const e={source,sourceKind:'theorem',normalized,mathlibTypeAxioms:raw,...(normalized?{normalizedType:ty}:{}),encodingRoute:'PA-finite-ternary-sign-observer',arithmeticStatement:'Full original native sign observer over arbitrary source carrier with exactly its supplied order and decidability assumptions, or arbitrary ternary sign cast preserving exactly the supplied 0,1,-1 laws. Actual checked PA ternary tag bound, trichotomy and sign order interpretation classify the native output sign; native decision tree and supplied order projections reconstruct the full observer relations. No arbitrary carrier specialization, no original proof used transitively including opaque values. Full original raw source definitional equality and independent fresh zero saved proof verified.',bridge:theorem,bridgeFile:bridge,bridgeSHA256:hf(bridge),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:refs,paCertificate};
 auditExactMode(e,read(out(bridge)),read(out(fresh)),log);entries.push(e);
}
for(const n of ['prepare-gates.mjs','package-sign.mjs','build-guarded.sh','candidates.json','observed.json'])copy(base+'generator/'+n,n);
write(base+'entries.json',JSON.stringify(entries,null,2)+'\n');write('ledger.json',JSON.stringify({mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n');
write(base+'README.md','# Exact native ternary sign observers\n\nAll ten complete original Mathlib.Data.Sign.Defs declarations pass stock Lean 4.33.1 original raw type kernel-defeq and zero saved theorem axioms, actual PA arithmetic interpretation and underlying Replay.verified dependency, opaque-inclusive original proof exclusion and independent fresh raw source check. Nine carry the disclosed raw source type dependencies and fresh typed-let, one direct finite ternary cast has raw[] and fresh raw declaration. Original carrier, full supplied preorder/linear order and decidability remain. Original pinned Mathlib cache retrieved from new official anonymous endpoint for exactly three required modules in a separate isolate; every extra compiled companion SHA, exact official cache keys and original source Git pin are recorded, and stock original import independently succeeded. No shared cache change.\n');
console.log('PASS',entries.length,hf(base+'entries.json'),hf('ledger.json'));
