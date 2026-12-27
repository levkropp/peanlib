import fs from 'node:fs';import path from 'node:path';import assert from 'node:assert/strict';
import {sha} from '../peanlib-release-cloud/tools/environment.mjs';
import {auditExactMode,normalizedTypeForDeclaration} from '../peanlib-release-cloud/tools/scope-coverage.mjs';
const root=path.resolve('../peanlib-release-cloud'),own=process.cwd(),module=process.argv[2]||'PermPeriodTransport',base=module==='PermPeriodTransport'?'survey/perm-period-arithmetic-exact/':'survey/samecycle-directional-exact/',host=base+'host/',release=path.join(own,'release-'+module+'');
const read=p=>fs.readFileSync(p,'utf8').replaceAll('\r\n','\n'),json=p=>JSON.parse(read(p)),out=p=>path.join(release,p),write=(p,data)=>{fs.mkdirSync(path.dirname(out(p)),{recursive:true});fs.writeFileSync(out(p),data)},copy=(p,src)=>write(p,read(src)),hf=p=>sha(read(out(p))),pr=p=>path.join(root,p);
assert.ok(!fs.existsSync(out('ledger.json')));
const getReceipt=d=>{
 const e=json(pr(d[3]));for(let i=0;i<3;i++)assert.equal(sha(read(pr(d[i]))),e.sha256[['task','proof','replay'][i]]);
 return {task_path:d[0],proof_path:d[1],replay_path:d[2],evidence_path:d[3],sha256:e.sha256,zeroAxiomDeclarations:e.zeroAxiomDeclarations};
};
const index=getReceipt(['task.json','proof.json','Replay.lean','evidence.json'].map(n=>'survey/finite-data/list-sort-insert-core/receipt/'+n));
const modulo=getReceipt(['task.json','proof.json','Replay.lean','evidence.json'].map(n=>'survey/finite-data/fin-rotate-mod/receipt/'+n));
const muladd=getReceipt(['tasks/nat_mod_eq_modulus_mul_add.json','proofs/nat_mod_eq_modulus_mul_add.json','replays/nat_mod_eq_modulus_mul_add.lean','evidence/nat_mod_eq_modulus_mul_add.json']);
const original='survey/samecycle-direct-exponent-exact/receipt/',direct=json(pr(original+'evidence.json'));assert.equal(direct.peanis,'0635186e36a48abecdb8b6631ecef31db10b353a');assert.equal(direct.receiptSchema,'peanis/checked-pa/v1');
for(const [f,k] of [['task.json','task'],['proof.json','proof'],['Replay.lean','replay']])assert.equal(sha(read(pr(original+f))),direct.sha256[k]);
const re=original;
assert.equal(sha(read('prefix/Replay.lean')),index.sha256.replay);
const p1='survey/list-formperm-pointwise-exact/host/',p2='survey/list-formperm-modulo-exact/host/',p3='survey/samecycle-direct-exponent-exact/host/',p4='survey/list-formperm-power-exact/host/',p5='survey/cycle-domain-transport-exact/host/',refs=[];
for(const [n,p] of [['CanonicalSupport',p1],['ListFormPermNative',p1],['ReplayModulo',p2],['ModuloSupport',p2],['ReplayExponent',p3],['SameCycleExponentLink',p3],['SameCycleCore',p3],['SameCycleTransport',p3],['CycleDomainCore',p5],...(module==='PermPeriodTransport'?[['ListFormPermModulo',p2],['ReplayMulAdd',p4],['RemainderSupport',p4]]:[['CycleDomainTransport',p5]])]){
 const f=p+n+'.lean';assert.equal(sha(read('prefix/'+n+'.lean')),sha(read(pr(f))));refs.push({path:f,sha256:sha(read(pr(f))),axioms:[]});copy(host+n+'.log','prefix/'+n+'.log');
}
copy(host+'Replay.log','prefix/Replay.log');
for(const n of [...(module==='PermPeriodTransport'?['PermPeriodCore']:[]),module,module+'-probe',module+'-normalized']){
 copy(host+n+'.lean','prefix/'+n+'.lean');copy(host+n+'.log','prefix/'+n+'.log');
}
for(const n of module==='PermPeriodTransport'?['PermPeriodCore']:[])refs.push({path:host+n+'.lean',sha256:hf(host+n+'.lean'),axioms:[]});
const fresh=host+module+'-normalized.lean',bridge=host+module+'.lean';
const observed=module==='PermPeriodTransport'?'observed-period.json':'observed-directional.json',obs=json(observed),cand=json('candidates.json'),names=cand.groups[module].filter(n=>obs[n]);assert.equal(names.length,cand.groups[module].length);
const lines=read('prefix/'+module+'-normalized.log').trimEnd().split('\n');assert.equal(lines.length,2*names.length);
const old=new Set([...json(pr('sources/scope-evidence.json')).entries.filter(e=>e.sourceKind==='theorem'&&e.paCertificate?.exact_import).map(e=>e.source),...json(pr('sources/comparisons.json')).declarations.map(e=>e.name)]);
const entries=[];
for(const [i,n] of names.entries()){
 const source=cand.sourceMap[n],theorem='Peanlib.'+module+'.exact_'+n;assert.ok(!old.has(source),'duplicate '+source);
 const raw=JSON.parse(lines[i*2]);assert.deepEqual(raw,obs[n]);assert.ok(raw.length);assert.equal(lines[i*2+1],"'"+theorem+"' does not depend on any axioms");
 const normalized=true,ty=normalizedTypeForDeclaration(read(out(bridge)),theorem),log=lines.slice(i*2,i*2+2).join('\n')+'\n';
 const report=host+'ExactImport-'+n+'.log';write(report,log);
 const exact={theorem,comparison_path:bridge,comparison_sha256:hf(bridge),fresh_import_path:fresh,fresh_import_sha256:hf(fresh),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized,fresh_check_kind:'kernel_defeq_typed_let',source_type_axioms:raw,normalized_type:ty,fresh_import_report_path:report,fresh_import_report_sha256:hf(report)};
 const period=module==='PermPeriodTransport'&&!n.startsWith('apply_');
 const p=period?modulo:{task_path:re+'task.json',proof_path:re+'proof.json',replay_path:re+'Replay.lean',evidence_path:re+'evidence.json',sha256:direct.sha256,zeroAxiomDeclarations:direct.zeroAxiomDeclarations};
 const extra=(period?[muladd]:module==='SameCycleDirectional'?[modulo]:[]).map(({zeroAxiomDeclarations,...e})=>e);
 const paCertificate={task_path:p.task_path,proof_path:p.proof_path,replay_path:p.replay_path,evidence_path:p.evidence_path,task_sha256:p.sha256.task,proof_sha256:p.sha256.proof,replay_sha256:p.sha256.replay,zero_axiom_declarations:p.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:exact,...(extra.length?{supporting_pa_certificates:extra}:{})};
 const e={source,sourceKind:'theorem',normalized,mathlibTypeAxioms:raw,normalizedType:ty,encodingRoute:period?'PA-finite-period-modulus-reduction':module==='PermPeriodTransport'?'PA-finite-exponent-additive-commutation':'PA-full-directional-finite-signed-orbit',arithmeticStatement:period?'Complete original native arbitrary permutation theorem about fixed points, two-cycle disjunction or disjoint support of signed or unsigned powers. A general finite count modulo positive pointwise period is established by actual checked PA residue successor, modulus-multiple, small/self residue cases and constructive native finite iteration. The arbitrary original carrier and hypotheses are not specialized; original proof excluded transitively including opaque values.':module==='PermPeriodTransport'?'Complete original generic signed or unsigned fixed-point transport across powers. Actual independently checked PA additive exponent commutation shifts finite iteration from left to right and native cancellation via the supplied permutation proves the iff.':'Complete original directional finite signed orbit witness transport using actual checked PA additive signed gap and independently verified finite cancellation; entire original arbitrary carrier and assumptions retained. Independent actual original source gate and opaque proof exclusion.',bridge:theorem,bridgeFile:bridge,bridgeSHA256:hf(bridge),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:[{path:index.replay_path,sha256:index.sha256.replay,axioms:[]},...refs],paCertificate};
 auditExactMode(e,read(out(bridge)),read(out(fresh)),log);entries.push(e);
}
for(const n of ['prepare-gates.mjs','package-period.mjs','build-guarded.sh','candidates.json',observed])copy(base+'generator/'+n,n);
write(base+'entries.json',JSON.stringify(entries,null,2)+'\n');write('ledger.json',JSON.stringify({mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n');
write(base+'README.md','# Exact finite-period arithmetic or directional signed orbit witness\n\nAll included full actual Mathlib declarations independently pass stock Lean 4.33.1 raw kernel defeq and fresh raw typed-let with zero saved proof axioms. Every original source proof excluded including opaque traversal. Required actual PA roots are declared per source; actual positive pointwise period residue reduction uses modulus-multiple and residue successor or direct additive commutation, and directional signed-gap transports use both exact prior roots. No arbitrary function equality or global finite carrier specialization.\n');
console.log('PASS',entries.length,hf(base+'entries.json'),hf('ledger.json'));
