import fs from 'node:fs';import path from 'node:path';import assert from 'node:assert/strict';
import {sha} from '../peanlib-release-cloud/tools/environment.mjs';
import {auditExactMode,normalizedTypeForDeclaration} from '../peanlib-release-cloud/tools/scope-coverage.mjs';
const root=path.resolve('../peanlib-release-cloud'),own=process.cwd(),module='CycleFiniteConcrete',base=module==='CycleDomainTransport'?'survey/cycle-domain-transport-exact/':'survey/cycle-finite-concrete-exact/',host=base+'host/',release=path.join(own,'release-'+module+'');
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
const p1='survey/list-formperm-pointwise-exact/host/',p2='survey/list-formperm-modulo-exact/host/',p3='survey/samecycle-direct-exponent-exact/host/',p4='survey/list-formperm-power-exact/host/',refs=[];
for(const [n,p] of [['CanonicalSupport',p1],['ListFormPermNative',p1],['ReplayModulo',p2],['ModuloSupport',p2],['ReplayExponent',p3],['SameCycleExponentLink',p3],['SameCycleCore',p3],['SameCycleTransport',p3],['ListFormPermModulo',p2],['ReplayMulAdd',p4],['RemainderSupport',p4],['ListFormPermPower',p4]]){
 const f=p+n+'.lean';assert.equal(sha(read('prefix/'+n+'.lean')),sha(read(pr(f))));refs.push({path:f,sha256:sha(read(pr(f))),axioms:[]});copy(host+n+'.log','prefix/'+n+'.log');
}
copy(host+'Replay.log','prefix/Replay.log');
for(const n of [module,module+'-probe',module+'-normalized']){
 copy(host+n+'.lean','prefix/'+n+'.lean');copy(host+n+'.log','prefix/'+n+'.log');
}
const core='survey/cycle-domain-transport-exact/host/CycleDomainCore.lean';assert.equal(sha(read('prefix/CycleDomainCore.lean')),sha(read('release-CycleDomainTransport/'+core)));refs.push({path:core,sha256:sha(read('prefix/CycleDomainCore.lean')),axioms:[]});
const fresh=host+module+'-normalized.lean',bridge=host+module+'.lean';
const obs=json('observed-finite.json'),cand=json('candidates.json'),names=cand.groups[module].filter(n=>obs[n]);assert.equal(names.length,5);
const lines=read('prefix/'+module+'-normalized.log').trimEnd().split('\n');assert.equal(lines.length,2*names.length);
const old=new Set([...json(pr('sources/scope-evidence.json')).entries.filter(e=>e.sourceKind==='theorem'&&e.paCertificate?.exact_import).map(e=>e.source),...json(pr('sources/comparisons.json')).declarations.map(e=>e.name)]);
const entries=[];
for(const [i,n] of names.entries()){
 const source=cand.sourceMap[n],theorem='Peanlib.'+module+'.exact_'+n;assert.ok(!old.has(source),'duplicate '+source);
 const raw=JSON.parse(lines[i*2]);assert.deepEqual(raw,obs[n]);assert.ok(raw.length);assert.equal(lines[i*2+1],"'"+theorem+"' does not depend on any axioms");
 const normalized=true,ty=normalizedTypeForDeclaration(read(out(bridge)),theorem),log=lines.slice(i*2,i*2+2).join('\n')+'\n';
 const report=host+'ExactImport-'+n+'.log';write(report,log);
 const exact={theorem,comparison_path:bridge,comparison_sha256:hf(bridge),fresh_import_path:fresh,fresh_import_sha256:hf(fresh),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized,fresh_check_kind:'kernel_defeq_typed_let',source_type_axioms:raw,normalized_type:ty,fresh_import_report_path:report,fresh_import_report_sha256:hf(report)};
 const extra=n==='nodup_of_pairwise_disjoint_cycles'?[]:[modulo,muladd].map(({zeroAxiomDeclarations,...e})=>e);
 const paCertificate={task_path:index.task_path,proof_path:index.proof_path,replay_path:index.replay_path,evidence_path:index.evidence_path,task_sha256:index.sha256.task,proof_sha256:index.sha256.proof,replay_sha256:index.sha256.replay,zero_axiom_declarations:index.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:exact,...(extra.length?{supporting_pa_certificates:extra}:{})};
 const e={source,sourceKind:'theorem',normalized,mathlibTypeAxioms:raw,normalizedType:ty,encodingRoute:'PA-finite-index-and-modular-residue-native-cycle-list-and-swap',arithmeticStatement:'Full original generic finite list, swap or pairwise-disjoint cycle theorem. Actual finite PA index witnesses identify members of a list or singleton and prove pairwise nonrepetition. For the four swap/list orbit sources the complete native cyclic traversal uses the independent PA modular and modulus-multiple receipts, with arbitrary supplied carrier and DecidableEq only when required. Full original source proof excluded transitively including opaque values.',bridge:theorem,bridgeFile:bridge,bridgeSHA256:hf(bridge),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:[{path:index.replay_path,sha256:index.sha256.replay,axioms:[]},...refs],paCertificate};
 auditExactMode(e,read(out(bridge)),read(out(fresh)),log);entries.push(e);
}
for(const n of ['prepare-gates.mjs','package-finite.mjs','build-guarded.sh','candidates.json','observed-finite.json'])copy(base+'generator/'+n,n);
write(base+'entries.json',JSON.stringify(entries,null,2)+'\n');write('ledger.json',JSON.stringify({mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n');
write(base+'README.md','# Exact native list-cycle and swap finite arithmetic proofs\n\nFive complete original declarations independently pass stock Lean 4.33.1 raw kernel definitional equality, saved zero axioms, and fresh raw typed-let; all source dependencies disclosed. The finite list-index certificate carries actual witness extraction for nonrepetition, and the four swap and list-orbit declarations use the additional immutable PA modular and modulus-multiple roots. The arbitrary supplied carrier and original hypotheses are preserved. No original proof used even through opaque values. The verified CycleDomainCore.lean is the separate companion 16-source packet; all other dependencies point to previously published immutable sources.\n');
console.log('PASS',entries.length,hf(base+'entries.json'),hf('ledger.json'));
