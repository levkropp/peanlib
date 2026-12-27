import fs from 'node:fs';import path from 'node:path';import assert from 'node:assert/strict';
import {sha} from '../peanlib-release-cloud/tools/environment.mjs';
import {auditExactMode,normalizedTypeForDeclaration} from '../peanlib-release-cloud/tools/scope-coverage.mjs';
const root=path.resolve('../peanlib-release-cloud'),own=process.cwd(),module=process.argv[2];assert.ok(['ListFormPermPower','ListFormPermNext'].includes(module));
const power=module==='ListFormPermPower',tag=power?'list-formperm-power-exact':'list-formperm-next-exact',base='survey/'+tag+'/',host=base+'host/',release=path.join(own,'release-'+tag);
const read=p=>fs.readFileSync(p,'utf8').replaceAll('\r\n','\n'),json=p=>JSON.parse(read(p)),out=p=>path.join(release,p),write=(p,data)=>{fs.mkdirSync(path.dirname(out(p)),{recursive:true});fs.writeFileSync(out(p),data)},copy=(p,src)=>write(p,read(src)),hf=p=>sha(read(out(p))),pr=p=>path.join(root,p);
assert.ok(!fs.existsSync(out('ledger.json')));
const getReceipt=d=>{
 const e=json(pr(d[3]));for(let i=0;i<3;i++)assert.equal(sha(read(pr(d[i]))),e.sha256[['task','proof','replay'][i]]);
 return {task_path:d[0],proof_path:d[1],replay_path:d[2],evidence_path:d[3],sha256:e.sha256,zeroAxiomDeclarations:e.zeroAxiomDeclarations};
};
const index=getReceipt(['task.json','proof.json','Replay.lean','evidence.json'].map(n=>'survey/finite-data/list-sort-insert-core/receipt/'+n));
const modulo=getReceipt(['task.json','proof.json','Replay.lean','evidence.json'].map(n=>'survey/finite-data/fin-rotate-mod/receipt/'+n));
const muladd=getReceipt(['tasks/nat_mod_eq_modulus_mul_add.json','proofs/nat_mod_eq_modulus_mul_add.json','replays/nat_mod_eq_modulus_mul_add.lean','evidence/nat_mod_eq_modulus_mul_add.json']);
assert.equal(sha(read('prefix/Replay.lean')),index.sha256.replay);
assert.equal(sha(read('standalone-modulo/Replay.lean')),modulo.sha256.replay);
if(power)assert.equal(sha(read('standalone-muladd/Replay.lean')),muladd.sha256.replay);
const p1='survey/list-formperm-pointwise-exact/host/',p2='survey/list-formperm-modulo-exact/host/',refs=[];
for(const [n,p] of [['CanonicalSupport',p1],['ListFormPermNative',p1],['ReplayModulo',p2],['ModuloSupport',p2],['ListFormPermModulo',p2]]){
 const f=p+n+'.lean';assert.equal(sha(read('prefix/'+n+'.lean')),sha(read(pr(f))));refs.push({path:f,sha256:sha(read(pr(f))),axioms:[]});copy(host+n+'.log','prefix/'+n+'.log');
}
const bridge=host+module+'.lean';
if(power){
 const aa=read('prefix/Replay.lean'),bb=read('standalone-muladd/Replay.lean'),ai=aa.indexOf('namespace Replay'),bi=bb.indexOf('namespace Replay');assert.ok(aa.slice(0,ai).startsWith(bb.slice(0,bi)));
 assert.equal(read('prefix/ReplayMulAdd.lean'),'import Replay\n'+bb.slice(bi).replaceAll('namespace Replay','namespace ReplayMulAdd').replaceAll('end Replay','end ReplayMulAdd'));
 for(const n of ['ReplayMulAdd','RemainderSupport']){copy(host+n+'.lean','prefix/'+n+'.lean');copy(host+n+'.log','prefix/'+n+'.log');refs.push({path:host+n+'.lean',sha256:hf(host+n+'.lean'),axioms:[]});}
 copy(host+'StandaloneMulAddReplay.log','standalone-muladd/Replay.log');
}
copy(host+'Replay.log','prefix/Replay.log');copy(host+'StandaloneModuloReplay.log','standalone-modulo/Replay.log');
copy(host+module+'.lean','prefix/'+module+'.lean');copy(host+module+'.log','prefix/'+module+'.log');
for(const n of [module+'-probe',module+'-normalized']){copy(host+n+'.lean','prefix/'+n+'.lean');copy(host+n+'.log','prefix/'+n+'.log');}
copy(host+'Concrete.log','prefix/Concrete.log');copy(host+'Concrete-olean.sha256','prefix/Concrete-olean.sha256');
const freshName=module+'-normalized',fresh=host+freshName+'.lean';
const obs=json('observed-'+module+'.json'),names=json('candidates.json').groups[module].filter(n=>obs[n]);const lines=read('prefix/'+freshName+'.log').trimEnd().split('\n');assert.equal(lines.length,names.length*2);assert.ok(names.length);
const old=new Set([...json(pr('sources/scope-evidence.json')).entries.filter(e=>e.sourceKind==='theorem'&&e.paCertificate?.exact_import).map(e=>e.source),...json(pr('sources/comparisons.json')).declarations.map(e=>e.name)]);
const needMul=new Set(['formPerm_pow_apply_getElem','formPerm_pow_apply_head','isCycle_formPerm','pairwise_sameCycle_formPerm']);
const entries=[];
for(const [i,n] of names.entries()){
 const source='List.'+n,theorem='Peanlib.'+module+'.exact_'+n;assert.ok(!old.has(source),'duplicate '+source);
 const raw=JSON.parse(lines[i*2]);assert.deepEqual(raw,obs[n]);assert.ok(raw.length);assert.equal(lines[i*2+1],"'"+theorem+"' does not depend on any axioms");
 const normalized=true,ty=normalizedTypeForDeclaration(read(out(bridge)),theorem),log=lines.slice(i*2,i*2+2).join('\n')+'\n';
 const report=host+'ExactImport-'+n+'.log';write(report,log);
 const exact={theorem,comparison_path:bridge,comparison_sha256:hf(bridge),fresh_import_path:fresh,fresh_import_sha256:hf(fresh),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized,fresh_check_kind:'kernel_defeq_typed_let',source_type_axioms:raw,normalized_type:ty,fresh_import_report_path:report,fresh_import_report_sha256:hf(report)};
 const extra=[...(n==='form_perm_zpow_apply_mem_imp_mem'?[]:[modulo]),...(needMul.has(n)?[muladd]:[])].map(({zeroAxiomDeclarations,...e})=>e);
 const paCertificate={task_path:index.task_path,proof_path:index.proof_path,replay_path:index.replay_path,evidence_path:index.evidence_path,task_sha256:index.sha256.task,proof_sha256:index.sha256.proof,replay_sha256:index.sha256.replay,zero_axiom_declarations:index.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:exact,...(extra.length?{supporting_pa_certificates:extra}:{})};
 const e={source,sourceKind:'theorem',normalized,mathlibTypeAxioms:raw,normalizedType:ty,encodingRoute:power?'PA-finite-index-and-modular-residue-finite-iterate':'PA-finite-index-and-modular-residue-next',arithmeticStatement:'Actual full native generic finite list permutation theorem with arbitrary supplied carrier and DecidableEq. Complete finite index/member and modular residue certificates carry the cyclic read, finite iterate witness, signed power membership, disjointness, or native next result as applicable. Original source full type matches the clean constructor representation definitionally. All used PA root reachability verified explicitly, including opaque source exclusion.',bridge:theorem,bridgeFile:bridge,bridgeSHA256:hf(bridge),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:[{path:index.replay_path,sha256:index.sha256.replay,axioms:[]},...refs],paCertificate};
 auditExactMode(e,read(out(bridge)),read(out(fresh)),log);entries.push(e);
}
for(const name of ['prepare-gates.mjs','package-power.mjs','build-guarded.sh','build-concrete-isolated.sh','candidates.json','observed-'+module+'.json'])copy(base+'generator/'+name,name);
write(base+'entries.json',JSON.stringify(entries,null,2)+'\n');write('ledger.json',JSON.stringify({mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n');
write(base+'README.md','# Exact native finite permutation power or next proof\n\nThe whole original generic source types match stock Lean 4.33.1, independently checked literal raw typed-let with zero saved axioms. The original arbitrary carrier and DecidableEq remain. Actual used immutable PA index, modular residue and arbitrary modulus multiplier roots are disclosed per source. Prior standalone replays are freshly checked, linked modules use exact verified common prefix and renamed namespace only. The pinned original Mathlib.GroupTheory.Perm.Cycle.Concrete source was independently compiled in private overlay, blob 14a488c67598bfad0c50beb375025262cd823991, SHA198f33ff882d42376cb3ec73f603b849b50d6786d4b7cca758ac2dad5d758a65; compiled digest and stock log retained. No arbitrary function equality or nominal carrier substitution.\n');
console.log('PASS',entries.length,hf(base+'entries.json'),hf('ledger.json'));
