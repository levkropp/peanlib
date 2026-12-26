import fs from 'node:fs';import path from 'node:path';import assert from 'node:assert/strict';import crypto from 'node:crypto';
import {reportReplay,serialize} from '../tools/records.mjs';import {auditExactMode,normalizedTypeForDeclaration} from '../tools/scope-coverage.mjs';
const dest='.work/zsqrtd-order-mul-package',folder='survey/checked-zsqrtd-order-mul-cohort/evidence',d=path.join(dest,folder);fs.mkdirSync(d,{recursive:true});
const copy=(orig,n)=>fs.copyFileSync(path.join('.work',orig,n),path.join(d,n));
for(const n of ['task.json','proof.json','Replay.lean','evidence.json'])copy('zsqrtd-order-mul-checked',n);
for(const n of ['ZsqrtdMulSupport.lean','ZsqrtdMulSupport.audit.txt','ZsqrtdMulReplay.lean','ZsqrtdMulReplay.audit.txt','ZsqrtdMulExact.lean','ZsqrtdMulExact.audit.txt','namespace-isolation.json',...['exactMul','exactScalar','exactSqrt','exactPositiveLeft','exactMulNonneg'].flatMap(x=>['ZsqrtdMulFresh'+x+'.lean','ZsqrtdMulFresh'+x+'.audit.txt'])])copy('zsqrtd-order-mul-exact',n);
const f=n=>folder+'/'+n,read=n=>fs.readFileSync(path.join(dest,n),'utf8'),sha=n=>crypto.createHash('sha256').update(fs.readFileSync(path.join(dest,n))).digest('hex');
const r=JSON.parse(read(f('evidence.json'))),cmp=f('ZsqrtdMulExact.lean');
const replay=read(f('Replay.lean')),end='\nend Replay\n',i=replay.indexOf(end);
assert.equal(serialize(reportReplay(r.id,read(f('task.json')),read(f('proof.json')),replay.slice(0,i+end.length),replay,r.verification,r.standalone)),read(f('evidence.json')));
assert.equal(r.peanis,'0635186e36a48abecdb8b6631ecef31db10b353a');
const support=['ZsqrtdMulReplay.lean','ZsqrtdMulSupport.lean'].map(n=>({path:f(n),sha256:sha(f(n)),axioms:[]}));
for(const n of ['survey/int-tranche-one/host/SignedEncoding.lean','survey/pnat-gcd/GraphHost.lean']){
 const b=fs.readFileSync(n),local=fs.readFileSync('.work/zsqrtd-order-mul-exact/'+path.basename(n));assert.ok(b.equals(local),n);
 support.push({path:n,sha256:crypto.createHash('sha256').update(b).digest('hex'),axioms:[]})
}
const ns=JSON.parse(read(f('namespace-isolation.json'))),pattern=new RegExp('\\b(?:'+Object.keys(ns.substitution).sort((a,b)=>b.length-a.length).join('|')+')\\b','g');
assert.equal(read(f('Replay.lean')).replace(pattern,k=>ns.substitution[k]),read(f('ZsqrtdMulReplay.lean')));assert.equal(sha(f('Replay.lean')),ns.canonical_sha256);assert.equal(sha(f('ZsqrtdMulReplay.lean')),ns.isolated_sha256);
const entries=[];
for(const [suffix,kind,normalized] of [
 ['nonneg_mul','exactMul',false],['nonneg_smul','exactScalar',true],['nonneg_muld','exactSqrt',false],['nonneg_mul_lem','exactPositiveLeft',false],['mul_nonneg','exactMulNonneg',true]]){
 const source='Zsqrtd.'+suffix,thm='Peanlib.ZsqrtdMulExact.'+kind,base='ZsqrtdMulFresh'+kind,fresh=f(base+'.lean'),raw=normalized?['propext']:[],log=read(f(base+'.audit.txt'));
 assert.match(log,/opaque-inclusive transitive dependency audit: source absent; PA export reached; visited [1-9][0-9]*/);assert.ok(log.includes((normalized?'normalized':'direct')+' exact zero-axiom: '+source+'; raw source type dependencies: ['+raw.join(', ')+']'));assert.ok(read(f('ZsqrtdMulExact.audit.txt')).includes('normalized exact zero-axiom '+source+' <- '+thm));
 const norm=normalized?normalizedTypeForDeclaration(read(cmp),thm):undefined;
 const exact={theorem:thm,comparison_path:cmp,comparison_sha256:sha(cmp),fresh_import_path:fresh,fresh_import_sha256:sha(fresh),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized,fresh_check_kind:normalized?'kernel_defeq_typed_let':'raw_source_declaration',source_type_axioms:raw,...(normalized?{normalized_type:norm}:{})};
 const cert={evidence_path:f('evidence.json'),task_path:f('task.json'),proof_path:f('proof.json'),replay_path:f('Replay.lean'),task_sha256:sha(f('task.json')),proof_sha256:sha(f('proof.json')),replay_sha256:sha(f('Replay.lean')),zero_axiom_declarations:r.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:exact,namespace_isolation_path:f('namespace-isolation.json'),namespace_isolation_sha256:sha(f('namespace-isolation.json')),namespace_isolated_negative_export:'ZsqrtdMulReplay.exportedNegative'};
 const e={source,sourceKind:'theorem',normalized,mathlibTypeAxioms:raw,...(normalized?{normalizedType:norm}:{}),encodingRoute:'checked-stock-v3-all-sign-quadratic-product-order-closure',arithmeticStatement:JSON.stringify(JSON.parse(read(f('task.json')))[1]),bridge:thm,bridgeFile:cmp,bridgeSHA256:sha(cmp),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:support,paCertificate:cert};
 auditExactMode(e,read(cmp),read(fresh));entries.push(e);console.log('canonical actual receipt, original type, independent saved zero, raw deps and PA lineage passed',source,r.sha256.task)
}
fs.writeFileSync(path.join(dest,'scope-evidence-fragment.json'),JSON.stringify({schemaVersion:1,mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n');
const gen=path.join(d,'../generator');fs.mkdirSync(gen,{recursive:true});for(const n of ['zsqrtd-order-mul-v3.mjs','zsqrtd-order-mul-package.mjs'])fs.copyFileSync(path.join('.work',n),path.join(gen,n));
