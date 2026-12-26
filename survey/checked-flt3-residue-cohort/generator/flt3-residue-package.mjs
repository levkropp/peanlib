import fs from 'node:fs';import path from 'node:path';import assert from 'node:assert/strict';import crypto from 'node:crypto';
import {reportReplay,serialize} from '../tools/records.mjs';import {auditExactMode,normalizedTypeForDeclaration} from '../tools/scope-coverage.mjs';
const dest='.work/flt3-residue-package',folder='survey/checked-flt3-residue-cohort/evidence',d=path.join(dest,folder);fs.mkdirSync(d,{recursive:true});
const copy=(orig,n)=>fs.copyFileSync(path.join('.work',orig,n),path.join(d,n));
for(const n of ['task.json','proof.json','Replay.lean','evidence.json'])copy('flt3-residue-checked',n);
for(const n of ['FLT3ResidueSupport.lean','FLT3ResidueSupport.audit.txt','FLT3ResidueReplay.lean','FLT3ResidueReplay.audit.txt','FLT3ResidueExact.lean','FLT3ResidueExact.audit.txt','namespace-isolation.json',...['exactCast','exactSigned'].flatMap(x=>['FLT3ResidueFresh'+x+'.lean','FLT3ResidueFresh'+x+'.audit.txt'])])copy('flt3-residue-exact',n);
const f=n=>folder+'/'+n,read=n=>fs.readFileSync(path.join(dest,n),'utf8'),sha=n=>crypto.createHash('sha256').update(fs.readFileSync(path.join(dest,n))).digest('hex');
const r=JSON.parse(read(f('evidence.json'))),cmp=f('FLT3ResidueExact.lean');
const replay=read(f('Replay.lean')),end='\nend Replay\n',i=replay.indexOf(end);
assert.equal(serialize(reportReplay(r.id,read(f('task.json')),read(f('proof.json')),replay.slice(0,i+end.length),replay,r.verification,r.standalone)),read(f('evidence.json')));
assert.equal(r.peanis,'0635186e36a48abecdb8b6631ecef31db10b353a');
const support=['FLT3ResidueReplay.lean','FLT3ResidueSupport.lean'].map(n=>({path:f(n),sha256:sha(f(n)),axioms:[]}));
for(const [n,local] of [
 ['survey/int-tranche-one/host/SignedEncoding.lean','.work/zsqrtd-order-mul-exact/SignedEncoding.lean'],
 ['survey/pnat-gcd/GraphHost.lean','.work/zsqrtd-order-mul-exact/GraphHost.lean'],
 ['.work/flt3-case1-package/survey/checked-flt3-case1-cohort/evidence/FLT3Case1Exact.lean','.work/flt3-case1-exact/FLT3Case1Exact.lean']]){
 const b=fs.readFileSync(n);assert.ok(b.equals(fs.readFileSync(local)),n);
 support.push({path:n.slice(n.indexOf('survey/')),sha256:crypto.createHash('sha256').update(b).digest('hex'),axioms:[]})
}
const ns=JSON.parse(read(f('namespace-isolation.json'))),pattern=new RegExp('\\b(?:'+Object.keys(ns.substitution).sort((a,b)=>b.length-a.length).join('|')+')\\b','g');
assert.equal(read(f('Replay.lean')).replace(pattern,k=>ns.substitution[k]),read(f('FLT3ResidueReplay.lean')));assert.equal(sha(f('Replay.lean')),ns.canonical_sha256);assert.equal(sha(f('FLT3ResidueReplay.lean')),ns.isolated_sha256);
const entries=[];
for(const [suffix,kind,raw] of [
 ['cube_of_castHom_ne_zero','exactCast',['propext','Quot.sound','Classical.choice']],['cube_of_not_dvd','exactSigned',['propext','Quot.sound']]]){
 const normalized=true,source='_private.Mathlib.NumberTheory.FLT.Three.0.'+suffix,thm='Peanlib.FLT3ResidueExact.'+kind,base='FLT3ResidueFresh'+kind,fresh=f(base+'.lean'),log=read(f(base+'.audit.txt'));
 assert.match(log,/opaque-inclusive transitive dependency audit: source absent; PA export reached; visited [1-9][0-9]*/);
 assert.ok(log.replaceAll(/\s+/g,' ').includes('normalized exact zero-axiom: '+source+'; raw source type dependencies: ['+raw.join(', ')+']'));
 assert.ok(read(f('FLT3ResidueExact.audit.txt')).includes('normalized exact zero-axiom '+source+' <- '+thm));
 const norm=normalized?normalizedTypeForDeclaration(read(cmp),thm):undefined;
 const exact={theorem:thm,comparison_path:cmp,comparison_sha256:sha(cmp),fresh_import_path:fresh,fresh_import_sha256:sha(fresh),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized,fresh_check_kind:normalized?'kernel_defeq_typed_let':'raw_source_declaration',source_type_axioms:raw,...(normalized?{normalized_type:norm}:{})};
 const cert={evidence_path:f('evidence.json'),task_path:f('task.json'),proof_path:f('proof.json'),replay_path:f('Replay.lean'),task_sha256:sha(f('task.json')),proof_sha256:sha(f('proof.json')),replay_sha256:sha(f('Replay.lean')),zero_axiom_declarations:r.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:exact,namespace_isolation_path:f('namespace-isolation.json'),namespace_isolation_sha256:sha(f('namespace-isolation.json')),namespace_isolated_negative_export:'FLT3ResidueReplay.exportedNegative'};
 const e={source,sourceKind:'theorem',normalized,mathlibTypeAxioms:raw,...(normalized?{normalizedType:norm}:{}),encodingRoute:'checked-stock-v3-fermat-exponent-three-finite-signed-residue-cube',arithmeticStatement:JSON.stringify(JSON.parse(read(f('task.json')))[1]),bridge:thm,bridgeFile:cmp,bridgeSHA256:sha(cmp),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:support,paCertificate:cert};
 auditExactMode(e,read(cmp),read(fresh));entries.push(e);console.log('canonical actual receipt, original type, independent saved zero, raw deps and PA lineage passed',source,r.sha256.task)
}
fs.writeFileSync(path.join(dest,'scope-evidence-fragment.json'),JSON.stringify({schemaVersion:1,mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n');
const gen=path.join(d,'../generator');fs.mkdirSync(gen,{recursive:true});for(const n of ['flt3-residue-v3.mjs','flt3-residue-package.mjs'])fs.copyFileSync(path.join('.work',n),path.join(gen,n));
