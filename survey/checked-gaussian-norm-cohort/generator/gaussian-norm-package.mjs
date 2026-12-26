import fs from 'node:fs';import path from 'node:path';import assert from 'node:assert/strict';import crypto from 'node:crypto';import {reportReplay,serialize} from '../tools/records.mjs';import {auditExactMode,normalizedTypeForDeclaration} from '../tools/scope-coverage.mjs';
const dest='.work/gaussian-norm-package',folder='survey/checked-gaussian-norm-cohort/evidence',d=path.join(dest,folder);fs.mkdirSync(d,{recursive:true});
const copy=(orig,n)=>fs.copyFileSync(path.join('.work',orig,n),path.join(d,n));for(const n of ['task.json','proof.json','Replay.lean','evidence.json'])copy('gaussian-norm-checked',n);for(const n of ['GaussianNormSupport.lean','GaussianNormSupport.audit.txt','GaussianNormExact.lean','GaussianNormExact.audit.txt','GaussianNormFreshnormNonneg.lean','GaussianNormFreshnormNonneg.audit.txt','GaussianNormFreshnormZero.lean','GaussianNormFreshnormZero.audit.txt','GaussianNormFreshnormPos.lean','GaussianNormFreshnormPos.audit.txt','GaussianNormFreshnormAbs.lean','GaussianNormFreshnormAbs.audit.txt','GaussianNormFreshnormMagnitude.lean','GaussianNormFreshnormMagnitude.audit.txt','GaussianNormReplay.lean','GaussianNormReplay.audit.txt','namespace-isolation.json'])copy('gaussian-norm-exact',n);
const f=n=>folder+'/'+n,read=n=>fs.readFileSync(path.join(dest,n),'utf8'),sha=n=>crypto.createHash('sha256').update(fs.readFileSync(path.join(dest,n))).digest('hex');
const r=JSON.parse(read(f('evidence.json'))),cmp=f('GaussianNormExact.lean'),raw=[];
const replay=read(f('Replay.lean')),end='\nend Replay\n',i=replay.indexOf(end);assert.equal(serialize(reportReplay(r.id,read(f('task.json')),read(f('proof.json')),replay.slice(0,i+end.length),replay,r.verification,r.standalone)),read(f('evidence.json')));
assert.equal(r.peanis,'0635186e36a48abecdb8b6631ecef31db10b353a');const done=new Set(JSON.parse(fs.readFileSync('../peanlib-current-6645-names.json')).exactNames),entries=[];
const support=['GaussianNormReplay.lean','GaussianNormSupport.lean'].map(n=>({path:f(n),sha256:sha(f(n)),axioms:[]}));
for(const [file,canonical] of [
['.work/fermat-four-exact/FermatFourSupport.lean','.work/fermat-four-package/survey/checked-fermat-four-cohort/evidence/FermatFourSupport.lean'],
['.work/int-fib-cassini-exact/IntPrimeSupport.lean','survey/int-prime-coprime-cohort/host/IntPrimeSupport.lean'],
['.work/int-fib-cassini-exact/IntGcdSupport.lean','survey/int-gcd-auto-cohort/host/IntGcdSupport.lean'],
['.work/int-fib-cassini-exact/SignedEncoding.lean','survey/int-tranche-one/host/SignedEncoding.lean']]) {
const b=fs.readFileSync(file);assert.ok(b.equals(fs.readFileSync(canonical)),file);support.push({path:canonical.slice(canonical.indexOf('survey/')),sha256:crypto.createHash('sha256').update(b).digest('hex'),axioms:[]})}
const ns=JSON.parse(read(f('namespace-isolation.json'))),pattern=new RegExp('\\b(?:'+Object.keys(ns.substitution).sort((a,b)=>b.length-a.length).join('|')+')\\b','g');assert.equal(read(f('Replay.lean')).replace(pattern,k=>ns.substitution[k]),read(f('GaussianNormReplay.lean')));assert.equal(sha(f('Replay.lean')),ns.canonical_sha256);assert.equal(sha(f('GaussianNormReplay.lean')),ns.isolated_sha256);
for(const [source,thm,kind,visited] of [
['GaussianInt.norm_nonneg','Peanlib.GaussianNorm.normNonneg','normNonneg',702],
['GaussianInt.norm_eq_zero','Peanlib.GaussianNorm.normZero','normZero',699],
['GaussianInt.norm_pos','Peanlib.GaussianNorm.normPos','normPos',733],
['GaussianInt.abs_natCast_norm','Peanlib.GaussianNorm.normAbs','normAbs',682],
['GaussianInt.natAbs_norm_eq','Peanlib.GaussianNorm.normMagnitude','normMagnitude',692]]){const fresh=f('GaussianNormFresh'+kind+'.lean');
assert.ok(read(f('GaussianNormFresh'+kind+'.audit.txt')).includes('opaque-inclusive transitive dependency audit: source absent; PA export reached; visited '+visited+'\ndirect exact zero-axiom: '+source+'; raw source type dependencies: []'));assert.ok(read(f('GaussianNormExact.audit.txt')).includes('normalized exact zero-axiom '+source+' <- '+thm));
const norm=normalizedTypeForDeclaration(read(cmp),thm);
const exact={theorem:thm,comparison_path:cmp,comparison_sha256:sha(cmp),fresh_import_path:fresh,fresh_import_sha256:sha(fresh),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:false,fresh_check_kind:'raw_source_declaration',source_type_axioms:raw};
const cert={evidence_path:f('evidence.json'),task_path:f('task.json'),proof_path:f('proof.json'),replay_path:f('Replay.lean'),task_sha256:sha(f('task.json')),proof_sha256:sha(f('proof.json')),replay_sha256:sha(f('Replay.lean')),zero_axiom_declarations:r.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:exact,namespace_isolation_path:f('namespace-isolation.json'),namespace_isolation_sha256:sha(f('namespace-isolation.json')),namespace_isolated_negative_export:'GaussianNormReplay.exportedNegative'};
const e={source,sourceKind:'theorem',normalized:false,mathlibTypeAxioms:raw,encodingRoute:'checked-stock-v3-gaussian-signed-norm-graph-positive-zero-magnitude',arithmeticStatement:JSON.stringify(JSON.parse(read(f('task.json')))[1]),bridge:thm,bridgeFile:cmp,bridgeSHA256:sha(cmp),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:support,paCertificate:cert};
auditExactMode(e,read(cmp),read(fresh));assert.ok(!done.has(source));entries.push(e);console.log('canonical receipt and independent direct raw exact source passed',source,r.sha256.task)
}
fs.writeFileSync(path.join(dest,'scope-evidence-fragment.json'),JSON.stringify({schemaVersion:1,mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n');
const gen=path.join(d,'../generator');fs.mkdirSync(gen,{recursive:true});for(const n of ['gaussian-norm-v3.mjs','gaussian-norm-package.mjs'])fs.copyFileSync(path.join('.work',n),path.join(gen,n));
