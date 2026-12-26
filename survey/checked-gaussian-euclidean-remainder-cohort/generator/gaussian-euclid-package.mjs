import fs from 'node:fs';import path from 'node:path';import assert from 'node:assert/strict';import crypto from 'node:crypto';import {execFileSync} from 'node:child_process'
import {validateComposedCertificate} from '../tools/composed-certificate.mjs';import {reportReplay,serialize} from '../tools/records.mjs';import {auditExactMode,normalizedTypeForDeclaration} from '../tools/scope-coverage.mjs'
const base='.work/',src=base+'gaussian-euclid-composed',rat=base+'gaussian-rat-clean',folder='survey/checked-gaussian-euclidean-remainder-cohort/evidence',dest=base+'gaussian-euclid-package',dir=path.join(dest,folder);fs.mkdirSync(dir,{recursive:true})
const f=n=>folder+'/'+n,read=n=>fs.readFileSync(path.join(dest,n),'utf8'),hash=b=>crypto.createHash('sha256').update(b).digest('hex'),sha=n=>hash(fs.readFileSync(path.join(dest,n))),copy=(from,to)=>{fs.mkdirSync(path.dirname(to),{recursive:true});fs.copyFileSync(from,to)}
const modules={normmul:'Replay',terminal:'GaussianEuclidLinked'},sources={normmul:base+'gaussian-norm-mul-checked',terminal:base+'gaussian-euclid-linked-checked'},keys={normmul:[],terminal:['normmul']}
const iso=JSON.parse(fs.readFileSync(src+'/namespace-isolation.json')),regex=m=>new RegExp('\\b(?:'+Object.keys(m).sort((a,b)=>b.length-a.length).join('|')+')\\b','g'),re=regex(iso.substitution)
for(const n of ['namespace-isolation.json','original-full-target.json','GaussianEuclidCoordinate.lean','GaussianEuclidCoordinate.audit.txt','GaussianEuclidExact.lean','GaussianEuclidExact.audit.txt','GaussianEuclidFreshnormModLt.lean','GaussianEuclidFreshnormModLt.audit.txt','GaussianEuclidFreshnatAbsModLt.lean','GaussianEuclidFreshnatAbsModLt.audit.txt'])copy(src+'/'+n,path.join(dir,n))
const logHashes={'Replay':'5a4aeddbcdf39a36b0d2d361529898496497ef478443bc7ad00bca9976a8c613','GaussianEuclidLinked':'1656b5ed38795a5f446356f9e9e2635fb80d5ef99c4a8eb67d4912fee7a45781','GaussianEuclidFormal':'cc05a5ba8b06e366f021e4f1e4beb5f08ceaf4038235e1cd907d705092a68025'}
const canonicalAuditNormalization=[]
for(const x of iso.files){
 for(const n of [x.canonical,x.namespaced])copy(src+'/'+n,path.join(dir,n))
 const b=read(f(x.namespaced)),a=read(f(x.canonical));assert.equal(hash(a),x.canonicalSha256);assert.equal(hash(b),x.namespacedSha256);assert.equal(b,a.replace(re,k=>iso.substitution[k]))
 const m=x.canonical.replace(/\.lean$/,'');const raw=fs.readFileSync(src+'/'+m+'.audit.txt');assert.equal(hash(raw),logHashes[m])
 const rawPath=path.join(dir,'canonical-windows-audits',m+'.audit.txt');fs.mkdirSync(path.dirname(rawPath),{recursive:true});fs.writeFileSync(rawPath,raw)
 const lf=raw.toString().replace(/\r\n/g,'\n');assert.ok(!lf.includes('\r'));fs.writeFileSync(path.join(dir,m+'.audit.txt'),lf)
 canonicalAuditNormalization.push({original:f('canonical-windows-audits/'+m+'.audit.txt'),originalSHA256:hash(raw),validatorLog:f(m+'.audit.txt'),validatorSHA256:hash(lf),transform:'CRLF to LF only, independently executed actual stock Windows Lean bytes preserved verbatim'})
 const name=x.namespaced.replace(/\.lean$/,'.audit.txt');copy((m==='Replay'?base+'gaussian-norm-mul-exact':src)+'/'+name,path.join(dir,name))
}
fs.writeFileSync(path.join(dir,'canonical-stock-audit-normalization.json'),JSON.stringify(canonicalAuditNormalization,null,2)+'\n')
const idx={},zero=['verified','paProof','paSound','paConsistent','exportedNegative','exported']
for(const [k,deps] of Object.entries(keys)){
 const m=modules[k],root='components/'+k+'/'
 for(const n of ['task.json','proof.json','evidence.json',...(k==='normmul'?[]:['Replay.lean'])])copy(sources[k]+'/'+n,path.join(dir,root,n))
 const task=f(root+'task.json'),proof=f(root+'proof.json'),e=f(root+'evidence.json'),rep=k==='normmul'?f('Replay.lean'):f(root+'Replay.lean'),linked=f(m+'.lean'),r=JSON.parse(read(e)),replay=read(rep)
 assert.equal(serialize(reportReplay(r.id,read(task),read(proof),replay,replay,r.verification,r.standalone)),read(e));assert.equal(r.receiptSchema,'peanis/checked-pa/v1');assert.equal(r.peanis,'0635186e36a48abecdb8b6631ecef31db10b353a')
 const pre=replay.split('namespace Replay')[0],prehash=hash(pre);assert.equal(prehash,'327e70ff0b5136e6e25e7fb6dddd26b71215a1aa94d513629d00dcbb83f2fb15');if(k!=='normmul')assert.equal(read(linked),'import Replay\n\n'+replay.slice(pre.length).replace(/\bReplay\b/g,m))
 for(const n of zero){assert.ok(read(f(m+'.audit.txt')).includes("'"+m+'.'+n+"' does not depend on any axioms"));assert.ok(read(f(iso.substitution[m]+'.audit.txt')).includes("'"+iso.substitution[m]+'.'+n+"' does not depend on any axioms"))}
 const conditional=JSON.parse(read(task))[1];let discharged=conditional;for(const p of deps){assert.equal(discharged[0],'imp');assert.deepEqual(discharged[1],idx[p].dischargedFormula);discharged=discharged[2]}
 idx[k]={checkerRevision:r.peanis,evidence_path:e,task_path:task,proof_path:proof,replay_path:rep,task_sha256:sha(task),proof_sha256:sha(proof),replay_sha256:sha(rep),linked_path:linked,linked_sha256:sha(linked),receiptSchema:r.receiptSchema,producerCommand:r.verification.producerCommand,sharedPreludeSha256:prehash,zero_axiom_declarations:r.zeroAxiomDeclarations,dependencyKeys:deps,leadingUniversalsBeforePremises:0,conditionalFormula:conditional,dischargedFormula:discharged}
}
const full=JSON.parse(read(f('original-full-target.json')));assert.deepEqual(full,idx.terminal.dischargedFormula);fs.writeFileSync(path.join(dir,'component-index.json'),JSON.stringify(idx,null,2)+'\n')
for(const m of ['GaussianEuclidFormal','GaussianEuclidIsoGaussianEuclidFormal'])for(const n of ['fullTargetExact','fullDerivation','fullPA','exportedNegative'])assert.ok(read(f(m+'.audit.txt')).includes("'Peanlib."+m+'.'+n+"' does not depend on any axioms"))
const dep=new Map(),addDep=n=>dep.set(n,{path:n,sha256:sha(n),axioms:[]}),canonicalDep=(n,b)=>dep.set(n,{path:n,sha256:hash(b),axioms:[]})
for(const x of iso.files)for(const n of [x.canonical,x.namespaced])addDep(f(n))
addDep(f('GaussianEuclidCoordinate.lean'))
const native=JSON.parse(fs.readFileSync(rat+'/native-isolation.json')),certIso=JSON.parse(fs.readFileSync(rat+'/cert-isolation.json'))
for(const n of ['native-isolation.json','cert-isolation.json','build-order.txt','GaussianRoundDef.lean','GaussianRoundDef.audit.txt','GaussianRoundArithmetic.lean','GaussianRoundArithmetic.audit.txt'])copy(rat+'/'+n,path.join(dir,'rat-support',n))
for(const record of [...native.files,...certIso]){
 const b=fs.readFileSync(record.canonical),m=record.substitution??native.substitution,r=regex(m);let isolated=b.toString().replace(r,k=>m[k]);if(!record.substitution)for(const [a,c] of Object.entries(native.qualified_substitution))isolated=isolated.replaceAll(a,c)
 assert.equal(hash(b),record.canonicalSHA256);const got=fs.readFileSync(rat+'/'+record.isolated,'utf8');assert.equal(isolated,got);assert.equal(hash(got),record.isolatedSHA256)
 copy(rat+'/'+record.isolated,path.join(dir,'rat-support',record.isolated));const log=record.isolated.replace(/\.lean$/,'.audit.txt');copy(rat+'/'+log,path.join(dir,'rat-support',log));addDep(f('rat-support/'+record.isolated));canonicalDep(record.canonical,b)
}
for(const n of ['GaussianRoundDef.lean','GaussianRoundArithmetic.lean'])addDep(f('rat-support/'+n))
for(const [local,canonical] of [
 ['.work/gaussian-norm-mul-package/survey/checked-gaussian-norm-mul-cohort/evidence/GaussianNormMulSupport.lean','survey/checked-gaussian-norm-mul-cohort/evidence/GaussianNormMulSupport.lean'],
 ['.work/gaussian-norm-mul-package/survey/checked-gaussian-norm-mul-cohort/evidence/GaussianNormMulExact.lean','survey/checked-gaussian-norm-mul-cohort/evidence/GaussianNormMulExact.lean'],
 ['.work/gaussian-norm-mul-package/survey/checked-gaussian-norm-mul-cohort/evidence/GaussianNormMulReplay.lean','survey/checked-gaussian-norm-mul-cohort/evidence/GaussianNormMulReplay.lean'],
 ['.work/gaussian-norm-package/survey/checked-gaussian-norm-cohort/evidence/GaussianNormSupport.lean','survey/checked-gaussian-norm-cohort/evidence/GaussianNormSupport.lean'],
 ['.work/gaussian-norm-package/survey/checked-gaussian-norm-cohort/evidence/GaussianNormExact.lean','survey/checked-gaussian-norm-cohort/evidence/GaussianNormExact.lean'],
 ['.work/gaussian-norm-package/survey/checked-gaussian-norm-cohort/evidence/GaussianNormReplay.lean','survey/checked-gaussian-norm-cohort/evidence/GaussianNormReplay.lean'],
 ['.work/int-fib-cassini-exact/IntFibRecSupport.lean','survey/int-fib-signed-recurrence-cohort/host/IntFibRecSupport.lean'],
 ['.work/int-fib-cassini-exact/FibAddSupport.lean','survey/int-fib-addition-reuse/FibAddSupport.lean']]){
 const b=fs.readFileSync(local);if(fs.existsSync(canonical))assert.ok(b.equals(fs.readFileSync(canonical)),local);else if(canonical.includes('FibAddSupport.lean'))assert.ok(b.equals(execFileSync('git',['-C','../peanlib-public','show','origin/main:'+canonical])));canonicalDep(canonical,b)
}
const cmplog=read(f('GaussianEuclidExact.audit.txt')),cmp=f('GaussianEuclidExact.lean'),r=JSON.parse(read(idx.terminal.evidence_path)),raw=['propext','Classical.choice','Quot.sound'],entries=[],done=new Set(JSON.parse(fs.readFileSync('../peanlib-current-6645-names.json')).exactNames)
for(const [source,thm,kind] of [['GaussianInt.norm_mod_lt','Peanlib.GaussianEuclidExact.normModLt','normModLt'],['GaussianInt.natAbs_norm_mod_lt','Peanlib.GaussianEuclidExact.natAbsModLt','natAbsModLt']]){
 const fresh=f('GaussianEuclidFresh'+kind+'.lean'),log=read(f('GaussianEuclidFresh'+kind+'.audit.txt'));assert.ok(log.includes('opaque-inclusive transitive dependency audit: source absent; PA export reached; visited 2225\nnormalized exact zero-axiom: '+source+'; raw source type dependencies: [propext,\n Classical.choice,\n Quot.sound]'));assert.ok(cmplog.includes('normalized exact zero-axiom '+source+' <- '+thm))
 const norm=normalizedTypeForDeclaration(read(cmp),thm)
 const exact={theorem:thm,comparison_path:cmp,comparison_sha256:sha(cmp),fresh_import_path:fresh,fresh_import_sha256:sha(fresh),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:true,fresh_check_kind:'kernel_defeq_typed_let',source_type_axioms:raw,normalized_type:norm}
 const cert={evidence_path:idx.terminal.evidence_path,task_path:idx.terminal.task_path,proof_path:idx.terminal.proof_path,replay_path:idx.terminal.replay_path,task_sha256:idx.terminal.task_sha256,proof_sha256:idx.terminal.proof_sha256,replay_sha256:idx.terminal.replay_sha256,zero_axiom_declarations:r.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:exact,component_index_path:f('component-index.json'),component_index_sha256:sha(f('component-index.json')),composedArithmeticStatement:JSON.stringify(full),formal_derivation_file:f('GaussianEuclidFormal.lean'),formal_derivation_sha256:sha(f('GaussianEuclidFormal.lean')),formal_derivation:'Peanlib.GaussianEuclidFormal.fullDerivation',formal_negative_export:'Peanlib.GaussianEuclidFormal.exportedNegative',formal_derivation_report_path:f('GaussianEuclidFormal.audit.txt'),formal_derivation_report_sha256:sha(f('GaussianEuclidFormal.audit.txt')),namespace_isolation_path:f('namespace-isolation.json'),namespace_isolation_sha256:sha(f('namespace-isolation.json')),namespace_isolated_formal_derivation:'Peanlib.GaussianEuclidIsoGaussianEuclidFormal.fullDerivation',namespace_isolated_negative_export:'Peanlib.GaussianEuclidIsoGaussianEuclidFormal.exportedNegative',canonical_audit_normalization_path:f('canonical-stock-audit-normalization.json'),canonical_audit_normalization_sha256:sha(f('canonical-stock-audit-normalization.json'))}
 const entry={source,sourceKind:'theorem',normalized:true,mathlibTypeAxioms:raw,normalizedType:norm,encodingRoute:'checked-stock-formally-composed-gaussian-complete-signed-euclidean-centered-rounded-residue',arithmeticStatement:JSON.stringify(JSON.parse(read(idx.terminal.task_path))[1]),bridge:thm,bridgeFile:cmp,bridgeSHA256:sha(cmp),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:[...dep.values()],paCertificate:cert}
 auditExactMode(entry,read(cmp),read(fresh));assert.ok(!done.has(source));const cv=validateComposedCertificate(cert,{readText:p=>read(p)});assert.equal(cv.ordered.length,2);entries.push(entry);console.log('canonical composed full PA, independent normalized source',source,'actual fresh zero',cv.ordered)
}
fs.writeFileSync(path.join(dest,'scope-evidence-fragment.json'),JSON.stringify({schemaVersion:1,mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n')
const gen=path.join(dir,'../generator');for(const n of ['gaussian-norm-mul-v3.mjs','gaussian-euclid-linked-v3.mjs','gaussian-euclid-render-composed.py','gaussian-euclid-package.mjs'])copy(base+n,path.join(gen,n))
