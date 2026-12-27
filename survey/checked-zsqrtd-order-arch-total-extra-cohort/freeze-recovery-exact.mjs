import fs from 'node:fs'
import {createHash} from 'node:crypto'
import {join,resolve} from 'node:path'
import assert from 'node:assert/strict'
import {auditExactMode,normalizedTypeForDeclaration} from '../../peanlib-release-cloud/tools/scope-coverage.mjs'
import {reportReplay} from '../../peanlib-release-cloud/tools/records.mjs'
const mode=process.argv[2],cfgs={
 order:{dir:'zsqrtd-order-extra-recovered',prefix:'survey/checked-zsqrtd-order-arch-total-extra-cohort',module:'QuadOrderRecoveredExact',sources:[['Zsqrtd.le_arch','Arch','exactArch',true],['Zsqrtd.le_total','Total','exactTotal',true],['Zsqrtd.le_of_le_le','Coord','exactCoord',true]],helpers:['GraphHost','SignedEncoding','ZsqrtdMulSupport','OrderSupport'],generator:'zsqrtd-order-extra-recovered.mjs',route:'checked-stock-full-signed-quadratic-arch-total-coordinate-order'},
 pell:{dir:'pell-special-nonsq',prefix:'survey/checked-pell-special-nonsquare-exact',module:'PellSpecialNonsq',sources:[['Pell.dnsq','Nonsq','exact',false]],helpers:['GraphHost'],generator:'pell-special-nonsq.mjs',route:'checked-stock-full-natural-square-gap-nonsquare'},
 domain:{dir:'zsqrtd-domain-class',prefix:'survey/checked-zsqrtd-domain-class-cohort',module:'QuadDomainClass',sources:[['Zsqrtd.instNoZeroDivisorsCastInt','NoZeroDivisors','exactNoZeroDivisors',false]],helpers:['GraphHost','SignedEncoding','ZsqrtdMulSupport','DomainSupport'],receipt:'../peanlib-release-cloud/survey/checked-zsqrtd-domain-cohort/evidence',generator:null,route:'checked-stock-concrete-quadratic-full-nonsquare-no-zero-divisors-class'},
 classes:{dir:'zsqrtd-scalar-classes',prefix:'survey/checked-zsqrtd-scalar-classes-cohort',module:'QuadScalarClassesExact',sources:[['Zsqrtd.nontrivial','Nontriv','exactNontriv',false],['Zsqrtd.instZeroLEOneClassCastInt','ZeroLEOne','exactZeroLEOne',true]],helpers:['GraphHost','SignedEncoding','ZsqrtdMulSupport','ClassSupport'],generator:'zsqrtd-scalar-classes.mjs',route:'checked-stock-concrete-quadratic-nontrivial-and-ordered-zero-one'},
 bound:{dir:'vonstaudt-factorization-bound',prefix:'survey/checked-vonstaudt-factorization-bound-cohort',module:'VonStaudtFactorBound',sources:[['_private.Mathlib.NumberTheory.Bernoulli.0.Bernoulli.factorization_succ_le_sub_one','Bound','exact',true]],helpers:['FactorGraph','FactorView'],generator:'vonstaudt-bound.mjs',route:'checked-stock-complete-prime-gated-factorization-valuation-power-bound'}
}
const cfg=cfgs[mode];assert.ok(cfg)
const W=resolve('.work'),out=join(W,cfg.dir+'-release'),prefix=cfg.prefix,dest=join(out,prefix),host=join(W,cfg.dir+'-host'),receipts=cfg.receipt?resolve(cfg.receipt):join(W,cfg.dir+'-checked')
const read=p=>fs.readFileSync(p),h=x=>createHash('sha256').update(x).digest('hex'),raw=p=>read(join(dest,p)),sha=p=>h(raw(p)),loc=p=>prefix+'/'+p
fs.mkdirSync(dest,{recursive:true});for(const f of ['task.json','proof.json','Replay.lean','evidence.json'])fs.copyFileSync(join(receipts,f),join(dest,f))
for(const m of [...cfg.helpers,'Replay','Exact',...cfg.sources.map(([_,n])=>'Fresh'+n)]){if(m!=='Replay')fs.copyFileSync(join(host,m+'.lean'),join(dest,m+'.lean'));fs.copyFileSync(join(host,m+'.audit.txt'),join(dest,m+'.audit.txt'))}
for(const f of ['freeze-recovery-exact.mjs',...(cfg.generator?[cfg.generator]:[]),...(mode==='order'?['zsqrtd-nonnegg-helpers.mjs']:[])])fs.copyFileSync(join(W,f),join(dest,f))
const rec=JSON.parse(raw('evidence.json')),task=raw('task.json').toString(),proof=raw('proof.json').toString(),replay=raw('Replay.lean').toString(),end='\nend Replay\n',pos=replay.indexOf(end)
assert.deepEqual(reportReplay(rec.id,task,proof,replay.slice(0,pos+end.length),replay,rec.verification,rec.standalone),rec)
const entries=[],cText=raw('Exact.lean').toString(),bridgeDeps=cfg.helpers.map(m=>({path:loc(m+'.lean'),sha256:sha(m+'.lean'),axioms:[]}))
for(const [source,n,short,normalized] of cfg.sources){
 const theorem='Peanlib.'+cfg.module+'.'+short,fresh='Fresh'+n+'.lean',log='Fresh'+n+'.audit.txt',norm=normalized?normalizedTypeForDeclaration(cText,theorem):undefined,rawDeps=normalized?JSON.parse(raw(log).toString().split('\n')[0]):[]
 assert.deepEqual(rawDeps,mode==='bound'?['propext','Classical.choice','Quot.sound']:normalized?['propext']:[])
 const c={evidence_path:loc('evidence.json'),task_path:loc('task.json'),proof_path:loc('proof.json'),replay_path:loc('Replay.lean'),task_sha256:rec.sha256.task,proof_sha256:rec.sha256.proof,replay_sha256:rec.sha256.replay,zero_axiom_declarations:rec.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:{theorem,comparison_path:loc('Exact.lean'),comparison_sha256:sha('Exact.lean'),fresh_import_path:loc(fresh),fresh_import_sha256:sha(fresh),kernel:true,fresh_import:true,axioms:[],additional_premises:[],source_type_axioms:rawDeps,normalized,fresh_check_kind:normalized?'kernel_defeq_typed_let':'raw_source_declaration',...(normalized?{normalized_type:norm,fresh_import_report_path:loc(log),fresh_import_report_sha256:sha(log)}:{})}}
 const entry={source,sourceKind:'theorem',normalized,...(normalized?{normalizedType:norm}:{}),mathlibTypeAxioms:rawDeps,arithmeticStatement:JSON.stringify(JSON.parse(task)[1]),encodingRoute:cfg.route,bridge:theorem,bridgeFile:loc('Exact.lean'),bridgeSHA256:sha('Exact.lean'),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:bridgeDeps,paCertificate:c}
 auditExactMode(entry,cText,raw(fresh).toString(),raw(log).toString());entries.push(entry);console.log('actual strict exact',source)
}
fs.writeFileSync(join(dest,'README.md'),'# '+cfg.route+'\n\nFull canonical PA derivation, stock Lean saved-zero exact comparison, independent fresh original source type gate and opaque-inclusive original source proof exclusion. The recovery archive is independently reverified after a cloud reprovision.\n')
fs.writeFileSync(join(out,'scope-evidence-fragment.json'),JSON.stringify({schemaVersion:1,mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries})+'\n');console.log('manifest',h(read(join(out,'scope-evidence-fragment.json'))))
