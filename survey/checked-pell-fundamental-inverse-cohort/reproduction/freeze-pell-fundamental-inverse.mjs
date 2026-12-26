import fs from 'node:fs'
import {resolve,join} from 'node:path'
import assert from 'node:assert/strict'
import {createHash} from 'node:crypto'
import {reportReplay,expectedLog} from '../tools/records.mjs'
import {auditExactMode,normalizedTypeForDeclaration} from '../tools/scope-coverage.mjs'
const W=resolve('.work'),H=join(W,'pell-general-power-formal'),N=join(W,'pell-general-power-native'),OUT=join(W,'pell-fundamental-inverse-release'),prefix='survey/checked-pell-fundamental-inverse-cohort',D=join(OUT,prefix)
const read=p=>fs.readFileSync(p,'utf8'),sha=p=>createHash('sha256').update(fs.readFileSync(p)).digest('hex'),mkdir=p=>fs.mkdirSync(p,{recursive:true}),cp=(a,b)=>{mkdir(resolve(b,'..'));fs.copyFileSync(a,b)}
const loc=p=>prefix+'/'+p,out=p=>join(D,p),rel=p=>join(OUT,p);mkdir(D)
const priorOut=join(W,'pell-general-power-release'),signedOut=join(W,'pell-general-zpower-release')
const old=JSON.parse(read(join(priorOut,'scope-evidence-fragment.json'))).entries[0]
const anchor=JSON.parse(read(join(priorOut,old.paCertificate.component_index_path))).product
const anchorRaw=read(join(priorOut,anchor.replay_path));assert.equal(sha(join(priorOut,anchor.replay_path)),anchor.replay_sha256)
const pre=anchorRaw.slice(0,anchorRaw.indexOf('namespace Replay'))
const records={},linked=[]
for(const k of ['basic','order']){
 const T=join(W,'pell-fundamental-inverse-'+k+'-checked'),m=k==='basic'?'PellFundInverseBasicReplay':'PellFundInverseOrderReplay',dir='proof/'+k
 const rec=JSON.parse(read(join(T,'evidence.json'))),task=read(join(T,'task.json')),proof=read(join(T,'proof.json')),replay=read(join(T,'Replay.lean'))
 assert.deepEqual(reportReplay(rec.id,task,proof,replay,replay,rec.verification,rec.standalone),rec)
 for(const f of ['task.json','proof.json','Replay.lean','evidence.json','Arithmetic.lean','arithmetic.json'])cp(join(T,f),out(dir+'/'+f))
 const i=replay.indexOf('namespace Replay');assert.equal(replay.slice(0,i),pre);assert.equal(read(join(H,m+'.lean')),'import Replay\n\n'+replay.slice(i).replace(/\bReplay\b/g,m))
 for(const f of [m+'.lean',m+'.audit.txt'])cp(join(H,f),out('host/'+f))
 assert.ok(!read(join(H,m+'.audit.txt')).includes('depends on axioms:'));for(const x of ['verified','paProof','paSound','paConsistent','exportedNegative','exported'])assert.ok(read(join(H,m+'.audit.txt')).includes(expectedLog([m+'.'+x]).trim()))
 records[k]={rec,task,dir};linked.push({canonical:loc(dir+'/Replay.lean'),canonicalSha256:rec.sha256.replay,linked:loc('host/'+m+'.lean'),linkedSha256:sha(out('host/'+m+'.lean')),sharedAnchor:anchor.replay_path,sharedAnchorSha256:anchor.replay_sha256})
}
fs.writeFileSync(out('linked-projections.json'),JSON.stringify(linked,null,2)+'\n')
for(const m of ['PellFundInverseNative','PellFundInverseExact','PellFundInverseFresh'])for(const ext of ['.lean','.audit.txt'])cp(join(N,m+ext),out('host/'+m+ext))
for(const m of ['PellFundInverseNative','PellFundInverseExact','PellFundInverseFresh'])assert.ok(!read(join(N,m+'.audit.txt')).includes('depends on axioms:'))
for(const f of ['pell-fundamental-inverse.mjs','pell-fundamental-inverse-v3.mjs','freeze-pell-fundamental-inverse.mjs'])cp(join(W,f),out('reproduction/'+f))
const priorDeps=old.bridgeDependencies
for(const p of priorDeps)assert.equal(sha(join(p.path.startsWith('survey/checked-pell-general-invariants-cohort/')?join(W,'pell-general-seven-release'):priorOut,p.path)),p.sha256)
const signedSupport='survey/checked-pell-general-zpower-cohort/native/PellZPowerSupport.lean',signed=JSON.parse(read(join(signedOut,'scope-evidence-fragment.json'))).entries[0].bridgeDependencies.find(x=>x.path===signedSupport)
assert.ok(signed);assert.equal(sha(join(signedOut,signed.path)),signed.sha256)
const fundOut=join(W,'pell-fundamental-release'),fundNative=JSON.parse(read(join(fundOut,'scope-evidence-fragment.json'))).entries[0].bridgeDependencies.find(x=>x.path==='survey/checked-pell-fundamental-order-cohort/host/PellFundNative.lean');assert.ok(fundNative);assert.equal(sha(join(fundOut,fundNative.path)),fundNative.sha256)
const deps=[...priorDeps,signed,fundNative,...['PellFundInverseBasicReplay','PellFundInverseOrderReplay','PellFundInverseNative'].map(m=>({path:loc('host/'+m+'.lean'),sha256:sha(out('host/'+m+'.lean')),axioms:[]}))]
const names=[['x_mul_y_le_y_mul_x','exactCross','basic'],['mul_inv_y_nonneg','exactY','basic'],['mul_inv_x_pos','exactX','order'],['mul_inv_x_lt_x','exactXLt','order']]
const cmp=loc('host/PellFundInverseExact.lean'),fresh=loc('host/PellFundInverseFresh.lean'),cmpText=read(rel(cmp)),freshText=read(rel(fresh)),logs=read(out('host/PellFundInverseFresh.audit.txt')),native=read(out('host/PellFundInverseExact.audit.txt')),entries=[]
for(const [s,name,k] of names){
 const source='Pell.IsFundamental.'+s,theorem='Peanlib.PellFundInverseExact.'+name
 assert.ok(native.includes('exact original type: '+source));assert.ok(native.includes(expectedLog([theorem]).trim()))
 const match=logs.match(new RegExp('PELLRAW '+source.replace(/\./g,'\\.')+' \\[([\\s\\S]*?)\\]; actual fresh source absent transitively; full PA reached; visited (\\d+)'))
 assert.ok(match,source);const raw=match[1].split(',').map(s=>s.trim()).filter(Boolean);assert.ok(logs.includes(expectedLog([theorem]).trim()))
 const report=loc('host/ExactImportNormalized_'+name+'.log');fs.writeFileSync(rel(report),JSON.stringify(raw)+'\n'+expectedLog([theorem]))
 const norm=normalizedTypeForDeclaration(cmpText,theorem),{rec,task,dir}=records[k]
 const cert={evidence_path:loc(dir+'/evidence.json'),task_path:loc(dir+'/task.json'),proof_path:loc(dir+'/proof.json'),replay_path:loc(dir+'/Replay.lean'),task_sha256:rec.sha256.task,proof_sha256:rec.sha256.proof,replay_sha256:rec.sha256.replay,zero_axiom_declarations:rec.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:{theorem,comparison_path:cmp,comparison_sha256:sha(rel(cmp)),fresh_import_path:fresh,fresh_import_sha256:sha(rel(fresh)),fresh_import_report_path:report,fresh_import_report_sha256:sha(rel(report)),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:true,source_type_axioms:raw,normalized_type:norm,fresh_check_kind:'kernel_defeq_typed_let'}}
 const e={source,sourceKind:'theorem',normalized:true,mathlibTypeAxioms:raw,normalizedType:norm,arithmeticStatement:JSON.stringify(JSON.parse(task)[1]),encodingRoute:'checked-stock-v3-full-quantified-pell-fundamental-inverse-descent',bridge:theorem,bridgeFile:cmp,bridgeSHA256:sha(rel(cmp)),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:deps,paCertificate:cert}
 auditExactMode(e,cmpText,freshText,read(rel(report)));entries.push(e);console.log('actual exact',source,'raw',raw.join(','),'visited',match[2])
}
fs.writeFileSync(join(OUT,'scope-evidence-fragment.json'),JSON.stringify({schemaVersion:1,mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n')
fs.writeFileSync(out('README.md'),'# Fundamental Pell inverse descent bounds\n\nFull general signed Pell solution and quantified fundamental minimality. Direct PA natural norm comparison bounds the cross product, then actual signed-coordinate inverse multiplication gives nonnegative imaginary, positive real, and strictly smaller real coordinates. The proof uses exact square order, natural multiplication cancellation and signed coordinate normalization, not imported source proofs. Two new official V3 direct canonical receipts, deterministic linked imports on prior exact stock core. All four full original source types kernel-defeq and fresh raw typed assignments; saved declarations zero, opaque-inclusive dependency traversal excludes original sources and reaches the actual PA proof. Compile prior checked-pell-general-power and PellZPowerSupport and checked-pell-fundamental-order-cohort host/PellFundNative, then linked receipts and native inverse exact/fresh modules.\n')
console.log('frozen',entries.length,'manifest',sha(join(OUT,'scope-evidence-fragment.json')))
