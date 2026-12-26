import fs from 'node:fs'
import {resolve,join} from 'node:path'
import assert from 'node:assert/strict'
import {createHash} from 'node:crypto'
import {reportReplay,expectedLog} from '../tools/records.mjs'
import {auditExactMode,normalizedTypeForDeclaration} from '../tools/scope-coverage.mjs'
const W=resolve('.work'),H=join(W,'pell-general-power-formal'),N=join(W,'pell-general-power-native'),T=join(W,'pell-positive-variant-checked'),OUT=join(W,'pell-positive-variant-release'),prefix='survey/checked-pell-positive-variant-cohort',D=join(OUT,prefix)
const read=p=>fs.readFileSync(p,'utf8'),sha=p=>createHash('sha256').update(fs.readFileSync(p)).digest('hex'),mkdir=p=>fs.mkdirSync(p,{recursive:true}),cp=(a,b)=>{mkdir(resolve(b,'..'));fs.copyFileSync(a,b)}
const loc=p=>prefix+'/'+p,out=p=>join(D,p),rel=p=>join(OUT,p);mkdir(D)
const powerOut=join(W,'pell-general-power-release'),invOut=join(W,'pell-fundamental-inverse-release')
const old=JSON.parse(read(join(powerOut,'scope-evidence-fragment.json'))).entries[0],anchor=JSON.parse(read(join(powerOut,old.paCertificate.component_index_path))).product
const anchorRaw=read(join(powerOut,anchor.replay_path));assert.equal(sha(join(powerOut,anchor.replay_path)),anchor.replay_sha256)
const pre=anchorRaw.slice(0,anchorRaw.indexOf('namespace Replay')),rec=JSON.parse(read(join(T,'evidence.json'))),task=read(join(T,'task.json')),proof=read(join(T,'proof.json')),replay=read(join(T,'Replay.lean'))
assert.deepEqual(reportReplay(rec.id,task,proof,replay,replay,rec.verification,rec.standalone),rec)
for(const f of ['task.json','proof.json','Replay.lean','evidence.json','Arithmetic.lean','arithmetic.json'])cp(join(T,f),out('proof/'+f))
const m='PellPositiveVariantReplay',i=replay.indexOf('namespace Replay');assert.equal(replay.slice(0,i),pre);assert.equal(read(join(H,m+'.lean')),'import Replay\n\n'+replay.slice(i).replace(/\bReplay\b/g,m))
for(const f of [m+'.lean',m+'.audit.txt'])cp(join(H,f),out('host/'+f))
assert.ok(!read(join(H,m+'.audit.txt')).includes('depends on axioms:'));for(const x of ['verified','paProof','paSound','paConsistent','exportedNegative','exported'])assert.ok(read(join(H,m+'.audit.txt')).includes(expectedLog([m+'.'+x]).trim()))
fs.writeFileSync(out('linked-projection.json'),JSON.stringify({canonical:loc('proof/Replay.lean'),canonicalSha256:rec.sha256.replay,linked:loc('host/'+m+'.lean'),linkedSha256:sha(out('host/'+m+'.lean')),sharedAnchor:anchor.replay_path,sharedAnchorSha256:anchor.replay_sha256},null,2)+'\n')
for(const m of ['PellPositiveVariantNative','PellPositiveVariantExact','PellPositiveVariantFresh'])for(const ext of ['.lean','.audit.txt'])cp(join(N,m+ext),out('host/'+m+ext))
for(const m of ['PellPositiveVariantNative','PellPositiveVariantExact','PellPositiveVariantFresh'])assert.ok(!read(join(N,m+'.audit.txt')).includes('depends on axioms:'))
for(const f of ['pell-positive-variant.mjs','pell-positive-variant-v3.mjs','freeze-pell-positive-variant.mjs'])cp(join(W,f),out('reproduction/'+f))
const prior=JSON.parse(read(join(invOut,'scope-evidence-fragment.json'))).entries[0].bridgeDependencies
const roots={'survey/checked-pell-general-invariants-cohort/':'.work/pell-general-seven-release','survey/checked-pell-general-power-cohort/':powerOut,'survey/checked-pell-general-zpower-cohort/':'.work/pell-general-zpower-release','survey/checked-pell-fundamental-order-cohort/':'.work/pell-fundamental-release','survey/checked-pell-fundamental-inverse-cohort/':invOut}
for(const p of prior){const r=Object.keys(roots).find(x=>p.path.startsWith(x));assert.ok(r,p.path);assert.equal(sha(resolve(roots[r],p.path)),p.sha256)}
const deps=[...prior,...['PellPositiveVariantReplay','PellPositiveVariantNative'].map(m=>({path:loc('host/'+m+'.lean'),sha256:sha(out('host/'+m+'.lean')),axioms:[]}))]
const cmp=loc('host/PellPositiveVariantExact.lean'),fresh=loc('host/PellPositiveVariantFresh.lean'),cmpText=read(rel(cmp)),freshText=read(rel(fresh)),logs=read(out('host/PellPositiveVariantFresh.audit.txt')),native=read(out('host/PellPositiveVariantExact.audit.txt'))
const source='Pell.Solution₁.exists_pos_variant',theorem='Peanlib.PellPositiveVariantExact.exact'
assert.ok(native.includes('exact original type: '+source));assert.ok(native.includes(expectedLog([theorem]).trim()))
const match=logs.match(new RegExp('PELLRAW '+source.replace(/\./g,'\\.')+' \\[([\\s\\S]*?)\\]; actual fresh source absent transitively; full PA reached; visited (\\d+)'))
assert.ok(match,source);const raw=match[1].split(',').map(s=>s.trim()).filter(Boolean);assert.ok(logs.includes(expectedLog([theorem]).trim()))
const report=loc('host/ExactImportNormalized_exact.log');fs.writeFileSync(rel(report),JSON.stringify(raw)+'\n'+expectedLog([theorem]))
const norm=normalizedTypeForDeclaration(cmpText,theorem)
const cert={evidence_path:loc('proof/evidence.json'),task_path:loc('proof/task.json'),proof_path:loc('proof/proof.json'),replay_path:loc('proof/Replay.lean'),task_sha256:rec.sha256.task,proof_sha256:rec.sha256.proof,replay_sha256:rec.sha256.replay,zero_axiom_declarations:rec.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:{theorem,comparison_path:cmp,comparison_sha256:sha(rel(cmp)),fresh_import_path:fresh,fresh_import_sha256:sha(rel(fresh)),fresh_import_report_path:report,fresh_import_report_sha256:sha(rel(report)),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:true,source_type_axioms:raw,normalized_type:norm,fresh_check_kind:'kernel_defeq_typed_let'}}
const e={source,sourceKind:'theorem',normalized:true,mathlibTypeAxioms:raw,normalizedType:norm,arithmeticStatement:JSON.stringify(JSON.parse(task)[1]),encodingRoute:'checked-stock-v3-explicit-pell-positive-signed-magnitude-variant',bridge:theorem,bridgeFile:cmp,bridgeSHA256:sha(rel(cmp)),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:deps,paCertificate:cert}
auditExactMode(e,cmpText,freshText,read(rel(report)))
fs.writeFileSync(join(OUT,'scope-evidence-fragment.json'),JSON.stringify({schemaVersion:1,mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries:[e]},null,2)+'\n')
fs.writeFileSync(out('README.md'),'# Explicit positive Pell signed variant\n\nActual PA constructs the positive-real/nonnegative-imaginary magnitude witness from full signed canonical coordinates, establishes norm and positivity, and proves the exact four alternatives of the source solution relative to that witness. Native proof reconstructs the subtype using exact verified norm and decides only finite coordinate equalities; the literal Set membership normalizes kernel-definitionally to the four alternatives. Full original source confirmed fresh, zero saved axioms and actual PA lineage. Prior checked Pell native modules are referenced by immutable paths; link exact new Replay block with prior stock core.\n')
console.log('actual exact',source,'raw',raw,'visited',match[2],'manifest',sha(join(OUT,'scope-evidence-fragment.json')))
