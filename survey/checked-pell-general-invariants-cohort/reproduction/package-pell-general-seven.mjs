import fs from 'node:fs'
import {resolve,join,basename} from 'node:path'
import assert from 'node:assert/strict'
import {createHash} from 'node:crypto'
import {reportReplay,expectedLog} from '../tools/records.mjs'
import {auditExactMode,normalizedTypeForDeclaration} from '../tools/scope-coverage.mjs'
const W=resolve('.work'),H=join(W,'pell-general-host'),P=join(W,'pell-general-prior/survey/checked-quadratic-pell-property-cohort/evidence'),T=join(W,'pell-general-invariants-checked'),OUT=join(W,'pell-general-seven-release'),prefix='survey/checked-pell-general-invariants-cohort',D=join(OUT,prefix)
const read=p=>fs.readFileSync(p,'utf8'),sha=p=>createHash('sha256').update(fs.readFileSync(p)).digest('hex'),mkdir=p=>fs.mkdirSync(p,{recursive:true}),cp=(a,b)=>{mkdir(resolve(b,'..'));fs.copyFileSync(a,b)}
const loc=p=>prefix+'/'+p,out=p=>join(D,p),rel=p=>join(OUT,p);mkdir(D)
const rec=JSON.parse(read(join(T,'evidence.json'))),task=read(join(T,'task.json')),proof=read(join(T,'proof.json')),replay=read(join(T,'Replay.lean'))
assert.deepEqual(reportReplay(rec.id,task,proof,replay,replay,rec.verification,rec.standalone),rec)
for(const f of ['task.json','proof.json','Replay.lean','evidence.json','Arithmetic.lean','arithmetic.json'])cp(join(T,f),out('proof/'+f))
for(const f of ['Replay.audit.txt','Arithmetic.audit.txt'])cp(join(H,f),out('proof/'+f))
const prior=JSON.parse(read(join(H,'prior-isolation.json')))
for(const row of prior){const raw=join(P,basename(row.original)),copy=join(H,row.copy);assert.equal(sha(raw),row.originalSha256);assert.equal(sha(copy),row.copySha256);let expected=read(raw).replace(/\bPeanis\b/g,'PellPriorPeanis').replace(/\bPeanisMeta\b/g,'PellPriorPeanisMeta').replace(/\bReplay\b/g,'PellPriorReplay');assert.equal(read(copy),expected);cp(copy,out('host/'+row.copy));const audit=join(H,basename(row.copy,'.lean')+'.audit.txt');assert.ok(!read(audit).includes('depends on axioms:'));cp(audit,out('host/'+basename(audit)));row.copy=loc('host/'+row.copy)}
fs.writeFileSync(out('namespace-isolation.json'),JSON.stringify({transform:'exact word tokens Peanis→PellPriorPeanis; PeanisMeta→PellPriorPeanisMeta; Replay→PellPriorReplay',files:prior},null,2)+'\n')
for(const f of ['PellGeneralSupport.lean','PellGeneralExact.lean','PellGeneralFresh.lean','PellGeneralSupport.audit.txt','PellGeneralExact.audit.txt','PellGeneralFresh.audit.txt'])cp(join(H,f),out('host/'+f))
for(const f of ['pell-general-invariants.mjs','pell-general-invariants-v3.mjs','eisenstein-core-helpers.mjs','eisenstein-norm-helpers.mjs','package-pell-general-seven.mjs'])cp(join(W,f),out('reproduction/'+f))
const names=[['eq_zero_of_d_neg','exactNeg'],['x_ne_zero','exactXNonzero'],['y_ne_zero_of_one_lt_x','exactYNonzero'],['d_pos_of_one_lt_x','exactDPos'],['d_nonsquare_of_one_lt_x','exactDNonsquare'],['eq_one_of_x_eq_one','exactOne'],['eq_one_or_neg_one_iff_y_eq_zero','exactTrivial']]
const cmp=loc('host/PellGeneralExact.lean'),fresh=loc('host/PellGeneralFresh.lean'),cmpText=read(rel(cmp)),freshText=read(rel(fresh)),logs=read(out('host/PellGeneralFresh.audit.txt')),native=read(out('host/PellGeneralExact.audit.txt'))
const deps=[...prior.map(x=>x.copy),loc('proof/Replay.lean'),loc('proof/Arithmetic.lean'),loc('host/PellGeneralSupport.lean')].map(path=>({path,sha256:sha(rel(path)),axioms:[]}))
const entries=[]
for(const [s,name] of names){
 const source='Pell.Solution₁.'+s,theorem='Peanlib.PellGeneralExact.'+name
 assert.ok(native.includes('exact original type: '+source));assert.ok(native.includes(expectedLog([theorem]).trim()))
 const match=logs.match(new RegExp('PELLRAW '+source.replace(/\./g,'\\.')+' \\[([\\s\\S]*?)\\]; actual fresh source absent transitively; full PA reached; visited (\\d+)'))
 assert.ok(match,source);const raw=match[1].split(',').map(s=>s.trim());assert.deepEqual(raw,['propext','Quot.sound']);assert.ok(logs.includes(expectedLog([theorem]).trim()))
 const report=loc('host/ExactImportNormalized_'+name+'.log');fs.writeFileSync(rel(report),JSON.stringify(raw)+'\n'+expectedLog([theorem]))
 const norm=normalizedTypeForDeclaration(cmpText,theorem)
 const cert={evidence_path:loc('proof/evidence.json'),task_path:loc('proof/task.json'),proof_path:loc('proof/proof.json'),replay_path:loc('proof/Replay.lean'),task_sha256:rec.sha256.task,proof_sha256:rec.sha256.proof,replay_sha256:rec.sha256.replay,zero_axiom_declarations:rec.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:{theorem,comparison_path:cmp,comparison_sha256:sha(rel(cmp)),fresh_import_path:fresh,fresh_import_sha256:sha(rel(fresh)),fresh_import_report_path:report,fresh_import_report_sha256:sha(rel(report)),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:true,source_type_axioms:raw,normalized_type:norm,fresh_check_kind:'kernel_defeq_typed_let'}}
 const e={source,sourceKind:'theorem',normalized:true,mathlibTypeAxioms:raw,normalizedType:norm,arithmeticStatement:JSON.stringify(JSON.parse(task)[1]),encodingRoute:'checked-stock-v3-full-signed-pell-norm-one-coordinate-invariants',bridge:theorem,bridgeFile:cmp,bridgeSHA256:sha(rel(cmp)),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:deps,paCertificate:cert}
 auditExactMode(e,cmpText,freshText,read(rel(report)));entries.push(e);console.log('actual exact',source,'raw',raw.join(','),'visited',match[2])
}
fs.writeFileSync(join(OUT,'scope-evidence-fragment.json'),JSON.stringify({schemaVersion:1,mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n')
fs.writeFileSync(out('README.md'),'# General signed Pell norm-one invariants\n\nAll integer parameters d (negative, zero, positive), all signed coordinates x,y, and full unitary subtype hypotheses preserved, with scalar PA canonical signed coordinate equality n² + d−y² = 1 + d+y². Actual PA normal form conversion, negative/positive cases, nonzero coordinates, nonsquare parameter, and trivial solutions. Native Sol whole kernel-defeq to original Pell.Solution₁, stock zero saved theorems, fresh exact typed let raw type audit [propext, Quot.sound] and every original source absent transitively; actual new verified PA arithmetic and previous property certificate reached. No arbitrary-d Pell existence asserted.\n\nReproduce in an isolated directory with pinned Mathlib and stock Lean 4.33.1: copy host/*.lean plus proof/Replay.lean and proof/Arithmetic.lean; compile PellPriorReplay, QuadDifference, QuadSigned, QuadSemantic, QuadSupport, PellSupport, PellPropertySupport, QuadPort_prop, Replay, Arithmetic, PellGeneralSupport, PellGeneralExact, PellGeneralFresh. The previous source copies have exact public original hashes and token substitution recorded in namespace-isolation.json.\n')
console.log('frozen',entries.length,'manifest',sha(join(OUT,'scope-evidence-fragment.json')))
