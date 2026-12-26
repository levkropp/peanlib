import fs from 'node:fs'
import {resolve,join,basename} from 'node:path'
import assert from 'node:assert/strict'
import {createHash} from 'node:crypto'
import {reportReplay,expectedLog} from '../tools/records.mjs'
import {auditExactMode,normalizedTypeForDeclaration} from '../tools/scope-coverage.mjs'
const W=resolve('.work'),H=join(W,'pell-general-host'),P=join(W,'pell-product-prior/survey/checked-quadratic-pell-cohort/evidence'),T=join(W,'pell-general-product-checked'),OUT=join(W,'pell-general-product-two-release'),prefix='survey/checked-pell-general-product-cohort',D=join(OUT,prefix)
const BASE=join(W,'pell-general-seven-release/survey/checked-pell-general-invariants-cohort'),basePublic='survey/checked-pell-general-invariants-cohort'
const read=p=>fs.readFileSync(p,'utf8'),sha=p=>createHash('sha256').update(fs.readFileSync(p)).digest('hex'),mkdir=p=>fs.mkdirSync(p,{recursive:true}),cp=(a,b)=>{mkdir(resolve(b,'..'));fs.copyFileSync(a,b)}
const loc=p=>prefix+'/'+p,out=p=>join(D,p),rel=p=>join(OUT,p);mkdir(D)
const rec=JSON.parse(read(join(T,'evidence.json'))),task=read(join(T,'task.json')),proof=read(join(T,'proof.json')),replay=read(join(T,'Replay.lean'))
assert.deepEqual(reportReplay(rec.id,task,proof,replay,replay,rec.verification,rec.standalone),rec)
for(const f of ['task.json','proof.json','Replay.lean','evidence.json','Arithmetic.lean','arithmetic.json'])cp(join(T,f),out('proof/'+f))
const prior=JSON.parse(read(join(H,'product-prior-isolation.json')))
for(const row of prior){const raw=join(P,basename(row.original)),copy=join(H,row.copy);assert.equal(sha(raw),row.originalSha256);assert.equal(sha(copy),row.copySha256);assert.equal(read(copy),read(raw).replace(/\bPeanis\b/g,'PellMulPriorPeanis').replace(/\bPeanisMeta\b/g,'PellMulPriorPeanisMeta').replace(/\bReplay\b/g,'PellMulPriorReplay'));cp(copy,out('host/'+row.copy));const audit=join(H,basename(row.copy,'.lean')+'.audit.txt');assert.ok(!read(audit).includes('depends on axioms:'));cp(audit,out('host/'+basename(audit)));row.copy=loc('host/'+row.copy)}
fs.writeFileSync(out('namespace-isolation.json'),JSON.stringify({transform:'exact word tokens Peanis→PellMulPriorPeanis; PeanisMeta→PellMulPriorPeanisMeta; Replay→PellMulPriorReplay',files:prior},null,2)+'\n')
const prelude=(a)=>a.slice(0,a.indexOf('namespace Replay')),body=a=>a.slice(a.indexOf('namespace Replay')).replace(/\bReplay\b/g,'PellProductReplay')
assert.equal(prelude(read(join(BASE,'proof/Replay.lean'))),prelude(replay))
assert.equal(prelude(read(join(BASE,'proof/Arithmetic.lean'))),prelude(read(join(T,'Arithmetic.lean'))))
assert.equal(read(join(H,'PellProductReplay.lean')),'import Replay\n\n'+body(replay))
assert.equal(read(join(H,'PellProductArithmetic.lean')),'import Arithmetic\nimport PellProductReplay\n\n'+body(read(join(T,'Arithmetic.lean'))))
const linked=['PellProductReplay','PellProductArithmetic'];for(const m of linked){cp(join(H,m+'.lean'),out('host/'+m+'.lean'));cp(join(H,m+'.audit.txt'),out('host/'+m+'.audit.txt'));assert.ok(!read(join(H,m+'.audit.txt')).includes('depends on axioms:'))}
fs.writeFileSync(out('linked-projection.json'),JSON.stringify({sharedReplay:basePublic+'/proof/Replay.lean',sharedArithmetic:basePublic+'/proof/Arithmetic.lean',canonicalReplay:loc('proof/Replay.lean'),canonicalArithmetic:loc('proof/Arithmetic.lean'),canonicalReplaySha256:rec.sha256.replay,canonicalArithmeticSha256:sha(join(T,'Arithmetic.lean')),linkedReplay:loc('host/PellProductReplay.lean'),linkedReplaySha256:sha(out('host/PellProductReplay.lean')),linkedArithmetic:loc('host/PellProductArithmetic.lean'),linkedArithmeticSha256:sha(out('host/PellProductArithmetic.lean'))},null,2)+'\n')
for(const f of ['PellGeneralProductExact.lean','PellGeneralProductFresh.lean','PellGeneralProductExact.audit.txt','PellGeneralProductFresh.audit.txt'])cp(join(H,f),out('host/'+f))
for(const f of ['pell-general-product.mjs','pell-general-product-v3.mjs','package-pell-general-product-two.mjs'])cp(join(W,f),out('reproduction/'+f))
const priorBase=JSON.parse(read(join(W,'pell-general-seven-release/scope-evidence-fragment.json'))).entries[0].bridgeDependencies
const baseDeps=priorBase.map(x=>{assert.equal(sha(join(W,'pell-general-seven-release',x.path)),x.sha256);return x})
const deps=[...baseDeps,...[...prior.map(x=>x.copy),...linked.map(x=>loc('host/'+x+'.lean'))].map(path=>({path,sha256:sha(rel(path)),axioms:[]}))]
const names=[['x_mul_pos','exactXMul'],['y_mul_pos','exactYMul']]
const cmp=loc('host/PellGeneralProductExact.lean'),fresh=loc('host/PellGeneralProductFresh.lean'),cmpText=read(rel(cmp)),freshText=read(rel(fresh)),logs=read(out('host/PellGeneralProductFresh.audit.txt')),native=read(out('host/PellGeneralProductExact.audit.txt'))
const entries=[]
for(const [s,name] of names){
 const source='Pell.Solution₁.'+s,theorem='Peanlib.PellGeneralProductExact.'+name
 assert.ok(native.includes('exact original type: '+source));assert.ok(native.includes(expectedLog([theorem]).trim()))
 const match=logs.match(new RegExp('PELLRAW '+source.replace(/\./g,'\\.')+' \\[([\\s\\S]*?)\\]; actual fresh source absent transitively; full PA reached; visited (\\d+)'))
 assert.ok(match,source);const raw=match[1].split(',').map(s=>s.trim());assert.deepEqual(raw,['propext','Quot.sound']);assert.ok(logs.includes(expectedLog([theorem]).trim()))
 const report=loc('host/ExactImportNormalized_'+name+'.log');fs.writeFileSync(rel(report),JSON.stringify(raw)+'\n'+expectedLog([theorem]))
 const norm=normalizedTypeForDeclaration(cmpText,theorem)
 const cert={evidence_path:loc('proof/evidence.json'),task_path:loc('proof/task.json'),proof_path:loc('proof/proof.json'),replay_path:loc('proof/Replay.lean'),task_sha256:rec.sha256.task,proof_sha256:rec.sha256.proof,replay_sha256:rec.sha256.replay,zero_axiom_declarations:rec.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:{theorem,comparison_path:cmp,comparison_sha256:sha(rel(cmp)),fresh_import_path:fresh,fresh_import_sha256:sha(rel(fresh)),fresh_import_report_path:report,fresh_import_report_sha256:sha(rel(report)),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:true,source_type_axioms:raw,normalized_type:norm,fresh_check_kind:'kernel_defeq_typed_let'}}
 const e={source,sourceKind:'theorem',normalized:true,mathlibTypeAxioms:raw,normalizedType:norm,arithmeticStatement:JSON.stringify(JSON.parse(task)[1]),encodingRoute:'checked-stock-v3-full-signed-pell-solution-product-positivity',bridge:theorem,bridgeFile:cmp,bridgeSHA256:sha(rel(cmp)),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:deps,paCertificate:cert}
 auditExactMode(e,cmpText,freshText,read(rel(report)));entries.push(e);console.log('actual exact',source,'raw',raw.join(','),'visited',match[2])
}
fs.writeFileSync(join(OUT,'scope-evidence-fragment.json'),JSON.stringify({schemaVersion:1,mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n')
fs.writeFileSync(out('README.md'),'# General Pell solution multiplication positivity\n\nThe full signed PA product bound handles all signs of d. For d≥0 the product-square norm argument strictly bounds the potentially negative cross term; for d<0 both imaginary coordinates vanish when real coordinates are positive. Positive imaginary product follows the exact elementary signed addition/multiplication law. Full actual original source propositions checked, raw nominal [propext, Quot.sound] disclosed, saved proofs zero and original sources absent opaque-inclusively. Actual new stock V3 direct PA receipt plus independently checked deterministic linked ordinary arithmetic export. The x-coordinate bridge reuses exact earlier published PA Pell x_mul equality, and both use the clean unitary subtype.\n\nCompile after checked-pell-general-invariants-cohort modules, then PellProductReplay, PellProductArithmetic, PellMulPriorReplay, QuadPort_x_mul, PellGeneralProductExact, PellGeneralProductFresh. Canonical new proof and linked projection hashes explicitly recorded.\n')
console.log('frozen',entries.length,'manifest',sha(join(OUT,'scope-evidence-fragment.json')))
