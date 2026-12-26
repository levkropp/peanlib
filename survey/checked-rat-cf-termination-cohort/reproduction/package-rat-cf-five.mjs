import fs from 'node:fs'
import {resolve,join,basename} from 'node:path'
import assert from 'node:assert/strict'
import {createHash} from 'node:crypto'
import {reportReplay,expectedLog} from '../tools/records.mjs'
import {auditExactMode,normalizedTypeForDeclaration} from '../tools/scope-coverage.mjs'
const W=resolve('.work'),H=join(W,'rat-cf-host'),P=join(W,'rat-cf-prior/survey/nnrat-complete-v10/evidence/ratfract_d76ecde423188c17'),T=join(W,'rat-cf-graph-checked')
const OUT=join(W,'rat-cf-five-release'),prefix='survey/checked-rat-cf-termination-cohort',D=join(OUT,prefix)
const read=p=>fs.readFileSync(p,'utf8'),sha=p=>createHash('sha256').update(fs.readFileSync(p)).digest('hex'),mkdir=p=>fs.mkdirSync(p,{recursive:true}),cp=(a,b)=>{mkdir(resolve(b,'..'));fs.copyFileSync(a,b)}
mkdir(D)
const loc=p=>prefix+'/'+p, out=p=>join(D,p), rel=p=>join(OUT,p)
const lex=(base,publicPath)=>{const rec=JSON.parse(read(join(base,'evidence.json'))),task=read(join(base,'task.json')),proof=read(join(base,'proof.json')),replay=read(join(base,'Replay.lean'));const end='\nend Replay\n',i=replay.indexOf(end);assert.ok(i>0);assert.deepEqual(reportReplay(rec.id,task,proof,rec.receiptSchema?replay:replay.slice(0,i+end.length),replay,rec.verification,rec.standalone),rec);return {record:rec,formula:JSON.stringify(JSON.parse(task)[1]),path:publicPath}}
const tr=lex(T,loc('trace')),old=lex(P,'survey/nnrat-complete-v10/evidence/ratfract_d76ecde423188c17')
for(const f of ['task.json','proof.json','Replay.lean','evidence.json'])cp(join(T,f),out('trace/'+f))
cp(join(H,'new-replay.audit.txt'),out('trace/Replay.audit.txt'))
const previous=JSON.parse(read(join(H,'prior-isolation.json')))
const priorPath='survey/nnrat-complete-v10/evidence/ratfract_d76ecde423188c17'
for(const x of previous.files){
 const f=basename(x.source),oldPath=join(P,f),newPath=join(H,x.copy);assert.equal(sha(oldPath),x.sourceSha256);assert.equal(sha(newPath),x.copySha256)
 const expected=read(oldPath).replace(/\bPeanis\b/g,'RatCFPriorPeanis').replace(/\bReplay\b/g,'RatCFPriorReplay').replace(/^import Arithmetic$/gm,'import RatCFPriorArithmetic')
 assert.equal(read(newPath),expected)
 x.source=priorPath+'/'+f;x.copy=loc('host/'+x.copy)
 cp(newPath,rel(x.copy))
 const audit=join(H,basename(x.copy,'.lean')+'.audit.txt');assert.ok(!read(audit).includes('depends on axioms:'),audit);cp(audit,out('host/'+basename(audit)))
}
fs.writeFileSync(out('namespace-isolation.json'),JSON.stringify(previous,null,2)+'\n')
for(const f of ['CFGraphSupport.lean','CFRatSupport.lean','CFRatExact.lean','CFRatFresh.lean','CFGraphSupport.audit.txt','CFRatSupport.audit.txt','CFRatExact.audit.txt','CFRatFresh.audit.txt','prior-order.txt'])cp(join(H,f),out('host/'+f))
for(const f of ['rat-cf-graph.mjs','rat-cf-graph-v3.mjs','package-rat-cf-five.mjs'])cp(join(W,f),out('reproduction/'+f))
const names=[
 ['GenContFract.IntFractPair.of_inv_fr_num_lt_num_of_pos','exactInv',old],
 ['GenContFract.IntFractPair.stream_succ_nth_fr_num_lt_nth_fr_num_rat','exactDecrease',tr],
 ['GenContFract.IntFractPair.stream_nth_fr_num_le_fr_num_sub_n_rat','exactBound',tr],
 ['GenContFract.IntFractPair.exists_nth_stream_eq_none_of_rat','exactNone',tr],
 ['GenContFract.terminates_of_rat','exactTerm',tr]
]
const cmp=loc('host/CFRatExact.lean'),fresh=loc('host/CFRatFresh.lean'),cmpText=read(rel(cmp)),freshText=read(rel(fresh)),logs=read(out('host/CFRatFresh.audit.txt')),native=read(out('host/CFRatExact.audit.txt'))
const deps=[...previous.files.map(x=>x.copy),loc('trace/Replay.lean'),loc('host/CFGraphSupport.lean'),loc('host/CFRatSupport.lean')].map(path=>({path,sha256:sha(rel(path)),axioms:[]}))
const entries=[]
for(const [source,name,r] of names){
 const theorem='Peanlib.CFRatExact.'+name
 assert.ok(native.includes('exact original type: '+source));assert.ok(native.includes(expectedLog([theorem]).trim()))
 const match=logs.match(new RegExp('CFRAW '+source.replace(/\./g,'\\.')+' \\[([\\s\\S]*?)\\]; actual fresh source absent transitively; full PA reached; visited (\\d+)'))
 assert.ok(match,source);const raw=match[1].split(',').map(s=>s.trim());assert.deepEqual([...raw].sort(),['Classical.choice','Quot.sound','propext'].sort());assert.ok(logs.includes(expectedLog([theorem]).trim()))
 const report=loc('host/ExactImportNormalized_'+name+'.log');fs.writeFileSync(rel(report),JSON.stringify(raw)+'\n'+expectedLog([theorem]))
 const norm=normalizedTypeForDeclaration(cmpText,theorem)
 const cert={theory:'pa',evidence_path:r.path+'/evidence.json',task_path:r.path+'/task.json',proof_path:r.path+'/proof.json',replay_path:r.path+'/Replay.lean',task_sha256:r.record.sha256.task,proof_sha256:r.record.sha256.proof,replay_sha256:r.record.sha256.replay,zero_axiom_declarations:r.record.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:{theorem,comparison_path:cmp,comparison_sha256:sha(rel(cmp)),fresh_import_path:fresh,fresh_import_sha256:sha(rel(fresh)),fresh_import_report_path:report,fresh_import_report_sha256:sha(rel(report)),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:true,source_type_axioms:raw,normalized_type:norm,fresh_check_kind:'kernel_defeq_typed_let'}}
 const e={source,sourceKind:'theorem',normalized:true,mathlibTypeAxioms:raw,normalizedType:norm,arithmeticStatement:r.formula,encodingRoute:source.endsWith('of_inv_fr_num_lt_num_of_pos')?'prior-checked-pa-rational-fract-inverse-exact-coordinate-projection':'checked-stock-v3-euclidean-continued-fraction-beta-trace-termination',bridge:theorem,bridgeFile:cmp,bridgeSHA256:sha(rel(cmp)),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:deps,paCertificate:cert}
 auditExactMode(e,cmpText,freshText,read(rel(report)));entries.push(e);console.log('actual exact',source,'raw',raw.join(','),'visited',match[2])
}
fs.writeFileSync(join(OUT,'scope-evidence-fragment.json'),JSON.stringify({schemaVersion:1,mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n')
fs.writeFileSync(out('README.md'),'# Rational continued-fraction termination\n\nActual official stock 4.33.1 PA proof of total and unique Euclidean pair-valued beta trace, strict decrease, numerator-plus-index bound and explicit termination at initial numerator+1. The constructive native negative-translation realization uses the actual certified totality, successor and unique-state theorems. Existing published stock PA clean rational normalization and fractional-part arithmetic are imported under an exact deterministic namespace isolation with both source hashes recorded. Full signed input q:Rat, all option stream branches, arbitrary indices, and full original continued-fraction termination proposition are preserved. Each saved native theorem has zero axioms; all original raw source types kernel-defeq and freshly typed-let accepted, raw [propext, Quot.sound, Classical.choice] closure disclosed. The original Mathlib proofs were excluded transitively across all five sources. The first of_inv projection uses prior published actual PA receipt; four new trace theorems use the new direct full checked PA receipt.\n\nRebuild in an isolated directory: copy host/*.lean and trace/Replay.lean to root basenames, compile modules listed in host/prior-order.txt on official stock Lean with pinned Mathlib LEAN_PATH, then Replay.lean, CFGraphSupport.lean, CFRatSupport.lean, CFRatExact.lean and CFRatFresh.lean. Actual logs are included. Canonical byte receipts and the exact PA graph generator are included; original prior files are immutable public paths named in namespace-isolation.json.\n')
console.log('frozen',entries.length,'manifest',sha(join(OUT,'scope-evidence-fragment.json')))
