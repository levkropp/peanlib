import fs from 'node:fs'
import assert from 'node:assert/strict'
import {createHash} from 'node:crypto'
import {normalizedTypeForDeclaration,auditExactMode} from '../../../tools/scope-coverage.mjs'
const BASE='survey/quadratic-reciprocity-floor-sum/closed/'
const source='ZMod.sum_mul_div_add_sum_mul_div_eq_mul'
const theorem='Peanlib.QR.sum_mul_div_add_sum_mul_div_eq_mul'
const h=s=>createHash('sha256').update(s).digest('hex')
const read=p=>fs.readFileSync(p,'utf8')
const fileHash=p=>h(fs.readFileSync(p))
const epath=BASE+'graph-scope_qr_floor_closed_identity/evidence.json'
const ev=JSON.parse(read(epath)),ledger=JSON.parse(read('sources/scope-evidence.json')),canonical=JSON.parse(read('sources/comparisons.json'))
assert(!ledger.entries.some(e=>e.source===source),'source already present')
assert(!canonical.declarations.some(e=>e.name===source),'source already canonical')
const cmpPath=BASE+'QRClosedExact.lean',freshPath=BASE+'QRClosedFresh.lean',reportPath=BASE+'QRClosedFresh.log'
const cmp=read(cmpPath),fresh=read(freshPath),report=read(reportPath)
const raw=JSON.parse(report.split(/\r?\n/)[0])
assert.deepEqual([...raw].sort(),['Classical.choice','Quot.sound','propext'].sort())
const type=normalizedTypeForDeclaration(cmp,theorem)
const expected={
 KummerValReplay:'810f5882a12ef8393be43bcbd91f3ad6b30a4efbcb9b99b88490e54fb28e4b75',
 KummerValBridge:'c8c9f2cfbc560e7c20ec435054b75c54978154ee3a09d32c712b85828f4ecf30',
 KummerValExact:'8a559ce09c5bc89ac4aa7d7f1aed67cb38054c64b02758f91143541e091ce3e4'
}
const deps=Object.entries(expected).map(([name,sha256])=>{
 const candidates=['survey/euclid-euler-pa-landmark/native/','survey/nat-kummer-factorization-exact/val/'].map(p=>p+name+'.lean')
 const path=candidates.find(p=>fs.existsSync(p)&&fileHash(p)===sha256)
 assert(path,'missing exact pinned host gateway dependency '+name)
 return {path,sha256,axioms:[]}
})
deps.push({path:BASE+'QRHostLogic.lean',sha256:fileHash(BASE+'QRHostLogic.lean'),axioms:[]})
const entry={source,sourceKind:'theorem',encodingRoute:'prime-rectangle-floor-sums-closed-first-order-pa-graph',
 arithmeticStatement:'For every natural prime p and q not divisible by p, there exist L=floor(p/2), M=floor(q/2), and complete beta-coded finite floor sums X=sum_{i=1..L} floor(i*q/p) and Y=sum_{j=1..M} floor(j*p/q), with X+Y=L*M. Both quotient existence and all finite trace totality are proven inside this single closed PA certificate. Exact computational Lean interpretation of the Mathlib finite interval sums and ZMod nonzero cast.',
 bridge:theorem,bridgeFile:cmpPath,bridgeSHA256:h(cmp),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:deps,
 mathlibTypeAxioms:raw,normalized:true,normalizedType:type,
 paCertificate:{evidence_path:epath,task_sha256:ev.sha256.task,proof_sha256:ev.sha256.proof,replay_sha256:ev.sha256.replay,
 zero_axiom_declarations:ev.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],
 exact_import:{theorem,comparison_path:cmpPath,comparison_sha256:h(cmp),fresh_import_path:freshPath,fresh_import_sha256:h(fresh),fresh_import_report_path:reportPath,fresh_import_report_sha256:h(report),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:true,fresh_check_kind:'kernel_defeq_typed_let',source_type_axioms:raw,normalized_type:type}}}
auditExactMode(entry,cmp,fresh,report)
fs.writeFileSync(BASE+'ledger.json',JSON.stringify({schemaVersion:ledger.schemaVersion,mathlibRevision:ledger.mathlibRevision,leanVersion:ledger.leanVersion,entries:[entry]},null,2)+'\n')
console.log('Strict exact metadata generated for',source,ev.sha256.task,ev.sha256.proof,ev.sha256.replay,h(report))
