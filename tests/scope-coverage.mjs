import assert from 'node:assert/strict'
import {supplementalCoverage,combinedCoverage,auditExactMode,normalizedTypeForDeclaration,explicitNumericSourceReference} from '../tools/scope-coverage.mjs'
import {json,read,sha,here,root} from '../tools/environment.mjs'
import {mkdirSync,mkdtempSync,writeFileSync,rmSync} from 'node:fs'
import {join,relative} from 'node:path'
import {sourceName} from '../survey/bridges.mjs'
import {floorPercent,inventory,lookup} from '../tools/progress.mjs'
// Numeric private names need actual Lean.Name.num construction and an
// executable full-spelling guard for the SAME source/proof lookup block.
const privateName='_private.Mathlib.NumberTheory.FermatPsp.0.Nat.a_id_helper'
const privateProof='Peanlib.PspGrowthExact.aId'
const privateBody=[
 'run_cmd liftTermElabM do',
 '  let source := '+sourceName(privateName),
 '  unless source.toString == '+JSON.stringify(privateName)+' do throwError "source name mismatch"',
 '  let proof := `'+privateProof,
 '  let some (.thmInfo raw) := env.find? source | throwError "source missing"',
 '  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"'
].join('\n')
assert.equal(explicitNumericSourceReference(privateBody,privateName,privateProof),true)
const shortName='_private.Mathlib.NumberTheory.PythagoreanTriples.0.coprime_sq_sub_mul'
const shortBody=[
 'run_cmd liftTermElabM do',
 '  let source := (Name.str (Name.num `_private.Mathlib.NumberTheory.PythagoreanTriples 0) "coprime_sq_sub_mul")',
 '  unless ("`" ++ source.toString) == '+JSON.stringify('`'+shortName)+' do throwError "private source canonical kernel name mismatch"',
 '  let proof := `'+privateProof,
 '  let some (.thmInfo raw) := env.find? source | throwError "source missing"',
 '  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"'
].join('\n')
assert.equal(explicitNumericSourceReference(shortBody,shortName,privateProof),true)
for(const bad of [
 privateBody.replace('"FermatPsp") 0)', '"FermatPsp") 1)'),
 privateBody.replace('"FermatPsp") 0)', '"Different") 0)'),
 privateBody.replace(JSON.stringify(privateName),JSON.stringify(privateName.replace('.0.','.1.'))),
 privateBody.replace(/  unless source\.toString[^\n]+\n/,''),
 privateBody.replace(/  unless source\.toString[^\n]+/,m=>'--'+m),
 privateBody.replace(/  let source[^\n]+/,m=>'/- '+m+' -/'),
 '/- '+privateBody+' -/',
 privateBody.replace('let proof := `'+privateProof,'let proof := `Different.proof'),
 privateBody.replace('let proof := `'+privateProof,'run_cmd liftTermElabM do\n  let proof := `'+privateProof),
 privateBody.replace('env.find? source','env.find? wrong'),
 privateBody.replace('env.find? proof','env.find? wrong')
])assert.equal(explicitNumericSourceReference(bad,privateName,privateProof),false)

const data=inventory(), {catalog,summary}=data, empty=new Map(), ledger=json('sources/scope-evidence.json')
// inventory() audits all supplementary rows before applying canonical filters.
const base=data.supplemental,first=base.exact[0]
// Sharing an already audited physical receipt must not bypass another
// source's own hash assertions or let it substitute an artifact path.
const shared=Map.groupBy(ledger.entries.filter(e=>e.paCertificate?.exact_import),e=>{
 const c=e.paCertificate;return JSON.stringify([c.evidence_path,c.task_path,c.proof_path,c.replay_path])
})
const pair=[...shared.values()].find(group=>group.length>1)?.slice(0,2)
assert.ok(pair,'Expected an existing shared source receipt')
const pairLedger={...ledger,entries:pair}
assert.equal(supplementalCoverage(catalog,empty,empty,pairLedger).exact.length,2)
const wrongClaim=structuredClone(pairLedger)
wrongClaim.entries[1].paCertificate.task_sha256='0'.repeat(64)
assert.throws(()=>supplementalCoverage(catalog,empty,empty,wrongClaim))
const different=base.exact.find(r=>r.task!==pair[0].paCertificate.task_sha256)
assert.ok(different)
const wrongPath=structuredClone(pairLedger)
wrongPath.entries[1].paCertificate.proof_path=different.proofPath
assert.throws(()=>supplementalCoverage(catalog,empty,empty,wrongPath))
// Shared host files are a per-invocation physical-read optimization only.
// A valid first source never authenticates a later source's expected digests
// or its independently bound fresh theorem and report.
const sharedHostGroups=Map.groupBy(ledger.entries.filter(e=>e.normalized===true&&e.paCertificate?.exact_import?.fresh_import_report_path),e=>e.paCertificate.exact_import.comparison_path)
const sharedHostPair=[...sharedHostGroups.values()].find(g=>g.length>1&&g[0].paCertificate.exact_import.fresh_import_path!==g[1].paCertificate.exact_import.fresh_import_path&&g[0].paCertificate.exact_import.fresh_import_report_path!==g[1].paCertificate.exact_import.fresh_import_report_path&&g[0].bridgeDependencies?.length&&g[1].bridgeDependencies?.some(d=>d.path===g[0].bridgeDependencies[0].path))?.slice(0,2)
assert.ok(sharedHostPair,'Expected separate normalized source rows sharing a real comparison artifact and dependency')
assert.notEqual(sharedHostPair[0].source,sharedHostPair[1].source)
assert.notEqual(sharedHostPair[0].paCertificate.exact_import.fresh_import_path,sharedHostPair[1].paCertificate.exact_import.fresh_import_path)
const sharedHostLedger={...ledger,entries:sharedHostPair}
assert.equal(supplementalCoverage(catalog,empty,empty,sharedHostLedger).exact.length,2)
const laterComparison=structuredClone(sharedHostLedger)
laterComparison.entries[1].paCertificate.exact_import.comparison_sha256='0'.repeat(64)
laterComparison.entries[1].bridgeSHA256='0'.repeat(64)
assert.throws(()=>supplementalCoverage(catalog,empty,empty,laterComparison),/comparison hash mismatch/)
const laterDependency=structuredClone(sharedHostLedger)
laterDependency.entries[1].bridgeDependencies.find(d=>d.path===laterDependency.entries[0].bridgeDependencies[0].path).sha256='0'.repeat(64)
assert.throws(()=>supplementalCoverage(catalog,empty,empty,laterDependency),/normalized bridge support hash mismatch/)
const laterReport=structuredClone(sharedHostLedger)
laterReport.entries[1].paCertificate.exact_import.fresh_import_report_sha256='0'.repeat(64)
assert.throws(()=>supplementalCoverage(catalog,empty,empty,laterReport),/fresh import report hash mismatch/)
// Real tainted bytes in an ignored temporary file must fail closed before
// a shared host cache can use the value. Never mutate the release artifact.
mkdirSync(here('.work'),{recursive:true})
const tamperDir=mkdtempSync(here('.work','shared-host-tamper-'))
try{
 const file=join(tamperDir,'comparison.lean')
 writeFileSync(file,read(sharedHostPair[0].paCertificate.exact_import.comparison_path)+'\n-- intentional fixture tampering\n')
 const tainted=structuredClone(sharedHostLedger), rel=relative(root,file).replaceAll('\\','/')
 for(const e of tainted.entries){e.paCertificate.exact_import.comparison_path=rel;e.bridgeFile=rel}
 assert.throws(()=>supplementalCoverage(catalog,empty,empty,tainted),/comparison hash mismatch/)
}finally{rmSync(tamperDir,{recursive:true,force:true})}
assert.ok(first,'The evidence ledger must have a checked supplemental port')
// Normalized evidence is a separate mode, never a claim of zero axioms in the
// original source type. Run the same metadata mutation regression even before
// a normalized cohort is shipped (the synthetic branch is only metadata, not
// a PA receipt and never inserted into the coverage ledger).
// Existing host theorem declarations with explicit binders are the same
// saved proposition as a full forall type; bind the normalized metadata to
// the precise reconstructed declaration header, not just a string claim.
const binderComparison='theorem clean {n : Nat} (h : n = 0) : n = 0 := h\n'
assert.equal(normalizedTypeForDeclaration(binderComparison,'Example.clean'),'∀ {n : Nat} (h : n = 0), n = 0')
assert.equal(normalizedTypeForDeclaration('theorem clean : True := True.intro\n','Example.clean'),'True')
assert.throws(()=>normalizedTypeForDeclaration('theorem clean (n : Nat : n = n := rfl\n','Example.clean'))
assert.throws(()=>normalizedTypeForDeclaration(binderComparison+binderComparison,'Example.clean'),/ambiguous/)
const actualNormalized=ledger.entries.find(r=>r.normalized===true)
const normalizedComparison=actualNormalized?read(actualNormalized.paCertificate.exact_import.comparison_path):'theorem clean : True := by trivial\n'
const normalizedFresh=actualNormalized?read(actualNormalized.paCertificate.exact_import.fresh_import_path):'let source := `Example.original\nlet proof := `Example.clean\nlet deps := collectAxioms proof\nlet same := Kernel.isDefEq env {} raw.type clean.type\nlet assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false\nlet check := Kernel.check env {} assignment\n'
const modeEntry=actualNormalized??{
 source:'Example.original',normalized:true,mathlibTypeAxioms:['propext'],normalizedType:'True',bridge:'Example.clean',
 bridgeKernelChecked:true,bridgeAxioms:[],bridgeFile:'Comparison.lean',bridgeSHA256:sha(normalizedComparison),
 paCertificate:{exact_comparison_test_axioms:[],exact_import:{
  theorem:'Example.clean',comparison_path:'Comparison.lean',comparison_sha256:sha(normalizedComparison),
  fresh_import_path:'Fresh.lean',fresh_import_sha256:sha(normalizedFresh),kernel:true,fresh_import:true,axioms:[],additional_premises:[],
  normalized:true,source_type_axioms:['propext'],normalized_type:'True',fresh_check_kind:'kernel_defeq_typed_let'}}
}
const originalReport=modeEntry.paCertificate.exact_import.fresh_import_report_path?read(modeEntry.paCertificate.exact_import.fresh_import_report_path):undefined
auditExactMode(modeEntry,normalizedComparison,normalizedFresh,originalReport)
for(const mutation of [
 t=>delete t.normalized,
 (t,e)=>delete e.normalized,
 (t,e)=>e.fresh_check_kind='raw_source_declaration',
 (t,e)=>delete e.source_type_axioms,
 t=>delete t.mathlibTypeAxioms,
 (t,e)=>e.source_type_axioms=['tampered'],
 (t,e)=>{t.mathlibTypeAxioms=[];e.source_type_axioms=[]},
 (t,e)=>{t.mathlibTypeAxioms=['propext','propext'];e.source_type_axioms=['propext','propext']},
 (t,e)=>delete e.normalized_type,
 (t,e)=>e.normalized_type='tampered',
 (t,e)=>{t.normalizedType='TamperedType';e.normalized_type='TamperedType'},
 (t,e)=>e.axioms=['propext'],
 (t,e)=>e.additional_premises=['unproved'],
 t=>t.bridgeAxioms=['propext'],
 t=>t.paCertificate.exact_comparison_test_axioms=['propext'],
 (t,e)=>e.fresh_import_sha256='tampered',
 (t,e)=>e.comparison_sha256='tampered',
 (t,e)=>{delete t.normalized;delete t.mathlibTypeAxioms;delete t.normalizedType;delete e.normalized;delete e.source_type_axioms;delete e.normalized_type;delete e.fresh_check_kind},
]){
 const bad=structuredClone(modeEntry);mutation(bad,bad.paCertificate.exact_import)
 assert.throws(()=>auditExactMode(bad,normalizedComparison,normalizedFresh,originalReport),undefined,'Tampered normalization metadata must reject')
}
assert.throws(()=>auditExactMode(modeEntry,normalizedComparison+'\n',normalizedFresh,originalReport),/comparison hash mismatch/)
assert.throws(()=>auditExactMode(modeEntry,normalizedComparison,normalizedFresh+'\n',originalReport),/fresh import hash mismatch/)
// Fresh exact audit output is optional for old normalized receipts but when
// supplied it must be complete and agree with the normalized proof metadata.
const reported=structuredClone(modeEntry),reportExact=reported.paCertificate.exact_import
const validReport=JSON.stringify(reportExact.source_type_axioms)+'\n'+"'"+reportExact.theorem+"' does not depend on any axioms\n"
reportExact.fresh_import_report_path='ExactImport.log'
reportExact.fresh_import_report_sha256=sha(validReport)
auditExactMode(reported,normalizedComparison,normalizedFresh,validReport)
for(const field of ['fresh_import_report_path','fresh_import_report_sha256']){
 const half=structuredClone(reported);delete half.paCertificate.exact_import[field]
 assert.throws(()=>auditExactMode(half,normalizedComparison,normalizedFresh,validReport),/requires both path and hash/)
}
assert.throws(()=>auditExactMode(reported,normalizedComparison,normalizedFresh),/missing fresh import report/)
assert.throws(()=>auditExactMode(reported,normalizedComparison,normalizedFresh,validReport+'\n'),/fresh import report hash mismatch/)
for(const badReport of [
 validReport+'extra output\n',
 validReport.replace(JSON.stringify(reportExact.source_type_axioms),'[]'),
 validReport.replace(reportExact.theorem,'Different.theorem'),
 validReport.replace('does not depend on any axioms','depends on axioms: [propext]'),
 validReport.trimEnd()
]){
 const bad=structuredClone(reported);bad.paCertificate.exact_import.fresh_import_report_sha256=sha(badReport)
 assert.throws(()=>auditExactMode(bad,normalizedComparison,normalizedFresh,badReport),/does not match source dependencies and saved theorem/)
}
const reportRows=ledger.entries.filter(r=>r.paCertificate?.exact_import?.fresh_import_report_path)
for(const r of reportRows){
 const e=r.paCertificate.exact_import
 auditExactMode(r,read(e.comparison_path),read(e.fresh_import_path),read(e.fresh_import_report_path))
}
const legacy=ledger.entries.find(r=>r.paCertificate?.exact_import&&!r.normalized)
auditExactMode(legacy,read(legacy.paCertificate.exact_import.comparison_path),read(legacy.paCertificate.exact_import.fresh_import_path))
// Promoting a source name into the canonical ledger grows the grammar count,
// never the combined count: a theorem is one source slot.
// The full ledger is already audited once by inventory() above.
// Exercise local promotion/pending invariants on the exact checked source under
// mutation rather than re-auditing thousands of unrelated certificates each time.
const focused={...ledger,entries:[ledger.entries.find(r=>r.source===first.name)]}
const sample=supplementalCoverage(catalog,empty,empty,focused)
assert.equal(sample.exact.length,1)
const promoted=supplementalCoverage(catalog,new Map([[first.name,{}]]),empty,focused)
assert.equal(1+promoted.exact.length,sample.exact.length)
// An accepted arithmetic PA proof with no exact type check is not source credit.
const pending=structuredClone(focused),e=pending.entries.find(r=>r.source===first.name)
delete e.paCertificate.exact_import
const unported=supplementalCoverage(catalog,empty,empty,pending)
assert.equal(unported.exact.length,sample.exact.length-1)
assert.equal(unported.pending.length,sample.pending.length+1)
// Canonical PA-only translation remains as a receipt, not as a pending source
// when supplementary evidence proves the exact original type.
const priorTranslation=new Map([[first.name,'prior-PA-certificate']])
const sameTarget=new Map([[first.name,{}]])
const pendingFirst=supplementalCoverage(catalog,empty,priorTranslation,pending)
assert.ok(!pendingFirst.pending.some(r=>r.name===first.name),'Canonical PA-only already represents this pending source')
const afterExact=supplementalCoverage(catalog,empty,priorTranslation,focused)
assert.ok(afterExact.exact.some(r=>r.name===first.name),'Supplemental exact proof must remain visible')
const before=combinedCoverage(sameTarget,empty,priorTranslation,pendingFirst)
const after=combinedCoverage(sameTarget,empty,priorTranslation,afterExact)
assert.equal(after.totalVerified,before.totalVerified+1)
assert.equal(after.totalAwaitingMatch,before.totalAwaitingMatch-1)
assert.equal(after.totalDirectAwaitingProof,0)
assert.equal(priorTranslation.get(first.name),'prior-PA-certificate')
assert.equal(combinedCoverage(sameTarget,empty,empty,unported).totalDirectAwaitingProof,0)
for(const port of data.supplemental.exact){const hit=lookup(data,port.name);assert.equal(hit.state,'verified');assert.equal(hit.supplemental,true);assert.deepEqual(hit.exact.axioms,[]);assert.equal(hit.exact.freshImport,true);if(port.exact.normalized){
 assert.equal(hit.exact.normalized,true);assert.equal(hit.exact.view,port.exact.normalized_type)
 assert.equal(hit.exact.freshCheckKind,'kernel_defeq_typed_let')
 assert.deepEqual(hit.mathlibTypeAxioms,port.exact.source_type_axioms)
}}
assert.equal(summary.totalVerified,summary.verified+summary.supplementalExact)
assert.equal(summary.supplementalNormalized,data.supplemental.exact.filter(r=>r.exact.normalized).length)
assert.equal(summary.totalNormalized,summary.normalized+summary.supplementalNormalized)
assert.equal(summary.globalFloorPercent,floorPercent(summary.totalVerified,summary.total))
assert.equal(summary.recognizedPercent,floorPercent(summary.verified,summary.recognized))
assert.equal(summary.totalAwaitingMatch,summary.paOnly+summary.supplementalAwaitingMatch-data.supplemental.exact.filter(r=>data.translated.has(r.name)).length)
assert.deepEqual(combinedCoverage(data.all,data.compared,data.translated,data.supplemental),{totalVerified:summary.totalVerified,totalAwaitingMatch:summary.totalAwaitingMatch,totalDirectAwaitingProof:summary.totalDirectAwaitingProof})
console.log('Supplementary promotion deduplicates; unported PA proof earns no exact-match credit; normalized exact metadata, artifact hashes, and fresh report contents reject tampering; legacy exact records remain valid.')