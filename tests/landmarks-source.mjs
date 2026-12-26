import assert from 'node:assert/strict'
import vm from 'node:vm'
import {read,json,here,sha} from '../tools/environment.mjs'
import {readFileSync} from 'node:fs'
import {validateConstructionLandmarks} from '../tools/construction-landmarks.mjs'
import {loadCatalog} from '../survey/catalog.mjs'
import {buildLandmarks} from '../tools/landmarks.mjs'

const context=vm.createContext({})
vm.runInContext(read('docs/landmarks.js'),context)
const live=context.Peanlib_landmarks
assert.equal(live.rows.filter(r=>r.group==='hundred').length,100)
assert.equal(live.rows.length,603)
assert.equal(live.rows.some(r=>r.group==='open'),false)
assert.equal(live.rows.filter(r=>r.title==='Riemann Hypothesis').length,1)
assert.deepEqual(Array.from(live.rows.filter(r=>r.group==='top500'),r=>r.rank),Array.from({length:500},(_,i)=>i+1))
assert.equal(live.rows.filter(r=>r.group==='top500'&&r.externalStatus==='full-claim').length,165)
assert.equal(live.rows.filter(r=>r.group==='top500'&&r.externalVerification==='reported-independent-check').length,32)
assert.equal(live.rows.filter(r=>r.group==='top500'&&r.strength==='known-unprovable').length,0)
assert.equal(live.rows.filter(r=>r.group==='top500'&&r.acl2!==null).length,0)
assert.equal(live.summary.acl2,44)
assert.equal(live.summary.nqthm,4)
assert.equal(live.rows.filter(r=>r.group==='hundred'&&r.strength==='known-unprovable').length,0)
assert.equal(live.rows.filter(r=>r.strength==='known-unprovable').length,3)
for(const r of live.rows.filter(r=>r.strength==='known-unprovable')){
  assert.equal(r.proof,'unprovable');assert.equal(r.formulation,'external-formalized');
  assert.match(r.formulationLink.url,/^https:\/\/github\.com\//);assert.equal(r.declarations.length,0);
}
assert.equal(live.rows.filter(r=>r.proof==='unprovable').length,3)
const get=(d,id)=>d.rows.find(r=>r.id===id)
assert.equal(get(live,'RH'),undefined)
assert.equal(get(live,'Graham'),undefined)
assert.equal(get(live,'top500-2').strength,'not-established')
assert.equal(get(live,'top500-2').declarations[0].kind,'definition')
assert.equal(get(live,'top500-2').legacyIds[0],'RH')
assert.ok(get(live,'top500-2').evidenceLinks.some(e=>e.url.includes('Peanis/Mertens.lean')))
assert.ok(get(live,'top500-2').externalLinks.some(e=>e.url.includes('mathnet.ru')))
assert.equal(get(live,'top500-2').formulation,'verified')
assert.equal(get(live,'top500-2').proof,'not-verified')
assert.equal(get(live,'top500-2').externalVerification,'reported-independent-check')
assert.equal(get(live,'top500-20').formulation,'mathematically-expressible')
assert.equal(get(live,'top500-20').proof,'not-verified')
assert.equal(get(live,'60').proof,'verified')
assert.equal(get(live,'23').proof,'verified')
assert.match(get(live,'23').note,/verified PA certificates/)
for(const r of live.rows.filter(r=>r.strength==='verified-pa'))
  assert.notEqual(r.note,'Route is a research lead, not a checked equivalence or proof.')
assert.equal(get(live,'1').proof,'verified-equivalence')
assert.equal(get(live,'1').formulation,'verified')
assert.equal(get(live,'1').strength,'verified-pa-equivalent')
assert.deepEqual(new Set(get(live,'1').declarations[0].semanticEquivalenceAxioms),new Set(['propext','Classical.choice','Quot.sound']))
assert.equal(get(live,'80').proof,'partial')
const der=get(live,'88')
assert.equal(der.proof,'verified-equivalence');assert.equal(der.formulation,'verified');assert.equal(der.strength,'verified-pa-equivalent')
assert.equal(der.declarations.find(d=>d.name==='numDerangements_sum').status,'exact')
assert.equal(der.declarations.find(d=>d.name==='card_derangements_eq_numDerangements').status,'semantic-equivalent')
assert.deepEqual(new Set(der.declarations.find(d=>d.name==='card_derangements_eq_numDerangements').semanticEquivalenceAxioms),new Set(['propext','Classical.choice','Quot.sound']))
const pell=get(live,'39')
assert.equal(pell.proof,'verified'); assert.equal(pell.formulation,'verified'); assert.equal(pell.strength,'verified-pa')
assert.equal(pell.declarations.find(d=>d.name==='Pell.eq_pell').status,'exact')
assert.equal(pell.declarations.find(d=>d.name==='Pell.exists_of_not_isSquare').status,'exact')
assert.match(pell.note,/positive nonsquare/)
assert.equal(get(live,'74').proof,'foundation-rule')
assert.equal(get(live,'33').proof,'not-verified')
assert.ok(get(live,'5').declarations.length===0)
assert.ok(get(live,'5').externalLinks.length>0)
const base={catalog:loadCatalog(),all:new Map(),compared:new Map(),translated:new Map(),supplemental:{exact:[],pending:[]}}
const fromEmpty=buildLandmarks(base)
const pellPartial={...base,supplemental:{exact:[{name:'Pell.eq_pell'}],pending:[]}}
const partialPell=get(buildLandmarks(pellPartial),'39')
assert.equal(partialPell.proof,'partial');assert.equal(partialPell.formulation,'partial')
assert.equal(partialPell.declarations.find(d=>d.name==='Pell.eq_pell').status,'exact')
assert.notEqual(partialPell.declarations.find(d=>d.name==='Pell.exists_of_not_isSquare').status,'exact')
const pellFull={...base,supplemental:{exact:[{name:'Pell.eq_pell'},{name:'Pell.exists_of_not_isSquare'}],pending:[]}}
const fullPell=get(buildLandmarks(pellFull),'39')
assert.equal(fullPell.proof,'verified');assert.equal(fullPell.formulation,'verified');assert.equal(fullPell.strength,'verified-pa')
assert.equal(get(fromEmpty,'60').proof,'not-verified')
assert.equal(get(fromEmpty,'23').note,'Route is a research lead, not a checked equivalence or proof.')
const derPartial={...base,supplemental:{exact:[{name:'numDerangements_sum'}],pending:[]}}
const derRow=get(buildLandmarks(derPartial),'88')
assert.equal(derRow.proof,'partial')
assert.match(derRow.note,/Verified PA proof evidence is available for 1 of 2 linked source statements/)
assert.match(derRow.note,/remaining statements still need review or proof/)
const exactPyth={...base,supplemental:{exact:[{name:'PythagoreanTriple.classification'}],pending:[]}}
assert.match(get(buildLandmarks(exactPyth),'23').note,/verified PA certificates/)
base.supplemental.pending=[{name:'Nat.gcd_eq_gcd_ab'}]
assert.equal(get(buildLandmarks(base),'60').proof,'certificate-awaiting-match')
base.supplemental.pending=[]
base.supplemental.exact=[{name:'Nat.gcd_eq_gcd_ab'}]
assert.equal(get(buildLandmarks(base),'60').proof,'verified')
const semBase={...base,supplemental:{exact:[],pending:[]},semantic:[{name:'Nat.gcd_eq_gcd_ab',semanticEquivalenceAxioms:['propext']}]}
const semRow=get(buildLandmarks(semBase),'60')
assert.equal(semRow.proof,'verified-equivalence')
assert.equal(semRow.formulation,'verified')
assert.equal(semRow.strength,'verified-pa-equivalent')
assert.deepEqual(semRow.declarations[0].semanticEquivalenceAxioms,['propext'])
const bad=json('sources/landmarks.json')
bad.rows.find(r=>r.id==='1').strength='known-unprovable'
assert.throws(()=>buildLandmarks(base,bad),/Nonprovability/)
const conflict=json('sources/landmarks.json')
conflict.rows.find(r=>r.id==='ConPA').names=['Nat.gcd_eq_gcd_ab']
assert.throws(()=>buildLandmarks(base,conflict),/Nonprovability/)
const badLink=json('sources/landmarks.json');delete badLink.rows.find(r=>r.id==='ConPA').formulationLink
assert.throws(()=>buildLandmarks(base,badLink),/External formulation/)
assert.ok(read('docs/index.html').includes('landmarks.html'))
assert.ok(read('docs/scope.html').includes('landmarks.html'))
console.log('Pinned 100 landmarks, audited live status, automatic transitions, separated PA limits and external ACL2 leads all verified.')


const ee=get(live,'70')
assert.equal(ee.formulation,'verified');assert.equal(ee.proof,'verified');assert.equal(ee.strength,'verified-pa')
assert.equal(ee.mathlibStatus,'archive-unindexed');assert.equal(ee.sourceIndexCredit,0)
assert.equal(ee.archiveSourceFreshVerified,true);assert.equal(ee.unindexedPAProof,true)
assert.ok(ee.evidenceLinks.some(x=>x.url.includes('euclid-euler-pa-landmark')))
assert.ok(ee.externalLinks.some(x=>x.url.includes('Archive/Wiedijk100Theorems/PerfectNumbers.lean')))
assert.equal(ee.declarations[0].status,'exact')
assert.match(ee.note,/No global coverage credit/)
assert.equal(get(fromEmpty,'70').proof,'verified','Standalone PA landmark evidence is separate from source coverage')
const triangle=get(live,'42')
assert.equal(triangle.formulation,'verified');assert.equal(triangle.proof,'verified-equivalence');assert.equal(triangle.strength,'verified-pa-equivalent')
assert.equal(triangle.mathlibStatus,'archive-unindexed');assert.equal(triangle.sourceIndexCredit,0)
assert.equal(triangle.archiveSourceFreshVerified,false);assert.equal(triangle.archiveSourceSemanticVerified,true)
assert.equal(triangle.declarations[0].status,'semantic-equivalent');assert.deepEqual(new Set(triangle.declarations[0].semanticEquivalenceAxioms),new Set(['propext','Classical.choice','Quot.sound']))
assert.ok(triangle.evidenceLinks.some(x=>x.url.includes('inverse-triangle-sum-pa-landmark')))
assert.ok(triangle.externalLinks.some(x=>x.url.includes('Archive/Wiedijk100Theorems/InverseTriangleSum.lean')))
assert.match(triangle.note,/No global coverage credit/)
assert.equal(get(fromEmpty,'42').proof,'verified-equivalence')

// A complete PA bijection with a checked forward proof of the original
// cardinality theorem is a verified mathematical construction, not an exact
// source type or a claimed biconditional with a particular enumeration.
const cw=get(live,'3')
assert.equal(cw.formulation,'verified-construction')
assert.equal(cw.proof,'verified-construction')
assert.equal(cw.strength,'verified-pa-construction')
assert.equal(cw.sourceProofVerified,true)
assert.equal(cw.sourceEquivalenceVerified,false)
assert.equal(cw.sourceIndexCredit,0)
assert.equal(cw.constructionPAProof,true)
const cardinal=cw.declarations.find(d=>d.name==='Cardinal.mkRat')
assert.equal(cardinal.status,'construction-proof')
assert.deepEqual(new Set(cardinal.sourceProofAxioms),new Set(['propext','Classical.choice','Quot.sound']))
assert.equal(cw.declarations.find(d=>d.name==='Rat.instDenumerable').status,'unreviewed')
assert.equal(cw.declarations.some(d=>['exact','semantic-equivalent'].includes(d.status)),false)
assert.equal(live.summary.constructionVerified,1)
assert.equal(get(fromEmpty,'3').proof,'verified-construction')
assert.equal(json('sources/scope-evidence.json').entries.some(e=>e.source==='Cardinal.mkRat'),false)
const constructionRegistry=json('sources/landmark-construction-evidence.json'),sourceRegistry=json('sources/landmarks.json'),record=constructionRegistry.entries[0],catalog3=loadCatalog();
const original=JSON.parse(read(record.candidate_path));
const tamper=(fn)=>{const c=structuredClone(original);fn(c);const bytes=Buffer.from(JSON.stringify(c));const reg=structuredClone(constructionRegistry);reg.entries[0].candidate_sha256=sha(bytes);assert.throws(()=>validateConstructionLandmarks(sourceRegistry,catalog3,reg,{readBytes:p=>p===record.candidate_path?bytes:readFileSync(here(p))}))}
tamper(c=>c.sourceIndexCredit=1);tamper(c=>c.countsTowardExactCoverage=true);tamper(c=>c.sourceEquivalenceVerified=true);tamper(c=>c.paComponents.pop());tamper(c=>c.paComponents[0].targetFormula=['bot']);tamper(c=>c.sourceGate.opaqueInclusiveSourceExclusion=false);tamper(c=>c.sourceGate.proofAxioms=[]);tamper(c=>c.sourceOrigin.gitBlobSHA1='0'.repeat(40));tamper(c=>c.sourceGate.stockEnumerationExclusion.pop());tamper(c=>c.sourceProofVerified=false);tamper(c=>c.sourceGate.actualPARoots.pop());
console.log('Complete Calkin-Wilf forward construction audited separately; no exact/equivalence credit, original stock enumeration and theorem excluded.')
