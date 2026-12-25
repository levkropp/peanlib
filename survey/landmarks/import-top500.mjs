// Project only factual rank/title/topic/claim metadata from the public explorer.
// The full problem wording, prose and proof claims remain at the cited source.
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
import {createHash} from 'node:crypto'
const [input,output='sources/top500.json']=process.argv.slice(2)
assert.ok(input,'Usage: node survey/landmarks/import-top500.mjs <downloaded JSON> [output]')
const raw=readFileSync(input),source=JSON.parse(raw.toString('utf8'))
const sourceSHA256=createHash('sha256').update(raw).digest('hex')
const metadata=source.metadata
assert.equal(source.records.length,500)
assert.deepEqual(source.records.map(r=>r.rank),Array.from({length:500},(_,i)=>i+1))
assert.equal(new Set(source.records.map(r=>r.problem_id)).size,500)
const url='https://top500.konsti.xyz/'
const dataUrl='https://top500.konsti.xyz/proofatlas_top500_status.data.json'
const sourceLinks=u=>typeof u==='string'&&u.startsWith('https://')
const annotations=JSON.parse(readFileSync(new URL('./top500-annotations.json',import.meta.url),'utf8'))
assert.equal(annotations.schemaVersion,1)
const curated=new Map(annotations.rows.map(r=>[r.rank,r]))
const arithmetic=new Map([
 [1,'Complexity classes may be stated using quantified codes for deterministic/nondeterministic machines and polynomial time bounds. Exact formalization remains to do.'],
 [9,'For positive rational epsilon, integer powers and finite coded prime radical give a natural arithmetic formulation. Exact equivalence, including real parameters, is not checked here.'],
 [16,'Quantify codes of deterministic algorithms and polynomial time bounds on binary inputs; arithmetic witness relation. No actual PA formulation yet.'],
 [20,'A natural arithmetic goal is that for every bound B there is a prime p>B with p+2 prime. No checked Peanis target yet.'],
 [25,'A natural PA sentence quantifies even n>2 and bounded prime summands p,q with p+q=n. No checked Peanis target yet.'],
 [53,'Finite coded integer polynomial families, irreducibility, divisibility, simultaneous primality and infinitely many witnesses give an arithmetic route.'],
 [58,'Finite lists of integer coefficients and natural prime witnesses give an integer arithmetic formulation.'],
 [102,'Coded integer polynomials, fixed-divisor and primality predicates are arithmetical.'],
 [104,'Consecutive primes and infinitely many gaps of any positive even size are arithmetical.'],
 [117,'Finite coded integer sets and cardinalities are arithmetic; using rational exponents requires an explicit equivalence and positive constants.'],
 [189,'A natural PA sentence is that every positive starting value has a finite coded Collatz trajectory reaching 1. No checked Peanis target yet.'],
 [250,'The existence/nonexistence of a positive odd n with divisor sum sigma(n)=2n is arithmetical. Existing divisor-sum infrastructure is not the distinction that proves this problem.'],
 [265,'Unbounded prime exponents p with 2^p-1 prime give an arithmetical formulation.'],
 [386,'Variables and exponents are integers; encode exponentiation and gcd or common prime divisibility as PA relations.'],
 [412,'Finiteness of coprime triples satisfying the power relation and rational exponent inequality is arithmetical with a bound and coded powers.'],
 [446,'Integer cubes and congruences are arithmetic; signed integers can be coded as pairs of naturals.'],
 [482,'Integer powers, gaps, and rational positive epsilon bounds admit an arithmetic formulation; any real-parameter equivalence remains to check.'],
 [493,'Infinitude of prime Fermat numbers is a quantified integer assertion with coded iterated exponentiation.']
])
const outcomeLabels={proved:'Reported proof',proved_claim:'Reported proof claim',disproved:'Reported disproof',disproved_claim:'Reported disproof claim',
 partial_claim:'Reported partial result',determined:'Reported determination',relative_independence:'Reported relative independence',unreviewed:'No result reported'}
const rows=source.records.map(r=>{
 assert.ok(Number.isSafeInteger(r.rank)&&r.problem_id&&r.title&&r.subject)
 assert.ok(['unmarked','full_claim'].includes(r.status))
 assert.ok(Object.hasOwn(outcomeLabels,r.outcome),'Unknown outcome '+r.outcome)
 const independent=r.independent_full_target_verification==='reported_by_independent_checkers_not_replayed_here'
 let formulation=arithmetic.has(r.rank)?'mathematically-expressible':'unreviewed'
 const acl2=null,nqthm=null
 let names=[],route=arithmetic.has(r.rank)?'Natural arithmetic / coded computation':r.subject
 let note=arithmetic.get(r.rank)??'PA formulation and exact pinned Mathlib declaration correspondence have not yet been assessed. The subject is from the external list.'
 let relatedLandmark=null
 const annotation=curated.get(r.rank)
 if(annotation){
   assert.equal(r.problem_id,annotation.problemId)
   ;({names,formulation,route,note}=annotation)
 }
 if(r.rank===370)note='Related to the geometry and triples landmarks, but its Ramsey-style coloring quantifier is a different statement; a finite compactness reformulation needs an explicit checked bridge.'
 if(r.rank===250)relatedLandmark='70'
 if(r.rank===265)relatedLandmark='70'
 if(r.rank===386||r.rank===412)relatedLandmark='33'
 if(r.rank===370)relatedLandmark='23'
 const externalLinks=[{label:'Top 500 problem '+r.rank,url},{label:'Public source data snapshot',url:dataUrl}]
 const primary=Array.isArray(r.primary_sources)?r.primary_sources:[]
 const src=primary.length?primary:(Array.isArray(r.sources)?r.sources:[])
 for(const u of src.filter(sourceLinks).filter(u=>!u.includes('/data/open-problems/')).slice(0,2))
   if(!externalLinks.some(x=>x.url===u))externalLinks.push({label:'External reference',url:u})
 for(const e of annotation?.externalLinks??[])if(!externalLinks.some(x=>x.url===e.url))externalLinks.push(e)
 return {id:'top500-'+r.rank,group:'top500',rank:r.rank,problemId:r.problem_id,title:r.title,subject:r.subject,
   route,formulation,proof:'not-verified',strength:'not-established',acl2,nqthm,names,note,relatedLandmark,
   externalStatus:r.status==='full_claim'?'full-claim':r.outcome==='partial_claim'?'partial-claim':'unmarked',
   externalOutcome:outcomeLabels[r.outcome],
   externalVerification:independent?'reported-independent-check':'not-established',
   reportedAt:r.change_date??null,externalLinks, ...(annotation?{evidenceLinks:annotation.evidenceLinks,legacyIds:annotation.legacyIds}:{})}
})
const full=rows.filter(r=>r.externalStatus==='full-claim').length
const partial=rows.filter(r=>r.externalStatus==='partial-claim').length
assert.equal(full,metadata.counts.full_claim_cells)
assert.equal(rows.filter(r=>r.externalVerification==='reported-independent-check').length,metadata.counts.reported_independently_verified_full_targets)
const result={schemaVersion:1,sourceUrl:url,dataUrl,sourceSHA256,updated:metadata.updated,rankingEdition:metadata.ranking_edition,
 rankingSource:metadata.ranking_source,registryStatusSource:metadata.status_source,
 note:'Original ranked problem identities from ProofAtlas, via the public Konsti explorer. External reports include claims, disproofs, partial results and relative independence. This is a frozen reported-status snapshot, not Peanlib audit or a decision about PA provability. No ranking or claim adds source coverage.',
 counts:{total:rows.length,full,partial,unmarked:rows.length-full-partial,independentlyReported:rows.filter(r=>r.externalVerification==='reported-independent-check').length},rows}
writeFileSync(output,JSON.stringify(result,null,2)+'\n')
console.log(result.sourceSHA256,result.updated,JSON.stringify(result.counts))

