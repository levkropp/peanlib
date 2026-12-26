// A landmark is about a mathematical claim, not the global source-slot denominator.
// Current exact status is derived from the same audited inventory as coverage.
import assert from 'node:assert/strict'
import {json} from './environment.mjs'
import {sourceLink} from '../survey/catalog.mjs'
import {validateUnindexedLandmarks} from './unindexed-landmarks.mjs'
import {validateConstructionLandmarks} from './construction-landmarks.mjs'

const firstOrderEvidence=new Set(['exact','defined','semantic-equivalent'])
const validFormulation=new Set(['verified','verified-construction','external-formalized','partial','candidate','mathematically-expressible','foundation-schema','unreviewed'])
const validStrength=new Set(['verified-pa','verified-pa-equivalent','verified-pa-construction','not-established','known-unprovable','not-applicable'])
const validGroups=new Set(['hundred','top500','limits'])
const safeLink=s=>typeof s==='string'&&s.startsWith('https://')
const links=items=>(items??[]).map(x=>{
  assert.ok(typeof x.label==='string'&&safeLink(x.url),'Unsafe landmark link')
  return {label:x.label,url:x.url}
})

export function buildLandmarks(inventory,registry=json('sources/landmarks.json'),ledger=json('sources/scope-evidence.json'),top500=json('sources/top500.json')){
  const {catalog,all,compared,translated,supplemental}=inventory
  assert.equal(registry.schemaVersion,1)
  assert.equal(registry.mathlibRevision,catalog.manifest.revision)
  assert.equal(ledger.mathlibRevision,catalog.manifest.revision)
  assert.match(registry.registrySHA256,/^[a-f0-9]{64}$/)
  assert.ok(safeLink(registry.sourceUrl))
  const hundred=registry.rows.filter(r=>r.group==='hundred')
  assert.deepEqual(hundred.map(r=>r.id),Array.from({length:100},(_,i)=>String(i+1)))
  assert.equal(top500.schemaVersion,1)
  assert.ok(safeLink(top500.sourceUrl)&&safeLink(top500.dataUrl))
  assert.match(top500.sourceSHA256,/^[a-f0-9]{64}$/)
  assert.deepEqual(top500.rows.map(r=>[r.rank,r.id]),Array.from({length:500},(_,i)=>[i+1,'top500-'+(i+1)]))
  assert.equal(new Set(top500.rows.map(r=>r.problemId)).size,500)
  for(const r of top500.rows){
    assert.equal(r.group,'top500')
    assert.ok(['full-claim','partial-claim','unmarked'].includes(r.externalStatus))
    assert.ok(['reported-independent-check','not-established'].includes(r.externalVerification))
    assert.equal(r.strength,'not-established')
    assert.equal(r.proof,'not-verified')
  }
  assert.equal(top500.rows.filter(r=>r.externalStatus==='full-claim').length,top500.counts.full)
  assert.equal(top500.rows.filter(r=>r.externalVerification==='reported-independent-check').length,top500.counts.independentlyReported)
  const unindexed=validateUnindexedLandmarks(registry,catalog)
  const constructions=validateConstructionLandmarks(registry,catalog)
  const exact=new Set([...compared.keys(),...supplemental.exact.map(r=>r.name)])
  const pending=new Set([...translated.keys(),...supplemental.pending.map(r=>r.name)])
  const semantic=new Map((inventory.semantic??[]).map(r=>[r.name,r]))
  const indexed=new Map()
  for(const {path,decls} of catalog.files.values()) for(const [name,line,k] of decls)
    if(!indexed.has(name)) indexed.set(name,{name,path,line,kind:k==='t'?'theorem':k==='d'?'definition':'unresolved'})
  const recordedDefinitions=new Map(ledger.entries.filter(e=>e.sourceKind==='proposition-definition'&&
    e.bridgeKernelChecked===true&&typeof e.arithmeticStatement==='string'&&e.bridge&&e.bridgeSHA256&&e.paTargetSHA256).map(e=>[e.source,e]))
  const ids=new Set()
  const allRows=[...registry.rows,...top500.rows]
  const rows=allRows.map(row=>{
    const {id,group,title,route,note,acl2,nqthm,names}=row
    assert.ok(typeof id==='string'&&!ids.has(id)&&validGroups.has(group),'Invalid landmark id/group')
    ids.add(id)
    assert.ok([title,route,note].every(x=>typeof x==='string'&&x.length>0))
    assert.ok(typeof acl2==='boolean'&&typeof nqthm==='boolean'||group==='top500'&&acl2===null&&nqthm===null)
    assert.ok(Array.isArray(names)&&names.every(n=>typeof n==='string'))
    assert.equal(new Set(names).size,names.length)
    assert.ok(validFormulation.has(row.formulation))
    assert.ok(row.proof===undefined||['foundation-rule','not-verified'].includes(row.proof),'Only audited data can grant proof')
    assert.ok(row.strength===undefined||['not-established','known-unprovable','not-applicable'].includes(row.strength),'Only audited data can grant PA strength')
    const ext=links(row.externalLinks), eLinks=links(row.evidenceLinks)
    const independent=unindexed.get(id),construction=constructions.get(id)
    assert.ok(!independent||!construction,'Conflicting independent landmark evidence')
    if(construction){ext.push({label:'Pinned original cardinality theorem',url:construction.sourceURL});eLinks.push({label:'Verified PA enumeration and native forward proof',url:construction.evidenceURL})}
    if(independent){ext.push({label:"Pinned Archive source (outside v2 index)",url:independent.sourceURL});eLinks.push({label:"Closed first-order PA proof and receipt",url:independent.evidenceURL})}
    const formulationLink=row.formulationLink?links([row.formulationLink])[0]:undefined
    if(row.formulation==='external-formalized')assert.ok(formulationLink,'External formulation requires a specific linked source '+id)
    if(group==='hundred')ext.push({label:'Current Lean 100-theorem entry',url:registry.leanStatusUrl+'#'+id})
    const declarations=names.map(name=>{
      const match=indexed.get(name)
      if(!match)return independent?{name,kind:'not-indexed',status:independent.sourceMatchVerified?'exact':independent.sourceSemanticVerified?'semantic-equivalent':'pa-only',url:independent.sourceURL,...(independent.sourceSemanticVerified?{semanticEquivalenceAxioms:independent.semanticEquivalenceAxioms}:{})}:{name,kind:id==='74'&&name==='Nat'?'core':'not-indexed',status:'unreviewed'}
      let status='unreviewed'
      if(match.kind==='theorem'){
        if(exact.has(name))status='exact'
        else if(semantic.has(name))status='semantic-equivalent'
        else if(pending.has(name))status='pa-only'
        else if(all.has(name))status='grammar-target'
      }else if(recordedDefinitions.has(name))status='defined'
      if(construction?.source===name){assert.ok(!exact.has(name)&&!semantic.has(name)&&!pending.has(name),'Forward construction conflicts with another indexed evidence tier');status='construction-proof'}
      return {...match,status,url:sourceLink(match.path,match.line),
        ...(status==='semantic-equivalent'?{semanticEquivalenceAxioms:semantic.get(name).semanticEquivalenceAxioms}:{}),
        ...(status==='construction-proof'?{sourceProofAxioms:construction.proofAxioms,sourceEquivalenceVerified:false}:{}),
        explorer:'index.html#file='+encodeURIComponent(match.path)+'&name='+encodeURIComponent(name)}
    })
    const mapped=declarations.filter(d=>d.path)
    const numExact=mapped.filter(d=>d.status==='exact').length
    const numPending=mapped.filter(d=>d.status==='pa-only').length
    const numSemantic=mapped.filter(d=>d.status==='semantic-equivalent').length
    const numDefined=mapped.filter(d=>firstOrderEvidence.has(d.status)).length
    const fullyExact=declarations.length>0&&numExact===declarations.length
    const fullyEquivalent=numSemantic>0&&numExact+numSemantic===declarations.length
    let formulation=row.formulation,proof=row.proof??'not-verified',strength=row.strength??'not-established'
    if(strength==='known-unprovable'){
      assert.ok(group==='limits'&&eLinks.length&&numExact===0&&numPending===0&&numSemantic===0,
        'Nonprovability requires a separate explicit metatheoretic reference and no conflicting PA evidence '+id)
      proof='unprovable'
    }else if(construction){
      assert.ok(numExact===0&&numSemantic===0&&numPending===0,'Construction landmark conflicts with an indexed exact/equivalence proof')
      formulation='verified-construction';proof='verified-construction';strength='verified-pa-construction'
    }else if(independent){
      assert.ok(numExact===0&&numSemantic===0&&numPending===0,'Unindexed landmark conflicts with indexed PA evidence '+id)
      formulation='verified';proof=independent.sourceSemanticVerified?'verified-equivalence':'verified';strength=independent.sourceSemanticVerified?'verified-pa-equivalent':'verified-pa'
    }else if(fullyExact){
      formulation='verified';proof='verified';strength='verified-pa'
    }else if(fullyEquivalent){formulation='verified';proof='verified-equivalence';strength='verified-pa-equivalent'}
    else if(numExact>0||numSemantic>0){formulation='partial';proof='partial'}
    else if(numPending>0){formulation='partial';proof='certificate-awaiting-match'}
    else if(numDefined>0)formulation=numDefined===declarations.length?'verified':'partial'
    // A metadata assertion of a verified formulation needs reviewed ledger evidence.
    if(formulation==='verified-construction')assert.ok(construction,'Missing checked construction proof '+id)
    if(formulation==='verified')assert.ok(independent||fullyExact||numDefined===declarations.length&&numDefined>0,
      'Missing checked formulation evidence '+id)
    if(strength==='known-unprovable')assert.ok(formulation!=='verified'||numDefined>0)
    if(proof==='foundation-rule'){assert.equal(id,'74');strength='not-applicable'}
    assert.ok(validStrength.has(strength))
    let mathlibStatus=independent?'archive-unindexed':mapped.length?(mapped.length===declarations.length?'indexed':'partial-index'):
      declarations.some(d=>d.kind==='core')?'core':group==='limits'?'not-in-pin':
      row.externalLinks?.length?'external':'not-listed-in-pin'
    // Generic research-lead notes describe an unverified state, not an immutable claim.
    // Once the linked actual sources are fully audited, derive the note from that same status.
    const liveNote=construction?construction.description+' The original Mathlib cardinality proof was independently stock-checked; the host proof axioms are disclosed separately. The original instance is context, not a claim of matching Mathlib’s stock enumeration order.':independent?independent.description+(independent.sourceMatchVerified?' The complete closed PA derivation and original Archive source types passed independent stock Lean; the Archive source is outside the v2 index. No global coverage credit.':independent.sourceSemanticVerified?' The complete closed PA derivation and original Archive semantic equivalence passed stock Lean; host axioms are disclosed separately. The Archive is not indexed. No global coverage credit.':' The closed arithmetic proof passed independent stock Lean; the original Archive source is outside the v2 index and exact source matching remains separate. No global coverage credit.'):note==='Route is a research lead, not a checked equivalence or proof.'
      ? fullyExact?'The linked original source theorem types have verified PA certificates and fresh stock Lean exact checks.'
        : fullyEquivalent?'The linked original propositions have verified PA equivalence and checked arithmetic proof evidence.'
        : numExact+numSemantic>0?`Verified PA proof evidence is available for ${numExact+numSemantic} of ${declarations.length} linked source statements. The remaining statements still need review or proof.`:note
      :note
    const result={id,group,title,route,formulation,proof,strength,note:liveNote,acl2,nqthm,mathlibStatus,
      declarations,externalLinks:ext,evidenceLinks:eLinks,...(construction?{sourceProofVerified:true,sourceEquivalenceVerified:false,sourceIndexCredit:0,constructionPAProof:true}:{}),...(independent?{unindexedPAProof:true,sourceIndexCredit:0,archiveSourceFreshVerified:independent.sourceMatchVerified,archiveSourceSemanticVerified:independent.sourceSemanticVerified}:{})}
    if(formulationLink)result.formulationLink=formulationLink
    if(group==='top500'){
      Object.assign(result,{rank:row.rank,problemId:row.problemId,subject:row.subject,externalStatus:row.externalStatus,
        externalOutcome:row.externalOutcome,externalVerification:row.externalVerification,reportedAt:row.reportedAt})
      if(row.legacyIds){
        assert.ok(Array.isArray(row.legacyIds)&&row.legacyIds.every(s=>typeof s==='string'&&!allRows.some(r=>r.id===s)))
        result.legacyIds=row.legacyIds
      }
      if(row.relatedLandmark){
        assert.ok(registry.rows.some(r=>r.id===row.relatedLandmark),'Unknown related landmark '+id)
        result.relatedLandmark=row.relatedLandmark
      }
    }
    return result
  })
  const count=(key,val,rs=rows)=>rs.filter(r=>r[key]===val).length
  const hundredRows=rows.filter(r=>r.group==='hundred')
  return {revision:registry.mathlibRevision,sourceUrl:registry.sourceUrl,listUrl:registry.listUrl,leanStatusUrl:registry.leanStatusUrl,
    top500SourceUrl:top500.sourceUrl,top500Updated:top500.updated,top500RankingEdition:top500.rankingEdition,
    top500SourceSHA256:top500.sourceSHA256,top500ExternalCounts:top500.counts,
    acl2Source:registry.acl2Source,acl2LogicUrl:registry.acl2LogicUrl,rows,
    summary:{total:rows.length,hundred:hundredRows.length,top500:count('group','top500'),limits:count('group','limits'),
      indexed:count('mathlibStatus','indexed',hundredRows),partialIndex:count('mathlibStatus','partial-index',hundredRows),
      verified:count('proof','verified',hundredRows),semanticVerified:count('proof','verified-equivalence',hundredRows),constructionVerified:count('proof','verified-construction',hundredRows),partial:count('proof','partial',hundredRows),
      formulated:count('formulation','verified',hundredRows),knownUnprovable:count('strength','known-unprovable'),
      acl2:hundredRows.filter(r=>r.acl2).length,nqthm:hundredRows.filter(r=>r.nqthm).length}}
}

