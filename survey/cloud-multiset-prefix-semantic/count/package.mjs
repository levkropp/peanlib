import fs from 'node:fs'
import crypto from 'node:crypto'
import {validateSemanticRecord} from '../../tools/semantic-evidence.mjs'
import {loadCatalog} from '../../../peanlib-release-cloud/survey/catalog.mjs'
const rows=[
 ['Pos','Pos','Multiset.countP_cons_of_pos','rawToPos','posToRaw','codedPos'],
 ['Neg','Neg','Multiset.countP_cons_of_neg','rawToNeg','negToRaw','codedNeg'],
 ['Add','Add','Multiset.countP_cons','rawToAdd','addToRaw','codedAdd'],
 ['Self','Pos','Multiset.count_cons_self','rawToSelf','selfToRaw','codedPos'],
 ['Ne','Neg','Multiset.count_cons_of_ne','rawToNe','neToRaw','codedNeg'],
 ['Count','Add','Multiset.count_cons','rawToCount','countToRaw','codedAdd'],
 ['Bound','Bound','Multiset.count_le_count_cons','rawToBound','boundToRaw','codedBound']]
const ns='Peanlib.CloudMultisetPrefix',work='.work/multiset-prefix/receipt',base='survey/cloud-multiset-prefix-semantic',plan='survey/cloud-multiset-prefix-planning'
const read=p=>fs.readFileSync(p,'utf8'),sha=p=>crypto.createHash('sha256').update(fs.readFileSync(p)).digest('hex')
const catalog=loadCatalog(),records=[]
for(const [raw,code,source,fw,bw,ct] of rows){
 if(process.argv.length>2&&!process.argv.slice(2).includes(raw))continue
 const log=read(work+'/'+raw+'Raw.log')+read(work+'/'+raw+'Fresh.log')
 if(!log.includes('fresh raw-to-coded typed assignment accepted; source theorem absent transitively'))throw Error('Fresh gate absent '+source)
 const dep=JSON.parse(log.split('\n').find(t=>t.startsWith('[['))),[rawDeps,[eqDeps,codedDeps]]=dep
 if(codedDeps.length)throw Error('coded target nonzero')
 const folder=base+'/'+raw.toLowerCase()
 fs.mkdirSync(folder,{recursive:true})
 for(const f of ['task.json','proof.json','Replay.lean','evidence.json','Host.lean','Host.log','Replay.log'])fs.copyFileSync(work+'/'+f,folder+'/'+f)
 fs.copyFileSync(work+'/'+raw+'Raw.lean',folder+'/RawTypeAudit.lean')
 fs.copyFileSync(work+'/'+raw+'Fresh.lean',folder+'/FreshSemantic.lean')
 for(const f of ['plan.mjs','prepare.py','package.mjs'])fs.copyFileSync(plan+'/'+f,folder+'/'+f)
 fs.copyFileSync('.work/multiset-prefix/StockPA.log',folder+'/StockPA.log')
 fs.writeFileSync(folder+'/validation.log',log)
 fs.writeFileSync(folder+'/README.md','# '+source+' — full first-order finite count semantics\n\nThe complete pinned original universe-polymorphic source proposition is compared to an ordinary closed natural-number formula. The tail count is a natural number, the leading item has one Boolean mark, and the multiset operation is checked on every concrete list representative. Every numerical tail count and both possible marks are explicitly realized with a same-universe ULift Bool multiset. This gives both implications with the original whole generic input type unchanged, rather than proving a specialized theorem on Bool. The actual PA proof establishes universal addition order/commutation; the coded projection consumes this checked negative export. The independently checked native theorem uses the original full source proposition via the coded-to-raw direction. Quotient-valued native cons prevents direct exact normalization, so this is **semantic only**. All host axioms are explicitly recorded; the coded target has none. The original source theorem is excluded transitively including opaque values.\n\nFresh stock commands: compile Replay.lean with empty LEAN_PATH; compile Host.lean with the pinned Mathlib paths and local replay; independently run RawTypeAudit.lean and FreshSemantic.lean.\n')
 const rec=JSON.parse(read(folder+'/evidence.json')),task=JSON.parse(read(folder+'/task.json'))
 const file_sha256=Object.fromEntries(fs.readdirSync(folder).filter(f=>f!=='semantic-evidence.json').map(f=>[f,sha(folder+'/'+f)]))
 const m={tier:'semantic_equivalence_only',countsTowardExactCoverage:false,source,sourceModule:'Mathlib.Data.Multiset.Count',mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',paTaskId:rec.id,paSha256:rec.sha256,paZeroAxiomDeclarations:rec.zeroAxiomDeclarations,paWholeFormula:task[1],codedTargetProjection:ns+'.'+ct,rawTypeExactKernelChecked:true,rawTypeAxioms:rawDeps,semanticEquivalence:ns+'.equiv'+raw,semanticEquivalenceAxioms:eqDeps,rawToCoded:ns+'.'+fw,codedToRaw:ns+'.'+bw,sourceProofOccursTransitively:false,codedTargetAxioms:[],semanticBridgeFiles:['Replay.lean','Host.lean'].map(f=>({path:folder+'/'+f,sha256:sha(folder+'/'+f)})),validationLogPath:'validation.log',validationLogSha256:sha(folder+'/validation.log'),freshTypedAssignmentAccepted:true,file_sha256}
 const path=folder+'/semantic-evidence.json'; fs.writeFileSync(path,JSON.stringify(m,null,2)+'\n')
 const row={path,sha256:sha(path)}
 console.log('strict',validateSemanticRecord(catalog,row))
 records.push(row)
}
fs.writeFileSync(base+'/semantic-fragment.json',JSON.stringify(records,null,2)+'\n')
console.log(records)
