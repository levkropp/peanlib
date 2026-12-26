// Run from Peanlib root after unpacking actual stock reports.
// Two distinct whole-source semantic names, one canonical arithmetic proof lineage.
import fs from 'node:fs'
import path from 'node:path'
import crypto from 'node:crypto'
import assert from 'node:assert/strict'
const base='survey/jacobi-supplementary-semantic/evidence/'
const sm='survey/jacobi-signed-mul-semantic/evidence/'
const leg='survey/legendre-signed-laws-semantic/evidence/'
const prior='survey/checked-quadratic-criterion-cohort/evidence/'
const qr='survey/quadratic-reciprocity-landmark/evidence/'
const jacobi='survey/jacobi-reciprocity-landmark/evidence/'
const read=p=>fs.readFileSync(p,'utf8'),json=p=>JSON.parse(read(p))
const sha=p=>crypto.createHash('sha256').update(fs.readFileSync(p)).digest('hex')
const file=p=>({path:p,sha256:sha(p)})
const write=(p,s)=>fs.writeFileSync(p,s)
const dump=(p,x)=>write(p,JSON.stringify(x,null,2)+'\n')
const ix=base+'component-index.json',original=json(ix)
for(const d of Object.values(original)){
 assert.equal(sha(d.replay_path),d.replay_sha256)
 const src=read(d.replay_path),off=src.indexOf('namespace Replay')
 if(d.linked_path!==d.replay_path){
  const bytes='import Replay\n\n'+src.slice(off).replace(/\bReplay\b/g,path.basename(d.linked_path,'.lean'))
  assert.equal(read(d.linked_path),bytes,'Linked artifact changed from audited canonical source '+d.linked_path)
 }
 d.linked_sha256=sha(d.linked_path)
}
dump(ix,original)
const formal=base+'JacobiSuppFormal.lean',formalLog=base+'JacobiSuppFormal.log',ns='Peanlib.JacobiSuppLinks'
for(const n of ['fullTargetExact','fullDerivation','fullPA','exportedNegative'])
 assert.ok(read(formalLog).includes("'"+ns+'.'+n+"' does not depend on any axioms"))
const support=[prior+'QuadraticFormalLinks.lean','survey/quadratic-reciprocity-two-exact/evidence/QRTwoFormalLinks.lean','survey/quadratic-reciprocity-neg-two-exact/evidence/QRNegTwoFormalLinks.lean'].map(file)
const semSupport=(group)=>[
 base+'JacobiSuppNative.lean',base+'JacobiSuppNative.log',base+'ChiSuppSemantic.lean',base+'ChiSuppSemantic.log',
 leg+'LegendreSignedNative.lean',leg+'LegendreSignedNative.log',sm+'JacobiSignedNative.lean',sm+'JacobiSignedNative.log',
 jacobi+'JacobiNative.lean',jacobi+'JacobiNativeGraphs.lean',qr+'QRLegendreSemantic.lean','survey/quadratic-legendre-semantic/LegendreGateway.lean',
 ...(group==='Legendre'?[base+'LegendreSuppSemantic.lean',base+'LegendreSuppSemantic.log']:[base+'JacobiSuppSemantic.lean',base+'JacobiSuppSemantic.log',sm+'JacobiSignedSemantic.lean',sm+'JacobiSignedSemantic.log'])
].map(file)
const semanticBridgeFiles=group=>[...new Map([...json((group==='Legendre'?leg:sm)+'components/terminal/semantic-evidence.json').semanticBridgeFiles,...semSupport(group).filter(x=>x.path.endsWith('.lean')),file(formal),file(base+'JacobiSuppLinked.lean')].map(x=>[x.path,x])).values()]
const entries=[]
for(const group of ['Legendre','Jacobi']) for(const [kind,suffix] of [['negOne','neg_one'],['two','two'],['negTwo','neg_two']]) {
 const mode=group+kind[0].toUpperCase()+kind.slice(1),source=(group==='Legendre'?'legendreSym':'jacobiSym')+'.at_'+suffix
 const ns2='Peanlib.'+group+'SuppSemantic',proofEq=kind+'Equivalence',rawTo=kind+'RawToCoded',codedTo=kind+'CodedToRaw'
 const codeN=kind+(group==='Legendre'?'Prime':'Jacobi')
 const lower=mode.toLowerCase(),leaf=base+'components/terminal'+(mode==='LegendreNegOne'?'':'-'+lower)+'/'
 const index=JSON.parse(JSON.stringify(original)),indexPath=mode==='LegendreNegOne'?ix:base+'component-index-'+lower+'.json'
 if(!fs.existsSync(base+mode+'Fresh.log')){console.log('Awaiting actual original source gate '+source);continue}
 const t=index.terminal
 if(mode!=='LegendreNegOne'){
  fs.mkdirSync(leaf,{recursive:true})
  for(const [key,name] of [['evidence_path','evidence.json'],['task_path','task.json'],['proof_path','proof.json'],['replay_path','Replay.lean']]){
   fs.copyFileSync(t[key],leaf+name);t[key]=leaf+name
  }
  dump(indexPath,index)
 }
 const receipt=json(t.evidence_path)
 assert.equal(t.evidence_path,leaf+'evidence.json')
 for(const k of ['task','proof','replay'])assert.equal(t[k+'_sha256'],receipt.sha256[k])
 fs.copyFileSync(base+mode+'Fresh.lean',leaf+'FreshSemantic.lean')
 fs.copyFileSync(base+'RawTypeAudit'+mode+'.lean',leaf+'RawTypeAudit.lean')
 write(leaf+'validation.log',read(base+'RawTypeAudit'+mode+'.log')+read(base+mode+'Fresh.log'))
 write(leaf+'README.md',`# Supplementary arithmetic character law: ${source}

The same exact 12-component unconditional PA composition proves the three prime character laws and complete finite factor-product extension to all positive odd denominators. The negative-one row uses Euler's criterion and predecessor parity; the two and negative-two rows use the exact verified PA prime supplement theorems. All 16 pairs of odd residues modulo eight are checked for each character and the fold extends over arbitrary finite prime arrays. The native target is zero-axiom; original Mathlib type and exact two-way semantic equivalence have their disclosed host dependency audit. This is semantic equivalence only, no exact coverage credit, and six source variants reuse the same PA proof.
`)
 const log=read(leaf+'validation.log'),rows=log.split('\n').filter(s=>s.startsWith('[[')).map(s=>JSON.parse(s))
 assert.equal(rows.length,1); const [raw,[eqdeps,zero]]=rows[0];assert.deepEqual(zero,[])
 assert.ok(log.includes('@'+source+' :')&&log.includes('fresh raw-to-coded typed assignment accepted; source theorem absent transitively'))
 const coded='Peanlib.JacobiSuppNative.'+codeN+'Proof',eqv=ns2+'.'+proofEq
 assert.ok(log.includes("'"+coded+"' does not depend on any axioms"))
 assert.ok(log.includes("'"+eqv+"' depends on axioms: ["))
 const certificate={...Object.fromEntries(['evidence_path','task_path','proof_path','replay_path','task_sha256','proof_sha256','replay_sha256','zero_axiom_declarations'].map(k=>[k,t[k]])),kernel:true,standalone:true,component_index_path:indexPath,component_index_sha256:sha(indexPath),composedArithmeticStatement:JSON.stringify(t.dischargedFormula),formal_derivation_file:formal,formal_derivation_sha256:sha(formal),formal_derivation:ns+'.fullDerivation',formal_negative_export:ns+'.exportedNegative',formal_derivation_report_path:formalLog,formal_derivation_report_sha256:sha(formalLog),formal_support_files:support}
 const files=Object.fromEntries(['Replay.lean','task.json','proof.json','evidence.json','FreshSemantic.lean','RawTypeAudit.lean','README.md','validation.log'].map(x=>[x,sha(leaf+x)]))
 const rec={tier:'semantic_equivalence_only',countsTowardExactCoverage:false,source,sourceModule:'Mathlib.NumberTheory.LegendreSymbol.'+(group==='Legendre'?(kind==='negOne'?'Basic':'QuadraticReciprocity'):'JacobiSymbol'),mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',paTaskId:receipt.id,paSha256:receipt.sha256,paZeroAxiomDeclarations:receipt.zeroAxiomDeclarations,paWholeFormula:t.conditionalFormula,composedArithmeticStatement:t.dischargedFormula,formalCompositionEvidencePath:formal,formalCompositionEvidenceSha256:sha(formal),formalPA:ns+'.fullDerivation',formalNegativeExport:ns+'.exportedNegative',formalCompositionAuditPath:formalLog,formalCompositionAuditSha256:sha(formalLog),formalSupportFiles:support,componentIndexPath:indexPath,componentIndexSha256:sha(indexPath),composedCertificate:certificate,...(group==='Legendre'?{}:{semanticAuxiliaryReceipts:json('survey/jacobi-reciprocity-landmark/evidence/components/terminal/semantic-evidence.json').semanticAuxiliaryReceipts}),semanticSupportFiles:semSupport(group),semanticBridgeFiles:semanticBridgeFiles(group),rawTypeExactKernelChecked:true,freshTypedAssignmentAccepted:true,sourceProofOccursTransitively:false,codedTargetAxioms:[],rawTypeAxioms:raw,semanticEquivalenceAxioms:eqdeps,semanticEquivalence:eqv,codedTargetProjection:coded,rawToCoded:ns2+'.'+rawTo,codedToRaw:ns2+'.'+codedTo,validationLogPath:'validation.log',validationLogSha256:sha(leaf+'validation.log'),file_sha256:files}
 dump(leaf+'semantic-evidence.json',rec)
 entries.push(file(leaf+'semantic-evidence.json'))
}
dump('.work/jacobi-supplementary-semantic-entries.json',entries)
console.log(entries.length,'actual source-gated semantic records; no exact coverage credit.')
