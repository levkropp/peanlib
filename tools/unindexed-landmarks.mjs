import assert from 'node:assert/strict'
import {json,read,sha,here} from './environment.mjs'
import {readFileSync} from 'node:fs'
import {createHash} from 'node:crypto'
import {assertReceiptRevision,reportReplay} from './records.mjs'
import {revision} from '../survey/catalog.mjs'

const safe=p=>typeof p==='string'&&/^survey\/(?:[A-Za-z0-9_-]+\/)+[A-Za-z0-9_.-]+$/.test(p)&&p.split('/').every(x=>x!=='.'&&x!=='..')
const hash=h=>typeof h==='string'&&/^[a-f0-9]{64}$/.test(h)

// An unindexed landmark proves a mathematical statement in PA but does not
// constitute an exact indexed-source port. It therefore has its own narrow
// evidence registry, separate from scope-evidence and its fixed denominator.
export function validateUnindexedLandmarks(registry,catalog,records=json('sources/unindexed-landmark-evidence.json'),{readText=read}={}){
 assert.equal(records.schemaVersion,1);assert.equal(records.mathlibRevision,revision)
 assert.equal(registry.mathlibRevision,revision)
 assert.ok(Array.isArray(records.entries));const out=new Map()
 const get=(p,h)=>{assert.ok(safe(p)&&hash(h),'Invalid unindexed landmark artifact');const s=readText(p);assert.equal(sha(s),h,'Unindexed landmark artifact hash differs');return s}
 for(const row of records.entries){
  assert.ok(typeof row.landmarkId==='string'&&!out.has(row.landmarkId),'Duplicate unindexed landmark')
  const dest=registry.rows.find(x=>x.id===row.landmarkId)
  assert.ok(dest&&dest.group==='hundred','Unindexed landmark requires a real landmark ID')
  const m=JSON.parse(get(row.candidate_path,row.candidate_sha256))
  assert.equal(m.kind,'unindexed-closed-first-order-pa-landmark')
  assert.equal(m.sourceIndexCredit,0,'Unindexed landmark must not receive global coverage credit')
  assert.equal(m.archiveSourceFreshVerified,false,'An unindexed proof record cannot claim the original source match')
  assert.equal(m.paProofVerified,true);assert.ok(Array.isArray(m.sourceDeclarations)&&m.sourceDeclarations.length)
  assert.ok(/^Archive\/(?:[A-Za-z0-9_]+\/)+[A-Za-z0-9_]+\.lean$/.test(m.sourceModule))
  assert.ok(dest.names.length&&dest.names.every(x=>m.sourceDeclarations.includes(x)),'Unindexed landmark source does not match registered landmark')
  for(const f of catalog.files.values())assert.ok(!f.decls.some(x=>m.sourceDeclarations.includes(x[0])),'Unindexed landmark source is already in exact coverage inventory')
  const r=m.receipt;assert.equal(r.receiptSchema,'peanis/checked-pa/v1')
  const task=get(r.task_path,r.task_sha256),proof=get(r.proof_path,r.proof_sha256),replay=get(r.replay_path,r.replay_sha256)
  const rb=JSON.parse(get(r.evidence_path,row.evidence_sha256))
  assertReceiptRevision(rb);assert.equal(rb.theory,'pa');assert.equal(rb.peanis,r.checkerRevision);assert.equal(rb.receiptSchema,r.receiptSchema)
  assert.deepEqual(JSON.parse(task),['pa',m.targetFormula,'?'])
  assert.deepEqual(reportReplay(rb.id,task,proof,replay,replay,rb.verification,rb.standalone),rb)
  assert.deepEqual(rb.sha256.task,r.task_sha256);assert.deepEqual(rb.sha256.proof,r.proof_sha256);assert.deepEqual(rb.sha256.replay,r.replay_sha256)
  assert.deepEqual(rb.zeroAxiomDeclarations,r.zero_axiom_declarations)
  const expected=['Replay.exportedNegative','Replay.exported','Replay.verified','Replay.paProof','Replay.paSound','Replay.paConsistent'].sort()
  assert.deepEqual([...r.zero_axiom_declarations].sort(),expected,'Incomplete independent PA proof audit')
  const log=get(row.stock_log_path,row.stock_log_sha256)
  assert.deepEqual(log.trimEnd().split('\n').sort(),expected.map(n=>"'"+n+"' does not depend on any axioms").sort(),'Unexpected actual stock PA audit output')
  assert.ok(typeof m.description==='string'&&m.description.length)
  let sourceMatchVerified=false,sourceSemanticVerified=false,semanticEquivalenceAxioms=[]
  if(row.sourceGate?.kind==='inverse-triangle-semantic-archive'){
   const g=row.sourceGate
   assert.equal(row.landmarkId,'42');assert.equal(m.sourceModule,'Archive/Wiedijk100Theorems/InverseTriangleSum.lean')
   assert.deepEqual(m.sourceDeclarations,['Theorems100.inverse_triangle_sum'])
   const base=row.candidate_path.slice(0,row.candidate_path.lastIndexOf('/')+1)
   const names=['ArchiveInverseTriangleSum.lean.txt','TriangleHost.lean','TriangleHost.log','TriangleArchiveFresh.lean','TriangleArchiveFresh.log','ArchiveBuild.log']
   assert.deepEqual(Object.keys(g.artifacts).sort(),names.sort(),'Incomplete inverse triangular source bridge')
   const artifacts={};for(const n of names){const o=g.artifacts[n];assert.equal(o.path,base+'native/'+n);if(n==='ArchiveInverseTriangleSum.lean.txt'){const raw=readFileSync(here(o.path));assert.equal(sha(raw),o.sha256,'Archive source bytes differ');assert.equal(g.source_sha256,o.sha256);const blobBytes=Buffer.from(raw.toString('utf8').replaceAll('\r\n','\n'));assert.equal(createHash('sha1').update('blob '+blobBytes.length+'\0').update(blobBytes).digest('hex'),g.source_git_blob,'Pinned Archive Git blob differs');assert.equal(g.source_git_blob,'77486ebfbdbf00017e6062cb7beebeeb1852211b');artifacts[n]=raw.toString('utf8')}else artifacts[n]=get(o.path,o.sha256)}
   assert.ok(artifacts['ArchiveInverseTriangleSum.lean.txt'].includes('theorem Theorems100.inverse_triangle_sum'))
   const deps=[{path:'survey/rat-padic-norm-basic-exact/prior/GraphBridge.lean',sha256:'e9ea2187edbed69c5ee20dfe81464410df46cc21badee6e6960ba499e8daa223'},{path:'survey/rat-padic-norm-basic-exact/prior/RatValReplay.lean',sha256:'17249cc86c1ebd1216aaa558329fc9edcbe72ffbccf0aca1eb427a66a9d96244'}]
   assert.deepEqual(g.dependencies,deps);for(const d of deps)get(d.path,d.sha256)
   const gate=artifacts['TriangleArchiveFresh.lean'],host=artifacts['TriangleHost.lean']
   for(const marker of ['import Archive.Wiedijk100Theorems.InverseTriangleSum','Kernel.isDefEq','Kernel.check','Expr.letE','allowOpaque := true','Replay.exportedNegative','Replay.verified','collectAxioms','source proof occurs transitively','actual PA target proof not reached'])assert.ok(gate.includes(marker),'Missing complete original semantic audit: '+marker)
   for(const marker of ['import Replay','import GraphBridge','theorem codedTarget','theorem total','theorem rawToCoded','theorem codedToRaw','theorem semantic','theorem sourceProof : RawTarget := codedToRaw codedTarget','Replay.exportedNegative'])assert.ok(host.includes(marker),'Missing actual PA-native arithmetic bridge: '+marker)
   const sourceTypeAxioms=['propext','Quot.sound','Classical.choice'],savedAxioms=['propext','Classical.choice','Quot.sound'],p='Peanlib.InverseTriangle.'
   const audit={source:'Theorems100.inverse_triangle_sum',saved:p+'sourceProof',equivalence:p+'semantic',rawToCoded:p+'rawToCoded',codedToRaw:p+'codedToRaw',coded:p+'codedTarget',total:p+'total',paDependent:true,sourceTypeAxioms,savedAxioms,equivalenceAxioms:savedAxioms,codedAxioms:[]}
   assert.deepEqual(g.sourceAudits,[audit],'Incorrect or incomplete semantic source audit')
   const ax=n=>"'"+p+n+"' depends on axioms: [propext, Classical.choice, Quot.sound]",zero=n=>"'"+p+n+"' does not depend on any axioms"
   const checked=[...['sourceProof','semantic','rawToCoded','codedToRaw'].map(ax),zero('total'),zero('codedTarget')]
   assert.equal(artifacts['TriangleArchiveFresh.log'],[JSON.stringify([sourceTypeAxioms,[savedAxioms,[savedAxioms,[]]]]),'fresh actual Archive source typed assignment and complete semantic equivalence accepted; source theorem absent transitively (opaque included)',...checked].join('\n')+'\n','Fresh whole-Rat source semantic audit differs')
   assert.equal(artifacts['TriangleHost.log'],[zero('total'),zero('codedTarget'),...checked.slice(0,4)].join('\n')+'\n','Native full trace audit differs')
   assert.equal(artifacts['ArchiveBuild.log'],'')
   sourceSemanticVerified=true;semanticEquivalenceAxioms=savedAxioms
  }else if(row.sourceGate!==undefined){
   assert.equal(row.landmarkId,'70','Unrecognized unindexed exact source gate')
   const g=row.sourceGate
   assert.ok(g&&typeof g==='object'&&g.artifacts&&Array.isArray(g.sourceAudits),'Missing unindexed source gate')
   const names=['ArchivePerfectNumbers.lean.txt','EulerSigmaReplay.lean','EulerSigmaReplay.log','EulerHostLogic.lean','EulerHostLogic.log','EulerNativeExact.lean','EulerNativeExact.log','EulerArchiveFresh.lean','EulerArchiveFresh.log','KummerValReplay.lean','KummerValBridge.lean','KummerValExact.lean']
   assert.deepEqual(Object.keys(g.artifacts).sort(),names.sort(),'Incomplete native source bridge artifacts')
   const a={};for(const n of names){const o=g.artifacts[n];assert.equal(o.path,row.candidate_path.slice(0,row.candidate_path.lastIndexOf('/')+1)+'native/'+n);if(n==='ArchivePerfectNumbers.lean.txt'){const raw=readFileSync(here(o.path));assert.equal(sha(raw),o.sha256,'Archive source bytes differ');a[n]=raw.toString('utf8');assert.equal(g.source_sha256,o.sha256,'Archive source hash differs')}else a[n]=get(o.path,o.sha256)}
   // This pinned old edition is not a source owner of the v2 catalog; its
   // archived exact source text and the original source audit are both retained.
   assert.ok(a['ArchivePerfectNumbers.lean.txt'].includes('namespace Theorems100'),'Wrong Archive source')
   const gate=a['EulerArchiveFresh.lean']
   assert.ok(gate.includes('import Archive.Wiedijk100Theorems.PerfectNumbers')&&gate.includes('Kernel.isDefEq')&&gate.includes('Kernel.check')&&gate.includes('Expr.letE')&&gate.includes('value? true')&&gate.includes('Replay.exportedNegative')&&gate.includes('collectAxioms'),'Missing actual complete archive typed assignment')
   assert.ok(a['EulerNativeExact.lean'].includes('theorem fullLaw : EulerLaw := Replay.exportedNegative')&&a['EulerNativeExact.lean'].includes('EulerSigmaReplay.exportedNegative'),'Missing actual native PA law import')
   const sigmaBase=row.candidate_path.slice(0,row.candidate_path.lastIndexOf('/')+1)+'evidence/scope_euler_sum_trace_bundle/'
   const sigmaReceipt=JSON.parse(readText(sigmaBase+'evidence.json')),sigmaTask=readText(sigmaBase+'task.json'),sigmaProof=readText(sigmaBase+'proof.json'),sigmaReplay=readText(sigmaBase+'Replay.lean')
   assertReceiptRevision(sigmaReceipt);assert.deepEqual(reportReplay(sigmaReceipt.id,sigmaTask,sigmaProof,sigmaReplay,sigmaReplay,sigmaReceipt.verification,sigmaReceipt.standalone),sigmaReceipt)
   const off=sigmaReplay.indexOf('namespace Replay');assert.ok(off>0&&sigmaReplay.slice(0,off)===replay.slice(0,replay.indexOf('namespace Replay')),'Changed PA core in sigma support')
   assert.equal(a['EulerSigmaReplay.lean'],'import Replay\n\n'+sigmaReplay.slice(off).replace(/\bReplay\b/g,'EulerSigmaReplay'),'Changed exact linked sigma block')
   const entries=g.sourceAudits,seen=new Set(),nativePrefix='Peanlib.EuclidEuler.',archivePrefix='Theorems100.Nat.'
   assert.equal(entries.length,5);const rawLines=[],zeroLines=[]
   for(const e of entries){assert.ok(typeof e.source==='string'&&e.source.startsWith(archivePrefix), 'Invalid original Archive reference');const leaf=e.source.slice(archivePrefix.length)
    assert.match(leaf,/^[A-Za-z0-9_]+$/);assert.ok(!seen.has(e.source),'Duplicate original Archive source');seen.add(e.source)
    assert.equal(e.saved,nativePrefix+leaf)
    assert.ok(a['ArchivePerfectNumbers.lean.txt'].includes(leaf)&&a['EulerNativeExact.lean'].includes('theorem '+leaf)&&gate.includes('"'+leaf+'"'),'Missing original or saved declaration')
    assert.equal(e.paDependent,leaf!=='ne_zero_of_prime_mersenne');if(m.sourceDeclarations.includes(e.source))assert.equal(e.paDependent,true)
    assert.ok(Array.isArray(e.sourceTypeAxioms)&&new Set(e.sourceTypeAxioms).size===e.sourceTypeAxioms.length&&e.sourceTypeAxioms.every(x=>['propext','Quot.sound','Classical.choice'].includes(x)),'Unapproved raw source-type dependency')
    rawLines.push(e.source+' source_type_axioms='+JSON.stringify(e.sourceTypeAxioms)+'; saved proof axiom-free; opaque source exclusion passed')
    zeroLines.push("'"+e.saved+"' does not depend on any axioms")
   }
   assert.ok(m.sourceDeclarations.every(x=>seen.has(x)),'Missing original landmark source check')
   assert.equal(a['EulerArchiveFresh.log'],[...rawLines,...zeroLines].join('\n')+'\n','Fresh original Archive audit differs')
   assert.equal(a['EulerNativeExact.log'],["'Peanlib.EuclidEuler.fullLaw' does not depend on any axioms","'Peanlib.EuclidEuler.sumTotal' does not depend on any axioms",...zeroLines].join('\n')+'\n','Native exact audit differs')
   assert.deepEqual(a['EulerSigmaReplay.log'].trimEnd().split('\n').sort(),expected.map(n=>"'"+n.replace(/^Replay\./,'EulerSigmaReplay.')+"' does not depend on any axioms").sort())
   assert.doesNotMatch(a['EulerHostLogic.log'],/depends on axioms:/)
   sourceMatchVerified=true
  }
  const sourceURL='https://github.com/leanprover-community/mathlib4/blob/'+revision+'/'+m.sourceModule
  const evidenceURL='https://github.com/levkropp/peanlib/tree/main/'+row.candidate_path.split('/').slice(0,-1).join('/')
  out.set(row.landmarkId,{sourceModule:m.sourceModule,sourceDeclarations:m.sourceDeclarations,description:m.description,sourceURL,evidenceURL,formulation:true,proof:true,sourceMatchVerified,sourceSemanticVerified,semanticEquivalenceAxioms,sourceIndexCredit:0})
 }
 return out
}
