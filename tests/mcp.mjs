import assert from 'node:assert/strict'
import {mkdtempSync,writeFileSync,unlinkSync,rmdirSync,mkdirSync} from 'node:fs'
import {join} from 'node:path'
import {run,here,json,read,sha,line} from '../tools/environment.mjs'
import {resources,tools,protocols} from '../mcp/contract.mjs'
import {expectedLog,conclusions} from '../tools/records.mjs'

const messages=[],expected=[]
const send=(method,params,cb)=>{
  messages.push(JSON.stringify({jsonrpc:'2.0',id:expected.length,method,params}))
  expected.push(cb)
}
const call=(name,args,cb)=>send('tools/call',{name:'peanlib_'+name,arguments:args},r=>{
  assert.ok(r.result&&!r.error,JSON.stringify(r.error))
  const data=JSON.parse(r.result.content[0].text)
  assert.equal(r.result.isError,data.ok===false)
  cb(data)
})
const err=r=>assert.ok(!r.ok&&!r.kernel)
for(const protocolVersion of protocols)send('initialize',{protocolVersion},r=>assert.equal(r.result.protocolVersion,protocolVersion))
messages.push('{"jsonrpc":"2.0","method":"notifications/initialized"}')
send('ping',{},r=>assert.deepEqual(r.result,{}))
send('tools/list',{},r=>assert.deepEqual(r.result.tools,tools))
send('resources/list',{},r=>assert.deepEqual(r.result.resources,resources))
for(const {uri} of resources)send('resources/read',{uri},r=>assert.ok(r.result.contents[0].text.length))
send('resources/read',{uri:'file:///tmp/test'},r=>assert.equal(r.error.code,-32002))
send('tools/call',{name:'peanlib_link',arguments:{task:[],draft:[]}},r=>assert.equal(r.error.code,-32602))
send('tools/call',{name:'peanlib_verify',arguments:{task:['pa','bot','?'],draft:['pa','bot','?'],path:'../x'}},r=>assert.equal(r.error.code,-32602))
send('tools/call',{name:'unknown',arguments:{}},r=>assert.equal(r.error.code,-32602))
send('unknown',{},r=>assert.equal(r.error.code,-32601))

let coverageSummary
call('coverage',{},r=>{coverageSummary=r;assert.equal(r.exactPAProvableDenominator,null);assert.equal(r.files,8311);assert.ok(r.verified>=21)})
call('search',{kind:'verified',limit:1},r=>assert.equal(r.total,coverageSummary.totalVerified))
call('search',{kind:'semantic',limit:100},r=>{assert.equal(r.total,coverageSummary.semanticEquivalences);assert.ok(r.results.every(x=>x.semanticEquivalence&&!x.countsTowardExactCoverage&&!x.sourceCertificate))})
call('mathlib',{name:'Nat.ModEq.multisetSum_zero'},r=>{
 assert.equal(r.state,'semantic-equivalent');assert.equal(r.countsTowardExactCoverage,false);assert.equal(r.sourceCertificate,false)
 assert.deepEqual(r.semantic.semanticEquivalenceAxioms,['propext']);assert.equal(sha(line(r.task)),r.sha256)
})
call('source_certificate',{name:'Nat.ModEq.multisetSum_zero'},err)
call('search',{kind:'lemma',limit:1},r=>assert.equal(r.total,json('index.json').names.length))
call('search',{kind:'supplementary',limit:1},r=>{
 assert.equal(r.total,coverageSummary.supplementalExact+coverageSummary.supplementalAwaitingMatch)
 assert.ok(r.results.every(x=>x.supplemental&&!x.canonicalLemma))
})
call('search',{query:'Nat.div2_val',kind:'verified'},r=>{
 assert.equal(r.results[0].name,'Nat.div2_val');assert.equal(r.results[0].sourceCertificate,true)
 assert.equal(r.results[0].canonicalLemma,false);assert.equal(r.results[0].id,undefined)
})
call('source_certificate',{name:'Nat.prod_fermatNumber',artifacts:'full'},r=>{
 assert.equal(r.recordedExactSourceMatch,true)
 assert.equal(r.peanis,'0635186e36a48abecdb8b6631ecef31db10b353a')
 assert.equal(JSON.parse(r.artifactText.evidence).verification.producerCommand,'verify-emit-checked')
 assert.deepEqual(r.sourceMatch.savedTheoremAxioms,[])
})
// Canonical sources sharing an arithmetic task still have distinct pinned
// source matches and independently audited replay/proof identities.
let canonicalParityReceipt
call('source_certificate',{name:'Nat.not_two_dvd_bit1',artifacts:'full'},r=>{
 assert.equal(r.canonicalLibraryId,'nat_not_two_dvd_bit1')
 assert.equal(r.sourceMatch.normalized,false)
 assert.ok(r.recordedExactSourceMatch&&r.receipt.auditedReceipt)
 assert.equal(sha(r.artifactText.task),r.receipt.sha256.task)
 assert.equal(sha(r.artifactText.proof),r.receipt.sha256.proof)
 assert.equal(sha(r.artifactText.replay),r.receipt.sha256.replay)
 canonicalParityReceipt=r.receipt
})
call('source_certificate',{name:'Nat.two_not_dvd_two_mul_add_one',artifacts:'full'},r=>{
 assert.equal(r.canonicalLibraryId,'nat_two_not_dvd_two_mul_add_one')
 assert.equal(r.sourceMatch.normalized,false)
 assert.ok(r.recordedExactSourceMatch&&r.receipt.auditedReceipt)
 assert.equal(sha(r.artifactText.task),canonicalParityReceipt.sha256.task)
 assert.notEqual(r.receipt.sha256.replay,canonicalParityReceipt.sha256.replay)
 assert.notEqual(r.receipt.sha256.proof,canonicalParityReceipt.sha256.proof)
 assert.equal(sha(r.artifactText.proof),r.receipt.sha256.proof)
 assert.equal(sha(r.artifactText.replay),r.receipt.sha256.replay)
})
call('source_certificate',{name:'Nat.Prime.two_le',artifacts:'full'},r=>{
 assert.equal(r.canonicalLibraryId,'nat_prime_two_le')
 assert.equal(r.sourceMatch.normalized,true)
 assert.ok(r.recordedExactSourceMatch&&r.receipt.auditedReceipt)
 assert.deepEqual(r.sourceMatch.savedTheoremAxioms,[])
 assert.equal(sha(r.artifactText.task),r.receipt.sha256.task)
 assert.equal(sha(r.artifactText.proof),r.receipt.sha256.proof)
 assert.equal(sha(r.artifactText.replay),r.receipt.sha256.replay)
})
call('source_certificate',{name:'Nat.div2_val',artifacts:'full'},r=>{
 assert.equal(r.recordedExactSourceMatch,true);assert.equal(r.canonicalLibraryMembership,false)
 assert.equal(r.newKernelCheck,false);assert.equal(sha(r.artifactText.replay),r.receipt.sha256.replay)
 assert.equal(sha(r.artifactText.proof),r.receipt.sha256.proof);assert.deepEqual(r.sourceMatch.savedTheoremAxioms,[])
})
call('source_certificate',{name:'RiemannHypothesis'},err)
const pendingSource=json('sources/scope-evidence.json').entries.find(e=>e.sourceKind==='theorem'&&e.paCertificate&&!e.paCertificate.exact_import)
if(pendingSource){
 call('search',{query:pendingSource.source,kind:'counterpart'},r=>assert.ok(r.results.some(x=>x.name===pendingSource.source&&x.receiptState==='awaiting-match'&&!x.sourceCertificate)))
 call('mathlib',{name:pendingSource.source},r=>{assert.equal(r.state,'open');assert.equal(r.counterpart.exactType,false);assert.ok(r.files.replay)})
 call('source_certificate',{name:pendingSource.source},err)
}
call('module',{sourceName:'Nat.div2_val',mathlib:'lake'},err)
call('search',{query:'Nat.dist',kind:'verified',limit:4},r=>{assert.equal(r.results.length,4);assert.ok(r.results.every(x=>x.state==='verified'))})
call('search',{query:'minor',kind:'lemma',limit:1,offset:1},r=>{assert.equal(r.offset,1);assert.equal(r.results.length,1)})
call('search',{query:'sub',kind:'predicate'},r=>assert.equal(r.results[0].name,'sub'))
call('lemma',{name:'sub_total'},r=>{assert.equal(r.theory,'pa');assert.ok(r.ordinaryExportPremise);assert.equal(r.zeroAxiomDeclarations.length,6)})
call('lemma',{name:'../../arbitrary'},err)
call('specialize',{name:'sub_self',terms:[5]},r=>{assert.ok(r.closed);assert.deepEqual(r.proof,['use','sub_self',5])})
call('specialize',{name:'sub_self',terms:[['v',0]]},r=>assert.equal(r.closed,false))
call('specialize',{name:'sub_self',terms:[256]},err)
call('predicate',{name:'distance',terms:[1,4,3]},r=>assert.deepEqual(r.formula,['imp',['not',['=',['+',1,3],4]],['=',['+',4,3],1]]))
call('predicate',{name:'sub',terms:[]},err)
call('mathlib',{name:'Nat.dist.triangle_inequality'},r=>{assert.equal(r.state,'verified');assert.deepEqual(r.task,json('examples/triangle.task.json'))})
call('mathlib',{name:'Nat.factorial_zero'},r=>{
  assert.equal(r.state,'verified')
  assert.deepEqual(r.needs,['factorial_total'])
})
call('mathlib',{name:'Nat.odd_iff'},r=>{
  assert.equal(r.state,'verified')
  assert.equal(r.id,'nat_odd_iff')
  assert.deepEqual(r.mathlibTypeAxioms,['propext'])
  assert.equal(r.exact.name,'Peanlib.AsMathlib.nat_odd_iff')
  assert.ok(r.exact.normalized)
  assert.deepEqual(r.exact.axioms,[])
  assert.deepEqual(r.exact.premises,[])
  assert.equal(sha(line(r.task)),r.sha256)
})
call('mathlib',{name:'Nat.multichoose_one_right'},r=>{
  assert.equal(r.state,'verified')
  assert.deepEqual(r.mathlibTypeAxioms,['Quot.sound','propext'])
  assert.equal(r.exact.name,'Peanlib.AsMathlib.nat_multichoose_one_right')
  assert.match(r.exact.view,/multiNat/)
  assert.deepEqual(r.exact.axioms,[])
  assert.deepEqual(r.exact.premises,[])
})
for(const [name,terms] of [['asc_factorial',[2,4,120]],['desc_factorial',[3,4,0]],
    ['multichoose',[3,4,15]],['central_binom',[4,70]]]){
  call('predicate',{name,terms},r=>assert.ok(r.closed&&r.ok&&!r.kernel))
}
call('mathlib',{name:'Nat.totient_prime'},r=>{
  assert.equal(r.state,'verified')
  assert.deepEqual(r.mathlibTypeAxioms,['Classical.choice','Quot.sound','propext'])
  assert.equal(r.exact.name,'Peanlib.AsMathlib.nat_totient_prime')
  assert.match(r.exact.view,/phiNat/)
  assert.match(r.exact.view,/Peanlib.MathlibView.prime/)
  assert.deepEqual(r.exact.axioms,[])
  assert.deepEqual(r.exact.premises,[])
})
call('search',{query:'Nat.odd_iff',kind:'counterpart'},r=>assert.equal(r.total,0))
call('search',{query:'Nat.odd_iff',kind:'verified'},r=>{
  assert.equal(r.results[0].id,'nat_odd_iff')
  assert.equal(r.results[0].state,'verified')
})
call('mathlib',{name:'Nat.exists_infinite_primes'},r=>{
  assert.deepEqual(r.needs,['factorial_total','least_prime_le_factorial_succ'])
  assert.deepEqual(r.exact.axioms,[])
  assert.equal(r.exact.kernel,'defeq')
})
call('mathlib',{name:'RiemannHypothesis'},err)
const task=['pa',['=',0,0],'?'],draft=['pa',task[1],'rfl']
const complex={task:json('examples/twice.task.json'),draft:json('examples/twice.draft.json')}
const mismatched=['pa',['=',1,1],'rfl']
const aca=['aca0',task[1],'?']
const rw=json('examples/rewrite.task.json'),plan=json('examples/rewrite.plan.json')
const {steps}=plan
let obligation
call('rewrite',{task:rw,steps},r=>{
  assert.ok(r.ok&&!r.kernel&&!r.standalone&&r.status==='preview')
  assert.deepEqual(r.draft.slice(0,2),rw.slice(0,2))
  assert.equal(r.draft[2][3],'?')
  assert.ok(r.obligation)
  obligation=r.obligation
})
call('rewrite',{task:rw,...plan,artifacts:'full'},r=>{
  assert.ok(r.ok&&r.kernel&&r.standalone&&r.status==='verified')
  assert.equal(r.inputTheory,'pa')
  assert.equal(r.theory,'pa')
  assert.deepEqual(r.draft.slice(0,2),rw.slice(0,2))
  assert.deepEqual(r.submission.slice(0,2),rw.slice(0,2))
  assert.equal(r.sha256.task,sha(line(rw)))
  assert.equal(sha(r.source),r.sha256.replay)
  assert.deepEqual(r.obligation,obligation)
})
call('rewrite',{task:rw,steps,proof:'rfl'},r=>{err(r);assert.equal(r.status,'rejected')})
call('rewrite',{task:rw,steps,proof:'?'},err)
call('rewrite',{task:aca,steps},err)
call('rewrite',{task:rw,steps:[{...steps[0],terms:[['v',2]]}]},err)
call('rewrite',{task:rw,steps:[{...steps[0],path:[]}]},err)
for(const bad of [{steps:[]},{steps:[{name:'x'}]},{steps:[{...steps[0],path:[0]}]},
    {steps:[{...steps[0],source:'Lean'}]},{proof:1},{artifacts:'path'}]){
  send('tools/call',{name:'peanlib_rewrite',arguments:{task:rw,steps,...bad}},r=>assert.equal(r.error.code,-32602))
}
const linear=['pa',['all',['imp',['le',['v',0],2],['lt',['v',0],3]]],'?']
call('linear',{task:linear,artifacts:'full'},r=>{
  assert.ok(r.ok&&r.kernel&&r.standalone&&r.theory==='pa'&&r.inputTheory==='pa',r.error)
  assert.equal(r.sha256.task,sha(line(linear)))
  assert.deepEqual(r.draft.slice(0,2),linear.slice(0,2))
  assert.deepEqual(r.submission.slice(0,2),linear.slice(0,2))
  assert.equal(sha(line(r.submission)),r.sha256.proof)
  assert.equal(sha(r.source),r.sha256.replay)
  assert.equal(sha(r.arithmeticSource),r.arithmetic.sha256)
  assert.deepEqual(r.arithmetic.premises,[])
  assert.match(r.arithmetic.statement,/≤ 2.*< 3/)
  assert.deepEqual(r.zeroAxiomDeclarations,conclusions())
})
call('linear',{task},r=>{
  assert.ok(r.ok&&r.kernel&&r.standalone)
  assert.equal(r.source,undefined)
  assert.equal(r.draft,undefined)
})
call('linear',{task,artifacts:'draft'},r=>{
  assert.ok(r.kernel&&r.standalone)
  assert.deepEqual(r.draft.slice(0,2),task.slice(0,2))
  assert.equal(r.source,undefined)
})
call('linear',{task:aca},err)
call('linear',{task:draft},err)
call('linear',{task:['pa','bot','?']},r=>{err(r);assert.equal(r.status,'not_found')})
call('linear',{task:['pa',['all',['le',0,['*',['v',0],['v',0]]]],'?']},r=>{
  err(r)
  assert.equal(r.status,'unsupported')
})
for(const args of [{task,artifacts:'file'},{task,path:'../file'},{task,draft}]){
  send('tools/call',{name:'peanlib_linear',arguments:args},r=>assert.equal(r.error.code,-32602))
}
call('trials',{task,proofs:['?', 'hyp','rfl','hyp']},r=>{
  assert.ok(r.ok&&!r.kernel)
  assert.deepEqual(r.results.map(x=>x.ok),[false,false,true,false])
  assert.deepEqual(r.results[0].issues[0].path,[2])
})
call('trials',{task:aca,proofs:['rfl']},err)
call('trials',{task,proofs:[['library',[['bad',task[1],'?']],'rfl']]},err)
call('link',complex,r=>{
  assert.equal(r.kernel,false)
  assert.equal(r.submission[2][0],'library')
  assert.ok(r.submission[2][1].some(([k])=>k==='nat_dist_triangle_inequality'))
  assert.deepEqual(r.submission.slice(0,2),complex.task.slice(0,2))
})
call('link',{task,draft:mismatched},err)
call('link',{task,draft:['aca0',task[1],'rfl']},err)
call('link',{task,draft:['pa',task[1],['library',[['sub_total',task[1],'rfl']],'rfl']]},err)
call('link',{task,draft:['pa',task[1],['library',[['unused',task[1],'?']],'rfl']]},err)
call('verify',{task,draft:mismatched},err)
call('verify',{task:aca,draft:['aca0',aca[1],'rfl']},err)
call('verify',{task,draft:task},err)
call('verify',{task:['pa','bot','?'],draft:['pa','bot','rfl']},err)
call('verify',complex,r=>{
  assert.ok(r.ok&&r.kernel&&r.standalone&&r.theory==='pa'&&r.inputTheory==='pa')
  assert.equal(r.sha256.task,sha(line(complex.task)))
  assert.deepEqual(r.zeroAxiomDeclarations,conclusions())
  assert.equal(r.ordinaryExportPremise,'∀ P : Prop, P ∨ ¬P')
})
call('emit',{task,draft},r=>{
  assert.ok(r.ok&&r.kernel&&r.standalone&&r.theory==='pa')
  assert.equal(r.ordinaryExportPremise,null)
  assert.equal(r.arithmetic.statement,'(0 = 0)')
  assert.match(r.arithmeticSource,/theorem arithmeticEncoding/)
  assert.equal(sha(r.source),r.sha256.replay)
  assert.deepEqual(r.submission,draft)
  mkdirSync(here('.work'),{recursive:true})
  const tmp=mkdtempSync(here('.work','mcp-')),file=join(tmp,'Replay.lean')
  try{
    writeFileSync(file,r.source)
    assert.equal(run('lean',[file],{env:{...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''}}),expectedLog(conclusions()))
  }finally{unlinkSync(file);rmdirSync(tmp)}
})
call('module',{names:['Nat.dist_comm','matrix_selector'],task,draft},r=>{
  assert.ok(r.ok&&r.kernel&&r.standalone&&r.importChecked&&r.theory==='pa',r.error)
  assert.deepEqual(r.axioms,[])
  assert.equal(sha(r.source),r.sha256.source)
  assert.equal(sha(r.check),r.sha256.check)
  assert.doesNotMatch(r.source,/^import (?:Mathlib|Peanis)/m)
  assert.match(r.source,/theorem noAcceptedFalse /)
  assert.equal(r.components.length,3)
  assert.deepEqual(r.components[0].originalPremises,[])
  assert.equal(r.components[1].ordinaryExportPremise,'∀ P : Prop, P ∨ ¬P')
  assert.equal(r.components[2].task,sha(line(task)))
  assert.equal(r.components[2].namespace,'Peanlib.Checked.submission')
})
call('module',{names:['Nat.factorial_zero','Nat.factorial_one']},r=>{
  assert.ok(r.ok&&r.kernel&&r.standalone&&r.importChecked,r.error)
  assert.deepEqual(r.axioms,[])
  assert.equal(r.components.length,3)
  for(const c of r.components.slice(0,2)){
    assert.deepEqual(c.needs,['factorial_total'])
    assert.deepEqual(c.originalPremises,[])
  }
  const support=r.components[2]
  assert.equal(support.id,'factorial_total')
  assert.equal(support.auxiliary,true)
  assert.equal(support.replay,sha(read('replays/factorial_total.lean')))
  assert.equal(support.mathlibName,undefined)
})
call('module',{linearTask:linear},r=>{
  assert.ok(r.kernel&&r.standalone&&r.importChecked,r.error)
  assert.equal(r.components.length,1)
  const c=r.components[0]
  assert.equal(c.task,sha(line(linear)))
  assert.deepEqual(c.arithmetic.premises,[])
  assert.ok(c.declarations.includes('Peanlib.Checked.submission.arithmetic'))
  assert.equal(c.mathlibName,undefined)
})
call('module',{linearTask:linear,task,draft},err)
call('module',{linearTask:aca},err)
call('module',{linearTask:['pa','bot','?']},err)
call('module',{names:['Nat.dist_comm','nat_dist_comm']},err)
call('module',{names:['../peanis']},err)
call('module',{names:['RiemannHypothesis']},err)
call('module',{task,draft:mismatched},err)
call('module',{task:aca,draft:['aca0',task[1],'rfl']},err)
call('module',{draft},err)
call('module',{},err)
for(const args of [{names:['x'],directory:'../'}, {names:[1]}, {names:Array(9).fill('nat_dist_comm')},
    {names:['Nat.prime_two'],mathlib:true}, {names:['Nat.prime_two'],mathlib:'skip-audit'}]){
  send('tools/call',{name:'peanlib_module',arguments:args},r=>assert.equal(r.error.code,-32602))
}
const estimate=['pa',['qnear',[1,0,1],[1,0,2],1,5],['both',['witness',0,'simp'],['witness',12,'simp']]]
call('verify',{task:['pa',estimate[1],'?'],draft:estimate},r=>{
  assert.ok(r.ok&&r.kernel&&r.standalone,r.error)
  assert.ok(r.zeroAxiomDeclarations.includes('Replay.errorBound'))
  assert.equal(r.arithmetic,null)
})
call('module',{names:['nat_dist_comm'],task:['pa',estimate[1],'?'],draft:estimate},r=>{
  assert.ok(r.ok&&r.kernel&&r.standalone&&r.importChecked,r.error)
  assert.ok(r.components[1].declarations.includes('Peanlib.Checked.submission.errorBound'))
  assert.match(r.source,/namespace Peanis.ReplayBlock/)
})
const bad=['1.0000000000000001','1e0','-0','9007199254740993'].map(x=>
  '{"jsonrpc":"2.0","id":55,"method":"tools/call","params":{"name":"peanlib_specialize","arguments":{"name":"sub_total","terms":['+x+']}}}')
const lines=run(process.execPath,['mcp/server.mjs'],{input:[...messages,...bad,'{'].join('\n')+'\n'}).trim().split('\n').map(JSON.parse)
assert.equal(lines.length,expected.length+bad.length+1)
for(const [i,check] of expected.entries()){
  assert.equal(lines[i].id,i)
  assert.equal(lines[i].jsonrpc,'2.0')
  check(lines[i])
}
for(const r of lines.slice(expected.length,-1))assert.equal(r.error.code,-32602)
assert.equal(lines.at(-1).error.code,-32700)
console.log('MCP passed',lines.length,'requests including kernel verification, standalone replay, PA pins and invalid inputs.')
