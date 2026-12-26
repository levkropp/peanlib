import assert from 'node:assert/strict'
import {fileURLToPath} from 'node:url'
import {resolve} from 'node:path'
import {Worker,isMainThread,parentPort,workerData} from 'node:worker_threads'
import {json,read,sha,pin,line} from './environment.mjs'
import {revision} from '../survey/catalog.mjs'
import {loadSourceCertificate,prepareSourceCertificateBatch} from './source-certificate.mjs'
import {prover} from './prover.mjs'
import {replayComposedProof} from './composed-certificate.mjs'

const usage='node tools/audit-source-certificates.mjs --mode source-host-records|pa-replay (--name SOURCE ... | --cohort SURVEY_SUBDIR ... | --all) [--offset N] [--limit N] [--jobs 1..8]'
const modes=['source-host-records','pa-replay']
const paths=r=>Object.fromEntries(['taskPath','proofPath','replayPath','evidencePath'].map(k=>[k,r[k]]))
const asPath=x=>x.replaceAll('\\','/')
const exactEntries=ledger=>ledger.entries.filter(e=>e.sourceKind==='theorem'&&e.paCertificate?.exact_import)
const pathIn=(entry,cohort)=>asPath(entry.paCertificate.evidence_path).startsWith('survey/'+cohort+'/')
const validCohort=x=>typeof x==='string'&&/^[A-Za-z0-9_-]+(?:\/[A-Za-z0-9_-]+)*$/.test(x)
const validNum=(n,min,max)=>Number.isSafeInteger(n)&&n>=min&&n<=max

export function parseOptions(args){
 const opts={names:[],cohorts:[],all:false,offset:0,limit:null,jobs:1},seen=new Set()
 for(let i=0;i<args.length;i++){
  const key=args[i],v=args[i+1]
  if(key==='--all'){assert.ok(!opts.all,'Repeated --all');opts.all=true;continue}
  assert.ok(['--name','--cohort','--mode','--offset','--limit','--jobs'].includes(key)&&v&&!v.startsWith('--'),usage)
  i++
  if(key==='--name'){opts.names.push(v);continue}
  if(key==='--cohort'){assert.ok(validCohort(v),'Specify a relative survey cohort directory');opts.cohorts.push(v);continue}
  assert.ok(!seen.has(key),'Repeated '+key);seen.add(key)
  if(key==='--mode'){opts.mode=v;continue}
  assert.match(v,/^(0|[1-9][0-9]*)$/)
  opts[key.slice(2)]=Number(v)
 }
 assert.ok(modes.includes(opts.mode),'Explicit audit --mode required: '+usage)
 assert.ok(Number(Boolean(opts.names.length))+Number(Boolean(opts.cohorts.length))+Number(opts.all)===1,'Choose exactly one source selection mode: '+usage)
 assert.ok(validNum(opts.offset,0,Number.MAX_SAFE_INTEGER)&&
  (opts.limit===null||validNum(opts.limit,1,Number.MAX_SAFE_INTEGER))&&validNum(opts.jobs,1,8),'Invalid offset, limit or jobs (1..8)')
 assert.ok(new Set(opts.names).size===opts.names.length&&new Set(opts.cohorts).size===opts.cohorts.length,'Repeated selection')
 assert.ok(!opts.all||opts.limit!==null,'--all requires an explicit --limit; use further offsets for additional pages')
 return opts
}

function select(options,ledger){
 const entries=exactEntries(ledger),names=options.names.length?[...options.names]:
  entries.filter(e=>options.all||options.cohorts.some(c=>pathIn(e,c))).map(e=>e.source)
 assert.ok(names.length,'No supplementary exact source selected')
 const sorted=[...new Set(names)].sort()
 const selected=sorted.slice(options.offset,options.limit===null?undefined:options.offset+options.limit)
 assert.ok(selected.length,'Offset exceeds selected sources')
 return {selected,total:sorted.length,nextOffset:options.offset+selected.length<sorted.length?options.offset+selected.length:null}
}

// Never trust a prior batch report, only actual current source and receipt
// bytes audited by the ordinary source-certificate loader. Different exact
// host aliases retain distinct provenance even if their portable PA proofs
// have identical byte-for-byte lineage. A hash collision alone cannot merge
// proof groups; compare the actual task, linked proof and replay text.
function addReceipt(groups,record){
 const {metadata:m,artifactText:t}=record,r=m.receipt
 const key=JSON.stringify([r.sha256.task,r.sha256.proof,r.sha256.replay,r.sha256.emit,r.peanis,...(m.composedProof?[m.composedProof.componentIndexPath,m.composedProof.formalDerivationPath]:[])])
 let group=groups.get(key)
 if(!group){
  group={key,sha256:r.sha256,peanis:r.peanis,...(r.receiptSchema?{receiptSchema:r.receiptSchema}:{}),text:{task:t.task,proof:t.proof,replay:t.replay,...(t.composition?{composition:t.composition}:{})},...(m.composedProof?{composedProof:m.composedProof}:{}),
   zeroAxiomDeclarations:r.zeroAxiomDeclarations,ordinaryExportPremise:r.ordinaryExportPremise,sources:[],locations:[]}
  groups.set(key,group)
 }else{
  assert.deepEqual(group.text,{task:t.task,proof:t.proof,replay:t.replay,...(t.composition?{composition:t.composition}:{})},'Receipt hashes matched but actual PA bytes differed');assert.deepEqual(group.composedProof,m.composedProof,'Conflicting formal composition')
  assert.deepEqual(group.zeroAxiomDeclarations,r.zeroAxiomDeclarations,'Conflicting replay audits for identical proof')
  assert.equal(group.ordinaryExportPremise,r.ordinaryExportPremise,'Conflicting export premises for identical proof')
 }
 const location={...paths(r),evidenceSHA256:sha(t.evidence)}
 if(!group.locations.some(p=>JSON.stringify(p)===JSON.stringify(location)))group.locations.push(location)
 group.sources.push(m.name)
 return {name:m.name,ok:true,receiptKey:key,location,host:{status:'recorded-evidence-audited',
  newKernelCheck:false,newFreshImportCheck:false,theorem:m.sourceMatch.theorem,normalized:m.sourceMatch.normalized,
  sourceTypeAxioms:m.sourceMatch.sourceTypeAxioms,savedTheoremAxioms:m.sourceMatch.savedTheoremAxioms,
  additionalPremises:m.sourceMatch.additionalPremises,exactEvidence:m.sourceMatch.evidence,...(m.composedProof?{composedProof:{componentCount:m.composedProof.componentCount,formalDerivation:m.composedProof.formalDerivation,terminalReceiptIsConditional:true}}:{})}}
}

async function freshCheck(group){
 if(group.composedProof)return replayComposedProof(group.composedProof,group.text.composition)
 const worker=prover([])
 try{
  const result=await worker.verify(JSON.parse(group.text.task),JSON.parse(group.text.proof),{receiptMode:group.receiptSchema?'checked':'legacy',...(group.receiptSchema?{checkerRevision:group.peanis}:{})})
  assert.ok(result.ok&&result.kernel&&result.summary.standalone,'Independent PA verification failed')
  assert.deepEqual(result.evidence.sha256,group.sha256,'Independent PA replay lineage differed')
  assert.equal(result.evidence.peanis,group.peanis,'Independent checker revision differed')
  assert.equal(result.evidence.receiptSchema,group.receiptSchema,'Independent receipt schema differed')
  assert.equal(result.taskText,group.text.task,'Independent task bytes differed')
  assert.equal(result.proofText,group.text.proof,'Independent proof bytes differed')
  assert.equal(result.src,group.text.replay,'Independent standalone replay bytes differed')
  assert.deepEqual(result.evidence.zeroAxiomDeclarations,group.zeroAxiomDeclarations)
  assert.equal(result.evidence.ordinaryExportPremise,group.ordinaryExportPremise)
  return {ok:true,newKernelCheck:true,newStandaloneCheck:true,arithmeticInterpretation:result.summary.arithmetic!==null}
 }finally{await worker.close()}
}
function isolatedCheck(group){
 return new Promise((resolve,reject)=>{
  const worker=new Worker(new URL(import.meta.url),{workerData:group,execArgv:[]})
  let reply
  worker.once('message',r=>{reply=r})
  worker.once('error',reject)
  worker.once('exit',code=>code===0&&reply?resolve(reply):reject(Error('PA audit worker exited '+code+' without a valid result')))
 })
}
const failure=e=>({ok:false,newKernelCheck:false,newStandaloneCheck:false,error:e.message??String(e)})

export async function audit(options){
 const ledgerText=read('sources/scope-evidence.json'),ledger=JSON.parse(ledgerText)
 assert.equal(ledger.mathlibRevision,revision);assert.equal(ledger.leanVersion,'4.33.1')
 const {selected,total,nextOffset}=select(options,ledger),sources=[],groups=new Map()
 const exact=exactEntries(ledger),allowed=new Set(exact.map(e=>e.source))
 const valid=selected.filter(name=>allowed.has(name));let batch=null
 // If any selected record fails the ordinary shared strict audit, fall back
 // to independent per-source error reporting without hiding a valid record.
 if(valid.length)try{batch=prepareSourceCertificateBatch(valid);assert.equal(batch.ledgerSHA256,sha(ledgerText),'Scope ledger changed before batch')}catch{batch=null}
 for(const name of selected){
  try{
   assert.ok(allowed.has(name),'Not an already exact supplementary source')
   const record=batch?batch.load(name):loadSourceCertificate(name)
   assert.equal(record.metadata.supplemental,true,'Canonical membership not included in supplementary audit')
   sources.push(addReceipt(groups,record))
  }catch(e){sources.push({name,ok:false,host:{status:'not-audited',newKernelCheck:false,newFreshImportCheck:false},error:e.message})}
 }
 const entries=[...groups.values()],receipts=new Array(entries.length)
 let next=0
 async function lane(){
  for(;;){
   const i=next++;if(i>=entries.length)return
   const {text,...group}=entries[i]
   let check={ok:true,newKernelCheck:false,newStandaloneCheck:false,status:'recorded-evidence-audited'}
   if(options.mode==='pa-replay')try{check=await isolatedCheck(entries[i])}catch(e){check=failure(e)}
   receipts[i]={...group,check}
  }
 }
 await Promise.all(Array.from({length:Math.min(options.jobs,entries.length)},lane))
 assert.equal(sha(read('sources/scope-evidence.json')),sha(ledgerText),'Scope ledger changed during audit; rerun on a stable revision')
 const ok=sources.every(s=>s.ok)&&receipts.every(r=>r.check.ok)
 return {ok,schema:'peanlib-supplementary-certificate-audit-v1',mode:options.mode,peanis:pin,lean:'4.33.1',
  checkerRevisions:[...new Set(receipts.map(r=>r.peanis))].sort(),
  mathlibRevision:revision,scopeLedgerSHA256:sha(ledgerText),noProgressMutation:true,newExactSourceChecks:0,
  selection:{...options,total,nextOffset},counts:{selectedSources:selected.length,recordedSourceAudits:sources.filter(s=>s.ok).length,
    uniquePAProofs:receipts.length,distinctReceiptPaths:receipts.reduce((n,r)=>n+r.locations.length,0),
    composedProofGroups:receipts.filter(r=>r.composedProof).length,componentReceiptCount:receipts.reduce((n,r)=>n+(r.composedProof?.componentCount??1),0),newPassedPAReplays:receipts.filter(r=>r.check.newStandaloneCheck).length,failedSources:sources.filter(s=>!s.ok).length,
    failedPAProofs:receipts.filter(r=>!r.check.ok).length},sources,receipts}
}

if(!isMainThread){
 try{parentPort.postMessage(await freshCheck(workerData))}
 catch(e){parentPort.postMessage(failure(e))}
}else if(process.argv[1]&&resolve(process.argv[1])===fileURLToPath(import.meta.url)){
 try{
  const result=await audit(parseOptions(process.argv.slice(2)))
  process.stdout.write(line(result));if(!result.ok)process.exitCode=1
 }catch(e){process.stderr.write(line({ok:false,error:e.message}));process.exitCode=2}
}
