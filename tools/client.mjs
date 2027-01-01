import assert from 'node:assert/strict'
import {isDeepStrictEqual as same} from 'node:util'
import {rewritePlan} from './rewrite.mjs'
import {tools,resources} from '../mcp/contract.mjs'
import {json,read,line} from './environment.mjs'
import {refreshLibrary,specialize,formula} from './library.mjs'
import {inventory,status,lookup} from './progress.mjs'
import {paths,receipt} from './records.mjs'
import {pinDraft,pinTask} from './validate.mjs'
import {linearScript} from './linear.mjs'
import {compileModule} from './module.mjs'
import {prover} from './prover.mjs'
import {sourceCertificate,verifySourceCertificate} from './source-certificate.mjs'

function validateField(k,x,p){
  if(p.type==='object'){
    assert.ok(x&&typeof x==='object'&&!Array.isArray(x),'Expected an object of named arguments')
    for(const key of p.required)assert.ok(Object.hasOwn(x,key),'Missing '+key)
    for(const [key,item] of Object.entries(x)){
      assert.ok(Object.hasOwn(p.properties,key),'Unexpected argument '+key)
      validateField(key,item,p.properties[key])
    }
  }
  if(p.type==='array'){
    assert.ok(Array.isArray(x)&&x.length>=(p.minItems??0)&&x.length<=(p.maxItems??Infinity),'Invalid '+k)
    if(p.items)for(const item of x)validateField(k,item,p.items)
  }
  if(p.type==='string')assert.ok(typeof x==='string'&&x.length>=(p.minLength??0),'Invalid '+k)
  if(Array.isArray(p.type))assert.ok(p.type.includes(Array.isArray(x)?'array':typeof x),'Invalid '+k)
  if(p.type==='integer')assert.ok(Number.isSafeInteger(x)&&x>=(p.minimum??0)&&x<=(p.maximum??Infinity),'Invalid '+k)
  if(p.enum)assert.ok(p.enum.includes(x),'Unknown value for '+k)
}

export function validate(name,args){
  const tool=tools.find(t=>t.name===name)
  assert.ok(tool,'Unknown Peanlib tool')
  validateField(name,args,tool.inputSchema)
}

const norm=s=>s.toLowerCase().replace(/[._/\s-]+/g,' ').trim()
export function client(){
  let cache,data,service,searchIndex
  const library=()=>cache??=refreshLibrary()
  const progress=()=>data??=inventory()
  const engine=()=>service??=prover(library().rows)
  function search({query='',kind='all',offset=0,limit=20}){
    if(!searchIndex){
      const lemmas=library().index.names.map(({name,parameters,depends})=>({name,kind:'lemma',parameters,depends}))
      const predicates=json('formulas.json').definitions.map(({name,parameters})=>({name,kind:'predicate',parameters}))
      const survey=progress()
      const targets=new Map([...survey.all.values()].map(({name,path,line})=>{
        const id=survey.compared.get(name)?.id
        return [name,{name,kind:'mathlib',state:id?'verified':'open',path,line,id,
          counterpart:survey.translated.get(name),sourceCertificate:Boolean(id),canonicalLemma:Boolean(id)}]
      }))
      // Exact supplementary records are discoverable by source name but
      // never add a canonical reusable lemma ID. Pending receipts remain
      // explicitly open; they are PA-backed, not exact source ports.
      for(const r of survey.supplemental.exact)targets.set(r.name,{name:r.name,kind:'mathlib',state:'verified',path:r.path,line:r.line,
        supplemental:true,canonicalLemma:false,sourceCertificate:true,receiptState:'exact'})
      for(const r of survey.supplemental.pending)targets.set(r.name,{name:r.name,kind:'mathlib',state:'open',path:r.path,line:r.line,
        supplemental:true,canonicalLemma:false,sourceCertificate:false,receiptState:'awaiting-match'})
      for(const r of survey.semantic??[]){
        const existing=targets.get(r.name)
        targets.set(r.name,{...(existing??{name:r.name,kind:'mathlib',state:'semantic-equivalent',path:r.path,line:r.line,sourceCertificate:false,canonicalLemma:false,receiptState:'semantic-equivalence-only'}),semanticEquivalence:true,countsTowardExactCoverage:false})
      }
      searchIndex=[...lemmas,...predicates,...targets.values()].map(r=>({r,key:norm(r.name),
        text:norm([r.name,r.path,r.id,r.counterpart,...r.parameters??[],...r.depends??[]].join(' '))}))
    }
    const q=norm(query)
    const hits=searchIndex.filter(({r,text})=>(kind==='all'||kind===r.kind||kind===r.state||
      kind==='semantic'&&r.semanticEquivalence||kind==='supplementary'&&r.supplemental||kind==='counterpart'&&(r.counterpart||r.receiptState==='awaiting-match')||kind==='unproved'&&r.state==='open'&&!r.counterpart&&r.receiptState!=='awaiting-match')&&text.includes(q))
    const rank=x=>x.key===q?0:x.key.startsWith(q)?1:x.key.includes(q)?2:3
    hits.sort((a,b)=>rank(a)-rank(b)||a.key.localeCompare(b.key,'en'))
    return {ok:true,theory:'pa',total:hits.length,offset,limit,
      results:hits.slice(offset,offset+limit).map(({r})=>r)}
  }
  async function linear(task,verificationOptions){
    pinTask(task)
    const candidate=linearScript(task[1])
    if(!candidate.proof)return {ok:false,kernel:false,theory:'pa',...candidate}
    const draft=structuredClone(task)
    draft[2]=candidate.proof
    const output=await engine().verify(task,draft,verificationOptions)
    if(!output.ok)return {...output,status:'rejected',theory:'pa'}
    return {...output,draft}
  }
  async function rewrite(task,plan){
    const {draft,obligation,preview}=rewritePlan(library().rows,task,plan)
    if(preview){
      const {trial}=await engine().attempt(task,draft[2])
      // A preview is meaningful only if *all* other branches passed.
      // The linked library wrapper comes before the chain of mp nodes.
      const path=[2,2,...plan.steps.map(()=>3)]
      const issue=trial.issues?.[0]
      if(!trial.ok&&trial.issues?.length===1&&issue.reason==='hole'&&same(issue.path,path))
        return {ok:true,kernel:false,standalone:false,status:'preview',theory:'pa',obligation,draft}
      return {ok:false,kernel:false,standalone:false,status:'rejected',theory:'pa',trial,obligation}
    }
    const verified=await engine().verify(task,draft)
    if(!verified.ok)return {...verified,theory:'pa',status:'rejected',obligation}
    return {...verified,draft,obligation,status:'verified'}
  }
  async function call(name,args={}){
    validate(name,args)
    const {task,draft}=args
    switch(name){
      case 'peanlib_coverage':return {ok:true,...status(progress())}
      case 'peanlib_search':return search(args)
      case 'peanlib_lemma':{
        const row=library().index.names.find(x=>x.name===args.name)
        assert.ok(row,'Unknown PA lemma')
        const files=paths(row.name),r=receipt(row.name)
        return {ok:true,theory:'pa',...row,task:json(files.task),files,
          ordinaryExportPremise:r.ordinaryExportPremise,zeroAxiomDeclarations:r.zeroAxiomDeclarations,
          replaySHA256:r.sha256.replay}
      }
      case 'peanlib_specialize':return {ok:true,kernel:false,...specialize(library().rows,args.name,args.terms)}
      case 'peanlib_predicate':return {ok:true,kernel:false,...formula(args.name,args.terms)}
      case 'peanlib_mathlib':{
        const result=lookup(progress(),args.name)
        assert.ok(result,'No arithmetic translation for this name at the pinned revision')
        return {ok:true,theory:'pa',...result}
      }
      case 'peanlib_source_certificate':return sourceCertificate(args.name,args.artifacts)
      case 'peanlib_trials':return engine().trials(task,args.proofs)
      case 'peanlib_rewrite':{
        const {steps,proof,artifacts}=args
        const result=await rewrite(task,Object.hasOwn(args,'proof')?{steps,proof}:{steps})
        if(!result.ok||!result.kernel)return result
        const info={...result.summary,obligation:result.obligation,status:result.status}
        if(artifacts==='full')return {...info,draft:result.draft,source:result.src,
          submission:JSON.parse(result.proofText),arithmeticSource:result.arithmeticSource}
        if(artifacts==='draft')return {...info,draft:result.draft}
        return info
      }
      case 'peanlib_linear':{
        const output=await linear(task)
        if(!output.ok)return output
        if(args.artifacts==='full')return {...output.summary,draft:output.draft,
          submission:JSON.parse(output.proofText),source:output.src,arithmeticSource:output.arithmeticSource}
        if(args.artifacts==='draft')return {...output.summary,draft:output.draft}
        return output.summary
      }
      case 'peanlib_link':{
        pinDraft(task,draft)
        const r=await engine().attempt(task,draft[2])
        return r.ok?{ok:true,kernel:false,theory:'pa',submission:r.candidate,imports:r.trial.imports}:r
      }
      case 'peanlib_module':{
        assert.equal(task===undefined,draft===undefined,'Supply task and draft together')
        assert.ok(!args.linearTask||!task,'Supply either linearTask or a task and draft pair')
        assert.ok(!args.sourceName||(!task&&!args.linearTask&&!args.mathlib),'Source-certificate modules are PA-only; do not combine with draft, linearTask or mathlib view')
        const selected=args.sourceName?await verifySourceCertificate(args.sourceName):undefined
        // Compound modules inline the historical literal replay prelude.
        // Keep that separate assembler on its exact supported schema.
        const result=selected?.result??(args.linearTask?await linear(args.linearTask,{receiptMode:'legacy'}):task?await engine().verify(task,draft,{receiptMode:'legacy'}):undefined)
        if(result&&!result.ok)return result
        const names=args.names??[]
        // Canonical-only module exports use the same audited canonical inventory
        // as the direct CLI. A cached full inventory can be reused; a hybrid
        // source-certificate plus named selection still requires the full audit.
        // The module assembler continues to check each selected exact receipt,
        // build its standalone Lean proof, and independently re-import it.
        const survey=names.length||args.mathlib!==undefined?(data??(selected?progress():undefined)):undefined
        return compileModule(names,{result,survey,mathlib:args.mathlib,sourceCertificate:selected?.sourceCertificate})
      }
      case 'peanlib_verify':
      case 'peanlib_emit':{
        const output=await engine().verify(task,draft)
        if(!output.ok)return output
        if(name==='peanlib_emit')return {...output.summary,source:output.src,arithmeticSource:output.arithmeticSource,submission:JSON.parse(output.proofText)}
        return output.summary
      }
    }
    throw Error('Unknown Peanlib tool')
  }
  function resource(uri){
    const info=resources.find(r=>r.uri===uri)
    assert.ok(info,'Unknown resource')
    const text=uri==='peanlib://guide'?read('AGENTS.md'):
      uri==='peanlib://index'?line(library().index):
      uri==='peanlib://predicates'?read('formulas.json'):
      uri==='peanlib://example'?line({task:json('examples/twice.task.json'),draft:json('examples/twice.draft.json')}):
      line(status(progress()))
    return {uri,mimeType:info.mimeType,text}
  }
  return {call,resource,linear,rewrite,verify:(task,draft,verificationOptions)=>engine().verify(task,draft,verificationOptions),
    close:async()=>{if(service)await service.close()}}
}
