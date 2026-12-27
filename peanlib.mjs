#!/usr/bin/env node
// JSON on stdout. Any persistent result is written to a new directory.
import {readFileSync,writeFileSync} from 'node:fs'
import {join} from 'node:path'
import {compileModule} from './tools/module.mjs'
import {names} from './tools/records.mjs'
import {client} from './tools/client.mjs'
import {parse} from './tools/validate.mjs'
import {saveResult} from './tools/prover.mjs'
import {line,pin,artifactStorage,readArtifactBytes} from './tools/environment.mjs'
import {writeExclusiveAtomic} from './tools/compressed-proof-codec.mjs'
import {tools,serverInfo} from './mcp/contract.mjs'
import {sourceCertificate,exportSourceCertificate,verifySourceCertificate} from './tools/source-certificate.mjs'
import {paSearch,importPA,paLink} from './tools/pa-reuse-entry.mjs'

const [action='help',...args]=process.argv.slice(2)
const input=path=>parse(path==='-'?readFileSync(0,'utf8'):artifactStorage.cliBytes(path).toString('utf8'))
const usage=['status','search QUERY [KIND]','show NAME','mathlib NAME','source-certificate NAME [--full | NEW_DIRECTORY]','specialize NAME TERMS',
  'formula NAME TERMS','linear TASK [NEW_DIRECTORY]','rewrite TASK PLAN [NEW_DIRECTORY]','link TASK DRAFT [OUTPUT]','verify TASK DRAFT [NEW_DIRECTORY]',
  'emit TASK DRAFT','module NEW_DIRECTORY [--peanis] [--mathlib [--lean-path]] [--draft TASK DRAFT | --linear TASK | --source-certificate NAME] [--all | NAME ...]',
  'unpack-artifact LOGICAL_PATH NEW_FILE',
  'pa-search QUERY [--research] [--limit N] [--offset N]','import-pa SOURCE_OR_TARGET NEW_DIRECTORY [--source NAME] [--target PA_TARGET_ID] [--local NAME] [--semantic PATH] [--new-proof-receipt legacy|checked] [--plan]','pa-link TASK DRAFT NEW_OUTPUT IMPORT_DIRECTORY ...','tools','call TOOL JSON_OR_DASH','version']
const api=client()
async function main(){
  const [a,b,c]=args
  const files=()=>({task:input(a),draft:input(b)})
  switch(action){
    case 'unpack-artifact':{if(args.length!==2||!artifactStorage.entry(a))throw Error('Expected a registered compressed logical artifact and a fresh output path');const raw=readArtifactBytes(a,artifactStorage.recordedProofSHA(a));writeExclusiveAtomic(b,raw);return {ok:true,path:a,output:b,sha256:artifactStorage.entry(a).rawSHA256,bytes:raw.length}}
    case 'pa-search':return paSearch(args)
    case 'import-pa':return importPA(args)
    case 'pa-link':return paLink(args)
    case 'version':return {ok:true,...serverInfo,peanis:pin,theory:'pa',lean:'4.33.1'}
    case 'help':return {ok:true,commands:usage}
    case 'tools':return {ok:true,tools}
    case 'call':return api.call(a,b==='-'?input('-'):parse(b??'{}'))
    case 'status':return api.call('peanlib_coverage')
    case 'search':return api.call('peanlib_search',{query:a??'',kind:b??'all'})
    case 'show':return api.call('peanlib_lemma',{name:a})
    case 'mathlib':return api.call('peanlib_mathlib',{name:a})
    case 'source-certificate':{
      if(args.length<1||args.length>2)throw Error('Expected exact source NAME [--full | NEW_DIRECTORY]')
      if(!b||b==='--full')return sourceCertificate(a,b==='--full'?'full':'summary')
      if(b.startsWith('--'))throw Error('Unknown source-certificate option '+b)
      return exportSourceCertificate(a,b)
    }
    case 'specialize':return api.call('peanlib_specialize',{name:a,terms:parse(b??'[]')})
    case 'formula':return api.call('peanlib_predicate',{name:a,terms:parse(b??'[]')})
    case 'module':{
      if(!a||a.startsWith('--'))throw Error('Expected a new output directory')
      let all=false,linked=false,mathlib=false,inherit=false,result,sourceName
      const ids=[]
      for(let i=1;i<args.length;i++){
        const arg=args[i]
        if(arg==='--peanis'&&!linked){linked=true;continue}
        if(arg==='--mathlib'&&!mathlib){mathlib=true;continue}
        if(arg==='--lean-path'&&!inherit){inherit=true;continue}
        if(arg==='--all'&&!all){all=true;continue}
        if(arg==='--source-certificate'&&!sourceName&&!result&&i+1<args.length&&!args[i+1].startsWith('--')){sourceName=args[++i];continue}
        if(arg==='--linear'&&!result&&!sourceName&&i+1<args.length){
          result=await api.linear(input(args[++i]),{receiptMode:'legacy'})
          if(!result.ok)return result
          continue
        }
        if(arg==='--draft'&&!result&&!sourceName&&i+2<args.length){
          result=await api.verify(input(args[++i]),input(args[++i]),{receiptMode:'legacy'})
          if(!result.ok)return result
          continue
        }
        if(arg.startsWith('--'))throw Error('Invalid or repeated module option '+arg)
        ids.push(arg)
      }
      if(all&&ids.length)throw Error('Choose either --all or individual lemma names')
      if(inherit&&!mathlib)throw Error('--lean-path requires --mathlib')
      if(sourceName&&mathlib)throw Error('--source-certificate produces a PA-only module; the archived exact host evidence remains separate')
      const selected=sourceName?await verifySourceCertificate(sourceName):undefined
      if(selected)result=selected.result
      return compileModule(all?names():ids,{directory:a,linked,result,mathlib:mathlib?(inherit?'lean-path':'lake'):undefined,sourceCertificate:selected?.sourceCertificate})
    }
    case 'rewrite':{
      if(args.length<2||args.length>3)throw Error('Expected TASK PLAN [NEW_DIRECTORY]')
      const plan=input(b)
      if(c&&!Object.hasOwn(plan,'proof'))throw Error('A preview cannot write a verified result')
      const result=await api.rewrite(input(a),plan)
      if(!result.ok||!result.kernel)return result
      const {draft,status,obligation}=result
      if(!c)return {...result.summary,draft,status,obligation}
      const saved=saveResult(result,c)
      for(const [file,value] of [['draft.json',draft],['plan.json',plan]]){
        writeFileSync(join(saved.directory,file),line(value),{flag:'wx'})
      }
      return {...saved,status,obligation}
    }
    case 'linear':{
      if(args.length<1||args.length>2)throw Error('Expected TASK [NEW_DIRECTORY]')
      const result=await api.linear(input(a))
      if(!result.ok)return result
      return b?saveResult(result,b):{...result.summary,draft:result.draft}
    }
    case 'link':{
      const result=await api.call('peanlib_link',files())
      if(!result.ok||!c)return result
      writeFileSync(c,line(result.submission),{flag:'wx'})
      return {ok:true,theory:'pa',kernel:false,file:c,imports:result.imports}
    }
    case 'verify':case 'emit':{
      if(args.length<2||args.length>(action==='emit'?2:3))throw Error('Expected TASK DRAFT'+(action==='verify'?' [NEW_DIRECTORY]':''))
      const {task,draft}=files()
      const result=await api.verify(task,draft)
      if(!result.ok)return result
      if(action==='emit')return result.src
      return c?saveResult(result,c):result.summary
    }
    default:throw Error('Unknown command. Use node peanlib.mjs help')
  }
}
try{
  const result=await main()
  if(result?.ok===false)process.exitCode=1
  process.stdout.write(typeof result==='string'?result:line(result))
}catch(e){
  process.exitCode=2
  process.stderr.write(line({ok:false,kernel:false,error:e.message}))
}finally{await api.close()}
