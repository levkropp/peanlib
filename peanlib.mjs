#!/usr/bin/env node
// JSON on stdout. Any persistent result is written to a new directory.
import {readFileSync,writeFileSync} from 'node:fs'
import {client} from './tools/client.mjs'
import {parse} from './tools/validate.mjs'
import {saveResult} from './tools/prover.mjs'
import {line,pin} from './tools/environment.mjs'
import {tools,serverInfo} from './mcp/contract.mjs'

const [action='help',...args]=process.argv.slice(2)
const input=path=>parse(readFileSync(path==='-'?0:path,'utf8'))
const usage=['status','search QUERY [KIND]','show NAME','mathlib NAME','specialize NAME TERMS',
  'formula NAME TERMS','link TASK DRAFT [OUTPUT]','verify TASK DRAFT [NEW_DIRECTORY]',
  'emit TASK DRAFT','tools','call TOOL JSON_OR_DASH','version']
const api=client()
async function main(){
  const [a,b,c]=args
  const files=()=>({task:input(a),draft:input(b)})
  switch(action){
    case 'version':return {ok:true,...serverInfo,peanis:pin,theory:'pa',lean:'4.33.1'}
    case 'help':return {ok:true,commands:usage}
    case 'tools':return {ok:true,tools}
    case 'call':return api.call(a,b==='-'?input('-'):parse(b??'{}'))
    case 'status':return api.call('peanlib_coverage')
    case 'search':return api.call('peanlib_search',{query:a??'',kind:b??'all'})
    case 'show':return api.call('peanlib_lemma',{name:a})
    case 'mathlib':return api.call('peanlib_mathlib',{name:a})
    case 'specialize':return api.call('peanlib_specialize',{name:a,terms:parse(b??'[]')})
    case 'formula':return api.call('peanlib_predicate',{name:a,terms:parse(b??'[]')})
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
