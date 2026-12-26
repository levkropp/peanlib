import {prover,saveResult,installReplayArtifacts} from './tools/prover.mjs'
import {readFileSync} from 'node:fs'
import {resolve} from 'node:path'
const rows=JSON.parse(readFileSync(new URL('pa.json',import.meta.url),'utf8'))
const r=rows.find(x=>x[0]==='gcd_scale')
const task=['pa',r[1],'?'],proof=['pa',r[1],['use','gcd_scale']]
const p=prover(rows)
try{
 const res=await p.verify(task,proof,{retainArtifacts:true,receiptMode:'legacy'})
 if(!res.ok||!res.kernel)throw Error(JSON.stringify(res))
 const dst=resolve(new URL('.work/gcd-scale-verified',import.meta.url).pathname)
 saveResult(res,dst);installReplayArtifacts(res,dst)
 console.log(JSON.stringify(res.summary))
}finally{await p.close()}
