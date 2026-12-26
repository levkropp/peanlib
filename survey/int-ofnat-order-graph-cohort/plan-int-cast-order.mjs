import {linearScript} from './tools/linear-search.mjs'
import {prover,saveResult,installReplayArtifacts} from './tools/prover.mjs'
import {readFileSync} from 'node:fs'
import {resolve} from 'node:path'
const rows=JSON.parse(readFileSync(new URL('pa.json',import.meta.url),'utf8'))
const a=['v',1],b=['v',0],l=['+',a,0],r=['+',0,b],
  rel=(o,x,y)=>[o,x,y], implication=(h,g)=>['all',['all',['imp',h,g]]]
const goals=['le','lt'].flatMap(o=>[implication(rel(o,a,b),rel(o,l,r)),implication(rel(o,l,r),rel(o,a,b))])
const proofs=goals.map(g=>{const s=linearScript(g);if(!s.proof)throw Error('linear proof missing '+JSON.stringify(g));return s.proof})
const fold=(verb,xs)=>xs.length===1?xs[0]:[verb,xs[0],fold(verb,xs.slice(1))]
const target=fold('and',goals),task=['pa',target,'?'],draft=['pa',target,fold('both',proofs)]
const p=prover(rows)
try{
 const res=await p.verify(task,draft,{retainArtifacts:true,receiptMode:'legacy'})
 if(!res.ok||!res.kernel)throw Error(JSON.stringify(res))
 const dst=resolve(new URL('.work/int-cast-order-verified',import.meta.url).pathname)
 saveResult(res,dst);installReplayArtifacts(res,dst)
 console.log(JSON.stringify(res.summary))
}finally{await p.close()}
