import '../tools/proofs.mjs'
import {entries,vars,add,mul,eq,conj,every,lemma,pack,use,request} from '../tools/calculus.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {readFileSync} from 'node:fs'
import {resolve} from 'node:path'
const plan=JSON.parse(readFileSync(process.argv[2],'utf8')),dest=resolve(process.argv[3])
const names=[]
function variables(e,arr=[]){if(e[0]==='v'){if(!arr.includes(e[1]))arr.push(e[1])}else if(e[0]!=='c')for(const s of e.slice(1))variables(s,arr);return arr}
function code(e,map){
 const tag=e[0]
 if(tag==='v')return map.get(e[1])
 if(tag==='c')return e[1]>=0?[e[1],0]:[0,-e[1]]
 const [a,b]=code(e[1],map)
 if(tag==='neg')return [b,a]
 const [c,d]=code(e[2],map)
 if(tag==='add')return [add(a,c),add(b,d)]
 if(tag==='sub')return [add(a,d),add(b,c)]
 if(tag==='mul')return [add(mul(a,c),mul(b,d)),add(mul(b,c),mul(a,d))]
 throw Error('unknown AST '+tag)
}
for(let i=0;i<plan.claims.length;i++){
 const [l,r]=plan.claims[i],vs=variables(r,variables(l)),ns=vs.length?vars(vs.flatMap((_,i)=>['p'+i,'n'+i]).join(' ')):[],map=new Map(vs.map((x,i)=>[x,[ns[2*i],ns[2*i+1]]]))
 const [a,b]=code(l,map),[c,d]=code(r,map),name='quad_'+plan.batch+'_'+i
 lemma(name,ns,[],eq(add(a,d),add(b,c)),'ring');names.push(name)
}
const forms=names.map(n=>{const e=entries.get(n);return every(e.xs,e.goal)})
const id='scope_quad_'+plan.batch+'_bundle'
lemma(id,[],[],conj(...forms),pack(...names.map(n=>use(n))))
const proof=request(id),task=['pa',proof[1],'?']
console.log('batch',plan.batch,'claims',names.length,'proof bytes',JSON.stringify(proof).length)
const worker=prover([])
try{
 const t=Date.now(),r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'})
 if(!r.ok){console.log(JSON.stringify(r.trial.issues.map(i=>({reason:i.reason,path:i.path,claim:i.claim,goal:i.goal}))));process.exitCode=1}
 else{saveResult(r,dest);console.log('checked',plan.batch,Date.now()-t,'ms',r.evidence.receiptSchema,r.evidence.peanis)}
}finally{await worker.close()}
