import '../tools/proofs.mjs'
import {entries,vars,add,mul,eq,neg,impl,conj,every,both,lemma,request,use,mp,sym} from '../tools/calculus.mjs'
import {refl,posSucc,change,ne} from '../tools/order.mjs'
import {division as D} from '../tools/graphs.mjs'
import {sameQ,sameR} from '../tools/division.mjs'
import {entry as E} from '../tools/sequence.mjs'
import {sameEntry} from '../tools/entry.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
const[a,b,x,y,u,v,c,d]=vars('first second firstValue secondValue firstOther secondOther code stride')
const even=x=>mul(2,x),odd=x=>add(mul(2,x),1)
const evenD=x=>both(posSucc(1),'ring'),oddD=x=>both(refl(2),'ring')
lemma('scope_x_signed_even',[a,b],[eq(even(a),even(b))],eq(a,b),sameQ(even(a),2,a,0,b,0,evenD(a),change(t=>D(t,2,b,0),even(b),even(a),sym(),evenD(b))))
lemma('scope_x_signed_odd',[a,b],[eq(odd(a),odd(b))],eq(a,b),sameQ(odd(a),2,a,1,b,1,oddD(a),change(t=>D(t,2,b,1),odd(b),odd(a),sym(),oddD(b))))
const dis= sameR(even(a),2,a,0,b,1,evenD(a),change(t=>D(t,2,b,1),odd(b),even(a),sym(),oddD(b)))
lemma('scope_x_signed_disjoint',[a,b],[eq(even(a),odd(b))], 'bot',mp(eq(0,1),ne(0,1,posSucc(0)),dis))
lemma('scope_x_pair_project',[c,d,x,y,u,v],[E(c,d,0,x),E(c,d,1,y),E(c,d,0,u),E(c,d,1,v)],conj(eq(x,u),eq(y,v)),both(sameEntry(c,d,0,x,u),sameEntry(c,d,1,y,v)))
const ids=['beta_append','scope_x_signed_even','scope_x_signed_odd','scope_x_signed_disjoint','scope_x_pair_project']
const F=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
function pack(ps){return ps.length===1?ps[0]:both(ps[0],pack(ps.slice(1)))}
const id='scope_lucas_x_project';lemma(id,[],[],conj(...ids.map(F)),pack(ids.map(x=>use(x))))
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);if(!result.ok){console.log(JSON.stringify(result.trial.issues.map(({reason,path,goal})=>({reason,path,goal}))));process.exitCode=1}else{const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
