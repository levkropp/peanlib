import '../tools/proofs.mjs'
import {entries,vars,add,mul,eq,lt,le,impl,conj,every,both,lemma,apply,use,request,sym,via,rw} from '../tools/calculus.mjs'
import {division as D,remainder as R,sub as S} from '../tools/graphs.mjs'
import {residuesEqual} from '../tools/mod-order.mjs'
import {posSucc} from '../tools/order.mjs'
import {subEq} from '../tools/truncated.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
const [m,a,b,x,y,u,v]=vars('modulus origA origB reducedA reducedB endA endB')
const ca=apply('nat_mod_mod_eq',[a,m,x]),cb=apply('nat_mod_mod_eq',[b,m,y])
for(const[op,name]of[[add,'add'],[mul,'mul']]){
 const h=apply('nat_mod_eq_'+name,[m,x,a,y,b],[ca,cb])
 lemma('scope_ll_x_'+name+'_reduce',[m,a,b,x,y,u,v],[R(a,m,x),R(b,m,y),R(op(a,b),m,u),R(op(x,y),m,v)],eq(u,v),sym(residuesEqual(m,op(x,y),op(a,b),v,u,h,'hyp','hyp')))
}
const small=apply('division_remainder',[a,m,0,a],[both('hyp','ring')])
lemma('scope_ll_x_small_rem',[a,m,x],[R(a,m,x),lt(a,m)],eq(x,a),apply('remainder_unique',[a,m,x,a],['hyp',small]))
const [q,d,r,s]=vars('modulus complement resultFst resultSnd')
const hq=subEq(q,1,d,(await import('../tools/order.mjs')).weaken(1,q,'hyp'),'hyp')
const e1=via(add(mul(3,add(1,d)),1),rw(q,add(1,d),sym(hq)),'ring')
const e2=via(mul(2,add(1,d)),rw(q,add(1,d),sym(hq)),'ring')
const r1=apply('division_remainder',[add(4,mul(3,d)),q,3,1],[both('hyp',e1)])
const r2=apply('division_remainder',[add(mul(2,d),2),q,2,0],[both((await import('../tools/order.mjs')).trans(1,2,q,posSucc(1),'hyp'),via(mul(q,2),'ring',e2))])
lemma('scope_ll_x_omega_inv',[q,d,r,s],[le(2,q),S(q,1,d),R(add(4,mul(3,d)),q,r),R(add(mul(2,d),2),q,s)],conj(eq(r,1),eq(s,0)),both(apply('remainder_unique',[add(4,mul(3,d)),q,r,1],['hyp',r1]),apply('remainder_unique',[add(mul(2,d),2),q,s,0],['hyp',r2])))
const ids=['scope_ll_x_add_reduce','scope_ll_x_mul_reduce','scope_ll_x_small_rem','scope_ll_x_omega_inv']
const F=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
function pack(ps){return ps.length===1?ps[0]:both(ps[0],pack(ps.slice(1)))}
const id='scope_lucas_x_inverse';lemma(id,[],[],conj(...ids.map(F)),pack(ids.map(x=>use(x))))
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);if(!result.ok){console.log(JSON.stringify(result.trial.issues.map(({reason,path,goal})=>({reason,path,goal}))));process.exitCode=1}else{const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
