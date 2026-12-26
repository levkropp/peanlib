import '../tools/proofs.mjs'
import {entries,vars,add,mul,eq,lt,impl,conj,every,both,lemma,apply,use,request,sym} from '../tools/calculus.mjs'
import {division as D,remainder as R} from '../tools/graphs.mjs'
import {residuesEqual} from '../tools/mod-order.mjs'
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
// Signed polynomial expressions, with actual natural coordinates for both signs.
const vars12=vars('p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5')
const atom=i=>[vars12[2*i],vars12[2*i+1]],lit=n=>[n,0]
const plus=(a,b)=>[add(a[0],b[0]),add(a[1],b[1])]
const times=(a,b)=>[add(mul(a[0],b[0]),mul(a[1],b[1])),add(mul(a[0],b[1]),mul(a[1],b[0]))]
const eqv=(a,b)=>eq(add(a[0],b[1]),add(a[1],b[0]))
const xadd=(a,b)=>[plus(a[0],b[0]),plus(a[1],b[1])]
const xmul=(a,b)=>[plus(times(a[0],b[0]),times(times(lit(3),a[1]),b[1])),plus(times(a[0],b[1]),times(a[1],b[0]))]
const xone=[lit(1),lit(0)],alpha=[lit(0),lit(1)],omega=[lit(2),lit(1)]
const xs=[atom(0),atom(1)],ys=[atom(2),atom(3)],zs=[atom(4),atom(5)]
function identity(name,left,right,vs){lemma('scope_ll_x_'+name,vs,[],conj(eqv(left[0],right[0]),eqv(left[1],right[1])),both('ring','ring'))}
identity('left_distrib',xmul(xs,xadd(ys,zs)),xadd(xmul(xs,ys),xmul(xs,zs)),vars12)
identity('right_distrib',xmul(xadd(xs,ys),zs),xadd(xmul(xs,zs),xmul(ys,zs)),vars12)
identity('alpha_sq',xmul(xmul(xone,alpha),alpha),[lit(3),lit(0)],[])
const a1=xadd(xone,alpha)
identity('one_add_alpha_sq',xmul(xmul(xone,a1),a1),xmul([lit(2),lit(0)],omega),[])
const ids=['scope_ll_x_add_reduce','scope_ll_x_mul_reduce','scope_ll_x_small_rem','scope_ll_x_left_distrib','scope_ll_x_right_distrib','scope_ll_x_alpha_sq','scope_ll_x_one_add_alpha_sq']
const F=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
function pack(ps){return ps.length===1?ps[0]:both(ps[0],pack(ps.slice(1)))}
const id='scope_lucas_x_polynomial';lemma(id,[],[],conj(...ids.map(F)),pack(ids.map(x=>use(x))))
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);if(!result.ok){console.log(JSON.stringify(result.trial.issues.map(({reason,path,goal})=>({reason,path,goal}))));process.exitCode=1}else{const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
