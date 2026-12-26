import '../tools/proofs.mjs'
import {entries,vars,s,add,mul,eq,lt,le,neg,impl,conj,every,both,lemma,apply,use,request,sym,have,mp,intro,via,congr,obtain,witness,left,right,unpack} from '../tools/calculus.mjs'

import {division as D,remainder as R} from '../tools/graphs.mjs'
import {refl,zero,plus,times,weaken,change,ltLe,leLt,posSucc,strict,unsucc,notLt,eqLE,ne,conflict,fromEq,trans,cancel,cancelLt,prev} from '../tools/order.mjs'
import {residuesEqual} from '../tools/mod-order.mjs'
import {changeM} from '../tools/modular.mjs'
import {divides as dvd} from '../tools/sequence.mjs'
import {reverse,addCan} from '../tools/divisibility.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
const [m,n,i,j,k,r,d,x,y,z]=vars('rotateLen rotateN rotateI rotateJ rotateK rotateR rotateD rotateX rotateY rotateZ')
const f=id=>{const q=entries.get(id);return every(q.xs,impl(...q.hs,q.goal))}
function pack(ps){return ps.length===1?ps[0]:both(ps[0],pack(ps.slice(1)))}
lemma('scope_rotate_small',[n,m,r],[R(n,m,r),lt(n,m)],eq(r,n),apply('remainder_unique',[n,m,r,n],['hyp',apply('division_remainder',[n,m,0,n],[both('hyp','ring')])]))




const nr=apply('nat_mod_mod_eq',[n,m,r])
const cm=apply('nat_mod_eq_add_left',[m,r,n,i],[nr])
lemma('scope_rotate_index_reduce',[i,n,m,r,x,y],[R(n,m,r),R(add(i,n),m,x),R(add(i,r),m,y)],eq(x,y),sym(residuesEqual(m,add(i,r),add(i,n),y,x,cm,'hyp','hyp')))

lemma('scope_rotate_mod_idempotent',[n,m,r,x],[R(n,m,r),R(r,m,x)],eq(x,r),residuesEqual(m,r,n,x,r,nr,'hyp','hyp'))
const jLess=cancelLt(j,r,d,change(t=>lt(add(j,d),t),m,add(r,d),sym('hyp'),change(t=>lt(t,m),i,add(j,d),via(add(d,j),sym('hyp'),'ring'),'hyp')))
const jBound=ltLe(j,r,m,jLess,weaken(r,m,'hyp'))
const divWrap=apply('division_remainder',[add(i,r),m,1,j],[both(jBound,via(add(m,j),'ring',add(add(r,d),j),congr(z,add(z,j),m,add(r,d),sym('hyp')),add(j,add(r,d)),'ring',add(add(d,j),r),'ring',congr(z,add(z,r),add(d,j),i,'hyp')))])
lemma('scope_rotate_wrap',[m,r,d,i,j,x],[lt(i,m),lt(r,m),eq(add(r,d),m),eq(add(d,j),i),R(add(i,r),m,x)],eq(x,j),apply('remainder_unique',[add(i,r),m,x,j],['hyp',divWrap]))
const jm=apply('nat_mod_mod_eq',[add(i,j),m,r])
const composeM=changeM(m,add(r,n),add(i,add(n,j)),add(r,n),add(add(i,j),n),apply('nat_mod_eq_add_right',[m,r,add(i,j),n],[jm]))
lemma('scope_rotate_composition',[m,i,n,j,r,x,y],[R(add(i,j),m,r),R(add(r,n),m,x),R(add(i,add(n,j)),m,y)],eq(x,y),residuesEqual(m,add(r,n),add(i,add(n,j)),x,y,composeM,'hyp','hyp'))
lemma('scope_rotate_length_partition',[m,r,d],[eq(add(r,d),m)],eq(add(d,r),m),via(add(r,d),'ring','hyp'))
lemma('scope_rotate_multiple',[m,k,x],[R(mul(m,k),m,x)],eq(x,0),reverse(eq(x,0),dvd(m,mul(m,k)),apply('remainder_eq_zero_iff_dvd',[mul(m,k),m,x]),witness(k,'rfl')))
const invM=changeM(m,add(n,d),m,add(n,d),add(r,d),apply('nat_mod_eq_add_right',[m,n,r,d],[apply('nat_mod_eq_symm',[m,r,n],[nr])]),'ring','hyp')
const zeroR=apply('remainder_unique',[m,m,x,0]) // use residue with constructed R(m,m,0)
const modR=have(dvd(m,m),witness(1,'ring'),obtain(y,R(m,m,y),use('remainder_total',m,m),have(eq(y,0),reverse(eq(y,0),dvd(m,m),apply('remainder_eq_zero_iff_dvd',[m,m,y]),'hyp'),via(y,residuesEqual(m,add(n,d),m,x,y,invM,'hyp','hyp'),'hyp'))))
lemma('scope_rotate_inverse',[m,n,r,d,x],[R(n,m,r),eq(add(r,d),m),R(add(n,d),m,x)],eq(x,0),modR)
const [t]=vars('cyclicTailLength')
lemma('scope_cyclic_count',[m,t,d],[eq(t,s(m)),eq(s(d),t)],eq(d,m),addCan(d,m,1,via(s(d),'ring',t,'hyp',s(m),'hyp','ring')))
const ids=['scope_rotate_small','scope_rotate_index_reduce','scope_rotate_mod_idempotent','scope_rotate_wrap','scope_rotate_composition','scope_rotate_length_partition','scope_rotate_multiple','scope_rotate_inverse','scope_cyclic_count']
const id='scope_list_cyclic_permutations';lemma(id,[],[],conj(...ids.map(f)),pack(ids.map(x=>use(x))))
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);if(!result.ok){console.log(JSON.stringify(result.trial.issues.map(({reason,path,goal})=>({reason,path,goal}))));process.exitCode=1}else{const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
