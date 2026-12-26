// Compact closed numeral equality proofs from ordinary PA bit identities.
// No reflection, new prover rule or numeric oracle is admitted: every proof
// resolves to registered arithmetic lemmas and Peanis validates it.
import '../../tools/proofs.mjs'
import {vars,v,s,add,mul,eq,congr,lemma,use,via,sym} from '../../tools/calculus.mjs'
import assert from 'node:assert/strict'
const [x,y,d,e,k]=vars('binary left right digit other replace')
const L='bertrand_binary_'
lemma(L+'add_expand',[x,y,d,e],[],eq(add(add(mul(2,x),d),add(mul(2,y),e)),add(mul(2,add(x,y)),add(d,e))),'ring')
lemma(L+'carry',[x],[],eq(add(mul(2,x),2),add(mul(2,add(x,1)),0)),'ring')
lemma(L+'mul_expand',[x,y,d],[],eq(mul(x,add(mul(2,y),d)),add(mul(2,mul(x,y)),mul(x,d))),'ring')
lemma(L+'succ_add',[x],[],eq(s(x),add(x,1)),'ring')
export const bin=n=>n<2?n:add(mul(2,bin(Math.floor(n/2))),n%2)
const exp=n=>add(mul(2,bin(Math.floor(n/2))),n%2)
const unfold=n=>n<2?'ring':'rfl'
const cache=new Map()
const named=(id,formula,body)=>{
 if(!cache.has(id)){lemma(L+id,[],[],formula,body);cache.set(id,true)}
 return use(L+id)
}
const add2=(a,b,c,d,p,q)=>applyCong('linear_add_congr',a,b,c,d,p,q)
const mul2=(a,b,c,d,p,q)=>via(mul(c,b),congr(k,mul(k,b),a,c,p),congr(k,mul(c,k),b,d,q))
const applyCong=(id,a,b,c,d,p,q)=>{
 // use explicit congruence to avoid dependence on solver registration.
 return via(add(c,b),congr(k,add(k,b),a,c,p),congr(k,add(c,k),b,d,q))
}
const normAdd=(a,b)=>{
 const id='sum_'+a+'_'+b
 if(cache.has(id))return use(L+id)
 if(!a)return use('zero_add',bin(b))
 if(!b)return use('add_zero',bin(a))
 const A=bin(a),B=bin(b),u=Math.floor(a/2),w=Math.floor(b/2),r=a%2,t=b%2,c=r+t,h=u+w
 const expanded=add(exp(a),exp(b))
 const aligned=add(mul(2,add(bin(u),bin(w))),add(r,t))
 const bits=add(mul(2,bin(h)),c)
 const p=via(expanded,add2(A,B,exp(a),exp(b),unfold(a),unfold(b)),
   aligned,use(L+'add_expand',bin(u),bin(w),r,t),
   bits,add2(mul(2,add(bin(u),bin(w))),add(r,t),mul(2,bin(h)),c,congr(k,mul(2,k),add(bin(u),bin(w)),bin(h),normAdd(u,w)),'ring'),
   ...(c<2?[sym(unfold(a+b))]:[
    add(mul(2,add(bin(h),1)),0),use(L+'carry',bin(h)),
    exp(a+b),add2(mul(2,add(bin(h),1)),0,mul(2,bin(h+1)),0,congr(k,mul(2,k),add(bin(h),1),bin(h+1),normAdd(h,1)),'rfl'),
    sym(unfold(a+b))]))
 return named(id,eq(add(A,B),bin(a+b)),p)
}
const normMul=(a,b)=>{
 const id='mul_'+a+'_'+b
 if(cache.has(id))return use(L+id)
 if(!b)return use('mul_zero',bin(a))
 if(!a)return use('zero_mul',bin(b))
 if(b===1)return use('mul_one',bin(a))
 const A=bin(a),B=bin(b),u=Math.floor(b/2),d=b%2,z=a*u,bd=a*d
 const doubled=mul(2,bin(z))
 const p=via(mul(A,exp(b)),congr(k,mul(A,k),B,exp(b),unfold(b)),
 add(mul(2,mul(A,bin(u))),mul(A,d)),use(L+'mul_expand',A,bin(u),d),
 add(doubled,bin(bd)),add2(mul(2,mul(A,bin(u))),mul(A,d),doubled,bin(bd),congr(k,mul(2,k),mul(A,bin(u)),bin(z),normMul(a,u)),use(d?'mul_one':'mul_zero',A)),
 add(bin(2*z),bin(bd)),add2(doubled,bin(bd),bin(2*z),bin(bd),z?sym(use('add_zero',doubled)):use('mul_zero',2),'rfl'),
 normAdd(2*z,bd))
 return named(id,eq(mul(A,B),bin(a*b)),p)
}
const lit=n=>{
 const id='literal_'+n
 if(n<2)return 'rfl'
 if(cache.has(id))return use(L+id)
 return named(id,eq(n,bin(n)),via(s(bin(n-1)),['congrS',lit(n-1)],add(bin(n-1),1),use(L+'succ_add',bin(n-1)),normAdd(n-1,1)))
}
const evalNorm=t=>{
 if(typeof t==='number'){assert(t<=255);return [t,lit(t)]}
 const [op,...args]=t
 if(op==='s'){
  const [a,p]=evalNorm(args[0])
  return [a+1,via(s(bin(a)),['congrS',p],add(bin(a),1),use(L+'succ_add',bin(a)),normAdd(a,1))]
 }
 const [[a,p],[b,q]]=args.map(evalNorm)
 assert(op==='+'||op==='*')
 return op==='+'?[a+b,via(add(bin(a),bin(b)),add2(args[0],args[1],bin(a),bin(b),p,q),normAdd(a,b))]:
 [a*b,via(mul(bin(a),bin(b)),mul2(args[0],args[1],bin(a),bin(b),p,q),normMul(a,b))]
}
export function closedEq(a,b){
 const [na,p]=evalNorm(a),[nb,q]=evalNorm(b)
 assert.equal(na,nb,'false closed equality')
 return via(bin(na),p,sym(q))
}
