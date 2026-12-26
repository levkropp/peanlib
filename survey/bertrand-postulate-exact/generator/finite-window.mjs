import '../../tools/proofs.mjs'
import {vars,add,mul,eq,le,lt,neg,imp,ex,conj,intros,gen,intro,witness,apply,use,lemma,request,mp,have,cases,pack,sym} from '../../tools/calculus.mjs'
import {divides as dvd,prime as Pr} from '../../tools/sequence.mjs'
import {refl,change,eqLE,conflict,notLe,convert,times} from '../../tools/order.mjs'
import {dvdLE,pos} from '../../tools/divisibility.mjs'
import {factorLeft} from '../../tools/scaling.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
import {here} from '../../tools/environment.mjs'
import assert from 'node:assert/strict'
import {bin,closedEq} from './bertrand-binary-arith.mjs'
const num=n=>n<=11?n:bin(n)
const cw=(x,y,g)=>witness(num(g),closedEq(add(x,num(g)),y))
const [d,n,p]=vars('trial divisor n prime')
const chain=[521,263,137,71,37,19,11,7,5,3,2]
for(const prime of chain){
 if(prime<=11)continue
 const P=num(prime), k=Math.floor(Math.sqrt(prime))
 const reject=i=>{
  const q=Math.floor(prime/i),r=prime%i; assert(r>0)
  const Q=num(q),prod=mul(i,Q)
  const pr=change(t=>dvd(t,P),d,i,'hyp','hyp')
  const dr=apply('dvd_remove_left',[i,prod,r],[factorLeft(i,Q),change(t=>dvd(i,t),P,add(prod,r),closedEq(P,add(prod,r)),pr)])
  return have(eq(d,i),eqLE(d,i),conflict(r,i,cw(['s',r],i,i-r-1),dvdLE(i,r,dr,['nz',r-1])))
 }
 const tree=(a,b)=>{
  if(a===b)return reject(a)
  const mid=Math.floor((a+b)/2)
  return cases('bot',le(d,mid),tree(a,mid),have(le(mid+1,d),notLe(d,mid),tree(mid+1,b)))
 }
 lemma('bertrand_prime_'+prime,[],[],Pr(P),apply('prime_of_no_small_divisor',[P,k],
  [cw(2,P,prime-2),cw(['s',P],mul(['s',k],['s',k]),(k+1)**2-prime-1),gen(d,intros(3,tree(2,k)))]))
}
const window=ex(p,conj(Pr(p),lt(n,p),le(p,mul(2,n))))
const primeProof=q=>q<=11?use({2:'nat_prime_two',3:'nat_prime_three',5:'nat_prime_five',7:'nat_prime_seven',11:'nat_prime_eleven'}[q]):use('bertrand_prime_'+q)
const cover=(i)=>{
 const q=chain[i],Q=num(q)
 if(q===2)return witness(2,pack(primeProof(2),'hyp',convert(2,mul(2,n),mul(2,1),mul(2,n),times(2,2,1,n,refl(2),'hyp'))))
 const next=chain[i+1],N=num(next)
 const lower=imp(lt(n,N),window)
 return apply('nat_exists_prime_lt_and_le_two_mul_succ',[n,N,Q],[primeProof(q),cw(Q,mul(2,N),2*next-q),intro(cover(i+1)),'hyp'])
}
lemma('scope_bertrand_finite_window',[n],[lt(0,n),lt(n,num(chain[0]))],window,cover(0))
export {window, num}
const id='scope_bertrand_finite_window',req=request(id),task=[req[0],req[1],'?'];if(!process.env.BERTRAND_WINDOW_LIB){if(process.env.DUMP_DIR){const fs=await import('node:fs');fs.mkdirSync(process.env.DUMP_DIR,{recursive:true});fs.writeFileSync(process.env.DUMP_DIR+'/task.json', JSON.stringify(task)+'\n');fs.writeFileSync(process.env.DUMP_DIR+'/proof.json', JSON.stringify(req)+'\n');process.exit(0)}if(process.env.BUILD_ONLY){console.log(id,JSON.stringify(task).length,JSON.stringify(req).length);process.exit(0)}const worker=prover([])
try{if(process.env.TRIAL_ONLY){const r=await worker.trials(task,[req[2]]);console.log(JSON.stringify(r.results?.[0]?.issues?.slice(0,8)),r.ok)}else{const r=await worker.verify(task,req);console.log(r.ok,r.kernel,JSON.stringify(r.trial?.issues?.slice(0,2)));if(r.ok&&r.kernel)saveResult(r,here('.work/bertrand-actual/graph-'+id))}}finally{await worker.close()}}
