import '../tools/proofs.mjs'
import {entries,request} from '../tools/calculus.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {sha,line} from '../tools/environment.mjs'
import {mkdirSync} from 'node:fs';import {join,resolve} from 'node:path'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,
  intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,
  via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,
  ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,
  posSucc,posPred,posMul} from '../tools/order.mjs'
import {entry as E} from '../tools/sequence.mjs'
const val=(i,x,y)=>mul(s(i),add(x,y))
const F=(n,z)=>{const [a,b,i,x,y]=vars('dc ds di dx dy');return exists([a,b],conj(E(a,b,0,1),E(a,b,1,0),every([i,x,y],impl(lt(s(i),n),E(a,b,i,x),E(a,b,s(i),y),E(a,b,s(s(i)),val(i,x,y)))),E(a,b,n,z)))}
import {cells,either,divides as dvd} from '../tools/sequence.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {appendCode,copyEntry} from '../tools/append.mjs'
import {readBack} from '../tools/tabulate.mjs'
import {pos,iff,forward,reverse,contradict} from '../tools/divisibility.mjs'
import {subEq,subZero} from '../tools/truncated.mjs'

// Extend the beta table at i+2 from the two preceding entries.
// The same code always contains both 0 and 1, even when n = 0.
const [a,b,c,d,n,x,y,z,u,w,i,j,k,p,q,r,t,h,l,m]=vars(
  'code stride newCode newStride n left right result u w i j k p q r t h l m')
const S=cells(a,b),T=cells(c,d)
const next=(S,i,u,w)=>S(s(s(i)),val(i,u,w))
const pairs=(S,n)=>every([i,u,w],impl(lt(s(i),n),S(i,u),S(s(i),w),next(S,i,u,w)))
const fs=(S,n,z)=>[S(0,1),S(1,0),pairs(S,n),S(n,z)]
const open=(n,z,d,f='hyp')=>obtainAll([a,b],conj(...fs(S,n,z)),f,unpack(fs(S,n,z),'hyp',d))
const applyAt=(n,i,u,w,g,e,f)=>invoke([j,p,q],
  [lt(s(j),n),S(j,p),S(s(j),q)],next(S,j,p,q),[i,u,w],[g,e,f])
const prefix=(n,z,lim,e)=>witnesses([a,b],pack('hyp','hyp',gens([i,u,w],
  intros(3,applyAt(lim,i,u,w,ltLe(s(i),n,lim,'hyp',e)))),'hyp'))
const read=(n,x,d)=>obtain(x,S(n,x),readEntry(a,b,n),d)
const cell0=both(witness(0),witness(1)),cell1=both(witness(2),witness(1))
const base=(n,end,leq)=>witnesses([3,1],pack(cell0,cell1,
  gens([i,u,w],intros(3,absurd(conflict(s(i),n,'hyp',leq)))),end))
lemma('derange_start_zero',[],[],F(0,1),base(0,cell0,zero(s(i))))
lemma('derange_start_one',[],[],F(1,0),base(1,cell1,posSucc(i)))
lemma('nat_derange_zero',[z],[F(0,z)],eq(z,1),open(0,z,sameEntry(a,b,0,z,1)))
lemma('nat_derange_one',[z],[F(1,z)],eq(z,0),open(1,z,sameEntry(a,b,1,z,0)))
export const derangeZero=(z,h)=>apply('nat_derange_zero',[z],[h])
export const derangeOne=(z,h)=>apply('nat_derange_one',[z],[h])

const one=s(n),two=s(one)
const copy=(i,v,p,h)=>copyEntry(a,b,c,d,two,i,v,p,h)
const up=use('le_succ',n)
const atOld=ltLe(n,one,two,refl(one),use('le_succ',one))
const first=sameEntry(c,d,n,x,u,copy(n,x,atOld),change(t=>T(t,u),i,n,'hyp','hyp'))
const second=sameEntry(c,d,one,y,w,copy(one,y,refl(two)),change(t=>T(s(t),w),i,n,'hyp','hyp'))
const last=change(t=>next(T,t,u,w),n,i,sym(),change(t=>next(T,n,t,w),x,u,first,
  change(t=>next(T,n,x,t),y,w,second,'hyp')))
const onOld=readBack(a,b,c,d,two,i,u,'hyp',weaken(s(i),two))
const onNext=readBack(a,b,c,d,two,s(i),w)
const oldIndex=succLe(s(i),n,strict(i,n,unsucc(i,n,unsucc(s(i),one))))
const old=have(lt(s(i),one),oldIndex,copy(s(s(i)),val(i,u,w),succLe(s(s(i)),one),
  applyAt(one,i,u,w,'hyp',onOld,onNext)))
const extended=gens([i,u,w],intros(3,cases(next(T,i,u,w),eq(i,n),last,old)))
const table=witnesses([c,d],pack(copy(0,1,posSucc(one)),copy(1,0,succLe(1,one,posSucc(n))),extended,'hyp'))
const advance=witness(x,both(prefix(n,x,one,up),appendCode(a,b,two,val(n,x,y),c,d,table)))
lemma('derange_extend',[n,y],[F(one,y)],ex(x,and(F(n,x),F(two,val(n,x,y)))),
  open(one,y,read(n,x,advance)))
const firstStep=obtain(y,F(one,y),'hyp',obtain(x,and(F(n,x),F(two,val(n,x,y))),
  apply('derange_extend',[n,y]),witness(val(n,x,y),right(F(n,x)))))
lemma('derange_positive_total',[],[],all(n,ex(z,F(one,z))),
  induct(n,witness(0,use('derange_start_one')),firstStep))
lemma('derange_total',[],[],all(n,ex(z,F(n,z))),
  induct(n,witness(1,use('derange_start_zero')),use('derange_positive_total',n)))
export const readFib=(n,x,d)=>obtain(x,F(n,x),use('derange_total',n),d)

const peelParts=(n,z,x,y)=>[F(n,x),F(s(n),y),eq(z,val(n,x,y))]
const lastPair=sameEntry(a,b,two,z,val(n,x,y),'hyp',applyAt(two,n,x,y,refl(two)))
const getPair=read(n,x,read(one,y,witnesses([x,y],pack(prefix(n,x,two,weaken(n,two,atOld)),
  prefix(one,y,two,use('le_succ',one)),lastPair))))
lemma('derange_peel',[n,z],[F(two,z)],exists([x,y],conj(...peelParts(n,z,x,y))),open(two,z,getPair))
export const peelFib=(n,z,x,y,d,h)=>obtainAll([x,y],conj(...peelParts(n,z,x,y)),
  apply('derange_peel',[n,z],[h]),unpack(peelParts(n,z,x,y),'hyp',d))

const single=n=>every([k,h],impl(F(n,k),F(n,h),eq(k,h)))
const uniq=d=>gens([l,m],intros(2,d))
const index=invoke([p,q],[F(n,p),F(n,q)],eq(p,q),[x,u],[],left(single(one)))
const later=invoke([p,q],[F(one,p),F(one,q)],eq(p,q),[y,w],[],right(single(n)))
const bothSame=via(val(n,x,y),'hyp',val(n,u,w),rw(x,u,index,rw(y,w,later)),sym())
const after=uniq(peelFib(n,l,x,y,peelFib(n,m,u,w,bothSame)))
lemma('derange_unique_pair',[],[],all(n,and(single(n),single(one))),
  induct(n,both(uniq(via(1,derangeZero(l),sym(derangeZero(m)))),uniq(via(0,derangeOne(l),sym(derangeOne(m))))),
    both(right(single(n)),after)))
lemma('derange_unique',[n],[],single(n),left(single(one),use('derange_unique_pair',n)))
export const sameFib=(n,x,y,d,e)=>ap(use('derange_unique',n,x,y),[F(n,x),d],[F(n,y),e])
const extend=apply('derange_extend',[n,y])
const nextVal=change(t=>F(two,val(n,t,y)),u,x,sameFib(n,u,x,left(F(two,val(n,u,y)))),right(F(n,u)))
lemma('derange_step',[n,x,y],[F(n,x),F(one,y)],F(two,val(n,x,y)),
  obtain(u,and(F(n,u),F(two,val(n,u,y))),extend,nextVal))
export const derangeStep=(n,x,y,p,q)=>apply('derange_step',[n,x,y],[p,q])
lemma('derange_at_step',[n,x,y,z],[F(n,x),F(one,y),F(two,z)],eq(z,val(n,x,y)),
  sameFib(two,z,val(n,x,y),'hyp',derangeStep(n,x,y)))
export const derangeSum=(n,x,y,z,h,p,d)=>apply('derange_at_step',[n,x,y,z],[h,p,d])
export const setFib=(n,m,x,e,h='hyp')=>change(t=>F(t,x),n,m,e,h)
export const derangeValue=(n,x,y,e,h='hyp')=>change(t=>F(n,t),x,y,e,h)


const A=(n)=>{const [x,y]=vars('evenLeft evenRight');return every([x,y],impl(F(n,x),F(s(n),y),eq(mul(s(n),x),s(y))))}
const B=(n)=>{const [x,y]=vars('oddLeft oddRight');return every([x,y],impl(F(n,x),F(s(n),y),eq(y,s(mul(s(n),x)))))}
const av=(n,x,y,h,p,a)=>invoke([l,m],[F(n,l),F(s(n),m)],eq(mul(s(n),l),s(m)),[x,y],[h,p],a)
const bv=(n,x,y,h,p,b)=>invoke([l,m],[F(n,l),F(s(n),m)],eq(m,s(mul(s(n),l))),[x,y],[h,p],b)
const stepEQ=derangeSum(n,x,y,z,'hyp','hyp','hyp')
const evenEq=av(n,x,y,'hyp','hyp','hyp')
const oddEq=bv(n,x,y,'hyp','hyp','hyp')
const toOdd=via(val(n,x,y),stepEQ,add(mul(s(n),x),mul(s(n),y)),'ring',add(s(y),mul(s(n),y)),rw(mul(s(n),x),s(y),evenEq),'ring')
lemma('derange_even_to_odd',[n,y,z],[A(n),F(s(n),y),F(s(s(n)),z)],eq(z,s(mul(s(s(n)),y))),readFib(n,x,toOdd))
const toEven=sym(via(s(val(n,x,y)),rw(z,val(n,x,y),stepEQ),add(s(mul(s(n),x)),mul(s(n),y)),'ring',add(y,mul(s(n),y)),rw(s(mul(s(n),x)),y,sym(oddEq)),'ring'))
lemma('derange_odd_to_even',[n,y,z],[B(n),F(s(n),y),F(s(s(n)),z)],eq(mul(s(s(n)),y),s(z)),readFib(n,x,toEven))
const eToO=(n,p)=>{const [y,z]=vars('toOddY toOddZ');return gens([y,z],intros(2,apply('derange_even_to_odd',[n,y,z],[p])))}
const oToE=(n,p)=>{const [y,z]=vars('toEvenY toEvenZ');return gens([y,z],intros(2,apply('derange_odd_to_even',[n,y,z],[p])))}
const baseA=gens([l,m],intros(2,rw(l,1,derangeZero(l),rw(m,0,derangeOne(m),'ring'))))
const pairAt=(k)=>and(A(mul(2,k)),B(s(mul(2,k))))
const stepEven=change(t=>A(t),s(s(mul(2,k))),mul(2,s(k)),'ring',oToE(s(mul(2,k)),right(A(mul(2,k)))))
const stepOdd=eToO(mul(2,s(k)),stepEven)
lemma('derange_parity_pair',[],[],all(k,pairAt(k)),induct(k,both(change(t=>A(t),0,mul(2,0),'ring',baseA),eToO(mul(2,0),change(t=>A(t),0,mul(2,0),'ring',baseA))),both(stepEven,stepOdd)))
const ids=['derange_total','derange_parity_pair']
const full=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
const bundle='scope_derange_parity';lemma(bundle,[],[],conj(...ids.map(full)),pack(...ids.map(id=>use(id))))
const proof=request(bundle),task=[...proof.slice(0,2),'?'],id='derange_parity_'+sha(line(task)).slice(0,16)
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const res=await worker.verify(task,proof);if(!res.ok){console.log(JSON.stringify(res.trial.issues.map(({reason,path,goal})=>({reason,path,goal}))));process.exitCode=1}else{saveResult(res,join(out,id));console.log(id)}}finally{await worker.close()}
