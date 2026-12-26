import '../../../tools/proofs.mjs'
import {entries,request} from '../../../tools/calculus.mjs'
import {prover,saveResult} from '../../../tools/prover.mjs'
import {sha,line} from '../../../tools/environment.mjs'
import {mkdirSync} from 'node:fs';import {join,resolve} from 'node:path'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,
  intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,
  via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr} from '../../../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,
  ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,
  posSucc,posPred,posMul} from '../../../tools/order.mjs'
import {entry as E} from '../../../tools/sequence.mjs'
const val=(i,x,y)=>mul(s(i),add(x,y))
const F=(n,z)=>{const [a,b,i,x,y]=vars('dc ds di dx dy');return exists([a,b],conj(E(a,b,0,1),E(a,b,1,0),every([i,x,y],impl(lt(s(i),n),E(a,b,i,x),E(a,b,s(i),y),E(a,b,s(s(i)),val(i,x,y)))),E(a,b,n,z)))}
import {cells,either,divides as dvd} from '../../../tools/sequence.mjs'
import {readEntry,sameEntry} from '../../../tools/entry.mjs'
import {appendCode,copyEntry} from '../../../tools/append.mjs'
import {readBack} from '../../../tools/tabulate.mjs'
import {pos,iff,forward,reverse,contradict} from '../../../tools/divisibility.mjs'
import {subEq,subZero} from '../../../tools/truncated.mjs'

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


import {division as Div} from '../../../tools/graphs.mjs'
import {addCan} from '../../../tools/divisibility.mjs'
const enVal=(i,x,y)=>add(mul(s(i),x),mul(s(i),y))
const Enum=(n,z)=>{const[a,b,i,x,y]=vars('enumCode enumStride enumIndex enumLeft enumRight');return exists([a,b],conj(E(a,b,0,1),E(a,b,1,0),every([i,x,y],impl(lt(s(i),n),E(a,b,i,x),E(a,b,s(i),y),E(a,b,s(s(i)),enVal(i,x,y)))),E(a,b,n,z)))}
const enumRule=(S,n)=>{const[i,x,y]=vars('enumStepIndex enumStepL enumStepR');return every([i,x,y],impl(lt(s(i),n),S(i,x),S(s(i),y),S(s(s(i)),enVal(i,x,y))))}
const eParts=(S,n,z)=>[S(0,1),S(1,0),enumRule(S,n),S(n,z)]
const toEnum=gens([i,u,w],intros(3,change(t=>S(s(s(i)),t),val(i,u,w),enVal(i,u,w),'ring',applyAt(n,i,u,w))))
lemma('derange_enum_of_graph',[n,z],[F(n,z)],Enum(n,z),open(n,z,witnesses([a,b],pack('hyp','hyp',toEnum,'hyp'))))
const fromEnum=gens([i,u,w],intros(3,change(t=>S(s(s(i)),t),enVal(i,u,w),val(i,u,w),'ring',invoke([j,p,q],[lt(s(j),n),S(j,p),S(s(j),q)],S(s(s(j)),enVal(j,p,q)),[i,u,w]))))
lemma('derange_graph_of_enum',[n,z],[Enum(n,z)],F(n,z),obtainAll([a,b],conj(...eParts(S,n,z)),'hyp',unpack(eParts(S,n,z),'hyp',witnesses([a,b],pack('hyp','hyp',fromEnum,'hyp')))))
lemma('derange_enum_total',[],[],all(n,ex(z,Enum(n,z))),gen(n,readFib(n,z,witness(z,apply('derange_enum_of_graph',[n,z])))))
lemma('derange_enum_equal',[n,x,y],[Enum(n,x),F(n,y)],eq(x,y),sameFib(n,x,y,apply('derange_graph_of_enum',[n,x]),'hyp'))
{
const [n,A,B,a,b,c,d,r,vv,t,q]=vars('choiceCount minusTwoSize minusOneSize partner localRank otherPartner otherRank globalRank sumRank offset quotient')
const S=add(A,B),T=add(mul(s(n),A),mul(s(n),B)),direct=mul(S,s(n)),rank=(a,v)=>add(mul(S,a),v)
const rkL=rank(a,b),rkR=rank(a,add(A,b))
const rankLow=convert(s(rank(a,vv)),mul(S,s(a)),add(s(vv),mul(S,a)),add(S,mul(S,a)),plus(s(vv),S,mul(S,a),mul(S,a),'hyp',refl(mul(S,a))))
const rankBound=ltLe(rank(a,vv),mul(S,s(a)),T,rankLow,change(t=>le(mul(S,s(a)),t),direct,T,'ring',times(S,S,s(a),s(n),refl(S),'hyp')))
lemma('derange_rank_bound',[n,A,B,a,vv],[lt(a,s(n)),lt(vv,S)],lt(rank(a,vv),T),rankBound)
const vL=ltLe(b,A,S,'hyp',witness(B))
const vR=convert(s(add(A,b)),S,add(s(b),A),add(B,A),plus(s(b),B,A,A,'hyp',refl(A)))
lemma('derange_rank_left',[n,A,B,a,b],[lt(a,s(n)),lt(b,A)],lt(rkL,T),apply('derange_rank_bound',[n,A,B,a,b],['hyp',vL]))
lemma('derange_rank_right',[n,A,B,a,b],[lt(a,s(n)),lt(b,B)],lt(rkR,T),apply('derange_rank_bound',[n,A,B,a,add(A,b)],['hyp',vR]))
const splitA=(()=>{const [a,b]=vars('rankPartner rankChild');return exists([a,b],either(conj(lt(a,s(n)),lt(b,A),eq(r,rank(a,b))),conj(lt(a,s(n)),lt(b,B),eq(r,rank(a,add(A,b))))))})()
// A zero radix would make the entire finite union empty.
const noZero=intro(have(eq(S,0),eqLE(S,0,'hyp',zero(S)),absurd(conflict(r,0,change(t=>lt(r,t),T,0,via(direct,'ring',rw(S,0,'hyp')),'hyp'),zero(r)))))
const radixPos=notLe(S,0,noZero)
const aLt=notLe(s(n),a,intro(conflict(r,T,'hyp',trans(T,mul(S,a),r,change(t=>le(t,mul(S,a)),direct,T,'ring',times(S,S,s(n),a,refl(S),'hyp')),witness(vv)))))
const remBound=left(eq(rank(a,vv),r),'hyp')
const leftChoice=witnesses([a,vv],intro(absurd(mp(conj(lt(a,s(n)),lt(vv,A),eq(r,rank(a,vv))),'hyp',pack(aLt,'hyp',sym())))))
const rEq=via(rank(a,vv),sym(),rw(vv,add(A,b),sym()))
const bBound=cancelLt(b,B,A,convert(s(add(b,A)),add(B,A),s(vv),S,'hyp',via(s(add(A,b)),'ring',congr(t,s(t),add(A,b),vv,'hyp')),'ring'))
const rightChoice=obtain(b,eq(add(A,b),vv),notLt(vv,A),witnesses([a,b],intro(pack(aLt,bBound,rEq))))
const unpackDiv=unpack([lt(vv,S),eq(rank(a,vv),r)],'hyp',cases(splitA,lt(vv,A),leftChoice,rightChoice))
lemma('derange_rank_total',[n,A,B,r],[lt(r,T)],splitA,obtainAll([a,vv],Div(r,S,a,vv),apply('division_total',[r,S],[radixPos]),unpackDiv))
const rankU=apply('division_unique',[rank(a,b),S,a,b,c,d],[both('hyp','rfl'),both('hyp',sym())])
lemma('derange_rank_unique',[A,B,a,b,c,d],[lt(b,S),lt(d,S),eq(rank(a,b),rank(c,d))],and(eq(a,c),eq(b,d)),rankU)
}
const ids=['derange_total','derange_enum_total','derange_enum_equal','derange_rank_left','derange_rank_right','derange_rank_total','derange_rank_unique']
const full=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
const bundle='scope_derange_rank';lemma(bundle,[],[],conj(...ids.map(full)),pack(...ids.map(id=>use(id))))
const proof=request(bundle),task=[...proof.slice(0,2),'?'],id='derange_rank_'+sha(line(task)).slice(0,16)
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const res=await worker.verify(task,proof);if(!res.ok){console.log(JSON.stringify(res.trial.issues.map(({reason,path,goal})=>({reason,path,goal}))));process.exitCode=1}else{saveResult(res,join(out,id));console.log(id)}}finally{await worker.close()}
