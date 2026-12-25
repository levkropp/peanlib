import '../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,both,pack,left,right,lemma,apply,use,request,witness,witnesses,via,sym,rw,cases,absurd,have,invoke,spec,induct,obtain,obtainAll,unpack,gap} from '../tools/calculus.mjs'
import {refl,zero,change,weaken,ltLe,succLe,posSucc,strict,unsucc,conflict,trans} from '../tools/order.mjs'
import {entry as E} from '../tools/sequence.mjs'
import {choose as C,fib as F} from '../tools/graphs.mjs'
import {readChoose,pascal} from '../tools/pascal.mjs'
import {fibStep} from '../tools/fibonacci.mjs'
import {addCan} from '../tools/divisibility.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {appendCode,copyEntry} from '../tools/append.mjs'
import {readBack} from '../tools/tabulate.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
const step=(n,a,b,L)=>{
  const [i,x,j,y]=vars('sumIndex prefix column coeff')
  return every([i,x,j,y],impl(lt(i,L),eq(add(i,j),n),E(a,b,i,x),C(i,j,y),E(a,b,s(i),add(x,y))))
}
const at=(n,a,b,L,i,x,j,y,ps=[],rule='hyp')=>{
  const [k,u,m,w]=vars('stepIndex stepPrefix stepColumn stepCoeff')
  return invoke([k,u,m,w],[lt(k,L),eq(add(k,m),n),E(a,b,k,u),C(k,m,w)],E(a,b,s(k),add(u,w)),[i,x,j,y],ps,rule)
}
const pieces=(n,L,z,a,b)=>[E(a,b,0,0),step(n,a,b,L),E(a,b,L,z)]
const S=(n,L,z)=>{const [a,b]=vars('sumCode sumStride');return exists([a,b],conj(...pieces(n,L,z,a,b)))}
{
const [n,L,e,a,b,c,d,i,u,j,w,x,j0,k]=vars('row length value code stride nextCode nextStride index prefix column coeff nextValue chosenColumn formalI')
const initial=both(witness(0),witness(0))
const base=intro(witness(0,witnesses([0,0],pack(initial,gens([i,u,j,w],intros(4,absurd(conflict(i,0,'hyp',zero(i))))),initial))))
const copy=(i,x,ps)=>copyEntry(a,b,c,d,s(L),i,x,...(ps||[]))
const exu=sameEntry(c,d,L,e,u,copy(L,e,[refl(s(L)),'hyp']),change(t=>E(c,d,t,u),i,L,'hyp','hyp'))
const colEq=addCan(j0,j,L,via(n,'hyp',sym(change(t=>eq(add(t,j),n),i,L,'hyp','hyp'))))
const coeffEq=apply('choose_unique',[L,j0,x,w],['hyp',change(t=>C(L,t,w),j,j0,sym(colEq),change(t=>C(t,j,w),i,L,'hyp','hyp'))])
const last=change(t=>E(c,d,s(t),add(u,w)),L,i,sym(),change(t=>E(c,d,s(L),add(t,w)),e,u,exu,change(t=>E(c,d,s(L),add(e,t)),x,w,coeffEq,'hyp')))
const old=have(lt(i,L),strict(i,L,unsucc(i,L)),copy(s(i),add(u,w),[succLe(s(i),L),at(n,a,b,L,i,u,j,w,['hyp','hyp',readBack(a,b,c,d,s(L),i,u),'hyp'])]))
const next=witnesses([c,d],pack(copy(0,0,[posSucc(L),'hyp']),gens([i,u,j,w],intros(4,cases(E(c,d,s(i),add(u,w)),eq(i,L),last,old))),'hyp'))
const prevBound=trans(L,s(L),s(n),use('le_succ',L),'hyp')
const prev=mp(le(L,s(n)),'hyp',prevBound)
const advance=intro(obtain(e,S(n,L,e),prev,obtainAll([a,b],conj(...pieces(n,L,e,a,b)),'hyp',unpack(pieces(n,L,e,a,b),'hyp',gap(j0,L,n,readChoose(L,j0,x,appendCode(a,b,s(L),add(e,x),c,d,witness(add(e,x),next))),unsucc(L,n))))))
lemma('diag_choose_prefix_total',[n],[],all(L,imp(le(L,s(n)),ex(e,S(n,L,e)))),induct(L,base,advance))
}
{
const [n,a,b,c,d,e,f,x,y,z,i,p,q,r,u,w,j,tx,ty,tz,k,X,Y,Z]=vars('diag code stride nextCode nextStride laterCode laterStride left mid right index prevLeft prevMid prevNew coeff coeffNext gap formalX formalY formalZ binder endpointX endpointY endpointZ')
const L=s(n)
const h=i=>imp(le(i,L),every([x,y,z],impl(E(a,b,i,x),E(c,d,i,y),E(e,f,s(i),z),eq(z,add(x,y)))))
const x0=sameEntry(a,b,0,x,0)
const y0=sameEntry(c,d,0,y,0)
const none=apply('choose_empty',[0,s(s(n))],[posSucc(s(n))])
const newFirst=at(s(s(n)),e,f,s(s(s(n))),0,0,s(s(n)),0,[posSucc(s(s(n))),'ring','hyp',none])
const z0=sameEntry(e,f,1,z,0,'hyp',change(t=>E(e,f,1,t),add(0,0),0,'ring',newFirst))
const base=intro(gens([x,y,z],intros(3,rw(x,0,x0,rw(y,0,y0,rw(z,0,z0,'ring'))))))
const ihBound=weaken(i,L)
const prev=invoke([tx,ty,tz],[E(a,b,i,tx),E(c,d,i,ty),E(e,f,s(i),tz)],eq(tz,add(tx,ty)),[p,q,r],['hyp','hyp','hyp'],mp(le(i,L),'hyp',ihBound))
const bound=unsucc(i,n)
const liveA=succLe(i,n,bound)
const liveB=ltLe(i,s(n),s(s(n)),liveA,use('le_succ',s(n)))
const liveC=ltLe(s(i),s(s(n)),s(s(s(n))),succLe(s(i),s(n),liveA),use('le_succ',s(s(n))))
const A=at(n,a,b,s(n),i,p,j,u,[liveA,'hyp','hyp','hyp'])
const B=at(s(n),c,d,s(s(n)),i,q,s(j),w,[liveB,rw(n,add(i,j),sym(),'ring'),'hyp','hyp'])
const D=at(s(s(n)),e,f,s(s(s(n))),s(i),r,s(j),add(u,w),[liveC,rw(n,add(i,j),sym(),'ring'),'hyp',pascal(i,j,u,w)])
const ex=sameEntry(a,b,s(i),x,add(p,u),'hyp',A)
const ey=sameEntry(c,d,s(i),y,add(q,w),'hyp',B)
const ez=sameEntry(e,f,s(s(i)),z,add(r,add(u,w)),'hyp',D)
const proof=rw(x,add(p,u),ex,rw(y,add(q,w),ey,rw(z,add(r,add(u,w)),ez,rw(r,add(p,q),prev,'ring'))))
const advance=intro(gens([x,y,z],intros(3,obtain(p,E(a,b,i,p),readEntry(a,b,i),obtain(q,E(c,d,i,q),readEntry(c,d,i),obtain(r,E(e,f,s(i),r),readEntry(e,f,s(i)),gap(j,i,n,readChoose(i,j,u,readChoose(i,s(j),w,proof)),bound)))))))
const final=have(all(i,h(i)),induct(i,base,advance),invoke([tx,ty,tz],[E(a,b,L,tx),E(c,d,L,ty),E(e,f,s(L),tz)],eq(tz,add(tx,ty)),[X,Y,Z],['hyp','hyp','hyp'],mp(le(L,L),spec(k,h(k),L),refl(L))))
lemma('diag_choose_partial_recurrence',[n,a,b,c,d,e,f,X,Y,Z],[E(a,b,0,0),E(c,d,0,0),E(e,f,0,0),step(n,a,b,s(n)),step(s(n),c,d,s(s(n))),step(s(s(n)),e,f,s(s(s(n)))),E(a,b,L,X),E(c,d,L,Y),E(e,f,s(L),Z)],eq(Z,add(X,Y)),final)
}
{
const [n,x,y,z,a,b,c,d,e,f,p,q]=vars('row earlier next result code stride midCode midStride lastCode lastStride midPartial laterPartial')
const oneMid=at(s(n),c,d,s(s(n)),s(n),p,0,1,[refl(s(s(n))),'ring','hyp',use('choose_first',s(n))])
const oneNew=at(s(s(n)),e,f,s(s(s(n))),s(s(n)),q,0,1,[refl(s(s(s(n)))),'ring','hyp',use('choose_first',s(s(n)))])
const ey=sameEntry(c,d,s(s(n)),y,add(p,1),'hyp',oneMid)
const ez=sameEntry(e,f,s(s(s(n))),z,add(q,1),'hyp',oneNew)
const mid=apply('diag_choose_partial_recurrence',[n,a,b,c,d,e,f,x,p,q])
const eqz=rw(y,add(p,1),ey,rw(z,add(q,1),ez,rw(q,add(x,p),mid,'ring')))
const close=obtain(p,E(c,d,s(n),p),readEntry(c,d,s(n)),obtain(q,E(e,f,s(s(n)),q),readEntry(e,f,s(s(n))),eqz))
const open=(n,v,a,b,h)=>obtainAll([a,b],conj(...pieces(n,s(n),v,a,b)),'hyp',unpack(pieces(n,s(n),v,a,b),'hyp',h))
lemma('diag_choose_full_recurrence',[n,x,y,z],[S(n,s(n),x),S(s(n),s(s(n)),y),S(s(s(n)),s(s(s(n))),z)],eq(z,add(x,y)),open(n,x,a,b,open(s(n),y,c,d,open(s(s(n)),z,e,f,close))))
}
{
const [n,z,a,b,x,y,k,j]=vars('row result code stride old next formal column')
const H=n=>{const zz=v('fibResult');return all(zz,imp(S(n,s(n),zz),F(s(n),zz)))}
const open=(n,z,body)=>obtainAll([a,b],conj(...pieces(n,s(n),z,a,b)),'hyp',unpack(pieces(n,s(n),z,a,b),'hyp',body))
const first=at(0,a,b,1,0,0,0,1,[refl(1),'ring','hyp',use('choose_first',0)])
const eq0=sameEntry(a,b,1,z,1,'hyp',change(t=>E(a,b,1,t),add(0,1),1,'ring',first))
const base0=gen(z,intro(open(0,z,change(t=>F(1,t),1,z,sym(eq0),use('fib_start_one')))))
const first1=at(1,a,b,2,0,0,1,0,[witness(1,'ring'),'ring','hyp',apply('choose_empty',[0,1],[refl(1)])])
const first1zero=change(t=>E(a,b,1,t),add(0,0),0,'ring',first1)
const second1=at(1,a,b,2,1,0,0,1,[refl(2),'ring',first1zero,use('choose_first',1)])
const eq1=sameEntry(a,b,2,z,1,'hyp',change(t=>E(a,b,2,t),add(0,1),1,'ring',second1))
const f2=change(t=>F(2,t),add(0,1),1,'ring',fibStep(0,0,1,use('fib_start_zero'),use('fib_start_one')))
const base1=gen(z,intro(open(1,z,change(t=>F(2,t),1,z,sym(eq1),f2))))
const Hx=invoke([k],[S(n,s(n),k)],F(s(n),k),[x],['hyp'],left(H(s(n))))
const Hy=invoke([k],[S(s(n),s(s(n)),k)],F(s(s(n)),k),[y],['hyp'],right(H(n)))
const recurrence=apply('diag_choose_full_recurrence',[n,x,y,z])
const finish=change(t=>F(s(s(s(n))),t),add(x,y),z,sym(recurrence),fibStep(s(n),x,y,Hx,Hy))
const advance2=gen(z,intro(obtain(x,S(n,s(n),x),applyTotal(n,s(n)),obtain(y,S(s(n),s(s(n)),y),applyTotal(s(n),s(s(n))),finish))))
function applyTotal(n,L){return mp(le(L,s(n)),use('diag_choose_prefix_total',n,L),refl(L))}
lemma('diag_choose_fib_pair',[],[],all(n,and(H(n),H(s(n)))),induct(n,both(base0,base1),both(right(H(n)),advance2)))
lemma('diag_choose_fib',[n],[],H(n),left(H(s(n)),use('diag_choose_fib_pair',n)))
}
const ids=['beta_append','factorial_total','fib_total','diag_choose_fib','diag_choose_prefix_total','diag_choose_full_recurrence']
const form=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
function packAll(ps){return ps.length===1?ps[0]:both(ps[0],packAll(ps.slice(1)))}
lemma('scope_choose_fib_diagonal',[],[],conj(...ids.map(form)),packAll(ids.map(x=>use(x))))
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const proof=request('scope_choose_fib_diagonal'),result=await worker.verify([...proof.slice(0,2),'?'],proof);if(!result.ok){console.log(JSON.stringify({keys:Object.keys(result.trial),issues:result.trial.issues?.map(x=>({reason:x.reason,path:x.path,goal:x.goal?.toString().slice(0,250)})),error:result.trial.error}));process.exitCode=1}else{const rec=saveResult(result,join(out,'scope_choose_fib_diagonal'));console.log(rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
