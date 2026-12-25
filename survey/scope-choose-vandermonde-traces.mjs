import '../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,both,pack,lemma,apply,use,request,witness,witnesses,via,sym,rw,cases,absurd,have,invoke,spec,induct,obtain,obtainAll,unpack,gap} from '../tools/calculus.mjs'
import {refl,zero,change,weaken,ltLe,succLe,posSucc,strict,unsucc,conflict,trans,prev} from '../tools/order.mjs'
import {entry as E} from '../tools/sequence.mjs'
import {choose as C} from '../tools/graphs.mjs'
import {readChoose,pascal} from '../tools/pascal.mjs'
import {addCan} from '../tools/divisibility.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {appendCode,copyEntry} from '../tools/append.mjs'
import {readBack} from '../tools/tabulate.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
const step=(m,n,k,a,b,L)=>{
  const [i,j,x,y,w]=vars('index complement prefix coeff1 coeff2')
  return every([i,j,x,y,w],impl(lt(i,L),eq(add(i,j),k),E(a,b,i,x),C(m,i,y),C(n,j,w),E(a,b,s(i),add(x,mul(y,w)))))
}
const at=(m,n,k,a,b,L,i,j,x,y,w,ps=[],rule='hyp')=>{
  const [r,t,u,p,q]=vars('stepIndex stepComplement stepPrefix stepCoeff1 stepCoeff2')
  return invoke([r,t,u,p,q],[lt(r,L),eq(add(r,t),k),E(a,b,r,u),C(m,r,p),C(n,t,q)],E(a,b,s(r),add(u,mul(p,q))),[i,j,x,y,w],ps,rule)
}
const pieces=(m,n,k,L,z,a,b)=>[E(a,b,0,0),step(m,n,k,a,b,L),E(a,b,L,z)]
const V=(m,n,k,L,z)=>{const [a,b]=vars('convCode convStride');return exists([a,b],conj(...pieces(m,n,k,L,z,a,b)))}
{
const [m,n,k,L,e,a,b,c,d,i,j,u,y,w,j0,p,q]=vars('left right diagonal length prefix code stride newCode newStride index column oldPrefix coeff1 coeff2 chosenCol chosen1 chosen2')
const initial=both(witness(0),witness(0))
const base=intro(witness(0,witnesses([0,0],pack(initial,gens([i,j,u,y,w],intros(5,absurd(conflict(i,0,'hyp',zero(i))))),initial))))
const copy=(i,x,ps)=>copyEntry(a,b,c,d,s(L),i,x,...(ps||[]))
const exu=sameEntry(c,d,L,e,u,copy(L,e,[refl(s(L)),'hyp']),change(t=>E(c,d,t,u),i,L,'hyp','hyp'))
const colEq=addCan(j0,j,L,via(k,'hyp',sym(change(t=>eq(add(t,j),k),i,L,'hyp','hyp'))))
const ep=apply('choose_unique',[m,L,p,y],['hyp',change(t=>C(m,t,y),i,L,'hyp','hyp')])
const eq2=apply('choose_unique',[n,j0,q,w],['hyp',change(t=>C(n,t,w),j,j0,sym(colEq),'hyp')])
const last=change(t=>E(c,d,s(t),add(u,mul(y,w))),L,i,sym(),change(t=>E(c,d,s(L),add(t,mul(y,w))),e,u,exu,change(t=>E(c,d,s(L),add(e,mul(t,w))),p,y,ep,change(t=>E(c,d,s(L),add(e,mul(p,t))),q,w,eq2,'hyp'))))
const old=have(lt(i,L),strict(i,L,unsucc(i,L)),copy(s(i),add(u,mul(y,w)),[succLe(s(i),L),at(m,n,k,a,b,L,i,j,u,y,w,['hyp','hyp',readBack(a,b,c,d,s(L),i,u),'hyp','hyp'])]))
const next=witnesses([c,d],pack(copy(0,0,[posSucc(L),'hyp']),gens([i,j,u,y,w],intros(5,cases(E(c,d,s(i),add(u,mul(y,w))),eq(i,L),last,old))),'hyp'))
const prev=mp(le(L,s(k)),'hyp',trans(L,s(L),s(k),use('le_succ',L),'hyp'))
const advance=intro(obtain(e,V(m,n,k,L,e),prev,obtainAll([a,b],conj(...pieces(m,n,k,L,e,a,b)),'hyp',unpack(pieces(m,n,k,L,e,a,b),'hyp',gap(j0,L,k,readChoose(m,L,p,readChoose(n,j0,q,appendCode(a,b,s(L),add(e,mul(p,q)),c,d,witness(add(e,mul(p,q)),next)))),unsucc(L,k))))))
lemma('vandermonde_prefix_total',[m,n,k],[],all(L,imp(le(L,s(k)),ex(e,V(m,n,k,L,e)))),induct(L,base,advance))
}
{
const [m,n,k,a,b,c,d,e,f,x,y,z,i,p,q,r,j,u,w,vv,tx,ty,tz,idx,X,Y,Z]=vars('left right diag oldCode oldStride nextCode nextStride liftedCode liftedStride old oldNext lifted index prevOld prevOldNext prevLifted column coeff coeffNext rightCoeff formalX formalY formalZ formalIndex endpointX endpointY endpointZ')
const L=s(k)
const H=i=>imp(le(i,L),every([x,y,z],impl(E(a,b,i,x),E(c,d,s(i),y),E(e,f,s(i),z),eq(z,add(x,y)))))
const first0=sameEntry(a,b,0,x,0)
const firstB=at(m,n,s(k),c,d,s(s(k)),0,s(k),0,1,vv,[posSucc(s(k)),'ring','hyp',use('choose_first',m),'hyp'])
const firstD=at(s(m),n,s(k),e,f,s(s(k)),0,s(k),0,1,vv,[posSucc(s(k)),'ring','hyp',use('choose_first',s(m)),'hyp'])
const y0=sameEntry(c,d,1,y,vv,'hyp',change(t=>E(c,d,1,t),add(0,mul(1,vv)),vv,'ring',firstB))
const z0=sameEntry(e,f,1,z,vv,'hyp',change(t=>E(e,f,1,t),add(0,mul(1,vv)),vv,'ring',firstD))
const base=intro(gens([x,y,z],intros(3,readChoose(n,s(k),vv,rw(x,0,first0,rw(y,vv,y0,rw(z,vv,z0,'ring')))))))
const prev=invoke([tx,ty,tz],[E(a,b,i,tx),E(c,d,s(i),ty),E(e,f,s(i),tz)],eq(tz,add(tx,ty)),[p,q,r],['hyp','hyp','hyp'],mp(le(i,L),'hyp',weaken(i,L)))
const bound=unsucc(i,k)
const liveA=succLe(i,k,bound)
const liveB=succLe(s(i),s(k),liveA)
const A=at(m,n,k,a,b,s(k),i,j,p,u,vv,[liveA,'hyp','hyp','hyp','hyp'])
const B=at(m,n,s(k),c,d,s(s(k)),s(i),j,q,w,vv,[liveB,rw(k,add(i,j),sym(),'ring'),'hyp','hyp','hyp'])
const D=at(s(m),n,s(k),e,f,s(s(k)),s(i),j,r,add(u,w),vv,[liveB,rw(k,add(i,j),sym(),'ring'),'hyp',pascal(m,i,u,w),'hyp'])
const ex=sameEntry(a,b,s(i),x,add(p,mul(u,vv)),'hyp',A)
const ey=sameEntry(c,d,s(s(i)),y,add(q,mul(w,vv)),'hyp',B)
const ez=sameEntry(e,f,s(s(i)),z,add(r,mul(add(u,w),vv)),'hyp',D)
const proof=rw(x,add(p,mul(u,vv)),ex,rw(y,add(q,mul(w,vv)),ey,rw(z,add(r,mul(add(u,w),vv)),ez,rw(r,add(p,q),prev,'ring'))))
const advance=intro(gens([x,y,z],intros(3,obtain(p,E(a,b,i,p),readEntry(a,b,i),obtain(q,E(c,d,s(i),q),readEntry(c,d,s(i)),obtain(r,E(e,f,s(i),r),readEntry(e,f,s(i)),gap(j,i,k,readChoose(m,i,u,readChoose(m,s(i),w,readChoose(n,j,vv,proof))),bound)))))))
const final=have(all(i,H(i)),induct(i,base,advance),invoke([tx,ty,tz],[E(a,b,L,tx),E(c,d,s(L),ty),E(e,f,s(L),tz)],eq(tz,add(tx,ty)),[X,Y,Z],['hyp','hyp','hyp'],mp(le(L,L),spec(idx,H(idx),L),refl(L))))
lemma('vandermonde_prefix_pascal',[m,n,k,a,b,c,d,e,f,X,Y,Z],[E(a,b,0,0),E(c,d,0,0),E(e,f,0,0),step(m,n,k,a,b,s(k)),step(m,n,s(k),c,d,s(s(k))),step(s(m),n,s(k),e,f,s(s(k))),E(a,b,L,X),E(c,d,s(L),Y),E(e,f,s(L),Z)],eq(Z,add(X,Y)),final)
}
{
const [m,n,k,x,y,z,a,b,c,d,e,f]=vars('left right diag value1 value2 result code1 stride1 code2 stride2 code3 stride3')
const open=(m,n,k,z,a,b,h)=>obtainAll([a,b],conj(...pieces(m,n,k,s(k),z,a,b)),'hyp',unpack(pieces(m,n,k,s(k),z,a,b),'hyp',h))
lemma('vandermonde_full_pascal',[m,n,k,x,y,z],[V(m,n,k,s(k),x),V(m,n,s(k),s(s(k)),y),V(s(m),n,s(k),s(s(k)),z)],eq(z,add(x,y)),
  open(m,n,k,x,a,b,open(m,n,s(k),y,c,d,open(s(m),n,s(k),z,e,f,apply('vandermonde_prefix_pascal',[m,n,k,a,b,c,d,e,f,x,y,z])))))
}
{
const [n,k,a,b,w,z,i,x,p,j,vv,tx,idx]=vars('right diag code stride chooseValue end index prefix previous column rightCoeff formalX formalI')
const H=i=>imp(le(i,k),all(x,imp(E(a,b,s(i),x),eq(x,w))))
const first=at(0,n,k,a,b,s(k),0,k,0,1,w,[posSucc(k),'ring','hyp',use('choose_first',0),'hyp'])
const base=intro(gen(x,intro(sameEntry(a,b,1,x,w,'hyp',change(t=>E(a,b,1,t),add(0,mul(1,w)),w,'ring',first)))))
const bound=mp(le(i,k),'hyp',weaken(i,k))
const prev=invoke([tx],[E(a,b,s(i),tx)],eq(tx,w),[p],['hyp'],bound)
const zeroC=apply('choose_empty',[0,s(i)],[posSucc(i)])
const atStep=at(0,n,k,a,b,s(k),s(i),j,p,0,vv,[succLe(s(i),k),'hyp','hyp',zeroC,'hyp'])
const eqNow=sameEntry(a,b,s(s(i)),x,add(p,mul(0,vv)),'hyp',atStep)
const result=via(add(p,mul(0,vv)),eqNow,rw(p,w,prev,'ring'))
const advance=intro(gen(x,intro(obtain(p,E(a,b,s(i),p),readEntry(a,b,s(i)),gap(j,s(i),k,readChoose(n,j,vv,result))))))
const goal=have(all(i,H(i)),induct(i,base,advance),invoke([tx],[E(a,b,s(k),tx)],eq(tx,w),[z],['hyp'],mp(le(k,k),spec(idx,H(idx),k),refl(k))))
lemma('vandermonde_zero_left',[n,k,a,b,w,z],[E(a,b,0,0),step(0,n,k,a,b,s(k)),C(n,k,w),E(a,b,s(k),z)],eq(z,w),goal)
}
{
const [m,n,k,z,a,b,x,y,j,p,q,t]=vars('left right resultColumn result code stride previous previousNext formerColumn formalCol formalValue temp')
const H=m=>{const [k,z]=vars('col value');return every([k,z],impl(V(m,n,k,s(k),z),C(add(m,n),k,z)))}
const open=(m,n,k,z,body)=>obtainAll([a,b],conj(...pieces(m,n,k,s(k),z,a,b)),'hyp',unpack(pieces(m,n,k,s(k),z,a,b),'hyp',body))
const base=gens([k,z],intro(open(0,n,k,z,readChoose(n,k,x,
  change(v=>C(v,k,z),n,add(0,n),'ring',change(v=>C(n,k,v),x,z,sym(apply('vandermonde_zero_left',[n,k,a,b,x,z])),'hyp'))))))
const first=at(s(m),n,0,a,b,1,0,0,0,1,1,[refl(1),'ring','hyp',use('choose_first',s(m)),use('choose_first',n)])
const zeroCase=open(s(m),n,0,z,change(v=>C(add(s(m),n),0,v),1,z,sym(sameEntry(a,b,1,z,1,'hyp',change(t=>E(a,b,1,t),add(0,mul(1,1)),1,'ring',first))),use('choose_first',add(s(m),n))))
const total=(m,n,k)=>mp(le(s(k),s(k)),use('vandermonde_prefix_total',m,n,k,s(k)),refl(s(k)))
const ih1=invoke([p,q],[V(m,n,p,s(p),q)],C(add(m,n),p,q),[j,x],['hyp'])
const ih2=invoke([p,q],[V(m,n,p,s(p),q)],C(add(m,n),p,q),[s(j),y],['hyp'])
const oldNew=change(v=>V(s(m),n,v,s(v),z),k,s(j),'hyp','hyp')
const sumEq=apply('vandermonde_full_pascal',[m,n,j,x,y,z],['hyp','hyp',oldNew])
const built=change(v=>C(v,s(j),z),s(add(m,n)),add(s(m),n),'ring',change(v=>C(s(add(m,n)),s(j),v),add(x,y),z,sym(sumEq),pascal(add(m,n),j,x,y,ih1,ih2)))
const nonzero=obtain(j,eq(k,s(j)),prev(k),obtain(x,V(m,n,j,s(j),x),total(m,n,j),obtain(y,V(m,n,s(j),s(s(j)),y),total(m,n,s(j)),change(v=>C(add(s(m),n),v,z),s(j),k,sym(),built))))
const advance=gens([k,z],intro(cases(C(add(s(m),n),k,z),eq(k,0),change(v=>C(add(s(m),n),v,z),0,k,sym(),change(v=>C(add(s(m),n),0,z),0,0,'rfl',zeroCase)),nonzero)))
// zeroCase uses the graph at k=0; transport before opening its existential.
const zeroFixed=have(V(s(m),n,0,1,z),change(v=>V(s(m),n,v,s(v),z),k,0,'hyp','hyp'),change(v=>C(add(s(m),n),v,z),0,k,sym(),zeroCase))
const advanceFixed=gens([k,z],intro(cases(C(add(s(m),n),k,z),eq(k,0),zeroFixed,nonzero)))
lemma('vandermonde_full',[n],[],all(m,H(m)),induct(m,base,advanceFixed))
}
const ids=['beta_append','factorial_total','vandermonde_full','vandermonde_prefix_total','vandermonde_full_pascal','nat_choose_symm_add']
const form=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
function packAll(ps){return ps.length===1?ps[0]:both(ps[0],packAll(ps.slice(1)))}
lemma('scope_choose_vandermonde',[],[],conj(...ids.map(form)),packAll(ids.map(x=>use(x))))
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const proof=request('scope_choose_vandermonde'),result=await worker.verify([...proof.slice(0,2),'?'],proof);if(!result.ok){console.log(JSON.stringify({keys:Object.keys(result.trial),issues:result.trial.issues?.map(x=>({reason:x.reason,path:x.path,goal:x.goal?.toString().slice(0,250)})),error:result.trial.error}));process.exitCode=1}else{const rec=saveResult(result,join(out,'scope_choose_vandermonde'));console.log(rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
