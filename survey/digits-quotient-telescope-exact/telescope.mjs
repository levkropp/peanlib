import '../../tools/proofs.mjs'
import {vars,s,add,mul,eq,lt,le,imp,impl,and,conj,all,every,exists,gen,gens,intro,intros,mp,both,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,request,entries} from '../../tools/calculus.mjs'
import {entry as E} from '../../tools/sequence.mjs'
import {readEntry,sameEntry} from '../../tools/entry.mjs'
import {refl,weaken} from '../../tools/order.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
import {here} from '../../tools/environment.mjs'
const [a,b,c,d,e,f,l,k,n,A,B,i,j,q,x,y,q0,x0,y0,u,r,v,w,z,g,h,t]=vars('quot code stride sumq stride sumr stride length predecessor input qtotal rtotal index j q x y priorQ priorX priorY next remainder v w z g h t')
const inv=(Q,X,Y)=>eq(add(add(Q,mul(k,X)),Y),n)
const at=i=>imp(le(i,l),every([q,x,y],impl(E(a,b,i,q),E(c,d,i,x),E(e,f,i,y),inv(q,x,y))))
const initial=intro(gens([q,x,y],intros(3,via(add(add(n,mul(k,0)),0),
  rw(q,n,sameEntry(a,b,0,q,n),rw(x,0,sameEntry(c,d,0,x,0),rw(y,0,sameEntry(e,f,0,y,0)))),'ring'))))
const stepParts=(i,Q,X,Y,U,R)=>[eq(Q,add(mul(s(k),U),R)),E(a,b,s(i),U),E(c,d,s(i),add(X,U)),E(e,f,s(i),add(Y,R))]
const step=every([i,q,x,y],impl(lt(i,l),E(a,b,i,q),E(c,d,i,x),E(e,f,i,y),exists([u,r],conj(...stepParts(i,q,x,y,u,r)))))
const chooseNext=invoke([j,v,w,z],[lt(j,l),E(a,b,j,v),E(c,d,j,w),E(e,f,j,z)],exists([u,r],conj(...stepParts(j,v,w,z,u,r))),[i,q0,x0,y0])
const previous=invoke([v,w,z],[E(a,b,i,v),E(c,d,i,w),E(e,f,i,z)],inv(v,w,z),[q0,x0,y0],[],mp(le(i,l),'hyp',weaken(i,l)))
const update=via(add(add(u,mul(k,add(x0,u))),add(y0,r)),
 rw(q,u,sameEntry(a,b,s(i),q,u),rw(x,add(x0,u),sameEntry(c,d,s(i),x,add(x0,u)),rw(y,add(y0,r),sameEntry(e,f,s(i),y,add(y0,r))))),
 add(add(add(mul(s(k),u),r),mul(k,x0)),y0),'ring',
 add(add(q0,mul(k,x0)),y0),rw(add(mul(s(k),u),r),q0,sym()),previous)
const advance=intro(gens([q,x,y],intros(3,obtain(q0,E(a,b,i,q0),readEntry(a,b,i),
 obtain(x0,E(c,d,i,x0),readEntry(c,d,i),obtain(y0,E(e,f,i,y0),readEntry(e,f,i),
 obtainAll([u,r],conj(...stepParts(i,q0,x0,y0,u,r)),chooseNext,unpack(stepParts(i,q0,x0,y0,u,r),'hyp',update))))))))
const endProof=invoke([q,x,y],[E(a,b,l,q),E(c,d,l,x),E(e,f,l,y)],inv(q,x,y),[0,A,B],[],mp(le(l,l),spec(j,at(j),l),refl(l)))
const conclusion=have(all(i,at(i)),induct(i,initial,advance),via(add(add(0,mul(k,A)),B),'ring',endProof))
lemma('digits_quotient_telescope',[a,b,c,d,e,f,l,k,n,A,B],[E(a,b,0,n),E(a,b,l,0),E(c,d,0,0),E(c,d,l,A),E(e,f,0,0),E(e,f,l,B),step],eq(add(mul(k,A),B),n),conclusion)
const formula=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
lemma('scope_digits_quotient_telescope',[],[],and(formula('beta_append'),formula('digits_quotient_telescope')),both(use('beta_append'),use('digits_quotient_telescope')))
const worker=prover([])
try{const req=request('scope_digits_quotient_telescope'),t=[req[0],req[1],'?'];const r=await worker.verify(t,req);console.log(r.ok,r.kernel,JSON.stringify(r.trial?.issues?.slice(0,1).map(e=>({reason:e.reason,path:e.path}))));if(r.ok&&r.kernel)saveResult(r,here('.work/digits-telescope/certificate'))}finally{await worker.close()}
