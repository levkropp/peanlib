import '../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,gen,gens,intro,intros,mp,both,left,right,lemma,apply,use,request,witness,via,sym,rw,cases,absurd,have,invoke,spec,induct,obtain} from '../tools/calculus.mjs'
import {refl,zero,change,weaken,succLe,posSucc} from '../tools/order.mjs'
import {entry as E} from '../tools/sequence.mjs'
import {choose as C,even as Ev} from '../tools/graphs.mjs'
import {readChoose,pascal} from '../tools/pascal.mjs'
import {iff,forward,reverse} from '../tools/divisibility.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
const [i]=vars('index')
lemma('alt_even_flip',[i],[],iff(Ev(s(i)),neg(Ev(i))),change(t=>iff(Ev(t),neg(Ev(i))),add(i,1),s(i),'ring',use('nat_even_add_one',i)))
const onEven=(a,b,c,d,i,x,y,z)=>and(E(a,b,s(i),add(x,z)),E(c,d,s(i),y))
const onOdd=(a,b,c,d,i,x,y,z)=>and(E(a,b,s(i),x),E(c,d,s(i),add(y,z)))
const step=(n,a,b,c,d,L)=>{
  const [i,x,y,z]=vars('sumIndex posTotal negTotal coefficient')
  return every([i,x,y,z],impl(lt(i,L),E(a,b,i,x),E(c,d,i,y),C(n,i,z),and(imp(Ev(i),onEven(a,b,c,d,i,x,y,z)),imp(neg(Ev(i)),onOdd(a,b,c,d,i,x,y,z)))))
}
const at=(n,a,b,c,d,L,i,x,y,z,ps=[],rule='hyp')=>{
  const [j,p,q,w]=vars('stepIndex posSum negSum value')
  return invoke([j,p,q,w],[lt(j,L),E(a,b,j,p),E(c,d,j,q),C(n,j,w)],and(imp(Ev(j),onEven(a,b,c,d,j,p,q,w)),imp(neg(Ev(j)),onOdd(a,b,c,d,j,p,q,w))),[i,x,y,z],ps,rule)
}
const R=(i,x,y,z)=>and(imp(Ev(i),eq(x,add(y,z))),imp(neg(Ev(i)),eq(y,add(x,z))))
{
const [n,L,a,b,c,d,X,Y,Z,i,x,y,z,p,q,u,tx,ty,tz,j]=vars('row length positiveCode positiveStride negativeCode negativeStride positiveEnd negativeEnd coefficientEnd index pos negative coeff priorPos priorNeg priorCoeff formalPos formalNeg formalCoeff formalI')
const H=i=>imp(le(i,L),every([x,y,z],impl(E(a,b,s(i),x),E(c,d,s(i),y),C(n,i,z),R(i,x,y,z))))
const first=at(s(n),a,b,c,d,s(L),0,0,0,1,[posSucc(L),'hyp','hyp',use('choose_first',s(n))])
const firstEven=mp(Ev(0),left(imp(neg(Ev(0)),onOdd(a,b,c,d,0,0,0,1)),first),witness(0,'ring'))
const ex=sameEntry(a,b,1,x,1,'hyp',change(t=>E(a,b,1,t),add(0,1),1,'ring',left(E(c,d,1,0),firstEven)))
const ey=sameEntry(c,d,1,y,0,'hyp',right(E(a,b,1,add(0,1)),firstEven))
const ez=apply('choose_unique',[n,0,z,1],['hyp',use('choose_first',n)])
const base=intro(gens([x,y,z],intros(3,both(intro(rw(x,1,ex,rw(y,0,ey,rw(z,1,ez,'ring')))),intro(absurd(mp(Ev(0),'hyp',witness(0,'ring'))))))))
const prev=invoke([tx,ty,tz],[E(a,b,s(i),tx),E(c,d,s(i),ty),C(n,i,tz)],R(i,tx,ty,tz),[p,q,u],['hyp','hyp','hyp'],mp(le(i,L),'hyp',weaken(i,L)))
const now=at(s(n),a,b,c,d,s(L),s(i),p,q,add(u,z),[succLe(s(i),L),'hyp','hyp',pascal(n,i,u,z)])
const flip=use('alt_even_flip',i)
const curNo=intro(mp(Ev(i),forward(Ev(s(i)),neg(Ev(i)),flip),'hyp'))
const curYes=reverse(Ev(s(i)),neg(Ev(i)),flip)
const oddCase=mp(neg(Ev(s(i))),right(imp(Ev(s(i)),onEven(a,b,c,d,s(i),p,q,add(u,z))),now),curNo)
const evenCase=mp(Ev(s(i)),left(imp(neg(Ev(s(i))),onOdd(a,b,c,d,s(i),p,q,add(u,z))),now),curYes)
const prevEven=mp(Ev(i),left(imp(neg(Ev(i)),eq(q,add(p,u))),prev))
const prevOdd=mp(neg(Ev(i)),right(imp(Ev(i),eq(p,add(q,u))),prev))
const oddX=sameEntry(a,b,s(s(i)),x,p,'hyp',left(E(c,d,s(s(i)),add(q,add(u,z))),oddCase))
const oddY=sameEntry(c,d,s(s(i)),y,add(q,add(u,z)),'hyp',right(E(a,b,s(s(i)),p),oddCase))
const evenX=sameEntry(a,b,s(s(i)),x,add(p,add(u,z)),'hyp',left(E(c,d,s(s(i)),q),evenCase))
const evenY=sameEntry(c,d,s(s(i)),y,q,'hyp',right(E(a,b,s(s(i)),add(p,add(u,z))),evenCase))
const fromEven=both(intro(absurd(mp(Ev(s(i)),curNo))),intro(rw(x,p,oddX,rw(y,add(q,add(u,z)),oddY,rw(p,add(q,u),prevEven,'ring')))))
const fromOdd=both(intro(rw(x,add(p,add(u,z)),evenX,rw(y,q,evenY,rw(q,add(p,u),prevOdd,'ring')))),intro(absurd(mp(Ev(s(i)),'hyp',curYes))))
const advance=intro(gens([x,y,z],intros(3,obtain(p,E(a,b,s(i),p),readEntry(a,b,s(i)),obtain(q,E(c,d,s(i),q),readEntry(c,d,s(i)),readChoose(n,i,u,cases(R(s(i),x,y,z),Ev(i),fromEven,fromOdd)))))))
const final=have(all(i,H(i)),induct(i,base,advance),invoke([tx,ty,tz],[E(a,b,s(L),tx),E(c,d,s(L),ty),C(n,L,tz)],R(L,tx,ty,tz),[X,Y,Z],['hyp','hyp','hyp'],mp(le(L,L),spec(j,H(j),L),refl(L))))
lemma('alt_choose_prefix',[n,L,a,b,c,d,X,Y,Z],[E(a,b,0,0),E(c,d,0,0),step(s(n),a,b,c,d,s(L)),E(a,b,s(L),X),E(c,d,s(L),Y),C(n,L,Z)],R(L,X,Y,Z),final)
}
const ids=['beta_append','factorial_total','alt_even_flip','alt_choose_prefix']
const form=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
function packAll(ps){return ps.length===1?ps[0]:both(ps[0],packAll(ps.slice(1)))}
lemma('scope_choose_alternating',[],[],conj(...ids.map(form)),packAll(ids.map(x=>use(x))))
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const proof=request('scope_choose_alternating'),result=await worker.verify([...proof.slice(0,2),'?'],proof);if(!result.ok){console.log(JSON.stringify({keys:Object.keys(result.trial),issues:result.trial.issues?.map(x=>({reason:x.reason,path:x.path,goal:x.goal?.toString().slice(0,250)})),error:result.trial.error}));process.exitCode=1}else{const rec=saveResult(result,join(out,'scope_choose_alternating'));console.log(rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
