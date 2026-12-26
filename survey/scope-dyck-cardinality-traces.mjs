import '../tools/proofs.mjs'
import {entries,vars,s,add,mul,eq,lt,le,neg,impl,conj,all,every,exists,intro,intros,mp,both,lemma,apply,use,request,via,rw,sym,invoke,witness,obtain,obtainAll,gen,gens,induct,spec,cases,absurd,unpack} from '../tools/calculus.mjs'
import {refl,zero,weaken,change,trans,posSucc,prev,eqLE,succLe} from '../tools/order.mjs'
import {entry as E} from '../tools/sequence.mjs'
import {sameEntry,readEntry} from '../tools/entry.mjs'
import {strongInduction} from '../tools/prime-divisors.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
const [a,b,c,d,e,f,g,h,n,N,j,k,u,v,x,y,t,q,R,S,ii,jj,kk,xx,yy,tt,uu,vv,rr,ss,p0,p1,p2,p3,t0,t1,i0]=vars('a b c d e f g h n N j k u v x y t q R S ii jj kk xx yy tt uu vv rr ss p0 p1 p2 p3 t0 t1 i0')
const row=(a,b,n,c,d)=>every([jj,kk,xx,yy,tt],impl(le(jj,n),eq(add(jj,kk),n),E(a,b,jj,xx),E(a,b,kk,yy),E(c,d,jj,tt),E(c,d,s(jj),add(tt,mul(xx,yy)))))
const eqPref=(a,b,c,d,n)=>every([ii,uu,vv],impl(le(ii,n),E(a,b,ii,uu),E(c,d,ii,vv),eq(uu,vv)))
const rowAt=(a,b,c,d,j,k,x,y,t,jLe,split,l,r,prev)=>invoke([jj,kk,xx,yy,tt],[le(jj,n),eq(add(jj,kk),n),E(a,b,jj,xx),E(a,b,kk,yy),E(c,d,jj,tt)],E(c,d,s(jj),add(tt,mul(xx,yy))),[j,k,x,y,t],[jLe,split,l,r,prev])
const inv=i=>impl(le(i,s(n)),every([uu,vv],impl(E(e,f,i,uu),E(g,h,i,vv),eq(uu,vv))))
const base=intro(gens([u,v],intros(2,via(0,sameEntry(e,f,0,u,0),sameEntry(g,h,0,0,v)))))
const js=apply('rp_succ_cancel',[j,n])
const eqJ=invoke([ii,uu,vv],[le(ii,n),E(a,b,ii,uu),E(c,d,ii,vv)],eq(uu,vv),[j,p0,p1],[js,'hyp','hyp'])
const kLe=witness(j,via(add(j,k),'ring','hyp'))
const eqK=invoke([ii,uu,vv],[le(ii,n),E(a,b,ii,uu),E(c,d,ii,vv)],eq(uu,vv),[k,p2,p3],[kLe,'hyp','hyp'])
const eqPrev=invoke([uu,vv],[E(e,f,j,uu),E(g,h,j,vv)],eq(uu,vv),[t0,t1],[],mp(le(j,s(n)),'hyp',weaken(j,s(n))))
const Astep=rowAt(a,b,e,f,j,k,p0,p2,t0,js,'hyp','hyp','hyp','hyp')
const Bstep=rowAt(c,d,g,h,j,k,p1,p3,t1,js,'hyp','hyp','hyp','hyp')
const nextEq=via(add(t0,mul(p0,p2)),sameEntry(e,f,s(j),u,add(t0,mul(p0,p2)),'hyp',Astep),add(t1,mul(p0,p2)),rw(t0,t1,eqPrev),add(t1,mul(p1,p2)),rw(p0,p1,eqJ),add(t1,mul(p1,p3)),rw(p2,p3,eqK),sameEntry(g,h,s(j),add(t1,mul(p1,p3)),v,Bstep,'hyp'))
const getK=js
const step=intro(gens([u,v],intros(2,obtain(k,eq(add(j,k),n),getK,obtain(p0,E(a,b,j,p0),readEntry(a,b,j),obtain(p1,E(c,d,j,p1),readEntry(c,d,j),obtain(p2,E(a,b,k,p2),readEntry(a,b,k),obtain(p3,E(c,d,k,p3),readEntry(c,d,k),obtain(t0,E(e,f,j,t0),readEntry(e,f,j),obtain(t1,E(g,h,j,t1),readEntry(g,h,j),nextEq))))))))))
const last=invoke([uu,vv],[E(e,f,s(n),uu),E(g,h,s(n),vv)],eq(uu,vv),[R,S],['hyp','hyp'],mp(le(s(n),s(n)),spec(i0,inv(i0),s(n),induct(j,base,step)),refl(s(n))))
lemma('scope_tree_count_row_eq',[a,b,c,d,e,f,g,h,n,R,S],[eqPref(a,b,c,d,n),row(a,b,n,e,f),row(c,d,n,g,h),E(e,f,0,0),E(g,h,0,0),E(e,f,s(n),R),E(g,h,s(n),S)],eq(R,S),last)
const rowParts=(a,b,n,c,d,z)=>[E(c,d,0,0),row(a,b,n,c,d),E(c,d,s(n),z),E(a,b,s(n),z)]
const [zz]=vars('rowLast')
const graph=(a,b,N)=>every([ii],impl(lt(ii,N),exists([rr,ss,zz],conj(...rowParts(a,b,ii,rr,ss,zz)))))
const [pu,pv]=vars('propU propV')
const prop=i=>every([pu,pv],impl(le(i,N),E(a,b,i,pu),E(c,d,i,pv),eq(pu,pv)))
const unique=strongInduction(prop,(I,ih)=>{
 const zeroCase=via(1,sameEntry(a,b,0,u,1,change(z=>E(a,b,z,u),I,0,'hyp','hyp'),'hyp'),sameEntry(c,d,0,1,v,'hyp',change(z=>E(c,d,z,v),I,0,'hyp','hyp')))
 const nLt=change(z=>le(z,N),I,s(n),'hyp','hyp')
 const rowsA=invoke([ii],[lt(ii,N)],exists([rr,ss,zz],conj(...rowParts(a,b,ii,rr,ss,zz))),[n],[nLt])
 const rowsB=invoke([ii],[lt(ii,N)],exists([rr,ss,zz],conj(...rowParts(c,d,ii,rr,ss,zz))),[n],[nLt])
 const l1=rowParts(a,b,n,e,f,R),l2=rowParts(c,d,n,g,h,S)
 const ep=gens([ii,uu,vv],intros(3,invoke([xx,yy],[le(ii,N),E(a,b,ii,xx),E(c,d,ii,yy)],eq(xx,yy),[uu,vv],[weaken(ii,N,trans(s(ii),I,N,change(z=>le(s(ii),z),s(n),I,sym(),succLe(ii,n,'hyp')),'hyp')),'hyp','hyp'],ih(ii,change(z=>lt(ii,z),s(n),I,sym(),succLe(ii,n,'hyp'))))))
 const rsEq=apply('scope_tree_count_row_eq',[a,b,c,d,e,f,g,h,n,R,S],[ep,'hyp','hyp','hyp','hyp','hyp','hyp'])
 const out=via(R,sameEntry(a,b,s(n),u,R,change(z=>E(a,b,z,u),I,s(n),'hyp','hyp'),'hyp'),S,rsEq,sameEntry(c,d,s(n),S,v,'hyp',change(z=>E(c,d,z,v),I,s(n),'hyp','hyp')))
 const nz=obtain(n,eq(I,s(n)),prev(I),obtainAll([e,f,R],conj(...l1),rowsA,unpack(l1,'hyp',obtainAll([g,h,S],conj(...l2),rowsB,unpack(l2,'hyp',out)))))
 return gens([u,v],intros(3,cases(eq(u,v),eq(I,0),zeroCase,nz)))
})
const result=invoke([pu,pv],[le(N,N),E(a,b,N,pu),E(c,d,N,pv)],eq(pu,pv),[t,q],[refl(N),'hyp','hyp'],spec(i0,prop(i0),N,unique))
lemma('scope_dyck_cardinality_unique',[a,b,c,d,N,t,q],[E(a,b,0,1),E(c,d,0,1),graph(a,b,N),graph(c,d,N),E(a,b,N,t),E(c,d,N,q)],eq(t,q),result)
const ids=['beta_append','scope_dyck_cardinality_unique']
const F=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
const id='scope_dyck_cardinality';lemma(id,[],[],conj(...ids.map(F)),both(use(ids[0]),use(ids[1])))
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);if(!result.ok){console.log(JSON.stringify(result.trial.issues.map(({reason,path,goal})=>({reason,path,goal}))));process.exitCode=1}else{const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
