import '../tools/proofs.mjs'
import './scope-dyck-parts-offset-helpers.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,conj,all,every,intro,intros,mp,both,lemma,apply,use,request,via,rw,sym,invoke,witness,obtain,gen,gens,induct,spec,cases,absurd,left,right} from '../tools/calculus.mjs'
import {refl,zero,weaken,change,eqLE,strict,conflict,trans,ne,posSucc} from '../tools/order.mjs'
import {entry as E,either} from '../tools/sequence.mjs'
import {pos} from '../tools/divisibility.mjs'
import {sameEntry,readEntry} from '../tools/entry.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
const[a,b,c,d,e,f,L,i,x,u,vv,p,q,t,jj,xx,uu,vv2]=vars('bitCode bitStride upCode upStride downCode downStride length index bit up down prevUp prevDown value instIndex instBit instUp instDown')
const U=(i,x)=>E(c,d,i,x),D=(i,x)=>E(e,f,i,x),B=(i,x)=>E(a,b,i,x)
const initU=U(0,0),initD=D(0,0)
const bitBound=every([jj,xx],impl(lt(jj,L),B(jj,xx),le(xx,1)))
const step0=every([jj,uu,vv2],impl(lt(jj,L),B(jj,0),U(jj,uu),D(jj,vv2),conj(U(s(jj),uu),D(s(jj),s(vv2)))))
const step1=every([jj,uu,vv2],impl(lt(jj,L),B(jj,1),U(jj,uu),D(jj,vv2),conj(U(s(jj),s(uu)),D(s(jj),vv2))))
const prefix=every([jj,uu,vv2],impl(le(jj,L),U(jj,uu),D(jj,vv2),le(vv2,uu)))
const final=every([uu,vv2],impl(U(L,uu),D(L,vv2),eq(uu,vv2)))
const hs=[initU,initD,bitBound,step0,step1]
const inv=i=>{const [p,q]=vars('up down');return impl(le(i,L),every([p,q],impl(U(i,p),D(i,q),eq(add(p,q),i))))}
const up0=sameEntry(c,d,0,u,0,'hyp','hyp'),down0=sameEntry(e,f,0,vv,0,'hyp','hyp')
const base=intro(gens([u,vv],intros(2,rw(u,0,up0,rw(vv,0,down0,'ring')))))
const prev=invoke([uu,vv2],[U(i,uu),D(i,vv2)],eq(add(uu,vv2),i),[p,q],[],mp(le(i,L),'hyp',weaken(i,L)))
const bitLe=invoke([jj,xx],[lt(jj,L),B(jj,xx)],le(xx,1),[i,x])
const bit1=eqLE(x,1,bitLe,pos(x))
const s0=invoke([jj,uu,vv2],[lt(jj,L),B(jj,0),U(jj,uu),D(jj,vv2)],conj(U(s(jj),uu),D(s(jj),s(vv2))),[i,p,q],['hyp',change(t=>B(i,t),x,0,'hyp','hyp'),'hyp','hyp'])
const s1=invoke([jj,uu,vv2],[lt(jj,L),B(jj,1),U(jj,uu),D(jj,vv2)],conj(U(s(jj),s(uu)),D(s(jj),vv2)),[i,p,q],['hyp',change(t=>B(i,t),x,1,bit1,'hyp'),'hyp','hyp'])
const out0=rw(u,p,sameEntry(c,d,s(i),u,p,'hyp',left(D(s(i),s(q)),s0)),rw(vv,s(q),sameEntry(e,f,s(i),vv,s(q),'hyp',right(U(s(i),p),s0)),via(s(add(p,q)),'ring',rw(add(p,q),i,prev,'ring'))))
const out1=rw(u,s(p),sameEntry(c,d,s(i),u,s(p),'hyp',left(D(s(i),q),s1)),rw(vv,q,sameEntry(e,f,s(i),vv,q,'hyp',right(U(s(i),s(p)),s1)),via(s(add(p,q)),'ring',rw(add(p,q),i,prev,'ring'))))
const step=intro(gens([u,vv],intros(2,obtain(x,B(i,x),readEntry(a,b,i),obtain(p,U(i,p),readEntry(c,d,i),obtain(q,D(i,q),readEntry(e,f,i),cases(eq(add(u,vv),s(i)),eq(x,0),out0,out1)))))))
lemma('scope_dyck_count_loop',[a,b,c,d,e,f,L],hs,all(i,inv(i)),induct(i,base,step))
const loopAt=(i,u,vv,h)=>invoke([uu,vv2],[U(i,uu),D(i,vv2)],eq(add(uu,vv2),i),[u,vv],[],mp(le(i,L),spec(jj,inv(jj),i,apply('scope_dyck_count_loop',[a,b,c,d,e,f,L])),h))
const bal=invoke([uu,vv2],[U(L,uu),D(L,vv2)],eq(uu,vv2),[u,vv])
lemma('scope_dyck_length',[a,b,c,d,e,f,L,u,vv],[...hs,final,U(L,u),D(L,vv)],eq(mul(2,u),L),via(add(u,u),'ring',add(u,vv),rw(u,vv,bal,'ring'),loopAt(L,u,vv,refl(L))))
lemma('scope_dyck_equal_counts',[c,d,e,f,L,u,vv],[final,U(L,u),D(L,vv)],eq(u,vv),bal)
const headBit=invoke([jj,xx],[lt(jj,L),B(jj,xx)],le(xx,1),[0,x])
const h0=invoke([jj,uu,vv2],[lt(jj,L),B(jj,0),U(jj,uu),D(jj,vv2)],conj(U(s(jj),uu),D(s(jj),s(vv2))),[0,0,0],['hyp',change(t=>B(0,t),x,0,'hyp','hyp'),'hyp','hyp'])
const badHead=invoke([jj,uu,vv2],[le(jj,L),U(jj,uu),D(jj,vv2)],le(vv2,uu),[1,0,1],['hyp',left(D(1,1),h0),right(U(1,0),h0)])
const headAns=cases(eq(x,1),eq(x,0),absurd(conflict(0,1,posSucc(0),badHead)),eqLE(x,1,headBit,pos(x)))
lemma('scope_dyck_head',[a,b,c,d,e,f,L,x],[...hs,prefix,lt(0,L),B(0,x)],eq(x,1),headAns)
const lastL=change(t=>le(t,L),s(i),L,'hyp',refl(L))
const lastBound=invoke([jj,xx],[lt(jj,L),B(jj,xx)],le(xx,1),[i,x],[change(t=>lt(i,t),s(i),L,'hyp',refl(s(i))),'hyp'])
const badLast1=invoke([jj,uu,vv2],[lt(jj,L),B(jj,1),U(jj,uu),D(jj,vv2)],conj(U(s(jj),s(uu)),D(s(jj),vv2)),[i,p,q],[change(t=>lt(i,t),s(i),L,'hyp',refl(s(i))),change(t=>B(i,t),x,1,eqLE(x,1,lastBound,pos(x)),'hyp'),'hyp','hyp'])
const lastUp=change(t=>U(t,s(p)),s(i),L,'hyp',left(D(s(i),q),badLast1)),lastDown=change(t=>D(t,q),s(i),L,'hyp',right(U(s(i),s(p)),badLast1))
const lastEq=invoke([uu,vv2],[U(L,uu),D(L,vv2)],eq(uu,vv2),[s(p),q],[lastUp,lastDown])
const lastPfx=invoke([jj,uu,vv2],[le(jj,L),U(jj,uu),D(jj,vv2)],le(vv2,uu),[i,p,q],[weaken(i,L,change(t=>le(s(i),t),s(i),L,'hyp',refl(s(i)))),'hyp','hyp'])
const lastContr=conflict(p,q,change(t=>lt(p,t),s(p),q,lastEq,refl(s(p))),lastPfx)
const lastAns=cases(eq(x,0),eq(x,0),'hyp',absurd(obtain(p,U(i,p),readEntry(c,d,i),obtain(q,D(i,q),readEntry(e,f,i),lastContr))))
lemma('scope_dyck_last',[a,b,c,d,e,f,L,i,x],[...hs,prefix,final,eq(s(i),L),B(i,x)],eq(x,0),lastAns)
lemma('scope_dyck_bit',[x],[le(x,1)],either(eq(x,0),eq(x,1)),intro(eqLE(x,1,'hyp',pos(x))))
const [inside,outside,total]=vars('inside outside total')
const sum=add(add(inside,outside),1)
const ineq=change(t=>le(s(inside),t),sum,total,'hyp',witness(outside,'ring'))
const outeq=change(t=>le(s(outside),t),sum,total,'hyp',witness(inside,'ring'))
lemma('scope_dyck_part_bounds',[inside,outside,total],[eq(sum,total)],conj(lt(inside,total),lt(outside,total)),both(ineq,outeq))
const [ka,kb,kn,kx,ky,ki,ku,kv,jidx,ju,jv]=vars('pathCode pathStride pathLength pathStart pathEnd pathIndex pathValue pathPrev instPathIdx instPathValue instPathPrev')
const descend=every([jidx,ju,jv],impl(lt(jidx,kn),E(ka,kb,jidx,ju),E(ka,kb,s(jidx),jv),le(jv,ju)))
const pathInv=i=>impl(le(i,kn),all(ju,impl(E(ka,kb,i,ju),le(ju,kx))))
const pathBase=intro(gen(ku,intro(change(t=>le(t,kx),kx,ku,sym(sameEntry(ka,kb,0,ku,kx)),refl(kx)))))
const pathPrev=invoke([ju],[E(ka,kb,ki,ju)],le(ju,kx),[kv],['hyp'],mp(le(ki,kn),'hyp',weaken(ki,kn)))
const pathDesc=invoke([jidx,ju,jv],[lt(jidx,kn),E(ka,kb,jidx,ju),E(ka,kb,s(jidx),jv)],le(jv,ju),[ki,kv,ku])
const pathStep=intro(gen(ku,intro(obtain(kv,E(ka,kb,ki,kv),readEntry(ka,kb,ki),trans(ku,kv,kx,pathDesc,pathPrev)))))
const pathFinal=invoke([ju],[E(ka,kb,kn,ju)],le(ju,kx),[ky],['hyp'],mp(le(kn,kn),spec(jidx,pathInv(jidx),kn,induct(ki,pathBase,pathStep)),refl(kn)))
lemma('scope_dyck_path_desc',[ka,kb,kn,kx,ky],[E(ka,kb,0,kx),E(ka,kb,kn,ky),descend],le(ky,kx),pathFinal)
const ids=['beta_append','scope_dyck_length','scope_dyck_equal_counts','scope_dyck_head','scope_dyck_last','scope_dyck_bit','list_trace_offset','scope_dyck_part_bounds','scope_dyck_path_desc']
const Formula=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
function pack(ps){return ps.length===1?ps[0]:both(ps[0],pack(ps.slice(1)))}
const id='scope_dyck_order';lemma(id,[],[],conj(...ids.map(Formula)),pack(ids.map(x=>use(x))))
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);if(!result.ok){console.log(JSON.stringify(result.trial.issues.map(({reason,path,goal})=>({reason,path,goal}))));process.exitCode=1}else{const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
