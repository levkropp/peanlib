import '../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,every,all,exists,ex,gen,gens,intro,intros,mp,both,lemma,apply,use,request,witness,witnesses,via,rw,sym,absurd,cases,have,invoke,spec,induct,obtain,obtainAll,unpack,left,right,pack} from '../tools/calculus.mjs'
import {refl,zero,ltLe,conflict,convert,timesLt,notLe,change,weaken,strict,unsucc,succLe,trans,ne,cancelMulLt} from '../tools/order.mjs'
import {quotient as Q,gcd as G,coprime as C} from '../tools/graphs.mjs'
import {divides as dvd,entry as E} from '../tools/sequence.mjs'
import {pos,dvdLE,factor,reverse} from '../tools/divisibility.mjs'
import {mulCancel} from '../tools/mod-cancel.mjs'
import {useG,sameG,gb,ga} from '../tools/euclid.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'

const [n,a,b,c,d]=vars('input left right otherLeft otherRight')
const aNonzero=intro(mp(eq(n,0),'hyp',via(mul(a,b),sym(),mul(0,b),rw(a,0,'hyp'),'ring')))
const bNonzero=intro(mp(eq(n,0),'hyp',via(mul(a,b),sym(),mul(a,0),rw(b,0,'hyp'),'ring')))
const aPos=pos(a,aNonzero),bPos=pos(b,bNonzero)
const aBound=dvdLE(a,n,witness(b,'hyp'),'hyp')
const q=apply('division_quotient',[n,a,b,0],[both(aPos,via(mul(a,b),'ring','hyp'))])
lemma('div_pair_bounds',[n,a,b],[neg(eq(n,0)),eq(mul(a,b),n)],conj(lt(0,a),le(a,n),Q(n,a,b),lt(0,b)),both(aPos,both(aBound,both(q,bPos))))
lemma('div_pair_active',[n,a],[lt(0,a),le(a,n)],neg(eq(n,0)),intro(conflict(0,a,'hyp',change(t=>le(a,t),n,0,'hyp','hyp'))))
const leftProduct=mul(a,b),rightProduct=mul(c,d)
const greater=timesLt(a,c,b,d,'hyp',bPos,'hyp')
const contradict=mp(lt(n,n),use('lt_irrefl',n),change(t=>lt(n,t),rightProduct,n,'hyp',change(t=>lt(t,rightProduct),leftProduct,n,'hyp',greater)))
lemma('div_pair_reverse_order',[n,a,b,c,d],[neg(eq(n,0)),lt(a,c),eq(mul(a,b),n),eq(mul(c,d),n)],lt(d,b),
  notLe(b,d,intro(contradict)))
lemma('div_pair_swap',[n,a,b],[eq(mul(a,b),n)],eq(mul(b,a),n),via(mul(a,b),'ring','hyp'))
lemma('div_pair_one',[],[],conj(Q(1,1,1),eq(mul(1,1),1)),both(apply('division_quotient',[1,1,1,0],[both(refl(1),'ring')]),'ring'))

lemma('div_pair_index_order',[a,b],[le(s(a),b)],lt(a,b),'hyp')
const nzA=intro(mp(eq(n,0),'hyp',apply('dvd_zero_left',[n],[change(t=>dvd(t,n),a,0,'hyp','hyp')])))
lemma('complement_divisor_bounds',[n,a],[neg(eq(n,0)),dvd(a,n)],conj(lt(0,a),le(a,n)),both(pos(a,nzA),dvdLE(a,n)))
lemma('complement_one_dvd',[n],[],dvd(1,n),use('one_divides',n))
lemma('complement_self_dvd',[n],[],dvd(n,n),use('divides_self',n))
{
const [d,q,k,x,g,n]=vars('factor quotient index point gcd input')
const scaled=apply('gcd_scale',[q,k,1,d],[apply('gcd_one_of_coprime',[q,k])])
const gOne=change(t=>G(mul(d,q),mul(d,k),t),mul(d,1),d,'ring',scaled)
const ltScale=change(t=>lt(mul(d,k),t),mul(q,d),mul(d,q),'ring',change(t=>lt(t,mul(q,d)),mul(k,d),mul(d,k),'ring',timesLt(k,q,d,d,'hyp','hyp',refl(d))))
lemma('gcd_fiber_forward',[d,q,k],[lt(0,d),lt(k,q),C(q,k)],conj(lt(mul(d,k),mul(d,q)),G(mul(d,q),mul(d,k),d)),both(ltScale,gOne))
const ltBack=cancelMulLt(k,q,d,change(t=>lt(mul(k,d),t),mul(d,q),mul(q,d),'ring',change(t=>lt(t,mul(d,q)),mul(d,k),mul(k,d),'ring',change(t=>lt(t,mul(d,q)),x,mul(d,k),sym(),'hyp'))))
const scaledBack=change(t=>G(mul(d,q),t,mul(d,g)),mul(d,k),x,'hyp',apply('gcd_scale',[q,k,g,d]))
const common=sameG(mul(d,q),x,mul(d,g),d,scaledBack,'hyp')
const nz=intro(mp(eq(0,d),ne(0,d),sym()))
const geq=mulCancel(g,1,d,via(mul(d,g),'ring',d,common,'ring'),nz)
const cop=reverse(C(q,k),eq(g,1),apply('coprime_iff_gcd_one',[q,k,g]),geq)
const result=witness(k,pack('hyp',ltBack,cop))
lemma('gcd_fiber_reverse',[d,q,x],[lt(0,d),lt(x,mul(d,q)),G(mul(d,q),x,d)],ex(k,conj(eq(mul(d,k),x),lt(k,q),C(q,k))),
  factor(d,x,k,useG(q,k,g,result),gb(mul(d,q),x,d)))
lemma('gcd_fiber_divisor',[n,x,g],[G(n,x,g)],dvd(g,n),ga(n,x,g))
lemma('gcd_fiber_mul_strict',[d,x,k],[lt(0,d),lt(x,k)],lt(mul(d,x),mul(d,k)),
  change(t=>lt(mul(d,x),t),mul(k,d),mul(d,k),'ring',change(t=>lt(t,mul(k,d)),mul(x,d),mul(d,x),'ring',timesLt(x,k,d,d,'hyp','hyp',refl(d)))))
}
const sumStep=(a,b,c,d,L)=>{
 const [i,x,y]=vars('sumIndex total value')
 return every([i,x,y],impl(lt(i,L),E(a,b,i,x),E(c,d,i,y),E(a,b,s(i),add(x,y))))
}
const stepAt=(a,b,c,d,L,i,x,y,ds=[])=>{
 const [j,p,q]=vars('stepIndex total value')
 return invoke([j,p,q],[lt(j,L),E(a,b,j,p),E(c,d,j,q)],E(a,b,s(j),add(p,q)),[i,x,y],ds)
}
const itemChange=(a,b,c,d,L,j)=>{
 const [i,x,y]=vars('itemIndex oldValue newValue')
 return every([i,x,y],impl(lt(i,L),E(a,b,i,x),E(c,d,i,y),and(imp(eq(i,j),eq(y,s(x))),imp(neg(eq(i,j)),eq(y,x)))))
}
const hitPieces=(a,b,c,d,e,f,g,h,L,j,X,Y)=>[
  E(a,b,0,0),E(c,d,0,0),E(a,b,L,X),E(c,d,L,Y),lt(j,L),
  sumStep(a,b,e,f,L),sumStep(c,d,g,h,L),itemChange(e,f,g,h,L,j)
]
{
const [a,b,c,d,e,f,g,h,L,j,X,Y,i,x,y,p,q,u,w,tx,ty,ti,tv,tw,k]=vars('oldSumCode oldSumStride newSumCode newSumStride oldItems oldStride newItems newStride length hit oldTotal newTotal index oldPrefix newPrefix prevOld prevNew oldItem newItem formalOld formalNew formalIndex formalItem formalOther specIndex')
const R=(i,x,y)=>and(imp(le(i,j),eq(y,x)),imp(lt(j,i),eq(y,s(x))))
const S=i=>imp(le(i,L),every([x,y],impl(E(a,b,i,x),E(c,d,i,y),R(i,x,y))))
const ex=sameEntry(a,b,0,x,0)
const ey=sameEntry(c,d,0,y,0)
const base=intro(gens([x,y],intros(2,both(intro(via(0,ey,sym(ex))),intro(absurd(conflict(j,0,'hyp',zero(j))))))))
const prev=invoke([tx,ty],[E(a,b,i,tx),E(c,d,i,ty)],R(i,tx,ty),[p,q],['hyp','hyp'],mp(le(i,L),'hyp',weaken(i,L)))
const old=stepAt(a,b,e,f,L,i,p,u)
const next=stepAt(c,d,g,h,L,i,q,w)
const eOld=sameEntry(a,b,s(i),x,add(p,u),'hyp',old)
const eNew=sameEntry(c,d,s(i),y,add(q,w),'hyp',next)
const ch=invoke([ti,tv,tw],[lt(ti,L),E(e,f,ti,tv),E(g,h,ti,tw)],and(imp(eq(ti,j),eq(tw,s(tv))),imp(neg(eq(ti,j)),eq(tw,tv))),[i,u,w])
const prevEq=mp(le(i,j),left(imp(lt(j,i),eq(q,s(p))),prev),trans(i,s(i),j,use('le_succ',i),'hyp'))
const notEq=intro(mp(lt(i,i),use('lt_irrefl',i),change(t=>le(s(i),t),j,i,sym(),'hyp')))
const sameItem=mp(neg(eq(i,j)),right(imp(eq(i,j),eq(w,s(u))),ch),notEq)
const before=intro(rw(x,add(p,u),eOld,rw(y,add(q,w),eNew,rw(q,p,prevEq,rw(w,u,sameItem,'ring')))))
const eqHitPrev=mp(le(i,j),left(imp(lt(j,i),eq(q,s(p))),prev),change(t=>le(i,t),i,j,'hyp',refl(i)))
const incItem=mp(eq(i,j),left(imp(neg(eq(i,j)),eq(w,u)),ch))
const atHit=rw(x,add(p,u),eOld,rw(y,add(q,w),eNew,rw(q,p,eqHitPrev,rw(w,s(u),incItem,'ring'))))
const pastStrict=strict(j,i,unsucc(j,i),intro(mp(eq(i,j),'hyp',sym())))
const pastPrev=mp(lt(j,i),right(imp(le(i,j),eq(q,p)),prev),pastStrict)
const pastItem=mp(neg(eq(i,j)),right(imp(eq(i,j),eq(w,s(u))),ch))
const afterHit=rw(x,add(p,u),eOld,rw(y,add(q,w),eNew,rw(q,s(p),pastPrev,rw(w,u,pastItem,'ring'))))
const after=intro(cases(eq(y,s(x)),eq(i,j),atHit,afterHit))
const advance=intro(gens([x,y],intros(2,obtain(p,E(a,b,i,p),readEntry(a,b,i),obtain(q,E(c,d,i,q),readEntry(c,d,i),obtain(u,E(e,f,i,u),readEntry(e,f,i),obtain(w,E(g,h,i,w),readEntry(g,h,i),both(before,after))))))))
const last=invoke([tx,ty],[E(a,b,L,tx),E(c,d,L,ty)],R(L,tx,ty),[X,Y],['hyp','hyp'],mp(le(L,L),spec(k,S(k),L),refl(L)))
const goal=have(all(i,S(i)),induct(i,base,advance),mp(lt(j,L),right(imp(le(L,j),eq(Y,X)),last)))
lemma('partition_one_hit_sum',[a,b,c,d,e,f,g,h,L,j,X,Y],hitPieces(a,b,c,d,e,f,g,h,L,j,X,Y),eq(Y,s(X)),goal)
}
const hitWitness=(X,Y)=>{
 const [a,b,c,d,e,f,g,h,L,j]=vars('oldSumCode oldSumStride newSumCode newSumStride oldCountCode oldCountStride newCountCode newCountStride keyCount hitIndex')
 return exists([a,b,c,d,e,f,g,h,L,j],conj(...hitPieces(a,b,c,d,e,f,g,h,L,j,X,Y)))
}
{
const [A,B,N,end,i,x,y,c,d,e,f,g,h,a,b,L,j,k,t]=vars('outerCode outerStride inputLength finalCount index value predecessor oldSumCode oldSumStride newSumCode newSumStride oldItemCode oldItemStride newItemCode newItemStride keyCount hitIndex formalIndex formalValue')
const outer=every([k,t,y],impl(lt(k,N),E(A,B,k,t),E(A,B,s(k),y),hitWitness(t,y)))
const S=i=>imp(le(i,N),all(x,imp(E(A,B,i,x),eq(x,i))))
const base=intro(gen(x,intro(sameEntry(A,B,0,x,0))))
const prev=invoke([t],[E(A,B,i,t)],eq(t,i),[y],['hyp'],mp(le(i,N),'hyp',weaken(i,N)))
const [k0,t0,x0]=vars('formalOuterIndex formalOldSum formalNewSum')
const step=invoke([k0,t0,x0],[lt(k0,N),E(A,B,k0,t0),E(A,B,s(k0),x0)],hitWitness(t0,x0),[i,y,x])
const inside=apply('partition_one_hit_sum',[c,d,e,f,g,h,a,b,L,j,y,x])
const next=via(s(y),inside,rw(y,i,prev))
const advance=intro(gen(x,intro(obtain(y,E(A,B,i,y),readEntry(A,B,i),obtainAll([c,d,e,f,g,h,a,b,L,j],conj(...hitPieces(c,d,e,f,g,h,a,b,L,j,y,x)),step,unpack(hitPieces(c,d,e,f,g,h,a,b,L,j,y,x),'hyp',next))))))
const goal=have(all(i,S(i)),induct(i,base,advance),invoke([t],[E(A,B,N,t)],eq(t,N),[end],['hyp'],mp(le(N,N),spec(k,S(k),N),refl(N))))
lemma('partition_total_sum',[A,B,N,end],[E(A,B,0,0),E(A,B,N,end),outer],eq(end,N),goal)
}
const ids=['div_pair_index_order','div_pair_bounds','div_pair_active','div_pair_reverse_order','div_pair_swap','div_pair_one','mul_quotient_of_dvd','complement_divisor_bounds','complement_one_dvd','complement_self_dvd','beta_append','gcd_fiber_forward','gcd_fiber_reverse','gcd_fiber_divisor','gcd_fiber_mul_strict','partition_one_hit_sum','partition_total_sum']
const form=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
function packAll(ps){return ps.length===1?ps[0]:both(ps[0],packAll(ps.slice(1)))}
lemma('scope_totient_divisor_sum',[],[],conj(...ids.map(form)),packAll(ids.map(x=>use(x))))
if(process.argv.includes('--debug')){
const proof=request('scope_totient_divisor_sum')
const paths=[[2,1,70,2,1,1,1,1,1,1,1,2,2],[2,1,70,2,1,1,1,1,1,1,1,3,2,3,2,2,2]]
for(const p of paths){console.log(proof[2][1][p[2]][0]);let t=proof;for(const i of p)t=t?.[i];console.log(JSON.stringify(t));console.log(JSON.stringify(p.slice(0,-3).reduce((x,i)=>x?.[i],proof)).slice(0,2500))}
process.exit(0)
}
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const proof=request('scope_totient_divisor_sum'),result=await worker.verify([...proof.slice(0,2),'?'],proof);if(!result.ok){console.log(JSON.stringify({keys:Object.keys(result.trial),issues:result.trial.issues?.map(x=>({reason:x.reason,path:x.path,goal:x.goal?.toString().slice(0,250)})),error:result.trial.error}));process.exitCode=1}else{const rec=saveResult(result,join(out,'scope_totient_divisor_sum'));console.log(rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
