import '../../tools/proofs.mjs'
import './rough-full-trace-helper.mjs'
import './rough-full-multiple-helper.mjs'
import './rough-full-rational-helper.mjs'
import {entries,v,vars,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,lemma,request,use,apply,have,invoke,induct,spec,cases,absurd,congr} from '../../tools/calculus.mjs'
import {entry as E,divides as dvd,prime as Pr} from '../../tools/sequence.mjs'
import {quotient as Q} from '../../tools/graphs.mjs'
import {readEntry,sameEntry} from '../../tools/entry.mjs'
import {refl,zero,fromEq,trans,plus,times,change,weaken,strict,ne,conflict,posSucc,ltLe,leLt,succLe} from '../../tools/order.mjs'
import {dvdLE} from '../../tools/divisibility.mjs'
import {nonzero} from '../../tools/prime.mjs'
import fs from 'node:fs'
const part=(fs,i,h='hyp')=>fs.length===1?h:i===0?left(conj(...fs.slice(1)),h):part(fs.slice(1),i-1,right(fs[0],h))
const sel=(k,p)=>and(le(k,p),Pr(p))
const bad=(k,n)=>{const p=v('roughPrime');return ex(p,and(sel(k,p),dvd(p,n)))}
const countStep=(k,i,x,y)=>and(imp(bad(k,s(i)),eq(y,s(x))),imp(neg(bad(k,s(i))),eq(y,x)))
const floorStep=(k,i,p,x,y)=>{const q=v('quot');return and(imp(sel(k,p),ex(q,and(Q(i,p,q),eq(y,add(x,q))))),imp(neg(sel(k,p)),eq(y,x)))}
const countSteps=(k,N,a,b)=>{const [i,x,y]=vars('countIndex countPrev countNext');return every([i,x,y],impl(lt(i,N),E(a,b,i,x),E(a,b,s(i),y),countStep(k,i,x,y)))}
const countParts=(k,N,a,b,R)=>[E(a,b,0,0),E(a,b,N,R),countSteps(k,N,a,b)]
const countGraph=(...args)=>conj(...countParts(...args))
const floorSteps=(k,i,L,a,b)=>{const [p,x,y]=vars('floorP floorPrev floorNext');return every([p,x,y],impl(lt(p,L),E(a,b,p,x),E(a,b,s(p),y),floorStep(k,i,p,x,y)))}
const floorParts=(k,i,L,a,b,F)=>[E(a,b,0,0),E(a,b,L,F),floorSteps(k,i,L,a,b)]
const floorGraph=(...args)=>conj(...floorParts(...args))
const floorExists=(k,i,L,F)=>{const [a,b]=vars('floorCode floorStride');return ex(a,ex(b,floorGraph(k,i,L,a,b,F)))}
const floorSeriesSteps=(k,N,a,b)=>{const [i,F]=vars('seriesIndex seriesValue');return every([i,F],impl(le(i,N),E(a,b,i,F),floorExists(k,i,s(N),F)))}
const seriesParts=(k,N,a,b,F)=>[E(a,b,N,F),floorSeriesSteps(k,N,a,b)]
const floorSeries=(...args)=>conj(...seriesParts(...args))
const weightStep=(k,p,d,w,d1,w1)=>and(imp(sel(k,p),and(eq(d1,mul(p,d)),eq(w1,add(d,mul(p,w))))),imp(neg(sel(k,p)),and(eq(d1,d),eq(w1,w))))
const weightSteps=(k,L,a,b,c,d)=>{const [p,u,v,u1,v1]=vars('weightIndex weightDen weightNum weightNextDen weightNextNum');return every([p,u,v,u1,v1],impl(lt(p,L),E(a,b,p,u),E(c,d,p,v),E(a,b,s(p),u1),E(c,d,s(p),v1),weightStep(k,p,u,v,u1,v1)))}
const weightParts=(k,L,a,b,c,d,D,W)=>[E(a,b,0,1),E(c,d,0,0),E(a,b,L,D),E(c,d,L,W),weightSteps(k,L,a,b,c,d)]
const weightGraph=(...args)=>conj(...weightParts(...args))
const fsAt=(k,i,L,a,b,p,x,y,h='hyp')=>{const [j,u,v]=vars('fStepIndex fStepPrev fStepNext');return invoke([j,u,v],[lt(j,L),E(a,b,j,u),E(a,b,s(j),v)],floorStep(k,i,j,u,v),[p,x,y],['hyp','hyp','hyp'],h)}
const csAt=(k,N,a,b,i,x,y,h='hyp')=>{const [j,u,v]=vars('cStepIndex cStepPrev cStepNext');return invoke([j,u,v],[lt(j,N),E(a,b,j,u),E(a,b,s(j),v)],countStep(k,j,u,v),[i,x,y],['hyp','hyp','hyp'],h)}
const wsAt=(k,L,a,b,c,d,p,x,y,x1,y1,h='hyp')=>{const [j,u,v,U,V]=vars('wStepIndex wStepDen wStepNum wStepNextDen wStepNextNum');return invoke([j,u,v,U,V],[lt(j,L),E(a,b,j,u),E(c,d,j,v),E(a,b,s(j),U),E(c,d,s(j),V)],weightStep(k,j,u,v,U,V),[p,x,y,x1,y1],['hyp','hyp','hyp','hyp','hyp'],h)}
const seriesAt=(k,N,a,b,i,F,h='hyp')=>{const [j,x]=vars('seriesReadIndex seriesReadValue');return invoke([j,x],[le(j,N),E(a,b,j,x)],floorExists(k,j,s(N),x),[i,F],['hyp','hyp'],h)}
// Direct quotient transition equivalence; no host quotient arithmetic premise.
{
 const [i,p,x,y]=vars('qtIndex qtP qtOld qtNew')
 const D=dvd(p,s(i)),cond=(x,y)=>and(imp(D,eq(y,s(x))),imp(neg(D),eq(y,x)))
 const yes=both(intro('rfl'),intro(absurd(mp(D,'hyp','hyp'))))
 const no=both(intro(absurd(mp(D,'hyp','hyp'))),intro('rfl'))
 const carry=apply('scope_count_multiple_step',[i,p,x,s(x)],['hyp',yes])
 const same=apply('scope_count_multiple_step',[i,p,x,x],['hyp',no])
 lemma('scope_full_rough_quot_transition',[i,p,x,y],[Q(i,p,x),Q(s(i),p,y)],cond(x,y),both(
   intro(apply('quotient_unique',[s(i),p,y,s(x)],['hyp',carry])),
   intro(apply('quotient_unique',[s(i),p,y,x],['hyp',same]))))
}
// A complete floor scan with input i=0 has endpoint zero.
{
 const [k,L,a,b,F,i,x,y,q]=vars('fzK fzL fzCode fzStride fzEnd fzI fzX fzY fzQ')
 const fs=floorParts(k,0,L,a,b,F),st=fs[2]
 const at=i=>{const u=v('fzRead');return all(u,impl(le(i,L),E(a,b,i,u),eq(u,0)))}
 const base=gen(x,intros(2,sameEntry(a,b,0,x,0)))
 const u=v('fzReadAt'),z=v('fzCongr');const ih=invoke([u],[le(i,L),E(a,b,i,u)],eq(u,0),[x],[weaken(i,L,'hyp'),'hyp'])
 const local=fsAt(k,0,L,a,b,i,x,y)
 const selYes=obtain(q,and(Q(0,i,q),eq(y,add(x,q))),mp(sel(k,i),left(imp(neg(sel(k,i)),eq(y,x)),local)),unpack([Q(0,i,q),eq(y,add(x,q))],'hyp',
   via(add(x,q),'hyp',add(x,0),congr(z,add(x,z),q,0,apply('quotient_zero',[i,q])) ,x,'ring',ih)))
 const selNo=via(x,mp(neg(sel(k,i)),right(imp(sel(k,i),ex(q,and(Q(0,i,q),eq(y,add(x,q))))),local)),ih)
 const step=gen(y,intros(2,obtain(x,E(a,b,i,x),readEntry(a,b,i),cases(eq(y,0),sel(k,i),selYes,selNo))))
 const body=invoke([x],[le(L,L),E(a,b,L,x)],eq(x,0),[F],[refl(L),'hyp'],spec(i,at(i),L,induct(i,base,step)))
 lemma('scope_full_rough_floor_zero',[k,L,a,b,F],[floorGraph(k,0,L,a,b,F)],eq(F,0),unpack(fs,'hyp',body))
}

// Pointwise floor scan comparison with an explicitly selected strict-witness index.
{
 const [k,i,L,a,b,A,c,d,B,t,p,x,y,u,V,q,r]=vars('fpK fpI fpL fpAC fpAB fpA fpBC fpBB fpB fpT fpP fpX fpY fpU fpV fpQ fpR')
 const f1=floorParts(k,i,L,a,b,A),f2=floorParts(k,s(i),L,c,d,B)
 const witnessCondition=imp(lt(t,L),and(sel(k,t),dvd(t,s(i))))
 const delta=(p,x,y,u,V,q,r)=>conj(eq(u,add(x,q)),eq(V,add(y,r)),le(q,r),imp(eq(p,t),lt(q,r)))
 const deltaTarget=ex(q,ex(r,delta(p,x,y,u,V,q,r)))
 const local1=fsAt(k,i,L,a,b,p,x,u),local2=fsAt(k,s(i),L,c,d,p,y,V)
 const group1=ex(q,and(Q(i,p,q),eq(u,add(x,q)))),group2=ex(r,and(Q(s(i),p,r),eq(V,add(y,r))))
 const sel1=mp(sel(k,p),left(imp(neg(sel(k,p)),eq(u,x)),local1))
 const sel2=mp(sel(k,p),left(imp(neg(sel(k,p)),eq(V,y)),local2))
 const dAt=dvd(p,s(i))
 const qt=apply('scope_full_rough_quot_transition',[i,p,q,r])
 const qEqSucc=(proof='hyp')=>mp(dAt,left(imp(neg(dAt),eq(r,q)),qt),proof)
 const qEq=(proof='hyp')=>mp(neg(dAt),right(imp(dAt,eq(r,s(q))),qt),proof)
 const qLe=cases(le(q,r),dAt,change(z=>le(q,z),s(q),r,sym(qEqSucc()),use('le_succ',q)),fromEq(q,r,sym(qEq())))
 const tLt=change(z=>lt(z,L),p,t,'hyp','hyp')
 const actualWitness=mp(lt(t,L),'hyp',tLt)
 const selectedAt=change(z=>sel(k,z),t,p,sym(),left(dvd(t,s(i)),actualWitness))
 const dvdAt=change(z=>dvd(z,s(i)),t,p,sym(),right(sel(k,t),actualWitness))
 const strictHere=intro(change(z=>lt(q,z),s(q),r,sym(qEqSucc(dvdAt)),refl(s(q))))
 const selected=obtain(q,and(Q(i,p,q),eq(u,add(x,q))),sel1,
   unpack([Q(i,p,q),eq(u,add(x,q))],'hyp',
     obtain(r,and(Q(s(i),p,r),eq(V,add(y,r))),sel2,
       unpack([Q(s(i),p,r),eq(V,add(y,r))],'hyp',
         witnesses([q,r],pack('hyp','hyp',qLe,strictHere))))))
 const unchanged1=mp(neg(sel(k,p)),right(imp(sel(k,p),group1),local1))
 const unchanged2=mp(neg(sel(k,p)),right(imp(sel(k,p),group2),local2))
 const unchanged=witnesses([0,0],pack(via(x,unchanged1,'ring'),via(y,unchanged2,'ring'),refl(0),
   intro(absurd(mp(sel(k,p),'hyp',selectedAt)))))
 const steps=gens([p,x,y,u,V],intros(5,cases(deltaTarget,sel(k,p),selected,unchanged)))
 const target=and(le(A,B),imp(lt(t,L),lt(A,B)))
 const body=apply('scope_rough_trace_bound',[a,b,c,d,L,A,B,t],['hyp','hyp','hyp','hyp',steps])
 lemma('scope_full_rough_floor_pair',[k,i,L,a,b,A,c,d,B,t],[floorGraph(k,i,L,a,b,A),floorGraph(k,s(i),L,c,d,B),witnessCondition],target,
   unpack(f1,'hyp',unpack(f2,'hyp',body)))
}
// Every valid floor graph for consecutive outer inputs is monotone, and
// genuinely strictly increases when the new positive integer has a selected prime divisor.
{
 const [k,N,i,F,G,a,b,c,d,p]=vars('fstK fstN fstI fstF fstG fstA fstB fstC fstD fstP')
 const L=s(N)
 const cond=bad(k,s(i))
 const pair=(t,w)=>apply('scope_full_rough_floor_pair',[k,i,L,a,b,F,c,d,G,t],['hyp','hyp',w])
 const weak=left(imp(lt(L,L),lt(F,G)),pair(L,intro(absurd(mp(lt(L,L),use('lt_irrefl',L))))))
 const pLe=trans(p,s(i),N,dvdLE(p,s(i),'hyp',nonzero(s(i),posSucc(i))),'hyp')
 const pLt=leLt(p,N,L,pLe,refl(L))
 const strong=intro(obtain(p,and(sel(k,p),dvd(p,s(i))),'hyp',
   unpack([sel(k,p),dvd(p,s(i))],'hyp',
     mp(lt(p,L),right(le(F,G),pair(p,intro(pack('hyp','hyp')))),pLt))))
 const body=both(weak,strong)
 lemma('scope_full_rough_floor_transition',[k,N,i,F,G],[lt(i,N),floorExists(k,i,L,F),floorExists(k,s(i),L,G)],
   and(le(F,G),imp(cond,lt(F,G))),
   obtainAll([a,b],floorGraph(k,i,L,a,b,F),'hyp',obtainAll([c,d],floorGraph(k,s(i),L,c,d,G),'hyp',body)))
}
// Induction through the entire rough-prefix table versus the entire independent
// floor-series table. Only graph correctness is assumed; the bound is derived in PA.
{
 const [k,N,a,b,R,c,d,F,i,x,y,U,V]=vars('cbK cbN cbRA cbRB cbR cbFA cbFB cbF cbI cbX cbY cbNextX cbNextY')
 const cp=countParts(k,N,a,b,R),sp=seriesParts(k,N,c,d,F)
 const at=i=>{const [r,f]=vars('countRead floorRead');return every([r,f],impl(le(i,N),E(a,b,i,r),E(c,d,i,f),le(r,f)))}
 const base=gens([x,y],intros(3,change(z=>le(z,y),0,x,sym(sameEntry(a,b,0,x,0)),zero(y))))
 const [j,z]=vars('cbOldR cbOldF')
 const ih=invoke([j,z],[le(i,N),E(a,b,i,j),E(c,d,i,z)],le(j,z),[x,y],[weaken(i,N,'hyp'),'hyp','hyp'])
 const countLocal=csAt(k,N,a,b,i,x,U)
 const oldFS=have(le(i,N),weaken(i,N,'hyp'),seriesAt(k,N,c,d,i,y))
 const newFS=seriesAt(k,N,c,d,s(i),V)
 const pair=apply('scope_full_rough_floor_transition',[k,N,i,y,V],['hyp',oldFS,newFS])
 const cond=bad(k,s(i)),floorWeak=left(imp(cond,lt(y,V)),pair)
 const floorStrong=mp(cond,right(le(y,V),pair),'hyp')
 const countInc=mp(cond,left(imp(neg(cond),eq(U,x)),countLocal))
 const countSame=mp(neg(cond),right(imp(cond,eq(U,s(x))),countLocal))
 const yes=change(z=>le(z,V),s(x),U,sym(countInc),trans(s(x),s(y),V,succLe(x,y,ih),floorStrong))
 const no=change(z=>le(z,V),x,U,sym(countSame),trans(x,y,V,ih,floorWeak))
 const adv=gens([U,V],intros(3,obtain(x,E(a,b,i,x),readEntry(a,b,i),obtain(y,E(c,d,i,y),readEntry(c,d,i),cases(le(U,V),cond,yes,no)))))
 const result=invoke([j,z],[le(N,N),E(a,b,N,j),E(c,d,N,z)],le(j,z),[R,F],[refl(N),'hyp','hyp'],spec(i,at(i),N,induct(i,base,adv)))
 lemma('scope_full_rough_count_bound',[k,N,a,b,R,c,d,F],[countGraph(k,N,a,b,R),floorSeries(k,N,c,d,F)],le(R,F),
   unpack(cp,'hyp',unpack(sp,'hyp',result)))
}
// The actual selected-prime rational numerator/denominator scan and the full
// quotient sum scan have the complete scaled relationship at every prefix.
{
 const [k,N,a,b,F,c,d,e,f,D,W,i,x,u,v,X,U,V,q]=vars('wbK wbN wbFA wbFB wbF wbDA wbDB wbWA wbWB wbD wbW wbI wbX wbU wbV wbNextX wbNextU wbNextV wbQ')
 const [z]=vars("weightCongr");const L=s(N),fp=floorParts(k,N,L,a,b,F),wp=weightParts(k,L,c,d,e,f,D,W)
 const at=i=>{const [x,u,v]=vars('weightReadF weightReadD weightReadW');return every([x,u,v],impl(le(i,L),E(a,b,i,x),E(c,d,i,u),E(e,f,i,v),le(mul(x,u),mul(N,v))))}
 const bx=sameEntry(a,b,0,x,0),bu=sameEntry(c,d,0,u,1),bv=sameEntry(e,f,0,v,0)
 const base=gens([x,u,v],intros(4,fromEq(mul(x,u),mul(N,v),via(mul(0,u),congr(z,mul(z,u),x,0,bx),mul(N,0),'ring',congr(z,mul(N,z),0,v,sym(bv))))))
 const [j,jd,jw]=vars('wbPrevF wbPrevD wbPrevW')
 const ih=invoke([j,jd,jw],[le(i,L),E(a,b,i,j),E(c,d,i,jd),E(e,f,i,jw)],le(mul(j,jd),mul(N,jw)),[x,u,v],[weaken(i,L,'hyp'),'hyp','hyp','hyp'])
 const fLocal=fsAt(k,N,L,a,b,i,x,X), wLocal=wsAt(k,L,c,d,e,f,i,u,v,U,V)
 const fYes=mp(sel(k,i),left(imp(neg(sel(k,i)),eq(X,x)),fLocal))
 const wYes=mp(sel(k,i),left(imp(neg(sel(k,i)),and(eq(U,u),eq(V,v))),wLocal))
 const wNo=mp(neg(sel(k,i)),right(imp(sel(k,i),and(eq(U,mul(i,u)),eq(V,add(u,mul(i,v))))),wLocal))
 const qLe=apply('quotient_lower',[N,i,q])
 const selectResult=apply('scope_reciprocal_sum_step',[N,i,q,x,u,v],[qLe,ih])
 const selected=obtain(q,and(Q(N,i,q),eq(X,add(x,q))),fYes,
   unpack([Q(N,i,q),eq(X,add(x,q))],'hyp',
   unpack([eq(U,mul(i,u)),eq(V,add(u,mul(i,v)))],wYes,
   change(z=>le(mul(X,U),mul(N,z)),add(u,mul(i,v)),V,sym(),
   change(z=>le(mul(X,z),mul(N,add(u,mul(i,v)))),mul(i,u),U,sym(),
   change(z=>le(mul(z,mul(i,u)),mul(N,add(u,mul(i,v)))),add(q,x),X,via(add(x,q),'ring',sym()),selectResult))))))
 const unselected=have(eq(X,x),mp(neg(sel(k,i)),right(imp(sel(k,i),ex(q,and(Q(N,i,q),eq(X,add(x,q))))),fLocal)),
   unpack([eq(U,u),eq(V,v)],wNo,change(z=>le(mul(X,U),mul(N,z)),v,V,sym(),
   change(z=>le(mul(X,z),mul(N,v)),u,U,sym(),change(z=>le(mul(z,u),mul(N,v)),x,X,sym(),ih)))))
 const adv=gens([X,U,V],intros(4,obtain(x,E(a,b,i,x),readEntry(a,b,i),
   obtain(u,E(c,d,i,u),readEntry(c,d,i),obtain(v,E(e,f,i,v),readEntry(e,f,i),
   cases(le(mul(X,U),mul(N,V)),sel(k,i),selected,unselected))))))
 const result=invoke([j,jd,jw],[le(L,L),E(a,b,L,j),E(c,d,L,jd),E(e,f,L,jw)],le(mul(j,jd),mul(N,jw)),[F,D,W],
   [refl(L),'hyp','hyp','hyp'],spec(i,at(i),L,induct(i,base,adv)))
 lemma('scope_full_rough_weighted_bound',[k,N,a,b,F,c,d,e,f,D,W],[floorGraph(k,N,L,a,b,F),weightGraph(k,L,c,d,e,f,D,W)],le(mul(F,D),mul(N,W)),unpack(fp,'hyp',unpack(wp,'hyp',result)))
}
// This is the entire first-order coded counterpart: three explicit
// representation graphs, with all arithmetic conclusions derived, not assumed.
{
 const [k,N,a,b,R,c,d,F,e,f,g,h,D,W,fa,fb]=vars('fullK fullN fullRA fullRB fullR fullFA fullFB fullF fullDA fullDB fullWA fullWB fullD fullW fullInnerA fullInnerB')
 const cg=countGraph(k,N,a,b,R),sg=floorSeries(k,N,c,d,F),wg=weightGraph(k,s(N),e,f,g,h,D,W)
 const count=apply('scope_full_rough_count_bound',[k,N,a,b,R,c,d,F])
 const inner=unpack(seriesParts(k,N,c,d,F),'hyp',seriesAt(k,N,c,d,N,F,'hyp')) 
 const floorN=have(le(N,N),refl(N),inner)
 const weighted=obtainAll([fa,fb],floorGraph(k,N,s(N),fa,fb,F),floorN,apply('scope_full_rough_weighted_bound',[k,N,fa,fb,F,e,f,g,h,D,W]))
 const result=trans(mul(R,D),mul(F,D),mul(N,W),times(R,F,D,D,count,refl(D)),weighted)
 lemma('scope_rough_reciprocal_complete_graph',[k,N,a,b,R,c,d,F,e,f,g,h,D,W],[cg,sg,wg],le(mul(R,D),mul(N,W)),result)
}
export {sel,bad,countGraph,floorGraph,floorExists,floorSeries,weightGraph}



