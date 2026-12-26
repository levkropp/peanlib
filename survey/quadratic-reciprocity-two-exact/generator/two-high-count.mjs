import '../../tools/proofs.mjs'
import {vars,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,gen,gens,intro,intros,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,request,mp,both,left,right,cases,absurd,congr,witness,witnesses,pack,entries} from '../../tools/calculus.mjs'
import {prime as Pr,divides as dvd,either} from '../../tools/sequence.mjs'
import {quotient as Q,remainder as R,modEq as M,even as Ev} from '../../tools/graphs.mjs'
import {refl,zero,fromEq,trans,plus,times,timesLt,cancel,convert,change,ltLe,weaken,posSucc,notLt,notLe,strict,unsucc,eqLE,conflict,leLt,succLe,ne,posMul,posPred,plusLt} from '../../tools/order.mjs'
import {forward,reverse,iff,addRightCan,dvdLE} from '../../tools/divisibility.mjs'
import {readQ,readR,identity,remBound} from '../../tools/mod-order.mjs'
import {count} from '../../tools/count-graph.mjs'
import {declareCount} from '../../tools/counting.mjs'
import {readPower} from '../../tools/recursion.mjs'
process.env.EULER_SIGMA_LIB='1';process.env.QR_TERMINAL_LIB='1'
const {finish}=await import('../euclid-euler/sigma-traces.mjs')
await import('./reciprocity-terminal.mjs')
const [p,l,t,i,r,u,n,k,j,K,h0,h1]=vars('p half threshold i residue u n count earlier K h0 h1')
const twice=x=>mul(2,x)
const H=i=>exists([r],and(R(twice(s(i)),p,r),lt(l,r)))
const C=(n,k)=>count(H,n,k)
declareCount('scope_qr_two_count',[p,l],H)
const halves=[eq(p,s(add(l,l))),le(twice(t),l),le(l,s(twice(t)))]
const iSmall=leLt(twice(s(i)),twice(l),p,times(2,2,s(i),l,refl(2),'hyp'),fromEq(s(twice(l)),p,via(s(add(l,l)),'ring',sym())))
const remSelf=apply('division_remainder',[twice(s(i)),p,0,twice(s(i))],[both(iSmall,'ring')])
const high=lt(l,twice(s(i)))
const threshold=le(t,i)
const tLow=trans(l,s(twice(t)),s(twice(i)), 'hyp',succLe(twice(t),twice(i),times(2,2,t,i,refl(2),'hyp')))
const hi=convert(s(l),twice(s(i)),s(l),s(s(twice(i))),succLe(l,s(twice(i)),tLow))
const noHi=intro(conflict(l,twice(s(i)), 'hyp',trans(twice(s(i)),twice(t),l,times(2,2,s(i),t,refl(2),notLe(t,i)))))
const hiTo=intro(['dne',intro(mp(high,noHi,'hyp'))])
const hTo= intro(obtain(r,and(R(twice(s(i)),p,r),lt(l,r)),'hyp',unpack([R(twice(s(i)),p,r),lt(l,r)],'hyp',
 mp(high,hiTo,change(x=>lt(l,x),r,twice(s(i)),apply('remainder_unique',[twice(s(i)),p,r,twice(s(i))],['hyp',remSelf]),'hyp')))))
const toH=intro(witness(twice(s(i)),both(remSelf,hi)))
lemma('scope_qr_two_high_threshold',[p,l,t,i],[...halves,lt(i,l)],iff(H(i),threshold),both(hTo,toH))
const hs=[...halves]
const prop=(n,k)=>and(imp(le(n,t),eq(k,0)),imp(le(t,n),eq(n,add(t,k))))
const whole=n=>every([K],impl(le(n,l),C(n,K),prop(n,K)))
const baseEq=apply('scope_qr_two_count_at_zero',[p,l,K])
const base=gen(K,intros(2,both(intro(baseEq),intro(rw(t,0,eqLE(t,0,'hyp',zero(t)),rw(K,0,baseEq,'ring'))))))
const nBound=weaken(n,l)
const ih=invoke([h0],[le(n,l),C(n,h0)],prop(n,h0),[j],[nBound,'hyp'])
const stepEq=apply('scope_qr_two_count_at_succ',[p,l,n,j,K])
const thresholdIff=apply('scope_qr_two_high_threshold',[p,l,t,n],['hyp','hyp','hyp','hyp'])
const hit=reverse(H(n),le(t,n),thresholdIff)
const miss=intro(mp(le(t,n),'hyp',forward(H(n),le(t,n),thresholdIff)))
const hitEq=mp(H(n),left(imp(neg(H(n)),eq(K,j)),stepEq),hit)
const missEq=mp(neg(H(n)),right(imp(H(n),eq(K,s(j))),stepEq),miss)
const leftIH=mp(le(n,t),left(imp(le(t,n),eq(n,add(t,j))),ih),weaken(n,t,notLe(t,n)))
const rightIH=mp(le(t,n),right(imp(le(n,t),eq(j,0)),ih))
const hitResult=both(intro(absurd(conflict(n,t,'hyp','hyp'))),intro(via(s(add(t,j)),['congrS',rightIH],add(t,s(j)),'ring',rw(K,s(j),hitEq,'ring'))))
const missResult=both(intro(via(j,missEq,leftIH)),intro(via(t,sym(eqLE(t,s(n),'hyp',notLe(t,n))),add(t,j),rw(j,0,leftIH,'ring'),rw(K,j,missEq,'ring'))))
const step=gen(K,intros(2,
 obtain(j,C(n,j),use('scope_qr_two_count_total',p,l,n),cases(prop(s(n),K),le(t,n),hitResult,missResult))))
lemma('scope_qr_two_count_prefix',[p,l,t],hs,all(n,whole(n)),induct(n,base,step))
const full=invoke([h0],[le(l,l),C(l,h0)],prop(l,h0),[k],[refl(l),'hyp'],spec(n,whole(n),l,apply('scope_qr_two_count_prefix',[p,l,t])))
const tle=trans(t,twice(t),l,convert(t,twice(t),t,add(t,t),witness(t)), 'hyp')
lemma('scope_qr_two_count_exact',[p,l,t,k],[...hs,C(l,k)],eq(l,add(t,k)),mp(le(t,l),right(imp(le(l,t),eq(k,0)),full),tle))
if(!process.env.QR_TWO_COUNT_LIB)await finish(process.argv[2]??'scope_qr_two_count_exact','.work/quadratic-reciprocity')
