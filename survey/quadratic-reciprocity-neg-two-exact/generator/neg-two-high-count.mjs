import '../../tools/proofs.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,gen,gens,intro,intros,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,request,mp,both,left,right,cases,absurd,congr,witness,witnesses,pack,entries,gap} from '../../tools/calculus.mjs'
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
const [p,b,l,t,i,r,u,n,k,j,K,h0,h1]=vars('p negativeTwo half threshold i residue other n count earlier K h0 h1')
const twice=x=>mul(2,x),A=twice(s(i))
const H=i=>{const [r]=vars('residue');return exists([r],and(R(mul(b,s(i)),p,r),lt(l,r)))}
const C=(n,k)=>count(H,n,k)
declareCount('scope_qr_neg_two_count',[p,b,l],H)
const halves=[eq(p,s(add(l,l))),eq(p,s(s(b))),le(twice(t),l),le(l,s(twice(t)))]
const iSmall=leLt(A,twice(l),p,times(2,2,s(i),l,refl(2),'hyp'),fromEq(s(twice(l)),p,via(s(add(l,l)),'ring',sym())))
const rLt=witness(s(twice(i)),via(add(A,r),'ring','hyp'))
const eqGap=eq(add(A,r),p)
const balanced=addRightCan(mul(b,s(i)),add(mul(p,i),r),A,
 via(mul(add(b,2),s(i)),'ring',mul(p,s(i)),rw(p,s(s(b)),'hyp','ring'),add(mul(p,i),p),'ring',rw(p,add(A,r),sym(),'ring')))
const remResult=apply('division_remainder',[mul(b,s(i)),p,i,r],[both(rLt,sym(balanced))])
// r > l iff 2(i+1) ≤ l by the exact balance r+2(i+1)=2l+1.
const hiToo=convert(s(p),p,add(s(l),s(l)),add(A,r),plus(s(l),A,s(l),r,notLe(A,l),'hyp'),rw(p,s(add(l,l)),'hyp','ring'),'hyp')
const hiImpl=intro(['dne',intro(mp(lt(p,p),use('lt_irrefl',p),hiToo))])
const loToo=convert(p,add(l,l),add(A,r),add(l,l),plus(A,l,r,l,'hyp',notLt(l,r)),sym())
const loImpl=intro(['dne',intro(conflict(add(l,l),p,fromEq(s(add(l,l)),p,sym()),loToo))])
const Ato=intro(['dne',intro(conflict(s(twice(t)),A,
 convert(s(s(twice(t))),A,s(s(twice(t))),s(s(twice(i))),succLe(s(twice(t)),s(twice(i)),succLe(twice(t),twice(i),times(2,2,t,i,refl(2),notLt(i,t))))),
 trans(A,l,s(twice(t)))))])
const Afrom=intro(trans(A,twice(t),l,times(2,2,s(i),t,refl(2),'hyp')))
const sameR=apply('remainder_unique',[mul(b,s(i)),p,u,r],['hyp',remResult])
const toLow=mp(lt(l,r),hiImpl,change(x=>lt(l,x),u,r,sameR,'hyp'))
const hTo=intro(obtain(u,and(R(mul(b,s(i)),p,u),lt(l,u)),'hyp',unpack([R(mul(b,s(i)),p,u),lt(l,u)],'hyp',mp(le(A,l),Ato,toLow))))
const toH=intro(witness(r,both(remResult,mp(le(A,l),loImpl,mp(lt(i,t),Afrom)))))
lemma('scope_qr_neg_two_high_threshold',[p,b,l,t,i],[...halves,lt(i,l)],iff(H(i),lt(i,t)),gap(r,A,p,both(hTo,toH),weaken(A,p,iSmall)))
const prop=(n,k)=>and(imp(le(n,t),eq(k,n)),imp(le(t,n),eq(k,t)))
const whole=n=>every([K],impl(le(n,l),C(n,K),prop(n,K)))
const baseEq=apply('scope_qr_neg_two_count_at_zero',[p,b,l,K])
const base=gen(K,intros(2,both(intro(baseEq),intro(via(0,baseEq,sym(eqLE(t,0,'hyp',zero(t))))))))
const ih=invoke([h0],[le(n,l),C(n,h0)],prop(n,h0),[j],[weaken(n,l),'hyp'])
const stepEq=apply('scope_qr_neg_two_count_at_succ',[p,b,l,n,j,K])
const thresholdIff=apply('scope_qr_neg_two_high_threshold',[p,b,l,t,n],['hyp','hyp','hyp','hyp','hyp'])
const hit=reverse(H(n),lt(n,t),thresholdIff)
const miss=intro(mp(lt(n,t),'hyp',forward(H(n),lt(n,t),thresholdIff)))
const hitEq=mp(H(n),left(imp(neg(H(n)),eq(K,j)),stepEq),hit)
const missEq=mp(neg(H(n)),right(imp(H(n),eq(K,s(j))),stepEq),miss)
const leftIH=mp(le(n,t),left(imp(le(t,n),eq(j,t)),ih),weaken(n,t))
const rightIH=mp(le(t,n),right(imp(le(n,t),eq(j,n)),ih),notLt(n,t))
const hitResult=both(intro(via(s(j),hitEq,['congrS',leftIH])),intro(via(s(j),hitEq,s(n),['congrS',leftIH],eqLE(s(n),t,'hyp','hyp'))))
const missResult=both(intro(absurd(conflict(n,t,'hyp',notLt(n,t)))),intro(via(j,missEq,rightIH)))
const step=gen(K,intros(2,obtain(j,C(n,j),use('scope_qr_neg_two_count_total',p,b,l,n),cases(prop(s(n),K),lt(n,t),hitResult,missResult))))
lemma('scope_qr_neg_two_count_prefix',[p,b,l,t],halves,all(n,whole(n)),induct(n,base,step))
const full=invoke([h0],[le(l,l),C(l,h0)],prop(l,h0),[k],[refl(l),'hyp'],spec(n,whole(n),l,apply('scope_qr_neg_two_count_prefix',[p,b,l,t])))
const tle=trans(t,twice(t),l,convert(t,twice(t),t,add(t,t),witness(t)), 'hyp')
lemma('scope_qr_neg_two_count_exact',[p,b,l,t,k],[...halves,C(l,k)],eq(k,t),mp(le(t,l),right(imp(le(l,t),eq(k,l)),full),tle))
if(!process.env.QR_NEG_TWO_COUNT_LIB)await finish(process.argv[2]??'scope_qr_neg_two_count_exact','.work/quadratic-reciprocity')
