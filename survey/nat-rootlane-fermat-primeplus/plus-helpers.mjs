import {helpers as earlier} from '../../survey/nat-power-difference/helpers-div-power.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gens,gen,intro,intros,mp,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,lemma,apply,use,have,invoke,spec,cases,absurd,induct,congr,gap} from '../../tools/calculus.mjs'
import {refl,zero,plus,times,weaken,change,convert,ltLe,leLt,posSucc,posPred,succLe,strict,unsucc,notLt,eqLE,ne,conflict,fromEq,notLe,trans,timesLt,plusLt,cancel,prev} from '../../tools/order.mjs'
import {power as P,odd as O,even as Ev,modEq as M} from '../../tools/graphs.mjs'
import {prime as Pr,divides as DVD,either} from '../../tools/sequence.mjs'
import {readPower,samePower} from '../../tools/recursion.mjs'
import {nextPower,zeroPower,onePower,stepPower,monoPow,sumPower,powerValue,setPower,peelPower} from '../../tools/power.mjs'
import {powPos} from '../../tools/fact.mjs'
import {pos,forward,reverse,addCan,factor} from '../../tools/divisibility.mjs'
import {changeM,mtrans} from '../../tools/modular.mjs'
const [N,n,m,t,k,p,w,u,vv,a,x,y,z,j,h,d,q,c,e,f,g]=vars('plusN plusn plusm plust plusk plusp plusw plusu plusv plusa plusx plusy plusz plusj plush plusd plusq plusc pluse plusf plusg')
const parts=(n,k,p,w)=>[P(2,k,p),O(w),eq(n,mul(p,w))]
const D=n=>{const [k,p,w]=vars('decompK decompP decompW');return exists([k,p,w],conj(...parts(n,k,p,w)))}
const At=N=>all(m,impl(le(m,N),neg(eq(m,0)),D(m)))
const base=gen(n,intros(2,absurd(mp(eq(n,0),'hyp',eqLE(n,0,'hyp',zero(n))))))
const oddCase=witnesses([0,1,n],both(use('power_start',2),both('hyp','ring')))
const tnz=intro(mp(eq(n,0),'hyp',via(add(t,t),'hyp',add(0,0),congr(j,add(j,j),t,0,'hyp'),'ring')))
const tlt=convert(s(t),n,add(t,1),add(t,t),plus(t,t,1,t,refl(t),pos(t,tnz)),'ring',sym('hyp'))
const tbound=unsucc(t,N,change(j=>lt(t,j),n,s(N),'hyp',tlt))
const ih=invoke([m],[le(m,N),neg(eq(m,0))],D(m),[t],[tbound,tnz])
const halfResult=witnesses([s(k),mul(p,2),w],both(stepPower(2,k,p,'hyp'),both('hyp',via(add(t,t),'hyp',add(mul(p,w),mul(p,w)),congr(j,add(j,j),t,mul(p,w),'hyp'),'ring'))))
const half=obtain(t,eq(n,add(t,t)),forward(neg(O(n)),Ev(n),use('nat_not_odd_iff_even',n),'hyp'),obtainAll([k,p,w],conj(...parts(t,k,p,w)),ih,unpack(parts(t,k,p,w),'hyp',halfResult)))
const stepLast=cases(D(n),O(n),oddCase,half)
const stepPrevious=invoke([m],[le(m,N),neg(eq(m,0))],D(m),[n],[unsucc(n,N,strict(n,s(N),'hyp','hyp')),'hyp'])
const advance=gen(n,intros(2,cases(D(n),eq(n,s(N)),stepLast,stepPrevious)))
lemma('scope_two_pow_odd_decomp_bounded',[],[],all(N,At(N)),induct(N,base,advance))
lemma('scope_two_pow_odd_decomp',[n],[neg(eq(n,0))],D(n),invoke([m],[le(m,n),neg(eq(m,0))],D(m),[n],[refl(n),'hyp'],use('scope_two_pow_odd_decomp_bounded',n)))
// Congruent-to-one power induction, all moduli (including 0).
const powAt=j=>all(u,imp(P(a,j,u),M(c,u,1)))
const powBase=gen(u,intro(change(t=>M(c,t,1),1,u,sym(zeroPower(a,u,'hyp')),use('nat_mod_eq_refl',c,1))))
const powIH=invoke([q],[P(a,j,q)],M(c,q,1),[vV()],['hyp'])
function vV(){return vv}
const powStep=gen(u,intro(peelPower(a,j,u,vv,change(t=>M(c,t,1),mul(vv,a),u,sym('hyp'),changeM(c,mul(vv,a),1,mul(vv,a),mul(1,1),apply('nat_mod_eq_mul',[c,vv,1,a,1],[powIH,'hyp']))))))
lemma('scope_pow_congr_one',[c,a],[M(c,a,1)],all(j,powAt(j)),induct(j,powBase,powStep))
const xSquareM=obtain(t,eq(x,s(t)),posPred(x,pos(x)),change(j=>M(s(j),mul(j,j),1),s(t),x,sym('hyp'),witnesses([0,t],'ring')))
lemma('scope_x_sq_mod_succ',[x],[neg(eq(x,0))],M(s(x),mul(x,x),1),xSquareM)
const lift=invoke([j,q],[P(mul(x,x),j,q)],P(x,mul(2,j),q),[k,u],['hyp'],apply('power_mul_exponents',[x,2,mul(x,x)],[use('power_at_two',x)]))
const stepPow=setPower(x,s(mul(2,k)),w,mul(u,x),via(add(mul(2,k),1),'ring',sym('hyp')),stepPower(x,mul(2,k),u,lift))
const yEq=samePower(x,w,y,mul(u,x),'hyp',stepPow)
const uMod=invoke([j,q],[P(mul(x,x),j,q)],M(s(x),q,1),[k,u],['hyp'],apply('scope_pow_congr_one',[s(x),mul(x,x)],[apply('scope_x_sq_mod_succ',[x],['hyp'])]))
const mulMod=apply('nat_mod_eq_mul_right',[s(x),u,1,x],[uMod])
const yMod=changeM(s(x),y,x,mul(u,x),mul(1,x),mulMod,sym(yEq),'ring')
const sumMod=changeM(s(x),s(y),s(x),add(y,1),add(x,1),apply('nat_mod_eq_add_right',[s(x),y,x,1],[yMod]))
const dvdPlus=apply('mod_eq_zero_dvd',[s(x),s(y)],[mtrans(s(x),s(y),s(x),0,sumMod,use('nat_modulus_mod_eq_zero',s(x)))])
lemma('scope_odd_pow_add_one_div',[x,w,y],[neg(eq(x,0)),O(w),P(x,w,y)],DVD(s(x),s(y)),obtain(k,eq(w,add(mul(2,k),1)),'hyp',readPower(mul(x,x),k,u,dvdPlus)))
const boundA=ltLe(0,1,a,posSucc(0),weaken(1,a,'hyp'))
const pPos=powPos(2,k,p,posSucc(1),'hyp')
const uGeA=monoPow(a,1,p,a,u,boundA,pPos,onePower(a),'hyp')
const uGt1=ltLe(1,a,u,'hyp',uGeA)
const powLift=invoke([j,q],[P(u,j,q)],P(a,mul(p,j),q),[w,vv],['hyp'],apply('power_mul_exponents',[a,p,u],['hyp']))
const liftAt=setPower(a,mul(p,w),n,vv,sym('hyp'),powLift)
const ySame=samePower(a,n,vv,y,liftAt,'hyp')
const powerUY=change(t=>P(u,w,t),vv,y,ySame,'hyp')
const dvdUY=apply('scope_odd_pow_add_one_div',[u,w,y],[intro(mp(eq(0,u),ne(0,u,ltLe(0,1,u,posSucc(0),weaken(1,u,uGt1))),sym())), 'hyp',powerUY])
const divEither=invoke([d],[DVD(d,s(y))],either(eq(d,1),eq(d,s(y))),[s(u)],[dvdUY],apply('nat_prime_eq_one_or_self_of_dvd',[s(y)],['hyp']))
const notOne=intro(conflict(1,s(u),succLe(1,u,weaken(1,u,uGt1)),fromEq(s(u),1,'hyp')))
const ySuccEq=mp(neg(eq(s(u),1)),divEither,notOne)
const uyEq=eqLE(u,y,unsucc(u,y,fromEq(s(u),s(y),ySuccEq)),unsucc(y,u,fromEq(s(y),s(u),sym(ySuccEq))))
const wEq1=apply('scope_power_inj_exponent',[u,w,1,y,u],[uGt1,powerUY,onePower(u),sym(uyEq)])
const nEqP=via(mul(p,w),'hyp',mul(p,1),congr(t,mul(p,t),w,1,wEq1),'ring')
const Pn=powerValue(2,k,p,n,sym(nEqP),'hyp')
const nGe2k=invoke([j,q],[P(2,j,q)],le(mul(2,j),q),[k,n],[Pn],apply('nat_mul_le_pow',[2],[intro(mp(eq(1,2),ne(1,2,refl(2)),sym()))]))
const kLe=trans(k,mul(2,k),n,convert(k,mul(2,k),mul(1,k),mul(2,k),times(1,2,k,k,use('le_succ',1),refl(k))),nGe2k)
const bounded=ex(k,and(le(k,n),P(2,k,n)))
const final=witness(k,both(kLe,Pn))
lemma('scope_fermat_prime_plus',[a,n,y],[lt(1,a),neg(eq(n,0)),P(a,n,y),Pr(s(y))],bounded,obtainAll([k,p,w],conj(...parts(n,k,p,w)),apply('scope_two_pow_odd_decomp',[n],['hyp']),unpack(parts(n,k,p,w),'hyp',readPower(a,p,u,readPower(u,w,vv,final)))))
const Fm=id=>{const a=entries.get(id);return every(a.xs,impl(...a.hs,a.goal))}
lemma('scope_fermat_prime_plus_bundle',[],[],and(Fm('power_total'),Fm('scope_fermat_prime_plus')),both(use('power_total'),use('scope_fermat_prime_plus')))
export const helpers=[...entries].filter(([id])=>id.startsWith('scope_')).map(([id,r])=>[id,r.formula,r.script])
