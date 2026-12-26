import '../../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gens,gen,intro,intros,mp,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,lemma,apply,use,have,invoke,spec,cases,absurd,induct,congr,gap} from '../../tools/calculus.mjs'
import {refl,zero,plus,times,weaken,change,convert,ltLe,leLt,posSucc,posPred,succLe,strict,unsucc,notLt,eqLE,ne,conflict,fromEq,notLe,trans,timesLt,plusLt,cancel,prev} from '../../tools/order.mjs'
import {power as P,odd as O,sub as S,remainder as R,quotient as Q,modEq as M} from '../../tools/graphs.mjs'
import {divides as DVD} from '../../tools/sequence.mjs'
import {readPower,samePower} from '../../tools/recursion.mjs'
import {nextPower,zeroPower,onePower,stepPower,monoPow,sumPower,powerValue,setPower,peelPower} from '../../tools/power.mjs'
import {powPos} from '../../tools/fact.mjs'
import {pos,forward,reverse,addCan,factor} from '../../tools/divisibility.mjs'
import {changeM} from '../../tools/modular.mjs'
const [m,n,x,y,p,q,r,j,k,u,vv,t,a,b,c,d]=vars('meM meN meX meY meP meQ meR meJ meK meU meV meT meA meB meC meD')
export const G=(n,x)=>P(2,n,s(x))
const strictP=apply('power_strict_exponent',[2,m,n,s(x),s(y)],[refl(2),'hyp','hyp','hyp'])
const monoP=monoPow(2,m,n,s(x),s(y),posSucc(1),'hyp','hyp','hyp')
lemma('scope_mersenne_strict',[m,n,x,y],[lt(m,n),G(m,x),G(n,y)],lt(x,y),unsucc(s(x),y,strictP))
lemma('scope_mersenne_mono',[m,n,x,y],[le(m,n),G(m,x),G(n,y)],le(x,y),unsucc(x,y,monoP))
const reverseLt=intro(notLe(n,m,intro(conflict(x,y,'hyp',apply('scope_mersenne_mono',[n,m,y,x],['hyp','hyp','hyp'])))))
const forwardLt=intro(apply('scope_mersenne_strict',[m,n,x,y],['hyp','hyp','hyp']))
lemma('scope_mersenne_lt',[m,n,x,y],[G(m,x),G(n,y)],['iff',lt(x,y),lt(m,n)],both(reverseLt,forwardLt))
const reverseLe=intro(notLt(n,m,intro(conflict(y,x,apply('scope_mersenne_strict',[n,m,y,x],['hyp','hyp','hyp']),'hyp'))))
const forwardLe=intro(apply('scope_mersenne_mono',[m,n,x,y],['hyp','hyp','hyp']))
lemma('scope_mersenne_le',[m,n,x,y],[G(m,x),G(n,y)],['iff',le(x,y),le(m,n)],both(reverseLe,forwardLe))
const zeroEq=eqLE(x,0,unsucc(x,0,fromEq(s(x),1,zeroPower(2,s(x),'hyp'))),zero(x))
lemma('scope_mersenne_zero',[x],[G(0,x)],eq(x,0),zeroEq)
const posFormula=apply('scope_mersenne_lt',[0,n,0,x],[use('power_start',2),'hyp'])
lemma('scope_mersenne_pos',[n,x],[G(n,x)],['iff',lt(0,x),lt(0,n)],posFormula)
lemma('scope_mersenne_one_lt',[n,x],[G(n,x)],['iff',lt(1,x),lt(1,n)],apply('scope_mersenne_lt',[1,n,1,x],[onePower(2),'hyp']))
const nextEq=nextPower(2,n,s(x),s(y),'hyp','hyp')
lemma('scope_mersenne_succ',[n,x,y],[G(n,x),G(s(n),y)],eq(y,add(mul(2,x),1)),addCan(y,add(mul(2,x),1),1,via(s(y),'ring',mul(s(x),2),nextEq,'ring')))
lemma('scope_mersenne_succ_val',[n,x,p],[G(n,x),P(2,n,p)],eq(s(x),p),samePower(2,n,s(x),p,'hyp','hyp'))
const oddBuild=obtain(j,eq(n,s(j)),posPred(n,pos(n)),peelPower(2,j,s(x),p,obtain(k,eq(p,s(k)),posPred(p,powPos(2,j,p,posSucc(1),'hyp')),witness(k,addCan(x,add(mul(2,k),1),1,via(s(x),'ring',mul(p,2),'hyp',mul(s(k),2),congr(t,mul(t,2),p,s(k),'hyp'),'ring')))),setPower(2,n,s(j),s(x),'hyp')))
const oddExcl=intro(intro(mp(O(0),use('nat_not_odd_zero'),change(t=>O(t),x,0,apply('scope_mersenne_zero',[x],[setPower(2,n,0,s(x),'hyp','hyp')]),'hyp'))))
lemma('scope_mersenne_odd',[n,x],[G(n,x)],['iff',O(x),neg(eq(n,0))],both(oddExcl,intro(oddBuild)))
function fixedPow(k){if(!k)return use('power_start',2);return powerValue(2,k,mul(2**(k-1),2),2**k,'ring',stepPower(2,k-1,2**(k-1),fixedPow(k-1)))}
for(const k of [2,3]){
 const D=2**k,rem=D-1
 const dvd=apply('power_dvd_of_le',[2,k,n,D,s(x)],['hyp',fixedPow(k),'hyp'])
 const nonzero=intro(mp(eq(0,s(x)),ne(0,s(x),posSucc(x)),via(mul(D,0),'ring',mul(D,t),sym(congr(j,mul(D,j),t,0,'hyp')),'hyp')))
 const xEq=addCan(x,add(mul(D,u),rem),1,via(s(x),'ring',mul(D,t),sym('hyp'),mul(D,s(u)),congr(j,mul(D,j),t,s(u),'hyp'),'ring'))
 const result=apply('remainder_unique',[x,D,r,rem],['hyp',apply('division_remainder',[x,D,u,rem],[both(refl(D),sym(xEq))])])
 lemma('scope_mersenne_mod_'+D,[n,x,r],[le(k,n),G(n,x),R(x,D,r)],eq(r,rem),factor(D,s(x),t,obtain(u,eq(t,s(u)),posPred(t,pos(t,nonzero)),result),dvd))
}
const modPow=i=>all(p,imp(P(4,i,p),M(3,p,1)))
const modBase=gen(p,intro(change(t=>M(3,t,1),1,p,sym(zeroPower(4,p,'hyp')),use('nat_mod_eq_refl',3,1))))
const mod4one= witnesses([0,1],'ring')
const pmIH=invoke([q],[P(4,j,q)],M(3,q,1),[u],['hyp'])
const modNext=gen(p,intro(peelPower(4,j,p,u,change(t=>M(3,t,1),mul(u,4),p,sym('hyp'),changeM(3,mul(u,4),1,mul(u,4),mul(1,1),apply('nat_mod_eq_mul',[3,u,1,4,1],[pmIH,mod4one]))))))
lemma('scope_four_pow_mod_three',[],[],all(j,modPow(j)),induct(j,modBase,modNext))
const lifted=invoke([j,p],[P(4,j,p)],P(2,mul(2,j),p),[k,u],['hyp'],apply('power_mul_exponents',[2,2,4],[fixedPow(2)]))
const oddExp=via(add(mul(2,k),1),'ring',sym('hyp'))
const twoStep=setPower(2,s(mul(2,k)),n,mul(u,2),oddExp,stepPower(2,mul(2,k),u,lifted))
const valueEq=samePower(2,n,s(x),mul(u,2),'hyp',twoStep)
const uMod=invoke([j,p],[P(4,j,p)],M(3,p,1),[k,u],['hyp'],use('scope_four_pow_mod_three'))
const mulMod=apply('nat_mod_eq_mul_right',[3,u,1,2],[uMod])
const plusMod=changeM(3,add(x,1),add(1,1),mul(u,2),mul(1,2),mulMod,via(s(x),sym(valueEq),'ring'),'ring')
const xMod=apply('nat_mod_eq_add_right_cancel_prime',[3,x,1,1],[plusMod])
const remThree=invoke([p],[R(x,3,p)],eq(p,1),[r],['hyp'],apply('nat_mod_eq_of_mod_eq',[x,1,3],[xMod,use('le_succ',2)]))
lemma('scope_mersenne_mod_three',[n,x,r],[O(n),le(3,n),G(n,x),R(x,3,r)],eq(r,1),obtain(k,eq(n,add(mul(2,k),1)),'hyp',readPower(4,k,u,remThree)))
const foldEq=apply('quot_rem_identity',[k,p,q,r],['hyp','hyp'])
const powerEq=samePower(2,n,p,s(x),'hyp','hyp')
const foldMod=witnesses([0,q],via(k,'ring',add(mul(p,q),r),sym(foldEq),add(mul(s(x),q),r),congr(t,add(mul(t,q),r),p,s(x),powerEq),'ring'))
lemma('scope_mersenne_mod_fold',[n,x,k,p,q,r],[G(n,x),P(2,n,p),Q(k,p,q),R(k,p,r)],M(x,k,add(q,r)),foldMod)
const F=id=>{const a=entries.get(id);return every(a.xs,impl(...a.hs,a.goal))}
const ids=['power_total','scope_mersenne_strict','scope_mersenne_lt','scope_mersenne_le','scope_mersenne_zero','scope_mersenne_odd','scope_mersenne_pos','scope_mersenne_succ','scope_mersenne_one_lt','scope_mersenne_succ_val','scope_mersenne_mod_4','scope_mersenne_mod_three','scope_mersenne_mod_8','scope_mersenne_mod_fold']
function pack(ps){return ps.length===1?ps[0]:both(ps[0],pack(ps.slice(1)))}
lemma('scope_mersenne_basic',[],[],conj(...ids.map(F)),pack(ids.map(k=>use(k))))
export const helpers=[...entries].filter(([id])=>id.startsWith('scope_mersenne')||id==='scope_four_pow_mod_three').map(([id,r])=>[id,r.formula,r.script])
