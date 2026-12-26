import '../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gens,gen,intro,intros,mp,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,lemma,apply,use,have,invoke,spec,cases,absurd,induct,congr,gap} from '../tools/calculus.mjs'
import {refl,zero,plus,times,weaken,change,convert,ltLe,leLt,posSucc,posPred,succLe,strict,unsucc,notLt,eqLE,ne,conflict,fromEq,notLe,trans,timesLt,plusLt,cancel,prev} from '../tools/order.mjs'
import {power as P,odd as O,sub as S,remainder as R,quotient as Q,modEq as M} from '../tools/graphs.mjs'
import {divides as DVD} from '../tools/sequence.mjs'
import {readPower,samePower} from '../tools/recursion.mjs'
import {nextPower,zeroPower,onePower,stepPower,monoPow,sumPower,powerValue,setPower,peelPower} from '../tools/power.mjs'
import {powPos} from '../tools/fact.mjs'
import {pos,forward,reverse,addCan,factor} from '../tools/divisibility.mjs'
import {changeM} from '../tools/modular.mjs'
const [m,n,x,y,p,q,r,j,k,u,vv,t,a,b,c,d]=vars('meM meN meX meY meP meQ meR meJ meK meU meV meT meA meB meC meD')
const G=(n,x)=>P(2,n,s(x))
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
