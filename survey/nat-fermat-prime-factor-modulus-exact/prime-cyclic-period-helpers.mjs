import '../../tools/proofs.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,request,pack} from '../../tools/calculus.mjs'
import {zero,refl,prev,leLt,succLe,strict,ne,posSucc,change,trans,fromEq,ltLe,weaken,notLe,notLt,conflict,unsucc,eqLE,posPred} from '../../tools/order.mjs'
import {power as P,modEq as M,remainder as R,quotient as Q,division as D,sub as Sub,coprime as C} from '../../tools/graphs.mjs'
import {prime as Pr,divides as dvd,entry} from '../../tools/sequence.mjs'
import {pos,factor} from '../../tools/divisibility.mjs'
import {strongInduction,withPrime} from '../../tools/prime-divisors.mjs'
import {withDivisor} from '../../tools/prime-factors.mjs'
import {primeNz,bound,nonunit} from '../../tools/prime.mjs'
import {readPower,samePower} from '../../tools/recursion.mjs'
import {sumPower,zeroPower} from '../../tools/power.mjs'
import {msym,mtrans,changeM,sameMod} from '../../tools/modular.mjs'
import {flipC,moveC} from '../../tools/coprime.mjs'
import {readR,remBound,sameRemainder} from '../../tools/mod-order.mjs'
import {tabulate,tabulated,valid,readValid} from '../../tools/tabulate.mjs'
import {mapsInto,maps,injective,inj,surjective,preimage} from '../../tools/finite.mjs'
import {commonOne,selfDvd,dvdZero} from '../../tools/euclid.mjs'
import {subEq,subZero} from '../../tools/truncated.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
const [m,a,n,k,d,r,q,p,t,u,w,x,y,z,i,j,b,c,A,B]=vars('m a n k d r q p t u w x y z i j b c A B');
const Per=(m,a,k)=>{const v1=v('powerValue');return ex(v1,and(P(a,k,v1),M(m,v1,1)))};
const openPer=(m,a,k,z,body,proof='hyp')=>obtain(z,and(P(a,k,z),M(m,z,1)),proof,unpack([P(a,k,z),M(m,z,1)],'hyp',body));
const per0=(m,a)=>witness(1,both(use('power_start',a),use('nat_mod_eq_refl',m,1)));
lemma('lucas_period_add',[m,a,k,n],[Per(m,a,k),Per(m,a,n)],Per(m,a,add(k,n)),openPer(m,a,k,x,openPer(m,a,n,y,witness(mul(x,y),both(sumPower(a,k,n,x,y),changeM(m,mul(x,y),1,mul(x,y),mul(1,1),apply('nat_mod_eq_mul',[m,x,1,y,1]),'ring','ring'))))));
const sumEq=samePower(a,add(k,n),mul(x,y),z,sumPower(a,k,n,x,y),'hyp');const prodMod=change(v=>M(m,v,1),z,mul(x,y),sym(sumEq),'hyp');const mulVal=changeM(m,mul(x,y),y,mul(x,y),mul(1,y),apply('nat_mod_eq_mul_right',[m,x,1,y]),'ring','ring');
lemma('lucas_period_cancel',[m,a,k,n],[Per(m,a,k),Per(m,a,add(k,n))],Per(m,a,n),openPer(m,a,k,x,openPer(m,a,add(k,n),z,readPower(a,n,y,witness(y,both('hyp',mtrans(m,y,mul(x,y),1,msym(m,mul(x,y),y,mulVal),prodMod)))))));
lemma('lucas_period_mult',[m,a,d],[Per(m,a,d)],all(k,Per(m,a,mul(d,k))),induct(k,change(t=>Per(m,a,t),0,mul(d,0),'ring',per0(m,a)),change(t=>Per(m,a,t),add(mul(d,k),d),mul(d,s(k)),'ring',apply('lucas_period_add',[m,a,mul(d,k),d]))));
const multPeriod=(m,a,d,k,h='hyp')=>invoke([p],[],Per(m,a,mul(d,p)),[k],[],apply('lucas_period_mult',[m,a,d],[h]));
const least=(m,a,d)=>{const j=v('smaller');return every([j],impl(lt(0,j),lt(j,d),neg(Per(m,a,j))))};
const leastProp=(m,a,n)=>{const d=v('order');return exists([d],conj(lt(0,d),le(d,n),Per(m,a,d),least(m,a,d)))};
const strongProp=n=>impl(lt(0,n),Per(m,a,n),leastProp(m,a,n));
const strongStep=(x,ih)=>{const small=ex(k,conj(lt(0,k),lt(k,x),Per(m,a,k)));const take=obtain(k,conj(lt(0,k),lt(k,x),Per(m,a,k)),'hyp',unpack([lt(0,k),lt(k,x),Per(m,a,k)],'hyp',obtain(d,conj(lt(0,d),le(d,k),Per(m,a,d),least(m,a,d)),ap(ih(k,'hyp'),[lt(0,k),'hyp'],[Per(m,a,k),'hyp']),unpack([lt(0,d),le(d,k),Per(m,a,d),least(m,a,d)],'hyp',witness(d,pack('hyp',trans(d,k,x,'hyp',weaken(k,x)),'hyp','hyp'))))));const skip=witness(x,pack('hyp',refl(x),'hyp',gen(j,intros(3,mp(small,'hyp',witness(j,pack('hyp','hyp','hyp')))))));return intros(2,cases(leastProp(m,a,x),small,take,skip))};
lemma('lucas_least_period',[m,a],[],all(n,strongProp(n)),strongInduction(strongProp,strongStep));
const getLeast=(m,a,n,h,per)=>ap(use('lucas_least_period',m,a,n),[lt(0,n),h],[Per(m,a,n),per]);
const leastDiv=(m,a,d,n)=>{const e=eq(add(mul(d,q),r),n),go=change(t=>Per(m,a,t),n,add(mul(d,q),r),sym(),'hyp'),red=apply('lucas_period_cancel',[m,a,mul(d,q),r],[multPeriod(m,a,d,q),go]);const noRem=invoke([p],[lt(0,p),lt(p,d)],neg(Per(m,a,p)),[r],[pos(r),'hyp']);return obtainAll([q,r],D(n,d,q,r),apply('division_total',[n,d]),unpack([lt(r,d),e],'hyp',cases(dvd(d,n),eq(r,0),witness(q,via(add(mul(d,q),r),rw(r,0,'hyp'),'hyp')),absurd(mp(Per(m,a,r),noRem,red)))))};
lemma('lucas_min_period_divides',[m,a,d,n],[lt(0,d),Per(m,a,d),least(m,a,d),Per(m,a,n)],dvd(d,n),leastDiv(m,a,d,n));

export {Per,least,getLeast,multPeriod,openPer};
