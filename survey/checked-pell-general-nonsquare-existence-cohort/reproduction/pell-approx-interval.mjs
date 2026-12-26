import './pell-approx-estimate.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,congr,lemma,apply,use,have,spec,invoke,induct,absurd,cases,gap} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelMulLt,posSucc,posMul} from '../tools/order.mjs'
import {sq,sqLE} from '../tools/sqrt.mjs'
import {power as P} from '../tools/graphs.mjs'
import {readPower,samePower} from '../tools/recursion.mjs'
import {zeroPower,onePower,stepPower,nextPower,powerValue,setPower,monoPow} from '../tools/power.mjs'
import {powPos} from '../tools/fact.mjs'
const [d,i,j,b,c,e,f,x,y,k,n]=vars('d i j b c exponent expnext x y k n')
const K=d=>add(mul(4,d),5),B=(d,i,b)=>{const e=v('exponent');return ex(e,and(P(3,i,e),P(K(d),e,b)))}
const NN=(d,t)=>s(add(mul(mul(2,d),t),add(1,mul(add(mul(2,d),1),sq(t)))))
const C=d=>add(mul(4,d),2)
const cube=b=>mul(sq(b),b)
const posK=convert(1,K(d),1,add(1,add(mul(4,d),4)),witness(add(mul(4,d),4),'rfl'))
const strictK=convert(2,K(d),2,add(2,add(mul(4,d),3)),witness(add(mul(4,d),3),'rfl'))
const one3=fromEq(1,1,'rfl')
lemma('pell_interval_total',[d,i],[],ex(b,B(d,i,b)),readPower(3,i,e,readPower(K(d),e,b,witness(b,witness(e,both('hyp','hyp'))))))
const kLeB=monoPow(K(d),1,e,K(d),b,posK,powPos(3,i,e,witness(2,'ring')),onePower(K(d)),'hyp')
lemma('pell_interval_base_bound',[d,i,b],[B(d,i,b)],le(K(d),b),obtain(e,and(P(3,i,e),P(K(d),e,b)),'hyp',unpack([P(3,i,e),P(K(d),e,b)],'hyp',kLeB)))
const pf1=apply('power_strict_exponent',[3,i,j,e,f],[witness(1,'ring'),'hyp','hyp','hyp'])
const pf2=apply('power_strict_exponent',[K(d),e,f,b,c],[strictK,'hyp','hyp','hyp'])
lemma('pell_interval_strict',[d,i,j,b,c],[lt(i,j),B(d,i,b),B(d,j,c)],lt(b,c),
 obtain(e,and(P(3,i,e),P(K(d),e,b)),'hyp',unpack([P(3,i,e),P(K(d),e,b)],'hyp',
 obtain(f,and(P(3,j,f),P(K(d),f,c)),'hyp',unpack([P(3,j,f),P(K(d),f,c)],'hyp',have(lt(e,f),pf1,pf2))))))
lemma('pell_interval_unique',[d,i,b,c],[B(d,i,b),B(d,i,c)],eq(b,c),
 obtain(e,and(P(3,i,e),P(K(d),e,b)),'hyp',unpack([P(3,i,e),P(K(d),e,b)],'hyp',
 obtain(f,and(P(3,i,f),P(K(d),f,c)),'hyp',unpack([P(3,i,f),P(K(d),f,c)],'hyp',
 samePower(K(d),e,b,c,'hyp',change(t=>P(K(d),t,c),f,e,samePower(3,i,f,e),'hyp')))))))
const pCube=stepPower(b,2,sq(b),use('power_at_two',b))
const mulExp=invoke([n,x],[P(b,n,x)],P(K(d),mul(e,n),x),[3,cube(b)],[pCube],apply('power_mul_exponents',[K(d),e,b]))
const succExp=nextPower(3,i,e,f,'hyp','hyp')
lemma('pell_interval_cube',[d,i,b,c],[B(d,i,b),B(d,s(i),c)],eq(c,cube(b)),
 obtain(e,and(P(3,i,e),P(K(d),e,b)),'hyp',unpack([P(3,i,e),P(K(d),e,b)],'hyp',
 obtain(f,and(P(3,s(i),f),P(K(d),f,c)),'hyp',unpack([P(3,s(i),f),P(K(d),f,c)],'hyp',
 samePower(K(d),f,c,cube(b),'hyp',change(t=>P(K(d),t,cube(b)),mul(e,3),f,sym(succExp),mulExp)))))))
const bPos=trans(1,K(d),b,posK,'hyp')
const bLeBB=convert(b,sq(b),mul(1,b),sq(b),times(1,b,b,b,bPos,refl(b)))
const bbPos=posMul(b,b,bPos,bPos)
const linLe=times(mul(2,d),mul(2,d),b,sq(b),refl(mul(2,d)),bLeBB)
const twoLe=convert(2,mul(2,sq(b)),mul(2,1),mul(2,sq(b)),times(2,2,1,sq(b),refl(2),bbPos))
const sumLe=convert(NN(d,b),mul(K(d),sq(b)),add(add(mul(mul(2,d),b),mul(add(mul(2,d),1),sq(b))),2),add(add(mul(mul(2,d),sq(b)),mul(add(mul(2,d),1),sq(b))),mul(4,sq(b))),
 plus(add(mul(mul(2,d),b),mul(add(mul(2,d),1),sq(b))),add(mul(mul(2,d),sq(b)),mul(add(mul(2,d),1),sq(b))),2,mul(4,sq(b)),
 plus(mul(mul(2,d),b),mul(mul(2,d),sq(b)),mul(add(mul(2,d),1),sq(b)),mul(add(mul(2,d),1),sq(b)),linLe,refl(mul(add(mul(2,d),1),sq(b)))),
 trans(2,mul(2,sq(b)),mul(4,sq(b)),twoLe,times(2,4,sq(b),sq(b),witness(2,'ring'),refl(sq(b))))))
lemma('pell_interval_next_bound',[d,b],[le(K(d),b)],le(NN(d,b),cube(b)),
 trans(NN(d,b),mul(K(d),sq(b)),cube(b),sumLe,convert(mul(K(d),sq(b)),cube(b),mul(K(d),sq(b)),mul(b,sq(b)),times(K(d),b,sq(b),sq(b),'hyp',refl(sq(b))))))
export {B,NN,C,K}
