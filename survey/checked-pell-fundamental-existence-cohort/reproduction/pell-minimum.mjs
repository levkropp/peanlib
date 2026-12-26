import './pell-approx-power-cert.mjs'
import {B,C} from './pell-approx-interval.mjs'
import {len,ns} from './pell-approx-collision.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,congr,lemma,apply,use,have,spec,invoke,induct,absurd,cases,gap,entries} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelMulLt,posSucc,posMul} from '../tools/order.mjs'
import {sq,sqLE} from '../tools/sqrt.mjs'
import {strongInduction} from '../tools/prime-divisors.mjs'
const [d,T,x,y,X,Y,u,w,z,k,t]=vars('d limit x y X Y u w z k t')
const sol=(d,x,y)=>and(lt(0,y),eq(sq(x),add(mul(d,sq(y)),1)))
const W=(d,x)=>{const y=v('y');return ex(y,sol(d,x,y))}
const least=(d,x)=>{const z=v('z');return all(z,imp(W(d,z),le(x,z)))}
const bound=(d,T)=>mul(add(add(sq(d),mul(2,d)),2),sq(T))
const lowReq=lt(1,x)
const dyy=mul(d,sq(y))
const dyyPos=posMul(d,sq(y),'hyp',posMul(y,y,'hyp','hyp'))
const x2pos=convert(2,sq(x),s(1),add(dyy,1),convert(s(1),add(dyy,1),add(1,1),add(dyy,1),plus(1,dyy,1,1,dyyPos,refl(1))),'ring',sym())
const xGtOne=notLe(x,1,intro(conflict(1,sq(x),x2pos,convert(sq(x),1,sq(x),sq(1),sqLE(x,1,'hyp')))))
lemma('pell_positive_x',[d,x,y],[lt(0,d),sol(d,x,y)],lt(1,x),unpack(sol(d,x,y).slice(1),'hyp',xGtOne))
const ySqLe=trans(sq(y),dyy,sq(x),convert(sq(y),dyy,mul(1,sq(y)),dyy,times(1,d,sq(y),sq(y),'hyp',refl(sq(y)))),witness(1,sym()))
const sqLt=(a,b,h='hyp')=>ltLe(sq(a),sq(s(a)),sq(b),use('square_succ_strict',a),sqLE(s(a),b,h))
const yBound=notLt(x,y,intro(conflict(sq(x),sq(y),sqLt(x,y),'hyp')))
lemma('pell_positive_y_bound',[d,x,y],[lt(0,d),sol(d,x,y)],le(y,x),unpack(sol(d,x,y).slice(1),'hyp',have(le(sq(y),sq(x)),ySqLe,yBound)))
const minAt=x=>exists([u,w],conj(le(u,x),sol(d,u,w),least(d,u)))
const minStep=(x,ih)=>{
 const zz=v('earlier');const find=ex(zz,and(lt(zz,x),W(d,zz)))
 const selfW=witnesses([x,y],pack(refl(x),'hyp',gen(z,intro(notLt(z,x,intro(mp(find,'hyp',witness(z,both('hyp','hyp')))))))))
 const h=and(lt(z,x),W(d,z))
 return intro(cases(minAt(x),find,
  obtain(z,h,'hyp',unpack(h.slice(1),'hyp',obtainAll([u,w],conj(le(u,z),sol(d,u,w),least(d,u)),mp(W(d,z),ih(z,'hyp')),
   unpack([le(u,z),sol(d,u,w),least(d,u)],'hyp',witnesses([u,w],pack(trans(u,z,x,'hyp',weaken(z,x,'hyp')),'hyp','hyp')))))),
  obtain(y,sol(d,x,y),'hyp',selfW)))
}
lemma('pell_least_natural_solution',[d],[],all(x,imp(W(d,x),minAt(x))),strongInduction(x=>imp(W(d,x),minAt(x)),minStep))
const finalTarget=exists([u,w],conj(le(u,bound(d,T)),le(w,bound(d,T)),lt(1,u),sol(d,u,w),least(d,u)))
const f0=[le(x,bound(d,T)),le(y,bound(d,T)),lt(0,y),eq(sq(x),add(mul(d,sq(y)),1))]
const result=obtainAll([x,y],conj(...f0),apply('scope_pell_nonsquare_exists_bounded',[d,T]),unpack(f0,'hyp',
 obtainAll([u,w],conj(le(u,x),sol(d,u,w),least(d,u)),mp(W(d,x),spec(z,imp(W(d,z),minAt(z)),x,apply('pell_least_natural_solution',[d])),witness(y,both('hyp','hyp'))),
 unpack([le(u,x),sol(d,u,w),least(d,u)],'hyp',
 have(le(u,bound(d,T)),trans(u,x,bound(d,T),'hyp','hyp'),
 witnesses([u,w],pack('hyp',trans(w,u,bound(d,T),apply('pell_positive_y_bound',[d,u,w]),'hyp'),apply('pell_positive_x',[d,u,w]),'hyp','hyp')))))))
lemma('scope_pell_minimum_bounded',[d,T],[lt(0,d),ns(d),B(d,len(d),T)],finalTarget,result)
import {i0,i1,iN,icode,inorm,ieq,imag,imul,isq,isub,iadd,ineg,iTrans,iSym,iMulCong,iSubCong,flat} from './eisenstein-core-helpers.mjs'
const D=iN(d),A=icode(),Bv=icode(),U=iN(x),V=iN(y)
const norm=(a,b)=>isub(isq(a),imul(D,isq(b)))
const R1=(a,b)=>iadd(imul(a,a),imul(imul(D,ineg(b)),b))
const R2=(a,b)=>iadd(imul(a,a),imul(imul(D,b),ineg(b)))
const I1=(a,b)=>iadd(imul(a,b),imul(ineg(b),a))
const I2=(a,b)=>iadd(imul(a,ineg(b)),imul(b,a))
const xsol=eq(sq(x),add(mul(d,sq(y)),1))
const normNat=ieq(norm(U,V),i1)
const normNatProof=via(sq(x),'ring',add(mul(d,sq(y)),1),'hyp','ring')
lemma('pell_nat_unitary',[d,x,y],[xsol],conj(ieq(R1(U,V),i1),ieq(I1(U,V),i0),ieq(R2(U,V),i1),ieq(I2(U,V),i0)),
 have(normNat,normNatProof,pack(iTrans(R1(U,V),norm(U,V),i1,'ring','hyp'),'ring',iTrans(R2(U,V),norm(U,V),i1,'ring','hyp'),'ring')))
const normCode=ieq(norm(A,Bv),i1),unit=ieq(R1(A,Bv),i1)
lemma('pell_unitary_magnitude_norm',[d,...A,...Bv],[inorm(A),inorm(Bv),unit],eq(sq(imag(A)),add(mul(d,sq(imag(Bv))),1)),
 have(normCode,iTrans(norm(A,Bv),R1(A,Bv),i1,'ring','hyp'),apply('pell_ratio_magnitude_norm',[d,...A,...Bv])))
const maj=[lt(1,x),eq(sq(x),add(mul(d,sq(y)),1))]
const xGtSq=ltLe(1,sq(2),sq(x),convert(2,sq(2),2,4,witness(2,'ring')),sqLE(2,x,'hyp'))
const zeroSq=via(add(mul(d,sq(y)),1),'hyp',rw(y,0,sym(),'ring'))
lemma('pell_large_x_nonzero_y',[d,x,y],maj,lt(0,y),strict(0,y,zero(y),intro(conflict(1,sq(x),xGtSq,fromEq(sq(x),1,zeroSq)))))
const ids=['pell_existence_power_cert','scope_pell_minimum_bounded','pell_nat_unitary','pell_unitary_magnitude_norm','pell_large_x_nonzero_y']
lemma('scope_pell_minimum_full',[],[],conj(...ids.map(k=>entries.get(k).formula)),pack(...ids.map(k=>use(k))))
