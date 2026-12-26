import './pell-dirichlet-approx.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,congr,lemma,apply,use,have,spec,invoke,induct,absurd,cases,gap} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelMulLt,posSucc,posMul} from '../tools/order.mjs'
import {sq,sqLE} from '../tools/sqrt.mjs'
import {pos} from '../tools/divisibility.mjs'
import {sqrt as S} from '../tools/graphs.mjs'
import {strongInduction} from '../tools/prime-divisors.mjs'
import {i0,iN,isq,isub,imul,ieq,iTrans,iSym,iSubCong,iMulCong} from './eisenstein-core-helpers.mjs'
const [d,k,x,y,u,r,t,z,w]=vars('d sqrt x y u r t z w')
const dN=iN(d),kN=iN(k),xN=iN(x),yN=iN(y),uN=iN(u),rN=iN(r)
const A=isub(imul(dN,yN),imul(kN,xN)),B=isub(xN,imul(kN,yN))
const norm=(a,b)=>isub(isq(a),imul(dN,isq(b)))
const diff=isub(isq(kN),dN),orig=norm(xN,yN),raw=norm(A,B),target=norm(uN,rN)
const hA=via(mul(d,y),'ring',add(mul(k,x),u),sym(),'ring')
const hB=via(x,'ring',add(mul(k,y),r),sym(),'ring')
const hO=via(sq(x),'ring',mul(d,sq(y)),'hyp','ring')
const hR=iTrans(raw,imul(diff,orig),i0,'ring',iTrans(imul(diff,orig),imul(diff,i0),i0,iMulCong(diff,diff,orig,i0,'ring',hO),'ring'))
const tr=iSubCong(isq(uN),isq(A),imul(dN,isq(rN)),imul(dN,isq(B)),
 iMulCong(uN,A,uN,A,iSym(A,uN,hA),iSym(A,uN,hA)),
 iMulCong(dN,dN,isq(rN),isq(B),'ring',iMulCong(rN,B,rN,B,iSym(B,rN,hB),iSym(B,rN,hB))))
const hTarget=iTrans(target,raw,i0,tr,hR)
lemma('pell_ratio_cancel',[d,k,x,y,u,r],[eq(add(mul(k,y),r),x),eq(add(mul(k,x),u),mul(d,y)),eq(sq(x),mul(d,sq(y)))],eq(sq(u),mul(d,sq(r))),
 via(ieq(target,i0)[1],'ring',ieq(target,i0)[2],hTarget,'ring'))
const sqStrict=(a,b,p='hyp')=>notLe(b,a,intro(conflict(sq(a),sq(b),p,sqLE(b,a))))
const stepH=[lt(sq(k),d),lt(d,sq(s(k))),lt(0,y),eq(sq(x),mul(d,sq(y)))]
const y2pos=posMul(y,y,'hyp','hyp')
const lowSq=convert(s(sq(mul(k,y))),sq(x),s(mul(sq(k),sq(y))),mul(d,sq(y)),
 timesLt(sq(k),d,sq(y),sq(y),'hyp',y2pos,refl(sq(y))),'ring',sym())
const highSq=convert(s(sq(x)),sq(mul(s(k),y)),s(mul(d,sq(y))),mul(sq(s(k)),sq(y)),
 timesLt(d,sq(s(k)),sq(y),sq(y),'hyp',y2pos,refl(sq(y))),rw(sq(x),mul(d,sq(y)),'hyp','ring'),'ring')
const low=sqStrict(mul(k,y),x,lowSq)
const high=sqStrict(x,mul(s(k),y),highSq)
const xpos=leLt(0,mul(k,y),x,zero(mul(k,y)),'hyp')
const uxPos=cancelMulLt(mul(k,x),mul(d,y),y,
 convert(s(mul(mul(k,x),y)),mul(mul(d,y),y),s(mul(mul(k,y),x)),sq(x),
 timesLt(mul(k,y),x,x,x,'hyp','hyp',refl(x)),'ring',via(mul(d,sq(y)),'hyp','ring')))
const rLt=apply('rp_add_lt_cancel',[r,y,mul(k,y)],[convert(s(add(r,mul(k,y))),add(y,mul(k,y)),s(x),mul(s(k),y),'hyp',rw(x,add(mul(k,y),r),sym(),'ring'),'ring')])
const witStep=obtain(r,and(lt(0,r),eq(add(mul(k,y),r),x)),apply('pell_positive_gap',[mul(k,y),x]),
 unpack([lt(0,r),eq(add(mul(k,y),r),x)],'hyp',
 obtain(u,and(lt(0,u),eq(add(mul(k,x),u),mul(d,y))),apply('pell_positive_gap',[mul(k,x),mul(d,y)]),
 unpack([lt(0,u),eq(add(mul(k,x),u),mul(d,y))],'hyp',
 witnesses([u,r],pack('hyp',rLt,apply('pell_ratio_cancel',[d,k,x,y,u,r])))))))
const step=have(lt(mul(k,y),x),low,have(lt(x,mul(s(k),y)),high,have(lt(0,x),xpos,have(lt(mul(k,x),mul(d,y)),uxPos,witStep))))
lemma('pell_ratio_descent',[d,k,x,y],stepH,exists([u,r],conj(lt(0,r),lt(r,y),eq(sq(u),mul(d,sq(r))))),step)
const P=y=>{const x=v('numerator');return all(x,imp(lt(0,y),neg(eq(sq(x),mul(d,sq(y))))))}
const iter=(N,ih)=>{
 const contra=mp(eq(sq(u),mul(d,sq(r))),mp(lt(0,r),spec(z,imp(lt(0,r),neg(eq(sq(z),mul(d,sq(r))))),u,ih(r,'hyp'))))
 const h=conj(lt(0,r),lt(r,N),eq(sq(u),mul(d,sq(r))))
 return gen(x,intros(2,obtainAll([u,r],h,apply('pell_ratio_descent',[d,k,x,N]),unpack([lt(0,r),lt(r,N),eq(sq(u),mul(d,sq(r)))],'hyp',contra))))
}
lemma('pell_ratio_impossible_between_squares',[d,k],[lt(sq(k),d),lt(d,sq(s(k)))],all(y,P(y)),strongInduction(P,iter))
const nonsquare=d=>{const k=v('root');return all(k,neg(eq(d,sq(k))))}
const lowerStrict=strict(sq(k),d,'hyp',intro(mp(eq(d,sq(k)),spec(t,neg(eq(d,sq(t))),k),sym())))
const out=obtain(k,S(d,k),use('sqrt_total',d),unpack(S(d,k).slice(1),'hyp',have(lt(sq(k),d),lowerStrict,
 mp(lt(0,y),spec(z,imp(lt(0,y),neg(eq(sq(z),mul(d,sq(y))))),x,spec(t,P(t),y,apply('pell_ratio_impossible_between_squares',[d,k])))))))
lemma('pell_nonsquare_no_ratio',[d,x,y],[nonsquare(d),lt(0,y)],neg(eq(sq(x),mul(d,sq(y)))),out)
