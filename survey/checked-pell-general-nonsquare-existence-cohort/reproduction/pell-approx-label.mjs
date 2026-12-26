import './pell-approx-interval.mjs'
import {B,NN,C,K} from './pell-approx-interval.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,congr,lemma,apply,use,have,spec,invoke,induct,absurd,cases,gap} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelMulLt,posSucc,posMul} from '../tools/order.mjs'
import {sq} from '../tools/sqrt.mjs'
import {inorm,ieq} from './eisenstein-core-helpers.mjs'
import {division as D} from '../tools/graphs.mjs'
import {either} from '../tools/sequence.mjs'
import {sameQ,sameR} from '../tools/division.mjs'
const [d,x,y,p,n,m,r,t,q,w,a,b,c,h,z,e,f,P,N,R,T,i,j,u,vb]=vars('d x y normpositive normnegative normmag rx ry qx qy a b c h label e f P N R T i j u v')
const X=sq(x),Y=mul(d,sq(y)),Knorm=(d,x,y,p,n)=>conj(inorm([p,n]),ieq([sq(x),mul(d,sq(y))],[p,n]),lt(0,add(p,n)),lt(add(p,n),C(d)))
const positiveGap=(a,b)=>apply('pell_positive_gap',[a,b])
const Cpos=convert(1,C(d),1,add(1,add(mul(4,d),1)),witness(add(mul(4,d),1),'ring'))
const firstLt=strict(X,Y,'hyp','hyp'),secondLt=notLe(X,Y)
const posB=apply('rp_add_lt_cancel',[m,C(d),X],[convert(s(add(m,X)),add(C(d),X),s(Y),add(X,C(d)),'hyp',rw(Y,add(X,m),sym(),'ring'),'ring')])
const negB=apply('rp_add_lt_cancel',[m,C(d),Y],[convert(s(add(m,Y)),add(C(d),Y),s(X),add(Y,C(d)),'hyp',rw(X,add(Y,m),sym(),'ring'),'ring')])
const first=have(lt(X,Y),firstLt,obtain(m,and(lt(0,m),eq(add(X,m),Y)),positiveGap(X,Y),unpack([lt(0,m),eq(add(X,m),Y)],'hyp',
 witnesses([0,m],pack('ring',via(Y,'hyp','ring'),convert(1,add(0,m),1,m,'hyp'),convert(s(add(0,m)),C(d),s(m),C(d),posB))))))
const second=have(lt(Y,X),secondLt,obtain(m,and(lt(0,m),eq(add(Y,m),X)),positiveGap(Y,X),unpack([lt(0,m),eq(add(Y,m),X)],'hyp',
 witnesses([m,0],pack('ring',via(X,'ring',sym()),convert(1,add(m,0),1,m,'hyp'),convert(s(add(m,0)),C(d),s(m),C(d),negB))))))
lemma('pell_approx_norm_code',[d,x,y],[lt(X,add(Y,C(d))),lt(Y,add(X,C(d))),neg(eq(X,Y))],exists([p,n],Knorm(d,x,y,p,n)),
 cases(exists([p,n],Knorm(d,x,y,p,n)),le(X,Y),first,second))
const digit=(base,a,b)=>add(mul(base,a),b)
const label=(d,p,n,r,t)=>digit(C(d),digit(C(d),digit(C(d),p,n),r),t)
const pow4=b=>mul(b,mul(b,sq(b)))
const rtl=lt(t,C(d)),rbl=lt(r,C(d)),pbl=lt(p,C(d)),nbl=lt(n,C(d))
const part=(base,a,b,bound)=>lt(digit(base,a,b),mul(base,bound))
const smallDigit=leLt(digit(a,b,c),add(mul(a,b),a),mul(a,h),plus(mul(a,b),mul(a,b),c,a,refl(mul(a,b)),weaken(c,a,'hyp')),
 convert(s(add(mul(a,b),a)),mul(a,h),s(mul(a,s(b))),mul(a,h),timesLt(s(b),h,a,a,'hyp','hyp',refl(a))))
// Direct: if a<bound and b<base then base*a+b < base*bound, since base*(a+1) ≤ base*bound.
const digitBound=ltLe(digit(a,b,c),mul(a,s(b)),mul(a,h),
 convert(s(digit(a,b,c)),mul(a,s(b)),s(add(c,mul(a,b))),add(a,mul(a,b)),plusLt(c,a,mul(a,b),mul(a,b),'hyp',refl(mul(a,b)))),
 times(a,a,s(b),h,refl(a),'hyp'))
lemma('pell_label_digit_bound',[a,b,c,h],[lt(b,h),lt(c,a)],part(a,b,c,h),digitBound)
const d1=digit(C(d),p,n),d2=digit(C(d),d1,r)
const db1=sq(C(d)),db2=mul(C(d),db1)
const bound1=apply('pell_label_digit_bound',[C(d),p,n,C(d)])
const bound2=apply('pell_label_digit_bound',[C(d),d1,r,db1])
const bound3=convert(s(label(d,p,n,r,t)),pow4(C(d)),s(label(d,p,n,r,t)),mul(C(d),db2),apply('pell_label_digit_bound',[C(d),d2,t,db2]))
lemma('pell_label_bound',[d,p,n,r,t],[pbl,nbl,rbl,rtl],lt(label(d,p,n,r,t),pow4(C(d))),have(lt(d1,db1),bound1,have(lt(d2,db2),bound2,bound3)))
const div1=both(lt(c,a)==='hyp'?'hyp':'hyp','rfl')
const div2=both('hyp',sym())
lemma('pell_label_digit_inj',[a,b,c,e,f],[lt(c,a),lt(f,a),eq(digit(a,b,c),digit(a,e,f))],and(eq(b,e),eq(c,f)),
 apply('division_unique',[digit(a,e,f),a,b,c,e,f],[both('hyp','hyp'),both('hyp','rfl')]))
const D1=digit(C(d),P,N),D2=digit(C(d),D1,R)
const di3=apply('pell_label_digit_inj',[C(d),d2,t,D2,T]),di2=apply('pell_label_digit_inj',[C(d),d1,r,D1,R]),di1=apply('pell_label_digit_inj',[C(d),p,n,P,N])
lemma('pell_label_inj',[d,p,n,r,t,P,N,R,T],[pbl,nbl,rbl,rtl,lt(P,C(d)),lt(N,C(d)),lt(R,C(d)),lt(T,C(d)),eq(label(d,p,n,r,t),label(d,P,N,R,T))],conj(eq(p,P),eq(n,N),eq(r,R),eq(t,T)),
 unpack([eq(d2,D2),eq(t,T)],di3,unpack([eq(d1,D1),eq(r,R)],di2,unpack([eq(p,P),eq(n,N)],di1,pack('hyp','hyp','hyp','hyp')))))
export {label,pow4,Knorm}
