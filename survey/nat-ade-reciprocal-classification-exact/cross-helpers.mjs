import {helpers as prior} from './helpers.mjs';import {entries,vars,add,mul,eq,lt,conj,every,impl,lemma,use,both,congr,via,sym} from '../../tools/calculus.mjs';import {refl,change,posMul,timesLt,cancelLt,cancelMulLt} from '../../tools/order.mjs';import {addCan} from '../../tools/divisibility.mjs';
const ltConvert=(a,b,x,y,proof,l="ring",r="ring")=>change(t=>lt(a,t),y,b,r,change(t=>lt(t,y),x,a,sym(l),proof));
const [p,q,r,A,B,D,C,E,F,t]=vars('adeCrossP adeCrossQ adeCrossR adeCrossA adeCrossB adeCrossD adeCrossC adeCrossE adeCrossF adeCrossT');const qr=mul(q,r),pd=mul(p,D),W=mul(pd,qr),V=mul(D,F),P=mul(p,qr),S=add(qr,mul(p,add(q,r))),N=mul(mul(B,p),mul(F,qr)),CW=mul(C,W),EW=mul(E,W),VS=mul(V,S),VP=mul(V,P);
const L1=mul(A,qr),R1=add(mul(add(q,r),D),mul(B,qr)),L2=add(mul(C,pd),mul(mul(B,p),F)),R2=add(mul(E,pd),mul(add(D,mul(A,p)),F));
const part=(v)=>add(add(mul(E,W),mul(V,qr)),mul(mul(p,F),v));
const expand=via(mul(L2,qr),'ring',mul(R2,qr),congr(t,mul(t,qr),L2,R2),part(L1),'ring',part(R1),congr(t,part(t),L1,R1),'ring');
const same=addCan(CW,add(EW,VS),N,expand);
const posW=posMul(pd,qr,posMul(p,D),posMul(q,r));
const allLess=timesLt(add(F,E),C,W,W,'hyp',posW,refl(W));
const bothLess=ltConvert(add(VP,EW),add(VS,EW),mul(add(F,E),W),CW,allLess,'ring',via(add(EW,VS),same,'ring'));
const reduced=cancelLt(VP,VS,EW,bothLess);
const factor=cancelMulLt(P,S,V,ltConvert(mul(P,V),mul(S,V),VP,VS,reduced));
lemma('scope_ade_reciprocal_cross',[p,q,r,A,B,D,C,E,F],[lt(0,p),lt(0,q),lt(0,r),lt(0,D),lt(0,F),eq(L1,R1),eq(L2,R2),lt(add(F,E),C)],lt(mul(mul(p,q),r),add(add(mul(p,q),mul(p,r)),mul(q,r))),ltConvert(mul(mul(p,q),r),add(add(mul(p,q),mul(p,r)),mul(q,r)),P,S,factor));
const labs=['scope_ade_lt_three','scope_ade_lt_four','scope_ade_lt_six','scope_ade_reciprocal_cross'];const f=id=>{let r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))};lemma('scope_ade_complete_bundle',[],[],conj(...labs.map(f)),labs.map(id=>use(id)).reduceRight((b,a)=>both(a,b)));export const helpers=[...entries].map(([id,r])=>[id,r.formula,r.script]);



