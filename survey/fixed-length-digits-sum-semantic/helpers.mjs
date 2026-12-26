import '../../tools/proofs.mjs';
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,lemma,use,apply,intro,intros,gen,gens,mp,obtain,obtainAll,unpack,witness,witnesses,via,sym,congr,invoke,induct,spec,have,cases,absurd,rw} from '../../tools/calculus.mjs';
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,posSucc,posPred,posMul} from '../../tools/order.mjs';
import {entry as E} from '../../tools/sequence.mjs';
import {readEntry,sameEntry} from '../../tools/entry.mjs';
import {power as P,choose as C,quotient as Q} from '../../tools/graphs.mjs';
import {readPower,samePower} from '../../tools/recursion.mjs';
import {zeroPower,onePower,stepPower,peelPower} from '../../tools/power.mjs';
import {addRightCan} from '../../tools/divisibility.mjs';
const [b,N,a,c,d,e,q,r,x,y,z,w,t,j,k,i,old,delta,u,U,V,H,L,M,A,B]=vars('radix bound digit-code digit-stride sum-code sum-stride quotient residue digit sumBase sumHere sumNext temp j k i old delta inner power1 power2 prev len limit aTmp bTmp');
const D=(i,x)=>E(a,c,i,x), T=(i,x)=>E(d,e,i,x);
const [dq,dr,dx,dy,si,sx,sy,sz]=vars("dq dr dx dy si sx sy sz"); const drec=every([dq,dr,dx,dy],impl(lt(dr,b),lt(add(mul(b,dq),dr),N),D(dq,dx),D(add(mul(b,dq),dr),dy),eq(dy,add(dx,dr))));
const srec=every([si,sx,sy,sz],impl(lt(si,N),D(si,sx),T(si,sy),T(s(si),sz),eq(sz,add(sy,sx))));
const arg=[le(2,b),D(0,0),T(0,0),drec,srec];
const getD=(q,r,x,y,pr,live,px,py)=>invoke([A,B,u,w],[lt(B,b),lt(add(mul(b,A),B),N),D(A,u),D(add(mul(b,A),B),w)],eq(w,add(u,B)),[q,r,x,y],[pr,live,px,py]);
const getS=(i,x,y,z,live,pd,py,pz)=>invoke([j,A,B,u],[lt(j,N),D(j,A),T(j,B),T(s(j),u)],eq(u,add(B,A)),[i,x,y,z],[live,pd,py,pz]);
const loc=(q,r)=>add(mul(b,q),r);
const binv=(q,r,x,y,z)=>eq(add(mul(2,z),r),add(add(mul(2,y),mul(mul(2,r),x)),mul(r,r)));
const at=r=>impl(le(r,b),le(loc(q,r),N),every([x,y,z],impl(D(q,x),T(mul(b,q),y),T(loc(q,r),z),binv(q,r,x,y,z))));
const base= intross();
function intross(){return intros(2,gens([x,y,z],intros(3,rw(z,y,sameEntry(d,e,mul(b,q),z,y,change(i=>T(i,z),loc(q,0),mul(b,q),'ring','hyp'),'hyp'),'ring'))))}
const boundR="hyp";
const live=ltLe(loc(q,r),loc(q,s(r)),N,fromEq(s(loc(q,r)),loc(q,s(r)),"ring"),"hyp");
const oldBound=weaken(loc(q,r),N,live);
const prevEq=invoke([A,B,u],[D(q,A),T(mul(b,q),B),T(loc(q,r),u)],binv(q,r,A,B,u),[x,y,old],["hyp","hyp","hyp"],mp(le(loc(q,r),N),mp(le(r,b),'hyp',weaken(r,b,boundR)),oldBound));
const rec=getS(loc(q,r),delta,old,z,live,'hyp','hyp',change(i=>T(i,z),loc(q,s(r)),s(loc(q,r)),'ring','hyp'));
const dg=getD(q,r,x,delta,boundR,live,'hyp','hyp');
const newEq=via(add(mul(2,add(old,delta)),s(r)),rw(z,add(old,delta),rec),add(mul(2,add(old,add(x,r))),s(r)),rw(delta,add(x,r),dg),add(add(mul(2,old),r),add(mul(2,x),s(mul(2,r)))),'ring',add(add(add(mul(2,y),mul(mul(2,r),x)),mul(r,r)),add(mul(2,x),s(mul(2,r)))),rw(add(mul(2,old),r),add(add(mul(2,y),mul(mul(2,r),x)),mul(r,r)) ,prevEq),'ring');
const step=intros(2,gens([x,y,z],intros(3,obtain(old,T(loc(q,r),old),readEntry(d,e,loc(q,r)),obtain(delta,D(loc(q,r),delta),readEntry(a,c,loc(q,r)),newEq)))));
const root=induct(r,base,step);
const scan=(t,p)=>{if(t===undefined)console.log('undefined',p);else if(Array.isArray(t))t.forEach((x,i)=>scan(x,p+'.'+i));else if(t&&typeof t==='object')Object.entries(t).forEach(([k,x])=>scan(x,p+'.'+k))};for(let [k,t] of Object.entries({base,live,oldBound,prevEq,rec,dg,newEq,step,root}))scan(t,k);lemma('scope_digit_block_partial',[b,N,a,c,d,e,q],arg,all(r,at(r)),root);


const bd=lambda=>mul(b,lambda);
const bsum=(q,x,y)=>eq(add(mul(2,y),bd(q)),add(mul(mul(2,b),x),mul(bd(q),b)));
const bAt=q=>imp(le(bd(q),N),every([x,y],impl(T(q,x),T(bd(q),y),bsum(q,x,y))));
const bbase=intro(gens([x,y],intros(2,rw(x,0,sameEntry(d,e,0,x,0,'hyp','hyp'),rw(y,0,sameEntry(d,e,0,y,0,change(j=>T(j,y),bd(0),0,'ring','hyp'),'hyp'),'ring')))));
const before=trans(bd(q),bd(s(q)),N,times(b,b,q,s(q),refl(b),use('le_succ',q)),'hyp');
const oneB=trans(1,2,b,use('le_succ',1),'hyp');
const sqBound=convert(s(q),bd(s(q)),mul(1,s(q)),bd(s(q)),times(1,b,s(q),s(q),oneB,refl(s(q))));
const qLive=ltLe(q,bd(s(q)),N,sqBound,'hyp');
const bRec=getS(q,delta,old,x,qLive,'hyp','hyp','hyp');
const bOld=invoke([A,B],[T(q,A),T(bd(q),B)],bsum(q,A,B),[old,t],['hyp','hyp'],mp(le(bd(q),N),'hyp',before));
const [ax,ay,az,ar]=vars('ax ay az ar');const freshAt=impl(le(ar,b),le(loc(q,ar),N),every([ax,ay,az],impl(D(q,ax),T(bd(q),ay),T(loc(q,ar),az),binv(q,ar,ax,ay,az))));
const inner=spec(ar,freshAt,b,apply('scope_digit_block_partial',[b,N,a,c,d,e,q]));
const ip=mp(le(loc(q,b),N),mp(le(b,b),inner,refl(b)),change(k=>le(k,N),bd(s(q)),loc(q,b),'ring','hyp'));
const part=invoke([A,B,u],[D(q,A),T(bd(q),B),T(loc(q,b),u)],binv(q,b,A,B,u),[delta,t,y],['hyp','hyp',change(k=>T(k,y),bd(s(q)),loc(q,b),'ring','hyp')],ip);
const bNew=via(add(add(mul(2,y),b),bd(q)),'ring',
 add(add(add(mul(2,t),mul(mul(2,b),delta)),mul(b,b)),bd(q)),rw(add(mul(2,y),b),add(add(mul(2,t),mul(mul(2,b),delta)),mul(b,b)),part),
 add(add(mul(2,t),bd(q)),add(mul(mul(2,b),delta),mul(b,b))),'ring',
 add(add(mul(mul(2,b),old),mul(bd(q),b)),add(mul(mul(2,b),delta),mul(b,b))),rw(add(mul(2,t),bd(q)),add(mul(mul(2,b),old),mul(bd(q),b)),bOld),
 add(mul(mul(2,b),add(old,delta)),mul(bd(s(q)),b)),'ring',
 rw(x,add(old,delta),bRec,'ring'));
const bstep=intro(gens([x,y],intros(2,obtain(old,T(q,old),readEntry(d,e,q),obtain(t,T(bd(q),t),readEntry(d,e,bd(q)),obtain(delta,D(q,delta),readEntry(a,c,q),bNew))))));
lemma('scope_digit_block_sum',[b,N,a,c,d,e],arg,all(q,bAt(q)),induct(q,bbase,bstep));


const O=(i,W,z)=>eq(add(mul(2,z),mul(i,W)),mul(mul(i,W),b));
const [ou,ov]=vars("ou ov");const oAt=i=>every([ou,ov],impl(P(b,i,ou),le(ou,N),T(ou,ov),O(i,ou,ov)));
const baseOne=zeroPower(b,U,'hyp');
const zeroLive=change(j=>le(j,N),U,1,baseOne,'hyp');
const sumOne=getS(0,0,0,V,change(j=>le(j,N),U,1,baseOne,'hyp'),'hyp','hyp',change(j=>T(j,V),U,1,baseOne,'hyp'));
const obase=gens([U,V],intros(3,rw(V,0,via(add(0,0),sumOne,'ring'),'ring')));
const oBefore=trans(old,U,N,convert(old,U,mul(1,old),mul(b,old),times(1,b,old,old,oneB,refl(old)),'ring',via(mul(old,b),'ring',sym())), 'hyp');
const IH=invoke([A,B],[P(b,i,A),le(A,N),T(A,B)],O(i,A,B),[old,t],['hyp',oBefore,'hyp']);
const bspec=spec(q,bAt(q),old,apply('scope_digit_block_sum',[b,N,a,c,d,e]));
const bUse=invoke([A,B],[T(old,A),T(bd(old),B)],bsum(old,A,B),[t,V],['hyp',change(j=>T(j,V),U,bd(old),via(mul(old,b),'hyp','ring'),'hyp')],mp(le(bd(old),N),bspec,change(j=>le(j,N),U,bd(old),via(mul(old,b),'hyp','ring'),'hyp')));
const oStepEq=rw(U,mul(b,old),via(mul(old,b),'hyp','ring'),
 via(add(add(mul(2,V),bd(old)),mul(i,bd(old))),'ring',
    add(add(mul(mul(2,b),t),mul(bd(old),b)),mul(i,bd(old))),rw(add(mul(2,V),bd(old)),add(mul(mul(2,b),t),mul(bd(old),b)),bUse),
    add(mul(b,add(mul(2,t),mul(i,old))),mul(bd(old),b)),'ring',
    add(mul(b,mul(mul(i,old),b)),mul(bd(old),b)),rw(add(mul(2,t),mul(i,old)),mul(mul(i,old),b),IH),'ring'));
const ostep=gens([U,V],intros(3,peelPower(b,i,U,old,obtain(t,T(old,t),readEntry(d,e,old),oStepEq),'hyp')));
lemma('scope_digit_power_sum_double',[b,N,a,c,d,e],arg,all(i,oAt(i)),induct(i,obase,ostep));
import {columnStep} from '../../tools/choose-step.mjs';
import {exactSub} from '../../tools/multichoose.mjs';
import {mulCancel} from '../../tools/mod-cancel.mjs';
import {nonzero} from '../../tools/prime.mjs';
const tri=(b,k)=>eq(add(mul(2,k),b),mul(b,b));
const triBody=obtain(r,eq(b,s(r)),posPred(b,weaken(1,b,'hyp')),via(add(mul(mul(b,r),1),b),rw(mul(2,k),mul(mul(b,r),1),via(mul(k,2),'ring',mul(b,r),columnStep(b,1,b,k,r,use('choose_singleton',b),'hyp',exactSub(b,1,r,via(s(r),'ring',sym()))),'ring')),mul(b,add(r,1)),'ring',rw(add(r,1),b,via(s(r),'ring',sym()))));
lemma('scope_digit_choose_two_double',[b,k],[le(2,b),C(b,2,k)],tri(b,k),triBody);
const rawUse=(i,U,V,hp,hl,hs)=>invoke([A,B],[P(b,i,A),le(A,N),T(A,B)],O(i,A,B),[U,V],[hp,hl,hs],spec(j,oAt(j),i,apply('scope_digit_power_sum_double',[b,N,a,c,d,e])));
const powerZero=rawUse(0,1,z,use('power_start',b),'hyp','hyp');
lemma('scope_digit_sum_power_zero',[b,N,a,c,d,e,z], [...arg,le(1,N),T(1,z)],eq(z,0),mulCancel(z,0,2,via(mul(2,z),'ring',add(mul(2,z),mul(0,1)),'ring',mul(mul(0,1),b),powerZero,'ring'),nonzero(2,posSucc(1))));
const up=stepPower(b,L,U,'hyp');
const powerDouble=rawUse(s(L),mul(U,b),z,up,'hyp','hyp');
const triEq=apply('scope_digit_choose_two_double',[b,k],['hyp','hyp']);
const finalR=mul(mul(s(L),U),k), common=mul(mul(s(L),U),b);
const end=addRightCan(mul(2,z),mul(2,finalR),common,via(add(mul(2,z),mul(s(L),mul(U,b))),'ring',mul(mul(s(L),mul(U,b)),b),powerDouble,mul(mul(s(L),U),mul(b,b)),'ring',mul(mul(s(L),U),add(mul(2,k),b)),rw(mul(b,b),add(mul(2,k),b),sym(triEq)),'ring'));
lemma('scope_digit_sum_power_succ',[b,N,a,c,d,e,L,U,z,k],[...arg,P(b,L,U),le(mul(U,b),N),T(mul(U,b),z),C(b,2,k)],eq(z,finalR),mulCancel(z,finalR,2,via(mul(2,z),'ring',mul(2,finalR),end,'ring'),nonzero(2,posSucc(1))));

const entries=(await import('../../tools/calculus.mjs')).entries;const labels=['beta_append','scope_digit_sum_power_zero','scope_digit_sum_power_succ'];const f=k=>{let r=entries.get(k);return every(r.xs,impl(...r.hs,r.goal))};lemma('scope_digit_sum_range_bundle',[],[],conj(...labels.map(f)),(await import('../../tools/calculus.mjs')).pack(...labels.map(k=>use(k))));export const helpers=[...entries].map(([k,r])=>[k,r.formula,r.script]);
