import '../tools/proofs.mjs'
import {entries,request,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,spec,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,lemma,apply,use,have,invoke,induct,absurd,cases} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt} from '../tools/order.mjs'
import {divides as dvd,either,prime as Pr} from '../tools/sequence.mjs'
import {sub as Sub,factorial as F,modEq as M,remainder as R,coprime as C,gcd as G} from '../tools/graphs.mjs'
import {pos,iff,forward,reverse,factor,addCan,dvdLE} from '../tools/divisibility.mjs'
import {subEq,subZero} from '../tools/truncated.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
const [n,k,f,d,p,a,b,c,i,j,x,y,z,t,q,r,u,w]=vars('n k f divisor prime a b c i j x y z t q r u w')
const D=dvd(n,s(f));
lemma('wilson_modulus_nonzero',[n,f],[D],neg(eq(n,0)),intro(mp(eq(s(f),0),['nz',f],apply('dvd_zero_left',[s(f)],[change(v=>dvd(v,s(f)),n,0,'hyp','hyp')]))));
const primeHyp=[neg(eq(n,1)),Sub(n,1,k),F(k,f),D];
const nz=apply('wilson_modulus_nonzero',[n,f]);
const n1=pos(n,nz);
const large=strict(1,n,n1,intro(mp(eq(n,1),'hyp',sym())));
const nEq=via(add(1,k),sym(subEq(n,1,k,n1)),'ring');
const nSucc=via(add(1,k),sym(subEq(n,1,k,n1)),'ring');
const nd=mp(eq(n,d),'hyp',sym());
const dpos=pos(d,intro(mp(eq(n,0),nz,apply('dvd_zero_left',[n],[change(v=>dvd(v,n),d,0,'hyp','hyp')]))));
const dlt=strict(d,n,dvdLE(d,n,'hyp',nz),intro(mp(eq(d,n),'hyp','hyp')));
const dk=change(v=>lt(d,v),n,s(k),via(add(1,k),sym(subEq(n,1,k,n1)),'ring'),dlt);
const dle=unsucc(d,k,dk);
const divFact=invoke([x],[F(k,x)],dvd(d,x),[f],['hyp'],apply('nat_dvd_factorial',[d,k],[dpos,dle]));
const divSum=apply('dvd_trans',[d,n,s(f)]);
const divOne=apply('dvd_remove_left',[d,f,1],[divFact,change(v=>dvd(d,v),s(f),add(f,1),'ring',divSum)]);
const improper=absurd(mp(eq(d,1),'hyp',apply('dvd_one',[d],[divOne])));
const each=gen(d,intros(2,cases(eq(d,n),eq(d,n),'hyp',absurd(mp(eq(d,1),'hyp',apply('dvd_one',[d],[divOne]))))));
// Primality: n>1 and every divisor is 1 or n. The proper-divisor case contradicts d | factorial and d | factorial+1.
lemma('wilson_converse',[n,k,f],primeHyp,Pr(n),both(large,each));

import {msym,mtrans,changeM} from '../tools/modular.mjs'
import {remBound,sameRemainder} from '../tools/mod-order.mjs'
const mid=(p,a)=>and(lt(1,a),lt(s(a),p));
const inv=(p,a,b)=>M(p,mul(a,b),1);
const pair=(p,a,b)=>conj(mid(p,a),mid(p,b),inv(p,a,b));
const midLo=(p,a,h='hyp')=>left(lt(s(a),p),h);
const midHi=(p,a,h='hyp')=>right(lt(1,a),h);
const midSmall=(p,a,h='hyp')=>ltLe(a,s(a),p,refl(s(a)),weaken(s(a),p,midHi(p,a,h)));
const midNz=(p,a,h='hyp')=>ne(0,a,ltLe(0,1,a,refl(1),weaken(1,a,midLo(p,a,h))));
const invSym=(p,a,b,h='hyp')=>changeM(p,mul(b,a),1,mul(a,b),1,h,'ring','ring');
lemma('wilson_inverse_symm',[p,a,b],[inv(p,a,b)],inv(p,b,a),invSym(p,a,b));
const invMul=(p,a,b,c,h='hyp')=>apply('nat_mod_eq_mul_right',[p,mul(a,b),1,c],[h]);
const equalSmall=(p,a,b,h,ha='hyp',hb='hyp')=>apply('nat_mod_eq_eq_of_lt_of_lt',[p,a,b],[h,ha,hb]);
const common=mul(mul(a,b),c);
const cMod=changeM(p,common,c,common,mul(1,c),invMul(p,a,b,c),'ring','ring');
const bMod=changeM(p,common,b,mul(mul(a,c),b),mul(1,b),invMul(p,a,c,b),'ring','ring');
lemma('wilson_inverse_unique',[p,a,b,c],[inv(p,a,b),inv(p,a,c),lt(b,p),lt(c,p)],eq(b,c),
  equalSmall(p,b,c,mtrans(p,b,common,c,msym(p,common,b,bMod),cMod)));
const psmall=apply('nat_prime_one_lt',[p]);
const zeroSmall=ltLe(0,1,p,refl(1),weaken(1,p,psmall));
const zeroMod=changeM(p,0,1,mul(a,b),1,'hyp',rw(b,0,'hyp','ring'),'ring');
lemma('wilson_inverse_nonzero',[p,a,b],[Pr(p),inv(p,a,b)],neg(eq(b,0)),
  intro(mp(eq(0,1),ne(0,1,refl(1)),equalSmall(p,0,1,zeroMod,zeroSmall,psmall))));
const oneMod=changeM(p,a,1,mul(a,b),1,'hyp',rw(b,1,'hyp','ring'),'ring');
lemma('wilson_inverse_not_one',[p,a,b],[Pr(p),mid(p,a),inv(p,a,b)],neg(eq(b,1)),
  intro(mp(eq(a,1),intro(mp(eq(1,a),ne(1,a,midLo(p,a)),sym())),equalSmall(p,a,1,oneMod,midSmall(p,a),psmall))));
const sq=x=>mul(x,x);
const bgt=apply('wilson_inverse_nonzero',[p,a,b]);
const lastEq=(p,b)=>eq(s(b),p);
// The last residue is self-inverse, including p=2.
const bMinus=via(s(t),sym(),'ring');
const lastMod=witnesses([0,t],rw(p,s(b),sym(),rw(b,s(t),'hyp','ring')));
lemma('wilson_last_inverse',[p,b],[Pr(p),lastEq(p,b)],inv(p,b,b),
  have(neg(eq(b,0)),intro(mp(eq(p,1),apply('nat_prime_ne_one',[p]),via(s(b),sym(),rw(b,0,'hyp')))),obtain(t,eq(b,s(t)),prev(b),lastMod)));
const bLast=eqLE(s(b),p,'hyp',notLt(s(b),p));
const badEqual=apply('wilson_inverse_unique',[p,b,a,b],[invSym(p,a,b),apply('wilson_last_inverse',[p,b],[ 'hyp',bLast]),midSmall(p,a),'hyp']);
const badMid=mp(eq(s(a),p),ne(s(a),p,midHi(p,a)),via(s(b),rw(a,b,badEqual),bLast));
lemma('wilson_inverse_mid',[p,a,b],[Pr(p),mid(p,a),lt(b,p),inv(p,a,b)],mid(p,b),
  both(strict(1,b,pos(b,apply('wilson_inverse_nonzero',[p,a,b])),intro(mp(eq(b,1),apply('wilson_inverse_not_one',[p,a,b]),sym()))),
    ['dne',intro(absurd(badMid))]));
// No interior residue is its own inverse: (a-1)*(a+1) is divisible by p.
const factorEq=rw(a,s(t),'hyp','ring');
const factMod=changeM(p,add(mul(t,s(a)),1),1,sq(a),1,'hyp',factorEq,'ring');
const divFactSquare=forward(M(p,add(mul(t,s(a)),1),1),dvd(p,mul(t,s(a))),apply('nat_add_mod_eq_right_iff',[p,mul(t,s(a)),1]),factMod);
const tsmall=ltLe(t,a,p,change(v=>lt(t,v),s(t),a,sym(),refl(s(t))),weaken(a,p,midSmall(p,a)));
const tnonzero=intro(mp(eq(a,1),intro(mp(eq(1,a),ne(1,a,midLo(p,a)),sym())),via(s(t),'hyp',rw(t,0,'hyp'))));
const noT=intro(conflict(t,p,tsmall,dvdLE(p,t,'hyp',tnonzero)));
const noS=intro(conflict(s(a),p,midHi(p,a),dvdLE(p,s(a),'hyp',['nz',a])));
lemma('wilson_interior_not_fixed',[p,a],[Pr(p),mid(p,a)],neg(inv(p,a,a)),intro(obtain(t,eq(a,s(t)),prev(a,intro(mp(eq(0,a),midNz(p,a),sym()))),
  mp(dvd(p,s(a)),noS,mp(neg(dvd(p,t)),forward(dvd(p,mul(t,s(a))),either(dvd(p,t),dvd(p,s(a))),apply('nat_prime_dvd_mul',[p,t,s(a)]),divFactSquare),noT)))));
const cop=apply('coprime_symm',[p,a],[apply('nat_coprime_of_lt_prime',[a,p],[intro(mp(eq(0,a),midNz(p,a),sym())),midSmall(p,a),'hyp'])]);
const solve=apply('solve_linear_congruence',[a,p,1,1],[apply('gcd_one_of_coprime',[a,p],[cop]),use('one_divides',1),zeroSmall]);
lemma('wilson_pair_exists',[p,a],[Pr(p),mid(p,a)],ex(b,pair(p,a,b)),
  obtain(b,and(lt(b,p),inv(p,a,b)),solve,unpack([lt(b,p),inv(p,a,b)],'hyp',witness(b,pack('hyp',apply('wilson_inverse_mid',[p,a,b]),'hyp')))));
import {product,multiply,peelProduct} from '../tools/product.mjs'
const [h0,h1,h2,h3,x0,x1,x2,x3,y0,y1,y2,y3,l0,l1,l2,l3]=vars('h0 h1 h2 h3 x0 x1 x2 x3 y0 y1 y2 y3 l0 l1 l2 l3')
const parts=(p,a,b)=>[mid(p,a),mid(p,b),inv(p,a,b)];
const unpackPair=(p,a,b,body,h='hyp')=>unpack(parts(p,a,b),h,body)
lemma('wilson_pair_symm',[p,a,b],[pair(p,a,b)],pair(p,b,a),unpackPair(p,a,b,pack('hyp','hyp',invSym(p,a,b))));
lemma('wilson_pair_unique',[p,a,b,c],[pair(p,a,b),pair(p,a,c)],eq(b,c),
  unpackPair(p,a,b,unpackPair(p,a,c,apply('wilson_inverse_unique',[p,a,b,c],['hyp','hyp',midSmall(p,b),midSmall(p,c)]))));
lemma('wilson_pair_distinct',[p,a,b],[Pr(p),pair(p,a,b)],neg(eq(a,b)),intro(unpackPair(p,a,b,mp(inv(p,a,a),apply('wilson_interior_not_fixed',[p,a]),change(v=>inv(p,a,v),b,a,sym(),'hyp')))));
const Active=(p,k,i)=>{const b=v('inverse');return ex(b,conj(pair(p,i,b),lt(i,k),lt(b,k)))};
const activeParts=(p,k,i,b)=>[pair(p,i,b),lt(i,k),lt(b,k)];
const activeOpen=(p,k,i,b,body,h='hyp')=>obtain(b,conj(...activeParts(p,k,i,b)),h,unpack(activeParts(p,k,i,b),'hyp',body));
const activeFill=(p,k,i,b,h='hyp',hi='hyp',hb='hyp')=>witness(b,pack(h,hi,hb));
const liftLt=(a,k,h='hyp')=>ltLe(a,k,s(k),h,use('le_succ',k));
lemma('wilson_active_monotone',[p,k,i],[Active(p,k,i)],Active(p,s(k),i),activeOpen(p,k,i,b,activeFill(p,s(k),i,b,'hyp',liftLt(i,k),liftLt(b,k))));
lemma('wilson_active_zero',[p,i],[],neg(Active(p,0,i)),intro(activeOpen(p,0,i,b,conflict(i,0,'hyp',zero(i)))));
const New=(p,k)=>{const b=v('inverse');return ex(b,and(pair(p,k,b),lt(b,k)))};
const newOpen=(p,k,b,body,h='hyp')=>obtain(b,and(pair(p,k,b),lt(b,k)),h,unpack([pair(p,k,b),lt(b,k)],'hyp',body));
const notEqFixed=(p,a,b)=>apply('wilson_pair_distinct',[p,a,b]);
const belowSucc=(u,k,h='hyp')=>unsucc(u,k,h); // lt u (k+1) encodes u≤k
const belowUnlessEq=(u,k,h='hyp',e='hyp')=>strict(u,k,belowSucc(u,k,h),e);
const actualNewFromI=change(q=>New(p,q),i,k,'hyp',witness(b,both('hyp',belowUnlessEq(b,i,change(q=>lt(b,s(q)),k,i,sym(),'hyp'),intro(mp(eq(i,b),notEqFixed(p,i,b),sym()))))));
const actualNewFromB=change(q=>New(p,q),b,k,'hyp',witness(i,both(apply('wilson_pair_symm',[p,i,b]),belowUnlessEq(i,b,change(q=>lt(i,s(q)),k,b,sym(),'hyp'),notEqFixed(p,i,b)))));
// Any newly active residue yields an inverse pair whose larger endpoint is exactly k.
lemma('wilson_active_new_implies_pair',[p,k,i],[Pr(p),Active(p,s(k),i),neg(Active(p,k,i))],New(p,k),
  activeOpen(p,s(k),i,b,cases(New(p,k),eq(i,k),actualNewFromI,cases(New(p,k),eq(b,k),actualNewFromB,
    absurd(mp(Active(p,k,i),'hyp',activeFill(p,k,i,b,'hyp',belowUnlessEq(i,k),belowUnlessEq(b,k))))))));
// If no new pair exists, every active factor remains unchanged.
lemma('wilson_active_no_new',[p,k,i],[Pr(p),neg(New(p,k)),Active(p,s(k),i)],Active(p,k,i),
  ['dne',intro(mp(New(p,k),'hyp',apply('wilson_active_new_implies_pair',[p,k,i])))]);
const iIsK=change(q=>Active(p,s(k),q),k,i,sym(),activeFill(p,s(k),k,j,'hyp',refl(s(k)),liftLt(j,k)));
const iIsJ=change(q=>Active(p,s(k),q),j,i,sym(),activeFill(p,s(k),j,k,apply('wilson_pair_symm',[p,k,j]),liftLt(j,k),refl(s(k))));
lemma('wilson_pair_active_left',[p,k,j],[pair(p,k,j),lt(j,k)],Active(p,s(k),k),activeFill(p,s(k),k,j,'hyp',refl(s(k)),liftLt(j,k)));
lemma('wilson_pair_active_right',[p,k,j],[pair(p,k,j),lt(j,k)],Active(p,s(k),j),activeFill(p,s(k),j,k,apply('wilson_pair_symm',[p,k,j]),liftLt(j,k),refl(s(k))));
lemma('wilson_pair_inactive_left',[p,k,j],[pair(p,k,j),lt(j,k)],neg(Active(p,k,k)),intro(activeOpen(p,k,k,b,mp(lt(k,k),use('lt_irrefl',k),'hyp'))));
lemma('wilson_pair_inactive_right',[p,k,j],[pair(p,k,j),lt(j,k)],neg(Active(p,k,j)),intro(activeOpen(p,k,j,b,mp(lt(k,k),use('lt_irrefl',k),change(q=>lt(q,k),b,k,apply('wilson_pair_unique',[p,j,b,k],['hyp',apply('wilson_pair_symm',[p,k,j])]),'hyp')))));
// Away from the two endpoints an active factor was already active at cutoff k.
const away=[Pr(p),pair(p,k,j),lt(j,k),neg(eq(i,k)),neg(eq(i,j)),Active(p,s(k),i)];
const endEq=apply('wilson_pair_unique',[p,k,i,j],[change(q=>pair(p,q,i),b,k,'hyp',apply('wilson_pair_symm',[p,i,b])),'hyp']);
lemma('wilson_pair_away',[p,k,j,i],away,Active(p,k,i),
  activeOpen(p,s(k),i,b,cases(Active(p,k,i),eq(b,k),absurd(mp(eq(i,j),'hyp',endEq)),activeFill(p,k,i,b,'hyp',belowUnlessEq(i,k),belowUnlessEq(b,k)))));
// The mask is i iff both members of its inverse pair lie below k, otherwise 1.
const cond=(A,x,y,z)=>and(imp(A,eq(x,y)),imp(neg(A),eq(x,z)));
const condTrue=(A,x,y,z,h='hyp',p='hyp')=>mp(A,left(imp(neg(A),eq(x,z)),h),p);
const condFalse=(A,x,y,z,h='hyp',p='hyp')=>mp(neg(A),right(imp(A,eq(x,y)),h),p);
const condBuildTrue=(A,x,y,z,p='hyp',e='rfl')=>both(intro(e),intro(absurd(mp(A,'hyp',p))));
const condBuildFalse=(A,x,y,z,p='hyp',e='rfl')=>both(intro(absurd(mp(A,p,'hyp'))),intro(e));
const mask=(p,k)=>(i,x)=>cond(Active(p,k,i),x,i,1);
const delta=j=>(i,x)=>cond(eq(i,j),x,j,1);
const maskF=(p,k,n,z)=>product(mask(p,k),n,z);
const deltaF=(j,n,z)=>product(delta(j),n,z);
const condTotal=(P,A,i,y,z)=>{const x=v('output');return cases(ex(x,P(i,x)),A,witness(y,condBuildTrue(A,y,y,z)),witness(z,condBuildFalse(A,z,y,z)))};
const condUnique=(A,x,y,t,u)=>cases(eq(x,y),A,via(t,condTrue(A,x,t,u),sym(condTrue(A,y,t,u))),via(u,condFalse(A,x,t,u),sym(condFalse(A,y,t,u))));
multiply('wilson_mask_fold',[p,k],mask(p,k),i=>condTotal(mask(p,k),Active(p,k,i),i,i,1),(i,x,y)=>condUnique(Active(p,k,i),x,y,i,1));
multiply('wilson_delta_fold',[j],delta(j),i=>condTotal(delta(j),eq(i,j),i,j,1),(i,x,y)=>condUnique(eq(i,j),x,y,j,1));
const oldA=Active(p,k,i),newA=Active(p,s(k),i),oldP=mask(p,k),newP=mask(p,s(k));
const pairHyp=[Pr(p),pair(p,k,j),lt(j,k)];
const oldTrue=condTrue(oldA,x,i,1),newTrue=condTrue(newA,y,i,1,'hyp',apply('wilson_active_monotone',[p,k,i]));
const oldFalse=condFalse(oldA,x,i,1),newNeg=intro(mp(oldA,'hyp',apply('wilson_active_no_new',[p,k,i]))),newFalse=condFalse(newA,y,i,1,'hyp',newNeg);
lemma('wilson_no_new_factor',[p,k,i,x,y],[Pr(p),neg(New(p,k)),oldP(i,x),newP(i,y)],eq(x,y),
  cases(eq(x,y),oldA,via(i,oldTrue,sym(newTrue)),via(1,oldFalse,sym(newFalse))));
const noIeqJ=intro(mp(eq(j,k),ne(j,k),via(i,sym(), 'hyp')));
const oldAtK=condFalse(oldA,x,i,1,'hyp',change(q=>neg(Active(p,k,q)),k,i,sym(),apply('wilson_pair_inactive_left',[p,k,j])));
const newAtK=condTrue(newA,y,i,1,'hyp',iIsK);
const deltaJnot=condFalse(eq(i,j),u,j,1,'hyp',noIeqJ),deltaKyes=condTrue(eq(i,k),w,k,1);
const facAtK=rw(x,1,oldAtK,rw(y,i,newAtK,rw(i,k,'hyp',rw(u,1,deltaJnot,rw(w,k,deltaKyes,'ring')))));
const oldAtJ=condFalse(oldA,x,i,1,'hyp',change(q=>neg(Active(p,k,q)),j,i,sym(),apply('wilson_pair_inactive_right',[p,k,j])));
const newAtJ=condTrue(newA,y,i,1,'hyp',iIsJ);
const facAtJ=rw(x,1,oldAtJ,rw(y,i,newAtJ,rw(i,j,'hyp',rw(u,j,condTrue(eq(i,j),u,j,1),rw(w,1,condFalse(eq(i,k),w,k,1),'ring')))));
const awayNewNeg=intro(mp(oldA,'hyp',apply('wilson_pair_away',[p,k,j,i])));
const awayEq=cases(eq(x,y),oldA,via(i,oldTrue,sym(newTrue)),via(1,oldFalse,sym(condFalse(newA,y,i,1,'hyp',awayNewNeg))));
const facAway=rw(y,x,sym(awayEq),rw(u,1,condFalse(eq(i,j),u,j,1),rw(w,1,condFalse(eq(i,k),w,k,1),'ring')));
const factorGoal=eq(y,mul(mul(x,u),w));
lemma('wilson_pair_factor',[p,k,j,i,x,y,u,w],[...pairHyp,oldP(i,x),newP(i,y),delta(j)(i,u),delta(k)(i,w)],factorGoal,
  cases(factorGoal,eq(i,k),facAtK,cases(factorGoal,eq(i,j),facAtJ,facAway)));
const sameGoal=n=>every([x,y],impl(maskF(p,k,n,x),maskF(p,s(k),n,y),eq(x,y)));
const sameIH=invoke([h0,h1],[maskF(p,k,n,h0),maskF(p,s(k),n,h1)],eq(h0,h1),[x0,y0]);
const sameBase=gens([x,y],intros(2,via(1,apply('wilson_mask_fold_zero',[p,k,x]),sym(apply('wilson_mask_fold_zero',[p,s(k),y])))));
const sameStep=gens([x,y],intros(2,peelProduct('wilson_mask_fold',[p,k],oldP,n,x,x0,x1,peelProduct('wilson_mask_fold',[p,s(k)],newP,n,y,y0,y1,
  rw(x,mul(x0,x1),'hyp',rw(y,mul(y0,y1),'hyp',rw(x0,y0,sameIH,rw(x1,y1,apply('wilson_no_new_factor',[p,k,n,x1,y1]),'rfl'))))))));
lemma('wilson_no_new_product',[p,k],[Pr(p),neg(New(p,k))],all(n,sameGoal(n)),induct(n,sameBase,sameStep));
const pairFoldGoal=n=>every([x,y,u,w],impl(maskF(p,k,n,x),maskF(p,s(k),n,y),deltaF(j,n,u),deltaF(k,n,w),eq(y,mul(mul(x,u),w))));
const pairIH=invoke([h0,h1,h2,h3],[maskF(p,k,n,h0),maskF(p,s(k),n,h1),deltaF(j,n,h2),deltaF(k,n,h3)],eq(h1,mul(mul(h0,h2),h3)),[x0,y0,l0,l2]);
const pairBase=gens([x,y,u,w],intros(4,rw(x,1,apply('wilson_mask_fold_zero',[p,k,x]),rw(y,1,apply('wilson_mask_fold_zero',[p,s(k),y]),rw(u,1,apply('wilson_delta_fold_zero',[j,u]),rw(w,1,apply('wilson_delta_fold_zero',[k,w]),'ring'))))));
const pairStepCore=rw(x,mul(x0,x1),'hyp',rw(y,mul(y0,y1),'hyp',rw(u,mul(l0,l1),'hyp',rw(w,mul(l2,l3),'hyp',rw(y0,mul(mul(x0,l0),l2),pairIH,rw(y1,mul(mul(x1,l1),l3),apply('wilson_pair_factor',[p,k,j,n,x1,y1,l1,l3]),'ring'))))));
const pairStep=gens([x,y,u,w],intros(4,peelProduct('wilson_mask_fold',[p,k],oldP,n,x,x0,x1,peelProduct('wilson_mask_fold',[p,s(k)],newP,n,y,y0,y1,peelProduct('wilson_delta_fold',[j],delta(j),n,u,l0,l1,peelProduct('wilson_delta_fold',[k],delta(k),n,w,l2,l3,pairStepCore))))));
lemma('wilson_pair_product',[p,k,j],pairHyp,all(n,pairFoldGoal(n)),induct(n,pairBase,pairStep));
// A single-coordinate indicator product is j iff its index j is in the prefix.
const dc=(j,n,z)=>cond(lt(j,n),z,j,1);
const dGoal=n=>all(z,imp(deltaF(j,n,z),dc(j,n,z)));
const dBase=gen(z,intro(condBuildFalse(lt(j,0),z,j,1,intro(conflict(j,0,'hyp',zero(j))),apply('wilson_delta_fold_zero',[j,z]))));
const dIH=invoke([h0],[deltaF(j,n,h0)],dc(j,n,h0),[x]);
const dPrevTrue=condTrue(lt(j,n),x,j,1,dIH),dPrevFalse=condFalse(lt(j,n),x,j,1,dIH);
const dAtBefore=condFalse(eq(n,j),y,j,1,'hyp',intro(mp(eq(j,n),ne(j,n),sym())));
const dAtEq=condTrue(eq(n,j),y,j,1);
const dAtAfter=condFalse(eq(n,j),y,j,1);
const dBefore=condBuildTrue(lt(j,s(n)),z,j,1,liftLt(j,n),via(mul(x,y),'hyp',mul(j,1),rw(x,j,dPrevTrue,rw(y,1,dAtBefore,'rfl')),'ring'));
const dExact=condBuildTrue(lt(j,s(n)),z,j,1,change(v=>lt(v,s(n)),n,j,'hyp',refl(s(n))),via(mul(x,y),'hyp',mul(1,j),rw(x,1,dPrevFalse,rw(y,j,dAtEq,'rfl')),'ring'));
const noNewIndex=intro(mp(lt(j,n),'hyp',strict(j,n,belowSucc(j,n),intro(mp(eq(n,j),'hyp',sym())))));
const dAfter=condBuildFalse(lt(j,s(n)),z,j,1,noNewIndex,via(mul(x,y),'hyp',mul(1,1),rw(x,1,dPrevFalse,rw(y,1,dAtAfter,'rfl')),'ring'));
const dStep=gen(z,intro(peelProduct('wilson_delta_fold',[j],delta(j),n,z,x,y,cases(dc(j,s(n),z),lt(j,n),dBefore,cases(dc(j,s(n),z),eq(n,j),dExact,dAfter)))));
lemma('wilson_delta_product_value',[j],[],all(n,dGoal(n)),induct(n,dBase,dStep));
import {peelFact,zeroFact} from '../tools/fact.mjs'
const sameGoalAt=n=>{const [a,b]=vars('old new');return every([a,b],impl(maskF(p,k,n,a),maskF(p,s(k),n,b),eq(a,b)))};
const pairGoalAt=n=>{const [a,b,c,d]=vars('old new deltaA deltaB');return every([a,b,c,d],impl(maskF(p,k,n,a),maskF(p,s(k),n,b),deltaF(j,n,c),deltaF(k,n,d),eq(b,mul(mul(a,c),d))))};
const deltaGoalAt=(j,n)=>{const a=v('delta result');return all(a,imp(deltaF(j,n,a),dc(j,n,a)))};
const deltaAt=(j,n,z,h='hyp',bound='hyp')=>condTrue(lt(j,n),z,j,1,invoke([h0],[deltaF(j,n,h0)],dc(j,n,h0),[z],[h],spec(h2,deltaGoalAt(j,h2),n,apply('wilson_delta_product_value',[j]))),bound);
const deltaJ=deltaAt(j,p,u,'hyp',ltLe(j,k,p,'hyp',weaken(k,p)));
const deltaK=deltaAt(k,p,w);
const productEq=invoke([h0,h1,h2,h3],[maskF(p,k,p,h0),maskF(p,s(k),p,h1),deltaF(j,p,h2),deltaF(k,p,h3)],eq(h1,mul(mul(h0,h2),h3)),[x,y,u,w],[],spec(h2,pairGoalAt(h2),p,apply('wilson_pair_product',[p,k,j])));
const pairMod=unpackPair(p,k,j,apply('nat_mod_eq_mul_left',[p,mul(k,j),1,x]));
const outMod=changeM(p,y,x,mul(x,mul(k,j)),mul(x,1),pairMod,via(mul(mul(x,u),w),rw(u,j,deltaJ,rw(w,k,deltaK,'ring')),sym(productEq)), 'ring');
// Cutoff increment either adds the two matching inverse factors or leaves the full finite product untouched.
const whenPair=newOpen(p,k,j,obtain(u,deltaF(j,p,u),use('wilson_delta_fold_total',j,p),obtain(w,deltaF(k,p,w),use('wilson_delta_fold_total',k,p),outMod)));
const eqProd=invoke([h0,h1],[maskF(p,k,p,h0),maskF(p,s(k),p,h1)],eq(h0,h1),[x,y],[],spec(h2,sameGoalAt(h2),p,apply('wilson_no_new_product',[p,k])));
const whenNone=change(v=>M(p,v,x),x,y,eqProd,use('nat_mod_eq_refl',p,x));
lemma('wilson_cutoff_preserves_product',[p,k,x,y],[Pr(p),lt(k,p),maskF(p,k,p,x),maskF(p,s(k),p,y)],M(p,y,x),cases(M(p,y,x),New(p,k),whenPair,whenNone));
const zGoal=n=>all(z,imp(maskF(p,0,n,z),eq(z,1)));
const zIH=invoke([h0],[maskF(p,0,n,h0)],eq(h0,1),[x]);
const zCurrent=condFalse(Active(p,0,n),y,n,1,'hyp',apply('wilson_active_zero',[p,n]));
const zStep=gen(z,intro(peelProduct('wilson_mask_fold',[p,0],mask(p,0),n,z,x,y,via(mul(x,y),'hyp',mul(1,1),rw(x,1,zIH,rw(y,1,zCurrent,'rfl')),'ring'))));
lemma('wilson_empty_cutoff_product',[p],[],all(n,zGoal(n)),induct(n,gen(z,intro(apply('wilson_mask_fold_zero',[p,0,z]))),zStep));
const modGoal=k=>imp(le(k,p),all(y,imp(maskF(p,k,p,y),M(p,y,1))));
const modBase=intro(gen(y,intro(change(v=>M(p,v,1),1,y,sym(invoke([h0],[maskF(p,0,p,h0)],eq(h0,1),[y],[],spec(h2,zGoal(h2),p,apply('wilson_empty_cutoff_product',[p])))),use('nat_mod_eq_refl',p,1)))));
const modIH=invoke([h0],[maskF(p,k,p,h0)],M(p,h0,1),[x],[],mp(le(k,p),'hyp',weaken(k,p)));
const modStep=intro(gen(y,intro(obtain(x,maskF(p,k,p,x),use('wilson_mask_fold_total',p,k,p),mtrans(p,y,x,1,apply('wilson_cutoff_preserves_product',[p,k,x,y]),modIH)))));
lemma('wilson_cutoff_product_one',[p],[Pr(p)],all(k,modGoal(k)),induct(k,modBase,modStep));
// Identify the full-cutoff factors with the usual factorial (the endpoints 0 and p-1 are neutral).
const fullMask=mask(p,p);
const fullZeroNeg=intro(activeOpen(p,p,0,b,unpackPair(p,0,b,conflict(1,0,midLo(p,0),zero(1)))));
lemma('wilson_full_zero_index',[p,x],[fullMask(0,x)],eq(x,1),condFalse(Active(p,p,0),x,0,1,'hyp',fullZeroNeg));
const fullLastNeg=intro(activeOpen(p,p,k,b,unpackPair(p,k,b,mp(lt(s(k),p),ne(s(k),p,midHi(p,k)), 'hyp'))));
// The previous expression is replaced by explicit contradiction of strict inequality and endpoint equality.
const lastNeg=intro(activeOpen(p,p,k,b,unpackPair(p,k,b,mp(eq(s(k),p),ne(s(k),p,midHi(p,k)),'hyp'))));
lemma('wilson_full_last_index',[p,k,x],[eq(s(k),p),fullMask(k,x)],eq(x,1),condFalse(Active(p,p,k),x,k,1,'hyp',lastNeg));
const fullMid=and(lt(1,i),lt(s(i),p));
const insideProof=both(strict(1,i,pos(i),intro(mp(eq(i,1),'hyp',sym()))),'hyp');
const midValue=have(mid(p,i),insideProof,obtain(b,pair(p,i,b),apply('wilson_pair_exists',[p,i]),
  condTrue(Active(p,p,i),x,i,1,'hyp',activeFill(p,p,i,b,'hyp',midSmall(p,i),unpackPair(p,i,b,midSmall(p,b))))));
const oneValue=cases(eq(x,i),Active(p,p,i),condTrue(Active(p,p,i),x,i,1),via(1,condFalse(Active(p,p,i),x,i,1),sym()));
lemma('wilson_full_internal_index',[p,i,x],[Pr(p),neg(eq(i,0)),lt(s(i),p),fullMask(i,x)],eq(x,i),cases(eq(x,i),eq(i,1),oneValue,midValue));
const prefixGoal=n=>imp(lt(s(n),p),every([x,y],impl(maskF(p,p,s(n),x),F(n,y),eq(x,y))));
const prefixBase=intro(gens([x,y],intros(2,peelProduct('wilson_mask_fold',[p,p],fullMask,0,x,x0,x1,
  via(mul(x0,x1),'hyp',mul(1,1),rw(x0,1,apply('wilson_mask_fold_zero',[p,p,x0]),rw(x1,1,apply('wilson_full_zero_index',[p,x1]),'rfl')),1,'ring',sym(zeroFact(y)))))));
const prefixIH=invoke([h0,h1],[maskF(p,p,s(n),h0),F(n,h1)],eq(h0,h1),[x0,y0],[],mp(lt(s(n),p),'hyp',ltLe(s(n),s(s(n)),p,refl(s(s(n))),weaken(s(s(n)),p))));
const prefixStep=intro(gens([x,y],intros(2,peelProduct('wilson_mask_fold',[p,p],fullMask,s(n),x,x0,x1,peelFact(n,y,y0,
  rw(x,mul(x0,x1),'hyp',rw(y,mul(s(n),y0),'hyp',rw(x0,y0,prefixIH,rw(x1,s(n),apply('wilson_full_internal_index',[p,s(n),x1],['hyp',['nz',n],'hyp','hyp']),'ring')))))))));
lemma('wilson_mask_factorial_prefix',[p],[Pr(p)],all(n,prefixGoal(n)),induct(n,prefixBase,prefixStep));
const finHyp=[Pr(p),Sub(p,1,k),F(k,f)];
const pk=via(add(1,k),sym(subEq(p,1,k,weaken(1,p,psmall))),'ring');
const pkEq=eq(s(k),p),kp=change(v=>lt(k,v),s(k),p,'hyp',refl(s(k)));
const knz=intro(mp(eq(p,1),apply('nat_prime_ne_one',[p]),via(s(k),sym(),rw(k,0,'hyp'))));
const atFull=invoke([h0],[maskF(p,p,p,h0)],M(p,h0,1),[z],[],mp(le(p,p),spec(h2,modGoal(h2),p,apply('wilson_cutoff_product_one',[p])),refl(p)));
const prefixBound=change(v=>lt(v,p),k,s(n),'hyp',kp);
const prefixUse=invoke([h0,h1],[maskF(p,p,s(n),h0),F(n,h1)],eq(h0,h1),[x0,y0],[change(v=>maskF(p,p,v,x0),k,s(n),'hyp','hyp'),'hyp'],mp(lt(s(n),p),spec(h2,prefixGoal(h2),n,apply('wilson_mask_factorial_prefix',[p])),prefixBound));
const lastValue=apply('wilson_full_last_index',[p,k,x1]);
const zEq=via(mul(x0,x1),'hyp',mul(y0,1),rw(x0,y0,prefixUse,rw(x1,1,lastValue,'rfl')),'ring');
const fEq=via(mul(s(n),y0),'hyp',mul(k,y0),rw(k,s(n),'hyp','ring'),'ring');
const fEq2=via(mul(s(n),y0),'hyp',mul(k,y0),rw(k,s(n),'hyp','ring'),'ring');
const outM=changeM(p,f,k,mul(k,z),mul(k,1),apply('nat_mod_eq_mul_left',[p,z,1,k],[atFull]),via(mul(k,y0),rw(z,y0,zEq,'rfl'),sym(fEq2)),'ring');
const finish=peelProduct('wilson_mask_fold',[p,p],fullMask,k,z,x0,x1,peelFact(n,f,y0,outM,change(v=>F(v,f),k,s(n),'hyp','hyp')),change(v=>maskF(p,p,v,z),p,s(k),sym(),'hyp'));
lemma('wilson_forward',[p,k,f],finHyp,M(p,f,k),have(pkEq,sym(pk),obtain(n,eq(k,s(n)),prev(k,knz),obtain(z,maskF(p,p,p,z),use('wilson_mask_fold_total',p,p,p),finish))));
const names=['beta_append','wilson_forward','wilson_converse'];
lemma('scope_wilson_full',[],[],conj(...names.map(n=>{const e=entries.get(n);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))})),pack(...names.map(n=>use(n))));
const proof=request('scope_wilson_full'),task=['pa',proof[1],'?'];console.log('claims',names.length,'bytes',JSON.stringify(proof).length);const worker=prover([]);try{const now=Date.now(),r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify(r.trial?.issues?.map(i=>({reason:i.reason,path:i.path}))??r.trial));process.exitCode=1}else{saveResult(r,'.work/wilson-full-checked');console.log('checked',Date.now()-now,'ms',r.evidence.verification.producerCommand,r.evidence.peanis)}}finally{await worker.close()}
