import '../tools/proofs.mjs'
import {entries,request,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,spec,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,lemma,apply,use,have,invoke,induct,absurd,cases} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt} from '../tools/order.mjs'
import {divides as dvd,either,prime as Pr} from '../tools/sequence.mjs'
import {sub as Sub,factorial as F,power as Pow,quotient as Q,division as Div,modEq as M,remainder as R,coprime as C,gcd as G} from '../tools/graphs.mjs'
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

import {flipC} from '../tools/coprime.mjs'
const g=v('target residue');
const ql=(name,xs,hs,goal,proof)=>lemma(name,[g,...xs],hs,goal,proof);
const qa=(name,xs,ds=[])=>apply(name,[g,...xs],ds);
const qu=(name,...xs)=>use(name,g,...xs);
const NonSquare=p=>{const z=v('squareRoot');return neg(ex(z,M(p,mul(z,z),g)))};
const NonzeroTarget=p=>neg(M(p,g,0));
const range=(p,i)=>and(lt(0,i),lt(i,p));
const qparts=(p,a,b)=>[Pr(p),NonSquare(p),NonzeroTarget(p),range(p,a),range(p,b),M(p,mul(a,b),g)];
const qPair=(p,a,b)=>conj(...qparts(p,a,b));
const qOpen=(p,a,b,body,h='hyp')=>unpack(qparts(p,a,b),h,body);
const rangeLo=(p,i,h='hyp')=>left(lt(i,p),h);
const rangeHi=(p,i,h='hyp')=>right(lt(0,i),h);
const copRange=(p,i)=>apply('nat_coprime_of_lt_prime',[i,p],[intro(mp(eq(0,i),ne(0,i,rangeLo(p,i)),sym())),rangeHi(p,i),'hyp']);
const symTarget=(p,a,b,h='hyp')=>changeM(p,mul(b,a),g,mul(a,b),g,h,'ring','ring');
ql('quad_pair_symm',[p,a,b],[qPair(p,a,b)],qPair(p,b,a),qOpen(p,a,b,pack('hyp','hyp','hyp','hyp','hyp',symTarget(p,a,b))));
const cancelTarget=apply('mod_eq_cancel_coprime',[p,b,c,a],[copRange(p,a),mtrans(p,mul(a,b),g,mul(a,c),'hyp',msym(p,mul(a,c),g))]);
ql('quad_pair_unique',[p,a,b,c],[qPair(p,a,b),qPair(p,a,c)],eq(b,c),qOpen(p,a,b,qOpen(p,a,c,equalSmall(p,b,c,cancelTarget,rangeHi(p,b),rangeHi(p,c)))));
ql('quad_pair_distinct',[p,a,b],[Pr(p),qPair(p,a,b)],neg(eq(a,b)),intro(qOpen(p,a,b,mp(ex(t,M(p,mul(t,t),g)),'hyp',witness(a,change(q=>M(p,mul(a,q),g),b,a,sym(),'hyp'))))));
const copInv=flipC(p,a,copRange(p,a));
const qSolve=apply('solve_linear_congruence',[a,p,1,g],[apply('gcd_one_of_coprime',[a,p],[copInv]),use('one_divides',g),ltLe(0,a,p,rangeLo(p,a),weaken(a,p,rangeHi(p,a)))]);
const bNonzero=intro(mp(M(p,g,0),'hyp',msym(p,0,g,changeM(p,0,g,mul(a,b),g,'hyp',rw(b,0,'hyp','ring'),'ring'))));
ql('quad_pair_exists',[p,a],[Pr(p),NonSquare(p),NonzeroTarget(p),range(p,a)],ex(b,qPair(p,a,b)),obtain(b,and(lt(b,p),M(p,mul(a,b),g)),qSolve,unpack([lt(b,p),M(p,mul(a,b),g)],'hyp',witness(b,pack('hyp','hyp','hyp','hyp',both(pos(b,bNonzero),'hyp'),'hyp')))));

const QActive=(p,k,i)=>{const b=v('inverse');return ex(b,conj(qPair(p,i,b),lt(i,k),lt(b,k)))};
const qActiveParts=(p,k,i,b)=>[qPair(p,i,b),lt(i,k),lt(b,k)];
const qActiveOpen=(p,k,i,b,body,h='hyp')=>obtain(b,conj(...qActiveParts(p,k,i,b)),h,unpack(qActiveParts(p,k,i,b),'hyp',body));
const qActiveFill=(p,k,i,b,h='hyp',hi='hyp',hb='hyp')=>witness(b,pack(h,hi,hb));
ql('quad_active_monotone',[p,k,i],[QActive(p,k,i)],QActive(p,s(k),i),qActiveOpen(p,k,i,b,qActiveFill(p,s(k),i,b,'hyp',liftLt(i,k),liftLt(b,k))));
ql('quad_active_zero',[p,i],[],neg(QActive(p,0,i)),intro(qActiveOpen(p,0,i,b,conflict(i,0,'hyp',zero(i)))));
const QNew=(p,k)=>{const b=v('inverse');return ex(b,and(qPair(p,k,b),lt(b,k)))};
const qNewOpen=(p,k,b,body,h='hyp')=>obtain(b,and(qPair(p,k,b),lt(b,k)),h,unpack([qPair(p,k,b),lt(b,k)],'hyp',body));
const qNotEqFixed=(p,a,b)=>qa('quad_pair_distinct',[p,a,b]);
const qActualNewFromI=change(q=>QNew(p,q),i,k,'hyp',witness(b,both('hyp',belowUnlessEq(b,i,change(q=>lt(b,s(q)),k,i,sym(),'hyp'),intro(mp(eq(i,b),qNotEqFixed(p,i,b),sym()))))));
const qActualNewFromB=change(q=>QNew(p,q),b,k,'hyp',witness(i,both(qa('quad_pair_symm',[p,i,b]),belowUnlessEq(i,b,change(q=>lt(i,s(q)),k,b,sym(),'hyp'),qNotEqFixed(p,i,b)))));
// Any newly active residue yields an inverse qPair whose larger endpoint is exactly k.
ql('quad_active_new_implies_pair',[p,k,i],[Pr(p),QActive(p,s(k),i),neg(QActive(p,k,i))],QNew(p,k),
  qActiveOpen(p,s(k),i,b,cases(QNew(p,k),eq(i,k),qActualNewFromI,cases(QNew(p,k),eq(b,k),qActualNewFromB,
    absurd(mp(QActive(p,k,i),'hyp',qActiveFill(p,k,i,b,'hyp',belowUnlessEq(i,k),belowUnlessEq(b,k))))))));
// If no new qPair exists, every active factor remains unchanged.
ql('quad_active_no_new',[p,k,i],[Pr(p),neg(QNew(p,k)),QActive(p,s(k),i)],QActive(p,k,i),
  ['dne',intro(mp(QNew(p,k),'hyp',qa('quad_active_new_implies_pair',[p,k,i])))]);
const qIIsK=change(q=>QActive(p,s(k),q),k,i,sym(),qActiveFill(p,s(k),k,j,'hyp',refl(s(k)),liftLt(j,k)));
const qIIsJ=change(q=>QActive(p,s(k),q),j,i,sym(),qActiveFill(p,s(k),j,k,qa('quad_pair_symm',[p,k,j]),liftLt(j,k),refl(s(k))));
ql('quad_pair_active_left',[p,k,j],[qPair(p,k,j),lt(j,k)],QActive(p,s(k),k),qActiveFill(p,s(k),k,j,'hyp',refl(s(k)),liftLt(j,k)));
ql('quad_pair_active_right',[p,k,j],[qPair(p,k,j),lt(j,k)],QActive(p,s(k),j),qActiveFill(p,s(k),j,k,qa('quad_pair_symm',[p,k,j]),liftLt(j,k),refl(s(k))));
ql('quad_pair_inactive_left',[p,k,j],[qPair(p,k,j),lt(j,k)],neg(QActive(p,k,k)),intro(qActiveOpen(p,k,k,b,mp(lt(k,k),use('lt_irrefl',k),'hyp'))));
ql('quad_pair_inactive_right',[p,k,j],[qPair(p,k,j),lt(j,k)],neg(QActive(p,k,j)),intro(qActiveOpen(p,k,j,b,mp(lt(k,k),use('lt_irrefl',k),change(q=>lt(q,k),b,k,qa('quad_pair_unique',[p,j,b,k],['hyp',qa('quad_pair_symm',[p,k,j])]),'hyp')))));
// Away from the two endpoints an active factor was already active at cutoff k.
const qAway=[Pr(p),qPair(p,k,j),lt(j,k),neg(eq(i,k)),neg(eq(i,j)),QActive(p,s(k),i)];
const qEndEq=qa('quad_pair_unique',[p,k,i,j],[change(q=>qPair(p,q,i),b,k,'hyp',qa('quad_pair_symm',[p,i,b])),'hyp']);
ql('quad_pair_away',[p,k,j,i],qAway,QActive(p,k,i),
  qActiveOpen(p,s(k),i,b,cases(QActive(p,k,i),eq(b,k),absurd(mp(eq(i,j),'hyp',qEndEq)),qActiveFill(p,k,i,b,'hyp',belowUnlessEq(i,k),belowUnlessEq(b,k)))));

const qMask=(p,k)=>(i,x)=>cond(QActive(p,k,i),x,i,1);
const qMaskF=(p,k,n,z)=>product(qMask(p,k),n,z);
multiply('quad_mask_fold',[g,p,k],qMask(p,k),i=>condTotal(qMask(p,k),QActive(p,k,i),i,i,1),(i,x,y)=>condUnique(QActive(p,k,i),x,y,i,1));
const qOldA=QActive(p,k,i),qNewA=QActive(p,s(k),i),qOldP=qMask(p,k),qNewP=qMask(p,s(k));
const qPairHyp=[Pr(p),qPair(p,k,j),lt(j,k)];
const qOldTrue=condTrue(qOldA,x,i,1),qNewTrue=condTrue(qNewA,y,i,1,'hyp',qa('quad_active_monotone',[p,k,i]));
const qOldFalse=condFalse(qOldA,x,i,1),qNewNeg=intro(mp(qOldA,'hyp',qa('quad_active_no_new',[p,k,i]))),qNewFalse=condFalse(qNewA,y,i,1,'hyp',qNewNeg);
ql('quad_no_new_factor',[p,k,i,x,y],[Pr(p),neg(QNew(p,k)),qOldP(i,x),qNewP(i,y)],eq(x,y),
  cases(eq(x,y),qOldA,via(i,qOldTrue,sym(qNewTrue)),via(1,qOldFalse,sym(qNewFalse))));
const qNoIeqJ=intro(mp(eq(j,k),ne(j,k),via(i,sym(), 'hyp')));
const qOldAtK=condFalse(qOldA,x,i,1,'hyp',change(q=>neg(QActive(p,k,q)),k,i,sym(),qa('quad_pair_inactive_left',[p,k,j])));
const qNewAtK=condTrue(qNewA,y,i,1,'hyp',qIIsK);
const qDeltaJnot=condFalse(eq(i,j),u,j,1,'hyp',qNoIeqJ),qDeltaKyes=condTrue(eq(i,k),w,k,1);
const qFacAtK=rw(x,1,qOldAtK,rw(y,i,qNewAtK,rw(i,k,'hyp',rw(u,1,qDeltaJnot,rw(w,k,qDeltaKyes,'ring')))));
const qOldAtJ=condFalse(qOldA,x,i,1,'hyp',change(q=>neg(QActive(p,k,q)),j,i,sym(),qa('quad_pair_inactive_right',[p,k,j])));
const qNewAtJ=condTrue(qNewA,y,i,1,'hyp',qIIsJ);
const qFacAtJ=rw(x,1,qOldAtJ,rw(y,i,qNewAtJ,rw(i,j,'hyp',rw(u,j,condTrue(eq(i,j),u,j,1),rw(w,1,condFalse(eq(i,k),w,k,1),'ring')))));
const qAwayNewNeg=intro(mp(qOldA,'hyp',qa('quad_pair_away',[p,k,j,i])));
const qAwayEq=cases(eq(x,y),qOldA,via(i,qOldTrue,sym(qNewTrue)),via(1,qOldFalse,sym(condFalse(qNewA,y,i,1,'hyp',qAwayNewNeg))));
const qFacAway=rw(y,x,sym(qAwayEq),rw(u,1,condFalse(eq(i,j),u,j,1),rw(w,1,condFalse(eq(i,k),w,k,1),'ring')));
const qFactorGoal=eq(y,mul(mul(x,u),w));
ql('quad_pair_factor',[p,k,j,i,x,y,u,w],[...qPairHyp,qOldP(i,x),qNewP(i,y),delta(j)(i,u),delta(k)(i,w)],qFactorGoal,
  cases(qFactorGoal,eq(i,k),qFacAtK,cases(qFactorGoal,eq(i,j),qFacAtJ,qFacAway)));
const qSameGoal=n=>every([x,y],impl(qMaskF(p,k,n,x),qMaskF(p,s(k),n,y),eq(x,y)));
const qSameIH=invoke([h0,h1],[qMaskF(p,k,n,h0),qMaskF(p,s(k),n,h1)],eq(h0,h1),[x0,y0]);
const qSameBase=gens([x,y],intros(2,via(1,apply('quad_mask_fold_zero',[g,p,k,x]),sym(apply('quad_mask_fold_zero',[g,p,s(k),y])))));
const qSameStep=gens([x,y],intros(2,peelProduct('quad_mask_fold',[g,p,k],qOldP,n,x,x0,x1,peelProduct('quad_mask_fold',[g,p,s(k)],qNewP,n,y,y0,y1,
  rw(x,mul(x0,x1),'hyp',rw(y,mul(y0,y1),'hyp',rw(x0,y0,qSameIH,rw(x1,y1,qa('quad_no_new_factor',[p,k,n,x1,y1]),'rfl'))))))));
ql('quad_no_new_product',[p,k],[Pr(p),neg(QNew(p,k))],all(n,qSameGoal(n)),induct(n,qSameBase,qSameStep));
const qPairFoldGoal=n=>every([x,y,u,w],impl(qMaskF(p,k,n,x),qMaskF(p,s(k),n,y),deltaF(j,n,u),deltaF(k,n,w),eq(y,mul(mul(x,u),w))));
const qPairIH=invoke([h0,h1,h2,h3],[qMaskF(p,k,n,h0),qMaskF(p,s(k),n,h1),deltaF(j,n,h2),deltaF(k,n,h3)],eq(h1,mul(mul(h0,h2),h3)),[x0,y0,l0,l2]);
const qPairBase=gens([x,y,u,w],intros(4,rw(x,1,apply('quad_mask_fold_zero',[g,p,k,x]),rw(y,1,apply('quad_mask_fold_zero',[g,p,s(k),y]),rw(u,1,apply('wilson_delta_fold_zero',[j,u]),rw(w,1,apply('wilson_delta_fold_zero',[k,w]),'ring'))))));
const qPairStepCore=rw(x,mul(x0,x1),'hyp',rw(y,mul(y0,y1),'hyp',rw(u,mul(l0,l1),'hyp',rw(w,mul(l2,l3),'hyp',rw(y0,mul(mul(x0,l0),l2),qPairIH,rw(y1,mul(mul(x1,l1),l3),qa('quad_pair_factor',[p,k,j,n,x1,y1,l1,l3]),'ring'))))));
const qPairStep=gens([x,y,u,w],intros(4,peelProduct('quad_mask_fold',[g,p,k],qOldP,n,x,x0,x1,peelProduct('quad_mask_fold',[g,p,s(k)],qNewP,n,y,y0,y1,peelProduct('wilson_delta_fold',[j],delta(j),n,u,l0,l1,peelProduct('wilson_delta_fold',[k],delta(k),n,w,l2,l3,qPairStepCore))))));
ql('quad_pair_product',[p,k,j],qPairHyp,all(n,qPairFoldGoal(n)),induct(n,qPairBase,qPairStep));

import {sum,summation,peel as peelSum} from '../tools/sums.mjs'
const qInd=(p,k)=>(i,x)=>cond(QActive(p,k,i),x,1,0);
const qDelta=j=>(i,x)=>cond(eq(i,j),x,1,0);
const qIndF=(p,k,n,z)=>sum(qInd(p,k),n,z);
const qDeltaF=(j,n,z)=>sum(qDelta(j),n,z);
summation('quad_ind_fold',[g,p,k],qInd(p,k),i=>condTotal(qInd(p,k),QActive(p,k,i),i,1,0),(i,x,y)=>condUnique(QActive(p,k,i),x,y,1,0));
summation('quad_delta_fold',[j],qDelta(j),i=>condTotal(qDelta(j),eq(i,j),i,1,0),(i,x,y)=>condUnique(eq(i,j),x,y,1,0));
const cOld=qInd(p,k),cNew=qInd(p,s(k));
const cOldTrue=condTrue(qOldA,x,1,0),cNewTrue=condTrue(qNewA,y,1,0,'hyp',qa('quad_active_monotone',[p,k,i]));
const cOldFalse=condFalse(qOldA,x,1,0),cNewFalse=condFalse(qNewA,y,1,0,'hyp',qNewNeg);
ql('quad_no_new_count_factor',[p,k,i,x,y],[Pr(p),neg(QNew(p,k)),cOld(i,x),cNew(i,y)],eq(x,y),cases(eq(x,y),qOldA,via(1,cOldTrue,sym(cNewTrue)),via(0,cOldFalse,sym(cNewFalse))));
const cOldAtK=condFalse(qOldA,x,1,0,'hyp',change(q=>neg(QActive(p,k,q)),k,i,sym(),qa('quad_pair_inactive_left',[p,k,j])));
const cNewAtK=condTrue(qNewA,y,1,0,'hyp',qIIsK);
const cAtK=rw(x,0,cOldAtK,rw(y,1,cNewAtK,rw(u,0,condFalse(eq(i,j),u,1,0,'hyp',qNoIeqJ),rw(w,1,condTrue(eq(i,k),w,1,0),'ring'))));
const cOldAtJ=condFalse(qOldA,x,1,0,'hyp',change(q=>neg(QActive(p,k,q)),j,i,sym(),qa('quad_pair_inactive_right',[p,k,j])));
const cNewAtJ=condTrue(qNewA,y,1,0,'hyp',qIIsJ);
const cAtJ=rw(x,0,cOldAtJ,rw(y,1,cNewAtJ,rw(u,1,condTrue(eq(i,j),u,1,0),rw(w,0,condFalse(eq(i,k),w,1,0),'ring'))));
const cAwayEq=cases(eq(x,y),qOldA,via(1,cOldTrue,sym(cNewTrue)),via(0,cOldFalse,sym(condFalse(qNewA,y,1,0,'hyp',qAwayNewNeg))));
const cAway=rw(y,x,sym(cAwayEq),rw(u,0,condFalse(eq(i,j),u,1,0),rw(w,0,condFalse(eq(i,k),w,1,0),'ring')));
const cFactorGoal=eq(y,add(add(x,u),w));
ql('quad_pair_count_factor',[p,k,j,i,x,y,u,w],[...qPairHyp,cOld(i,x),cNew(i,y),qDelta(j)(i,u),qDelta(k)(i,w)],cFactorGoal,cases(cFactorGoal,eq(i,k),cAtK,cases(cFactorGoal,eq(i,j),cAtJ,cAway)));
const cSameGoal=n=>every([x,y],impl(qIndF(p,k,n,x),qIndF(p,s(k),n,y),eq(x,y)));
const cSameIH=invoke([h0,h1],[qIndF(p,k,n,h0),qIndF(p,s(k),n,h1)],eq(h0,h1),[x0,y0]);
const cSameBase=gens([x,y],intros(2,via(0,apply('quad_ind_fold_zero',[g,p,k,x]),sym(apply('quad_ind_fold_zero',[g,p,s(k),y])))));
const cSameStep=gens([x,y],intros(2,peelSum('quad_ind_fold',[g,p,k],cOld,n,x,x0,x1,peelSum('quad_ind_fold',[g,p,s(k)],cNew,n,y,y0,y1,
  rw(x,add(x0,x1),'hyp',rw(y,add(y0,y1),'hyp',rw(x0,y0,cSameIH,rw(x1,y1,qa('quad_no_new_count_factor',[p,k,n,x1,y1]),'rfl'))))))));
ql('quad_no_new_count',[p,k],[Pr(p),neg(QNew(p,k))],all(n,cSameGoal(n)),induct(n,cSameBase,cSameStep));
const cPairGoal=n=>every([x,y,u,w],impl(qIndF(p,k,n,x),qIndF(p,s(k),n,y),qDeltaF(j,n,u),qDeltaF(k,n,w),eq(y,add(add(x,u),w))));
const cPairIH=invoke([h0,h1,h2,h3],[qIndF(p,k,n,h0),qIndF(p,s(k),n,h1),qDeltaF(j,n,h2),qDeltaF(k,n,h3)],eq(h1,add(add(h0,h2),h3)),[x0,y0,l0,l2]);
const cPairBase=gens([x,y,u,w],intros(4,rw(x,0,apply('quad_ind_fold_zero',[g,p,k,x]),rw(y,0,apply('quad_ind_fold_zero',[g,p,s(k),y]),rw(u,0,apply('quad_delta_fold_zero',[j,u]),rw(w,0,apply('quad_delta_fold_zero',[k,w]),'ring'))))));
const cPairStepCore=rw(x,add(x0,x1),'hyp',rw(y,add(y0,y1),'hyp',rw(u,add(l0,l1),'hyp',rw(w,add(l2,l3),'hyp',rw(y0,add(add(x0,l0),l2),cPairIH,rw(y1,add(add(x1,l1),l3),qa('quad_pair_count_factor',[p,k,j,n,x1,y1,l1,l3]),'ring'))))));
const cPairStep=gens([x,y,u,w],intros(4,peelSum('quad_ind_fold',[g,p,k],cOld,n,x,x0,x1,peelSum('quad_ind_fold',[g,p,s(k)],cNew,n,y,y0,y1,peelSum('quad_delta_fold',[j],qDelta(j),n,u,l0,l1,peelSum('quad_delta_fold',[k],qDelta(k),n,w,l2,l3,cPairStepCore))))));
ql('quad_pair_count',[p,k,j],qPairHyp,all(n,cPairGoal(n)),induct(n,cPairBase,cPairStep));
const cdc=(j,n,z)=>cond(lt(j,n),z,1,0);
const cdGoal=n=>all(z,imp(qDeltaF(j,n,z),cdc(j,n,z)));
const cdBase=gen(z,intro(condBuildFalse(lt(j,0),z,1,0,intro(conflict(j,0,'hyp',zero(j))),apply('quad_delta_fold_zero',[j,z]))));
const cdIH=invoke([h0],[qDeltaF(j,n,h0)],cdc(j,n,h0),[x]);
const cdPrevTrue=condTrue(lt(j,n),x,1,0,cdIH),cdPrevFalse=condFalse(lt(j,n),x,1,0,cdIH);
const cdAtBefore=condFalse(eq(n,j),y,1,0,'hyp',intro(mp(eq(j,n),ne(j,n),sym())));
const cdAtEq=condTrue(eq(n,j),y,1,0);
const cdAtAfter=condFalse(eq(n,j),y,1,0);
const cdBefore=condBuildTrue(lt(j,s(n)),z,1,0,liftLt(j,n),via(add(x,y),'hyp',add(1,0),rw(x,1,cdPrevTrue,rw(y,0,cdAtBefore,'rfl')),'ring'));
const cdExact=condBuildTrue(lt(j,s(n)),z,1,0,change(v=>lt(v,s(n)),n,j,'hyp',refl(s(n))),via(add(x,y),'hyp',add(0,1),rw(x,0,cdPrevFalse,rw(y,1,cdAtEq,'rfl')),'ring'));
const cdAfter=condBuildFalse(lt(j,s(n)),z,1,0,noNewIndex,via(add(x,y),'hyp',add(0,0),rw(x,0,cdPrevFalse,rw(y,0,cdAtAfter,'rfl')),'ring'));
const cdStep=gen(z,intro(peelSum('quad_delta_fold',[j],qDelta(j),n,z,x,y,cases(cdc(j,s(n),z),lt(j,n),cdBefore,cases(cdc(j,s(n),z),eq(n,j),cdExact,cdAfter)))));
lemma('quad_delta_count_value',[j],[],all(n,cdGoal(n)),induct(n,cdBase,cdStep));
const qsameAt=n=>{const [a,b]=vars('old new');return every([a,b],impl(qMaskF(p,k,n,a),qMaskF(p,s(k),n,b),eq(a,b)))};
const qpairAt=n=>{const [a,b,c,d]=vars('old new deltaA deltaB');return every([a,b,c,d],impl(qMaskF(p,k,n,a),qMaskF(p,s(k),n,b),deltaF(j,n,c),deltaF(k,n,d),eq(b,mul(mul(a,c),d))))};
const csameAt=n=>{const [a,b]=vars('old new');return every([a,b],impl(qIndF(p,k,n,a),qIndF(p,s(k),n,b),eq(a,b)))};
const cpairAt=n=>{const [a,b,c,d]=vars('old new deltaA deltaB');return every([a,b,c,d],impl(qIndF(p,k,n,a),qIndF(p,s(k),n,b),qDeltaF(j,n,c),qDeltaF(k,n,d),eq(b,add(add(a,c),d))))};
const deltaCountAt=(j,n)=>{const z=v('count');return all(z,imp(qDeltaF(j,n,z),cdc(j,n,z)))};
const qDeltaCount=(j,n,z,h='hyp',bound='hyp')=>condTrue(lt(j,n),z,1,0,invoke([h0],[qDeltaF(j,n,h0)],cdc(j,n,h0),[z],[h],spec(h2,deltaCountAt(j,h2),n,apply('quad_delta_count_value',[j]))),bound);
const qProdEq=invoke([h0,h1,h2,h3],[qMaskF(p,k,p,h0),qMaskF(p,s(k),p,h1),deltaF(j,p,h2),deltaF(k,p,h3)],eq(h1,mul(mul(h0,h2),h3)),[x,y,u,w],[],spec(h2,qpairAt(h2),p,qa('quad_pair_product',[p,k,j])));
const qModPair=qOpen(p,k,j,apply('nat_mod_eq_mul_left',[p,mul(k,j),g,x]));
const qProdMod=changeM(p,y,mul(x,g),mul(x,mul(k,j)),mul(x,g),qModPair,via(mul(mul(x,u),w),rw(u,j,deltaJ,rw(w,k,deltaK,'ring')),sym(qProdEq)),'ring');
ql('quad_cutoff_pair_product',[p,k,j,x,y],[...qPairHyp,lt(k,p),qMaskF(p,k,p,x),qMaskF(p,s(k),p,y)],M(p,y,mul(x,g)),obtain(u,deltaF(j,p,u),use('wilson_delta_fold_total',j,p),obtain(w,deltaF(k,p,w),use('wilson_delta_fold_total',k,p),qProdMod)));
const cDeltaJ=qDeltaCount(j,p,u,'hyp',ltLe(j,k,p,'hyp',weaken(k,p))),cDeltaK=qDeltaCount(k,p,w);
const qCountEq=invoke([h0,h1,h2,h3],[qIndF(p,k,p,h0),qIndF(p,s(k),p,h1),qDeltaF(j,p,h2),qDeltaF(k,p,h3)],eq(h1,add(add(h0,h2),h3)),[x,y,u,w],[],spec(h2,cpairAt(h2),p,qa('quad_pair_count',[p,k,j])));
const countEq=via(add(add(x,u),w),qCountEq,rw(u,1,cDeltaJ,rw(w,1,cDeltaK,'ring')));
ql('quad_cutoff_pair_count',[p,k,j,x,y],[...qPairHyp,lt(k,p),qIndF(p,k,p,x),qIndF(p,s(k),p,y)],eq(y,add(x,2)),obtain(u,qDeltaF(j,p,u),use('quad_delta_fold_total',j,p),obtain(w,qDeltaF(k,p,w),use('quad_delta_fold_total',k,p),countEq)));
const qZeroProd=n=>all(z,imp(qMaskF(p,0,n,z),eq(z,1)));
const qZeroProdIH=invoke([h0],[qMaskF(p,0,n,h0)],eq(h0,1),[x]);
const qZeroProdFactor=condFalse(QActive(p,0,n),y,n,1,'hyp',qa('quad_active_zero',[p,n]));
const qZeroProdStep=gen(z,intro(peelProduct('quad_mask_fold',[g,p,0],qMask(p,0),n,z,x,y,via(mul(x,y),'hyp',mul(1,1),rw(x,1,qZeroProdIH,rw(y,1,qZeroProdFactor,'rfl')),'ring'))));
ql('quad_empty_cutoff_product',[p],[],all(n,qZeroProd(n)),induct(n,gen(z,intro(apply('quad_mask_fold_zero',[g,p,0,z]))),qZeroProdStep));
const qZeroCount=n=>all(z,imp(qIndF(p,0,n,z),eq(z,0)));
const qZeroCountIH=invoke([h0],[qIndF(p,0,n,h0)],eq(h0,0),[x]);
const qZeroCountFactor=condFalse(QActive(p,0,n),y,1,0,'hyp',qa('quad_active_zero',[p,n]));
const qZeroCountStep=gen(z,intro(peelSum('quad_ind_fold',[g,p,0],qInd(p,0),n,z,x,y,via(add(x,y),'hyp',add(0,0),rw(x,0,qZeroCountIH,rw(y,0,qZeroCountFactor,'rfl')),'ring'))));
ql('quad_empty_cutoff_count',[p],[],all(n,qZeroCount(n)),induct(n,gen(z,intro(apply('quad_ind_fold_zero',[g,p,0,z]))),qZeroCountStep));
const qInvProp=(x,y)=>{const [t,w]=vars('pair count power');return exists([t,w],conj(eq(y,mul(2,t)),Pow(g,t,w),M(p,x,w)))};
const qInvGoal=k=>imp(le(k,p),every([x,y],impl(qMaskF(p,k,p,x),qIndF(p,k,p,y),qInvProp(x,y))));
const qiBaseProd=invoke([h0],[qMaskF(p,0,p,h0)],eq(h0,1),[x],[],spec(h2,qZeroProd(h2),p,qa('quad_empty_cutoff_product',[p])));
const qiBaseCount=invoke([h0],[qIndF(p,0,p,h0)],eq(h0,0),[y],[],spec(h2,qZeroCount(h2),p,qa('quad_empty_cutoff_count',[p])));
const qiBase=intro(gens([x,y],intros(2,witnesses([0,1],pack(via(0,qiBaseCount,'ring'),use('power_start',g),change(v=>M(p,v,1),1,x,sym(qiBaseProd),use('nat_mod_eq_refl',p,1)))))));
const qiIH=invoke([h0,h1],[qMaskF(p,k,p,h0),qIndF(p,k,p,h1)],qInvProp(h0,h1),[x0,y0],[],mp(le(k,p),'hyp',weaken(k,p,'hyp')));
const qiParts=(x,y,t,w)=>[eq(y,mul(2,t)),Pow(g,t,w),M(p,x,w)];
const cNewEq=qa('quad_cutoff_pair_count',[p,k,j,y0,y]);
const cStepEq=via(add(y0,2),cNewEq,add(mul(2,t),2),rw(y0,mul(2,t),'hyp','rfl'),'ring');
const pNewMod=qa('quad_cutoff_pair_product',[p,k,j,x0,x]);
const pOldMul=apply('nat_mod_eq_mul_right',[p,x0,w,g]);
const qiPair=newOpen(p,k,j,witnesses([s(t),mul(w,g)],pack(cStepEq,apply('power_step',[g,t,w]),mtrans(p,x,mul(x0,g),mul(w,g),pNewMod,pOldMul))));
// The generalized pair wrapper is qNewOpen, not the original Wilson predicate.
const qiPairActual=qNewOpen(p,k,j,witnesses([s(t),mul(w,g)],pack(cStepEq,apply('power_step',[g,t,w]),mtrans(p,x,mul(x0,g),mul(w,g),pNewMod,pOldMul))));
const noneProd=invoke([h0,h1],[qMaskF(p,k,p,h0),qMaskF(p,s(k),p,h1)],eq(h0,h1),[x0,x],[],spec(h2,qsameAt(h2),p,qa('quad_no_new_product',[p,k])));
const noneCount=invoke([h0,h1],[qIndF(p,k,p,h0),qIndF(p,s(k),p,h1)],eq(h0,h1),[y0,y],[],spec(h2,csameAt(h2),p,qa('quad_no_new_count',[p,k])));
const qiNone=witnesses([t,w],pack(via(y0,sym(noneCount),'hyp'),'hyp',change(v=>M(p,v,w),x0,x,noneProd,'hyp')));
const qiStep=intro(gens([x,y],intros(2,obtain(x0,qMaskF(p,k,p,x0),use('quad_mask_fold_total',g,p,k,p),obtain(y0,qIndF(p,k,p,y0),use('quad_ind_fold_total',g,p,k,p),obtainAll([t,w],conj(...qiParts(x0,y0,t,w)),qiIH,unpack(qiParts(x0,y0,t,w),'hyp',cases(qInvProp(x,y),QNew(p,k),qiPairActual,qiNone))))))));
ql('quad_cutoff_pair_invariant',[p],[Pr(p)],all(k,qInvGoal(k)),induct(k,qiBase,qiStep));
import {readFact,readPower,samePower} from '../tools/recursion.mjs'
const fullHyp=[Pr(p),NonSquare(p),NonzeroTarget(p)];
const qFull=qMask(p,p),cFull=qInd(p,p);
const qFullZeroNeg=intro(qActiveOpen(p,p,0,b,qOpen(p,0,b,mp(lt(0,0),use('lt_irrefl',0),rangeLo(p,0)))));
ql('quad_full_zero_factor',[p,x],[qFull(0,x)],eq(x,1),condFalse(QActive(p,p,0),x,0,1,'hyp',qFullZeroNeg));
ql('quad_full_zero_count',[p,x],[cFull(0,x)],eq(x,0),condFalse(QActive(p,p,0),x,1,0,'hyp',qFullZeroNeg));
const fullExists=qa('quad_pair_exists',[p,i]);
const fullActive=obtain(b,qPair(p,i,b),fullExists,qActiveFill(p,p,i,b,'hyp',rangeHi(p,i),qOpen(p,i,b,rangeHi(p,b))));
ql('quad_full_active',[p,i],[...fullHyp,range(p,i)],QActive(p,p,i),fullActive);
ql('quad_full_positive_factor',[p,i,x],[...fullHyp,range(p,i),qFull(i,x)],eq(x,i),condTrue(QActive(p,p,i),x,i,1,'hyp',qa('quad_full_active',[p,i])));
ql('quad_full_positive_count',[p,i,x],[...fullHyp,range(p,i),cFull(i,x)],eq(x,1),condTrue(QActive(p,p,i),x,1,0,'hyp',qa('quad_full_active',[p,i])));
const qPrefixGoal=n=>imp(lt(n,p),every([x,y],impl(qMaskF(p,p,s(n),x),F(n,y),eq(x,y))));
const qPrefixBase=intro(gens([x,y],intros(2,peelProduct('quad_mask_fold',[g,p,p],qFull,0,x,x0,x1,
  via(mul(x0,x1),'hyp',mul(1,1),rw(x0,1,apply('quad_mask_fold_zero',[g,p,p,x0]),rw(x1,1,qa('quad_full_zero_factor',[p,x1]),'rfl')),1,'ring',sym(zeroFact(y)))))));
const qPrefixIH=invoke([h0,h1],[qMaskF(p,p,s(n),h0),F(n,h1)],eq(h0,h1),[x0,y0],[],mp(lt(n,p),'hyp',ltLe(n,s(n),p,refl(s(n)),weaken(s(n),p))));
const qPrefixStep=intro(gens([x,y],intros(2,peelProduct('quad_mask_fold',[g,p,p],qFull,s(n),x,x0,x1,peelFact(n,y,y0,
  rw(x,mul(x0,x1),'hyp',rw(y,mul(s(n),y0),'hyp',rw(x0,y0,qPrefixIH,rw(x1,s(n),qa('quad_full_positive_factor',[p,s(n),x1],['hyp','hyp','hyp',both(pos(s(n),['nz',n]),'hyp'),'hyp']),'ring')))))))));
ql('quad_full_factorial_prefix',[p],fullHyp,all(n,qPrefixGoal(n)),induct(n,qPrefixBase,qPrefixStep));
const cPrefixGoal=n=>imp(lt(n,p),all(x,imp(qIndF(p,p,s(n),x),eq(x,n))));
const cPrefixBase=intro(gen(x,intro(peelSum('quad_ind_fold',[g,p,p],cFull,0,x,x0,x1,
  via(add(x0,x1),'hyp',add(0,0),rw(x0,0,apply('quad_ind_fold_zero',[g,p,p,x0]),rw(x1,0,qa('quad_full_zero_count',[p,x1]),'rfl')),'ring')))));
const cPrefixIH=invoke([h0],[qIndF(p,p,s(n),h0)],eq(h0,n),[x0],[],mp(lt(n,p),'hyp',ltLe(n,s(n),p,refl(s(n)),weaken(s(n),p))));
const cPrefixStep=intro(gen(x,intro(peelSum('quad_ind_fold',[g,p,p],cFull,s(n),x,x0,x1,
  via(add(x0,x1),'hyp',add(n,1),rw(x0,n,cPrefixIH,rw(x1,1,qa('quad_full_positive_count',[p,s(n),x1],['hyp','hyp','hyp',both(pos(s(n),['nz',n]),'hyp'),'hyp']),'rfl')),'ring')))));
ql('quad_full_count_prefix',[p],fullHyp,all(n,cPrefixGoal(n)),induct(n,cPrefixBase,cPrefixStep));
const invAt=k=>{const [x,y]=vars('product count');return imp(le(k,p),every([x,y],impl(qMaskF(p,k,p,x),qIndF(p,k,p,y),qInvProp(x,y))))};
const qPrefixAt=n=>{const [x,y]=vars('product factorial');return imp(lt(n,p),every([x,y],impl(qMaskF(p,p,s(n),x),F(n,y),eq(x,y))))};
const cPrefixAt=n=>{const x=v('count');return imp(lt(n,p),all(x,imp(qIndF(p,p,s(n),x),eq(x,n))))};
const w0=v("pair power value"),l=v("half exponent");
const nsHyp=[...fullHyp,Sub(p,1,k),Q(p,2,l),Pow(g,l,w)];
const nspk=via(add(1,k),sym(subEq(p,1,k,weaken(1,p,psmall))),'ring');
const nskp=change(v=>lt(k,v),s(k),p,'hyp',refl(s(k)));
const nsInv=invoke([h0,h1],[qMaskF(p,p,p,h0),qIndF(p,p,p,h1)],qInvProp(h0,h1),[x,y],[],mp(le(p,p),spec(h2,invAt(h2),p,qa('quad_cutoff_pair_invariant',[p])),refl(p)));
const nsProdEq=invoke([h0,h1],[qMaskF(p,p,s(k),h0),F(k,h1)],eq(h0,h1),[x,f],[change(v=>qMaskF(p,p,v,x),p,s(k),sym(),'hyp'),'hyp'],mp(lt(k,p),spec(h2,qPrefixAt(h2),k,qa('quad_full_factorial_prefix',[p])),nskp));
const nsCountEq=invoke([h0],[qIndF(p,p,s(k),h0)],eq(h0,k),[y],[change(v=>qIndF(p,p,v,y),p,s(k),sym(),'hyp')],mp(lt(k,p),spec(h2,cPrefixAt(h2),k,qa('quad_full_count_prefix',[p])),nskp));
const kEq=via(y,sym(nsCountEq),'hyp'); // k = 2*t
const halfDiv=apply('division_quotient',[p,2,t,1],[both(refl(2),via(s(k),'ring',s(mul(2,t)),rw(k,mul(2,t),kEq),'hyp'))]);
// Correct explicit quotient equation orientation: 2*t+1 = p via k=2*t and s(k)=p.
const halfDiv2=apply('division_quotient',[p,2,t,1],[both(refl(2),via(s(mul(2,t)),'ring',s(k),rw(k,mul(2,t),kEq,'rfl'),'hyp'))]);
const lEq=apply('quotient_unique',[p,2,l,t],['hyp',halfDiv2]);
const wEq=samePower(g,t,w,w0,change(v=>Pow(g,v,w),l,t,lEq,'hyp'),'hyp');
const wMod=change(v=>M(p,v,k),w0,w,sym(wEq),mtrans(p,w0,x,k,msym(p,x,w0),change(v=>M(p,v,k),f,x,sym(nsProdEq),apply('wilson_forward',[p,k,f]))));
const pNotTwo=intro(mp(eq(2,1),ne(1,2,refl(2)),apply('dvd_one',[2],[witness(t,via(k,sym(kEq),mp(eq(s(k),2),['inj',k,1],via(p,'hyp','hyp'))))])));
// dvd_one result is 2=1; contradiction uses reversed orientation.
const pNotTwo2=intro(mp(eq(2,1),intro(mp(eq(1,2),ne(1,2,refl(2)),sym())),apply('dvd_one',[2],[witness(t,via(k,sym(kEq),mp(eq(s(k),2),['inj',k,1],via(p,'hyp','hyp'))))])));
const finalNS=both(wMod,pNotTwo2);
ql('quad_nonsquare_half_power',[p,k,l,w],nsHyp,and(M(p,w,k),neg(eq(p,2))),have(eq(s(k),p),sym(nspk),obtain(x,qMaskF(p,p,p,x),use('quad_mask_fold_total',g,p,p,p),obtain(y,qIndF(p,p,p,y),use('quad_ind_fold_total',g,p,p,p),obtainAll([t,w0],conj(...qiParts(x,y,t,w0)),nsInv,unpack(qiParts(x,y,t,w0),'hyp',readFact(k,f,finalNS)))))));
import './euler-proof-helper.mjs'
import {peelPower,zeroPower,onePower,setPower} from '../tools/power.mjs'
import {withTotient} from '../tools/counting.mjs'
import {identity,readR} from '../tools/mod-order.mjs'
import {totient as Tot} from '../tools/graphs.mjs'
import {oneMod as parityOneMod,readRem} from '../tools/parity.mjs'
const Square=p=>{const b=v('root');return ex(b,M(p,mul(b,b),g))};
const pcongr=n=>every([x,y],impl(Pow(a,n,x),Pow(b,n,y),M(p,x,y)));
const pcongrIH=invoke([h0,h1],[Pow(a,n,h0),Pow(b,n,h1)],M(p,h0,h1),[x0,y0]);
const pcongrBase=gens([x,y],intros(2,changeM(p,x,y,1,1,use('nat_mod_eq_refl',p,1),sym(zeroPower(a,x)),sym(zeroPower(b,y)))));
const pcongrStep=gens([x,y],intros(2,peelPower(a,n,x,x0,peelPower(b,n,y,y0,changeM(p,x,y,mul(x0,a),mul(y0,b),apply('nat_mod_eq_mul',[p,x0,y0,a,b],[pcongrIH,'hyp']),sym(),sym())))));
lemma('quad_numeric_power_congr',[p,a,b],[M(p,a,b)],all(n,pcongr(n)),induct(n,pcongrBase,pcongrStep));
// Nonzero residue modulo 2 is one, and its half exponent is one.
const rTwo=remBound(g,2,r,witness(1));
const rNotZero=intro(mp(M(2,g,0),'hyp',change(q=>M(2,g,q),r,0,'hyp',msym(2,r,g,sameRemainder(g,2,r)))));
const rOne=eqLE(r,1,unsucc(r,1,rTwo),pos(r,rNotZero));
ql('quad_nonzero_two',[],[NonzeroTarget(2)],M(2,g,1),readR(g,2,r,change(q=>M(2,g,q),r,1,rOne,msym(2,r,g,sameRemainder(g,2,r)))));
const twoQ=apply('division_quotient',[2,2,1,0],[both(witness(1),'ring')]);
const halfOne=apply('quotient_unique',[2,2,l,1],['hyp',twoQ]);
const powOneEq=samePower(g,1,w,g,setPower(g,l,1,w,halfOne),onePower(g));
ql('quad_half_two',[l,w],[NonzeroTarget(2),Q(2,2,l),Pow(g,l,w)],M(2,w,1),change(v=>M(2,v,1),g,w,sym(powOneEq),qa('quad_nonzero_two',[])));
// For an odd prime and nonzero square g=b² modulo p, Euler's theorem for b and p-1=2*(p/2) yields the half power 1.
const bDvdZero=apply('dvd_mod_eq_zero_nat',[p,b]);
const bSqZero=changeM(p,mul(b,b),0,mul(b,b),mul(0,b),apply('nat_mod_eq_mul_right',[p,b,0,b],[bDvdZero]),'ring','ring');
const bNotDvd=intro(mp(M(p,g,0),'hyp',mtrans(p,g,mul(b,b),0,msym(p,mul(b,b),g),bSqZero)));
const bCop=reverse(C(p,b),neg(dvd(p,b)),apply('nat_prime_coprime_iff_not_dvd',[p,b]),bNotDvd);
const oddRem=reverse(parityOneMod(p),neg(eq(p,2)),apply('nat_prime_mod_two_eq_one_iff_ne_two',[p]),'hyp');
const remOne=readRem(p,2,1,r,oddRem,'hyp');
const doublePlus=via(add(mul(2,l),r),'ring',p,identity(p,2,l,r),'rfl');
const subDouble=apply('sub_of_sum',[p,1,mul(2,l)],[via(add(mul(2,l),r),rw(r,1,remOne,'ring'),identity(p,2,l,r))]);
const phiDouble=invoke([h0,h1],[Tot(p,h0),Sub(p,1,h1)],eq(h0,h1),[t,mul(2,l)],['hyp',subDouble],apply('nat_totient_prime',[p]));
const sqPow=invoke([h0,h1],[Pow(mul(b,b),h0,h1)],Pow(b,mul(2,h0),h1),[l,z],[],apply('power_mul_exponents',[b,2,mul(b,b)],[use('power_at_two',b)]));
const bFull=change(v=>Pow(b,v,z),mul(2,l),t,sym(phiDouble),sqPow);
const eulerMod=apply('euler_totient_all',[p,b,t,z],[bCop,'hyp',bFull]);
// Use a capture-free actual formula rather than the temporary placeholder above.
const congAt=n=>{const [x,y]=vars('square power target power');return every([x,y],impl(Pow(mul(b,b),n,x),Pow(g,n,y),M(p,x,y)))};
const squareCongrActual=invoke([h0,h1],[Pow(mul(b,b),l,h0),Pow(g,l,h1)],M(p,h0,h1),[z,w],[],spec(h2,congAt(h2),l,apply('quad_numeric_power_congr',[p,mul(b,b),g])));
const squareOdd=obtain(b,M(p,mul(b,b),g),'hyp',readR(p,2,r,withTotient(p,t,readPower(mul(b,b),l,z,mtrans(p,w,z,1,msym(p,z,w,squareCongrActual),eulerMod)))));
ql('quad_square_half_odd',[p,l,w],[Pr(p),neg(eq(p,2)),NonzeroTarget(p),Q(p,2,l),Pow(g,l,w),Square(p)],M(p,w,1),squareOdd);
const squareTwo=change(v=>M(v,w,1),2,p,sym(),qa('quad_half_two',[l,w],[change(v=>NonzeroTarget(v),p,2,'hyp','hyp'),change(v=>Q(v,2,l),p,2,'hyp','hyp'),'hyp']));
ql('quad_square_half',[p,l,w],[Pr(p),NonzeroTarget(p),Q(p,2,l),Pow(g,l,w),Square(p)],M(p,w,1),cases(M(p,w,1),eq(p,2),squareTwo,qa('quad_square_half_odd',[p,l,w])));
const revBound=change(v=>lt(k,v),s(k),p,'hyp',refl(s(k)));
const revK=equalSmall(p,k,1,mtrans(p,k,w,1,msym(p,w,k),'hyp'),revBound,psmall);
const revP=via(s(k),sym(),rw(k,1,revK,'ring'));
const nsReverse=obtain(k,Sub(p,1,k),use('sub_total',p,1),have(eq(s(k),p),sym(nspk),unpack([M(p,w,k),neg(eq(p,2))],qa('quad_nonsquare_half_power',[p,k,l,w]),mp(eq(p,2),'hyp',revP))));
ql('quad_euler_criterion',[p,l,w],[Pr(p),NonzeroTarget(p),Q(p,2,l),Pow(g,l,w)],iff(Square(p),M(p,w,1)),both(intro(qa('quad_square_half',[p,l,w])),intro(['dne',intro(nsReverse)])));
ql('quad_half_dichotomy',[p,k,l,w],[Pr(p),NonzeroTarget(p),Sub(p,1,k),Q(p,2,l),Pow(g,l,w)],either(M(p,w,k),M(p,w,1)),
  intro(cases(M(p,w,1),Square(p),qa('quad_square_half',[p,l,w]),absurd(mp(M(p,w,k),'hyp',left(neg(eq(p,2)),qa('quad_nonsquare_half_power',[p,k,l,w])))))));

import {replace,lower,instantiate,refs} from '../tools/calculus.mjs'
import {mkdirSync,writeFileSync,readFileSync} from 'node:fs'
import assert from 'node:assert/strict'
function freshen(t,env=new Map()){if(env.has(t))return env.get(t);if(Array.isArray(t))return t.map(x=>freshen(x,env));if(t?.op){const x=v(t.x.name),e=new Map(env);e.set(t.x,x);return {...t,x,args:t.args.map((a,i)=>freshen(a,t.positions.includes(i)?e:env))}}return t}
const full=n=>{const e=entries.get(n);return freshen(every(e.xs,impl(...e.hs,e.goal)))};
const bundles={euler_totient_all:['beta_append','euler_totient_all','euler_add_period','euler_multiple_period','euler_power_reduction'],wilson_forward:['beta_append','wilson_forward','wilson_converse']};
for(const [n,dir] of [['euler_totient_all','euler-period-checked'],['wilson_forward','wilson-full-checked']])assert.deepEqual(lower(conj(...bundles[n].map(full))),JSON.parse(readFileSync(`.work/${dir}/task.json`))[1],`actual published bundle goal mismatch ${n}`);
const premise=n=>bundles[n]?conj(...bundles[n].map(full)):full(n);
const projection=n=>bundles[n]?left(conj(...bundles[n].slice(2).map(full)),right(full(bundles[n][0]))):'hyp';
const names=['beta_append','quad_euler_criterion','quad_half_dichotomy'];
lemma('scope_quad_criterion',[],[],conj(...names.map(n=>{const e=entries.get(n);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))})),pack(...names.map(n=>use(n))));
function split(name,cuts){
  const A=cuts.map(c=>lower(premise(c))), cutset=new Set(cuts), memo=new Map(),rows=new Map();
  const affected=name=>{if(memo.has(name))return memo.get(name);if(!entries.has(name))return false;const r=cutset.has(name)||[...refs(entries.get(name).script)].some(affected);memo.set(name,r);return r};
  const extra=(formula,i)=>i?['all',extra(formula[1],i-1)]:A.reduceRight((b,a)=>['imp',a,b],formula);
  const wrap=(script,i)=>i?['gen',wrap(script[1],i-1)]:A.reduceRight((body,_)=>['intro',body],script);
  const shift=(t,k)=>Array.isArray(t)?(t[0]==='v'?['v',t[1]+k]:t.map(x=>shift(x,k))):t;
  const rewrite=node=>{if(!Array.isArray(node))return node;if(node[0]==='use'&&affected(node[1])){const missing=entries.get(node[1]).xs.length-(node.length-2);if(missing<0)throw Error('too many args');const filled=['use',node[1],...node.slice(2).map(t=>shift(t,missing)),...Array.from({length:missing},(_,i)=>['v',missing-1-i])];let d=A.reduce((body,a)=>['mp',a,body,'hyp'],filled);for(let i=0;i<missing;i++)d=['gen',d];return d}return node.map(rewrite)};
  function visit(n){if(rows.has(n)||!entries.has(n))return;const e=entries.get(n);let f=e.formula,d=e.script;if(cutset.has(n)){const ys=e.xs.map(x=>v('formal_'+x.name));const map=new Map(e.xs.map((x,i)=>[x,ys[i]]));const core=replace(impl(...e.hs,e.goal),map);d=lower(gens(e.xs,intros(A.length,instantiate(ys,core,e.xs,projection(n)))));f=extra(f,e.xs.length)}else{for(const r of refs(d))visit(r);if(affected(n)){f=extra(f,e.xs.length);d=wrap(rewrite(d),e.xs.length)}}rows.set(n,[n,f,d])}
  visit(name);const [_,goal,root]=rows.get(name);rows.delete(name);return ['pa',goal,['library',[...rows.values()],root]]
}
const config=[['cutoffproduct','quad_cutoff_pair_product',[]],['cutoffcount','quad_cutoff_pair_count',[]],['invariant','quad_cutoff_pair_invariant',['quad_cutoff_pair_product','quad_cutoff_pair_count']],['square','quad_square_half',['euler_totient_all']],['nonsquare','quad_nonsquare_half_power',['quad_cutoff_pair_invariant','wilson_forward']],['terminal','scope_quad_criterion',['quad_square_half','quad_nonsquare_half_power']]];
mkdirSync('.work/quadratic-split-v2-inputs',{recursive:true});const worker=prover([]);try{for(const [key,name,cuts] of config.filter(r=>process.argv.length<3||process.argv.includes(r[0]))){const proof=cuts.length?split(name,cuts):request(name),task=['pa',proof[1],'?'];console.log(key,'size',JSON.stringify(proof).length);writeFileSync(`.work/quadratic-split-v2-inputs/${key}.task.json`,JSON.stringify(task)+'\n');writeFileSync(`.work/quadratic-split-v2-inputs/${key}.proof.json`,JSON.stringify(proof)+'\n');writeFileSync(`.work/quadratic-split-v2-inputs/${key}.cuts.json`,JSON.stringify(cuts.map(c=>[c,lower(premise(c))]))+'\n');const r=(await worker.trials(task,[proof[2]])).results[0];console.log(key,r.ok,JSON.stringify(r.issues?.map(i=>({reason:i.reason,path:i.path,goal:i.goal}))??[]).slice(0,3000));}}finally{await worker.close()}
