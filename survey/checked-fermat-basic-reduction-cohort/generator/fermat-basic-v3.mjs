import '../tools/proofs.mjs'
import {entries,request,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via as via0,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,posSucc,posPred,posMul} from '../tools/order.mjs'
import {division as D,remainder as R,quotient as Q,modEq as M,coprime as C,gcd as G,power as Pow,odd as Odd} from '../tools/graphs.mjs'
import {divides as dvd,either,prime as Pr} from '../tools/sequence.mjs'
import {pos,iff,forward,reverse,factor,addCan} from '../tools/divisibility.mjs'
import {mulDivides,scaleDvd,unscaleDvd} from '../tools/scaling.mjs'
import {ga,gb,intoG,commonOne,dividesThrough,dvdZero} from '../tools/euclid.mjs'
import {mulCancel} from '../tools/mod-cancel.mjs'
import {strongInduction,withPrime} from '../tools/prime-divisors.mjs'
import {primeNu,primeSplit} from '../tools/prime.mjs'
import {openR} from '../tools/division.mjs'
import {mtrans,msym,changeM} from '../tools/modular.mjs'
import {residuesEqual,readR,sameRemainder,remBound} from '../tools/mod-order.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {resolve} from 'node:path'
const via=(...xs)=>{if(xs.length<3||xs.length%2===0)throw Error('bad transitivity arity '+xs.length);return via0(...xs)};
const [a,b,c,k,d,g,h,p,q,r,u,w,x,y,z,t]=vars('x y z k d g h prime q residue u v a b c tmp')
const sq=x=>mul(x,x),P=(a,b,c)=>eq(add(sq(a),sq(b)),sq(c)); const sc=x=>mul(k,x)
lemma('pt_zero',[],[],P(0,0,0),'ring');
lemma('pt_comm',[a,b,c],[P(a,b,c)],P(b,a,c),via(add(sq(a),sq(b)),'ring','hyp'));
lemma('pt_scale',[a,b,c,k],[P(a,b,c)],P(sc(a),sc(b),sc(c)),via(mul(sq(k),add(sq(a),sq(b))),'ring',mul(sq(k),sq(c)),rw(add(sq(a),sq(b)),sq(c),'hyp'),'ring'));
const sqNZ=x=>ne(0,sq(x),posMul(x,x,pos(x),pos(x)));
const sqNZ2=x=>intro(mp(eq(0,sq(x)),ne(0,sq(x),posMul(x,x,pos(x),pos(x))),sym()));
lemma('pt_sq_nz',[a],[neg(eq(a,0))],neg(eq(sq(a),0)),sqNZ2(a));
lemma('pt_unscale',[a,b,c,k],[neg(eq(k,0)),P(sc(a),sc(b),sc(c))],P(a,b,c),mulCancel(add(sq(a),sq(b)),sq(c),sq(k),via(add(sq(sc(a)),sq(sc(b))),'ring',sq(sc(c)),'hyp','ring'),apply('pt_sq_nz',[k])));
lemma('pt_sq_zero',[a],[eq(sq(a),0)],eq(a,0),cases(eq(a,0),eq(a,0),'hyp',absurd(mp(eq(sq(a),0),apply('pt_sq_nz',[a]),'hyp'))));
const leftZero=eqLE(sq(a),0,trans(sq(a),add(sq(a),sq(b)),0,witness(sq(b)),fromEq(add(sq(a),sq(b)),0,via(sq(0),'hyp','ring'))),zero(sq(a)));
const rightZero=eqLE(sq(b),0,trans(sq(b),add(sq(a),sq(b)),0,witness(sq(a)),fromEq(add(sq(a),sq(b)),0,via(sq(0),'hyp','ring'))),zero(sq(b)));
lemma('pt_zero_hypotenuse',[a,b],[P(a,b,0)],and(eq(a,0),eq(b,0)),both(apply('pt_sq_zero',[a],[leftZero]),apply('pt_sq_zero',[b],[rightZero])));
lemma('pt_coprime_ne_zero',[a,b,c],[P(a,b,c),C(a,b)],neg(eq(c,0)),intro(have(P(a,b,0),change(t=>P(a,b,t),c,0,'hyp','hyp'),have(and(eq(a,0),eq(b,0)),apply('pt_zero_hypotenuse',[a,b]),mp(C(0,0),use('nat_not_coprime_zero_zero'),change(t=>C(t,0),a,0,left(eq(b,0)),change(t=>C(a,t),b,0,right(eq(a,0)),'hyp')))))));
const twiceR=lt(r,2); const r1=eq(r,1);const r0=eq(r,0);
const notOne=intro(mp(eq(r,1),'hyp',sym()));
lemma('pt_bit_residue',[r],[twiceR],either(r0,r1),intro(cases(r1,r1,'hyp',absurd(conflict(r,2,'hyp',strict(1,r,pos(r),notOne))))));
// A concrete remainder of 0 or 1 mod 2 gives the same square remainder mod 4.
const sqMod=(e)=>openR(a,2,e,q,witnesses([0,e===0?sq(q):add(sq(q),q)],via(sq(add(mul(2,q),e)),rw(a,add(mul(2,q),e),sym()),'ring')),witness(1));
lemma('pt_even_square',[a],[R(a,2,0)],M(4,sq(a),0),sqMod(0));
lemma('pt_odd_square',[a],[R(a,2,1)],M(4,sq(a),1),sqMod(1));
const natEqOfSmall=(a,b,p)=>apply('nat_mod_eq_eq_of_lt_of_lt',[4,a,b],[p,witness(4-a-1),witness(4-b-1)]);
const smallerConflict=(a,b,p)=>mp(eq(a,b),ne(a,b,witness(b-a-1)),p);
const notResidue2=e=>smallerConflict(e,2,natEqOfSmall(e,2,mtrans(4,e,sq(a),2,msym(4,sq(a),e,apply(e===0?'pt_even_square':'pt_odd_square',[a])),'hyp')));
const useR=(e)=>change(t=>R(a,2,t),r,e,'hyp',apply('division_remainder',[a,2,q,r]));
lemma('pt_sq_not_two',[a],[M(4,sq(a),2)],'bot',obtainAll([q,r],D(a,2,q,r),apply('division_total',[a,2],[witness(1)]),unpack([lt(r,2),eq(add(mul(2,q),r),a)],'hyp',cases('bot',r0,have(R(a,2,0),useR(0),notResidue2(0)),have(r1,mp(neg(r0),apply('pt_bit_residue',[r]),'hyp'),have(R(a,2,1),useR(1),notResidue2(1)))))));
// parity of primitive triple. Here exactly the input remainders are supplied.
const evenD=x=>openR(x,2,0,q,witness(q,via(add(mul(2,q),0),'ring','hyp')),witness(1));
const oddBoth=apply('pt_sq_not_two',[c],[change(t=>M(4,t,2),add(sq(a),sq(b)),sq(c),'hyp',change(t=>M(4,add(sq(a),sq(b)),t),add(1,1),2,'ring',apply('nat_mod_eq_add',[4,sq(a),1,sq(b),1],[apply('pt_odd_square',[a]),apply('pt_odd_square',[b])])))]);
const evenBoth=smallerConflict(1,2,sym(commonOne(a,b,2,evenD(a),evenD(b))));
const alt=either(and(eq(r,0),eq(t,1)),and(eq(r,1),eq(t,0)));
const first=both('hyp','hyp'),leftAlt=intro(absurd(mp(and(eq(r,0),eq(t,1)),'hyp',both('hyp','hyp'))));
const er=(v,e)=>change(s=>R(v,2,s),v===a?r:t,e,'hyp','hyp');
const case00=absurd(have(R(a,2,0),er(a,0),have(R(b,2,0),er(b,0),evenBoth)));
const case11=absurd(have(R(a,2,1),er(a,1),have(R(b,2,1),er(b,1),oddBoth)));
const ralt=apply('pt_bit_residue',[r],[left(eq(add(mul(2,q),r),a))]);
const rrB=(v,res)=>openR(v,2,res,q,apply('pt_bit_residue',[res]),witness(1));
lemma('pt_primitive_parity',[a,b,c,r,t],[P(a,b,c),C(a,b),R(a,2,r),R(b,2,t)],alt,
  have(either(r0,r1),rrB(a,r),have(either(eq(t,0),eq(t,1)),rrB(b,t),
    cases(alt,r0,cases(alt,eq(t,0),case00,intro(absurd(mp(and(eq(r,0),eq(t,1)),'hyp',both('hyp',mp(neg(eq(t,0)),'hyp')))))),
      have(r1,mp(neg(r0),'hyp'),cases(alt,eq(t,0),intro(both('hyp','hyp')),have(eq(t,1),mp(neg(eq(t,0)),'hyp'),case11)))))));
lemma('pt_sq_dvd',[d,a],[dvd(d,a)],dvd(sq(d),sq(a)),factor(d,a,u,witness(sq(u),via(sq(mul(d,u)),'ring',rw(mul(d,u),a,'hyp')))));
const prop=A=>{const zz=v('squareRight');return all(zz,imp(dvd(sq(A),sq(zz)),dvd(A,zz)))};
const squareStep=(A,ih)=>{
 const zeroCase=have(dvd(0,sq(z)),change(t=>dvd(t,sq(z)),sq(A),0,via(sq(0),rw(A,0,'hyp'),'ring'),'hyp'),
   have(eq(sq(z),0),apply('dvd_zero_left',[sq(z)]),witness(0,via(0,'ring',sym(apply('pt_sq_zero',[z]))))));
 const oneCase=change(t=>dvd(t,z),1,A,sym(),use('one_divides',z));
 const primeSquareDvd=dividesThrough(p,sq(A),sq(z),mulDivides(p,A,A),'hyp');
 const pInZ=have(dvd(p,sq(z)),primeSquareDvd,cases(dvd(p,z),dvd(p,z),'hyp',primeSplit(p,z,z,'hyp','hyp')));
 const uNZ=intro(mp(eq(A,0),'hyp',via(mul(p,u),sym(),mul(p,0),rw(u,0,'hyp'),'ring')));
 const hh=left(all(x,imp(dvd(x,p),either(eq(x,1),eq(x,p)))),'hyp');
 const uLT=change(t=>lt(u,t),mul(p,u),A,'hyp',change(t=>lt(t,mul(p,u)),mul(1,u),u,'ring',timesLt(1,p,u,u,hh,pos(u,uNZ),refl(u))));
 const eqA=via(sq(mul(p,u)),rw(A,mul(p,u),sym()),'ring');
 const eqZ=via(sq(mul(p,w)),rw(z,mul(p,w),sym()),'ring');
 const scaled=change(t=>dvd(mul(sq(p),sq(u)),t),sq(z),mul(sq(p),sq(w)),eqZ,change(t=>dvd(t,sq(z)),sq(A),mul(sq(p),sq(u)),eqA,'hyp'));
 const pNZ=ne(0,p,ltLe(0,1,p,witness(0),weaken(1,p,hh)));
 const pNotZero=intro(mp(eq(0,p),pNZ,sym()));
 const reduced=unscaleDvd(sq(p),sq(u),sq(w),scaled,apply('pt_sq_nz',[p],[pNotZero]));
 const zz=v('smallerSquareArg');const rec=mp(dvd(sq(u),sq(w)),spec(zz,imp(dvd(sq(u),sq(zz)),dvd(u,zz)),w,ih(u,uLT)),reduced);
 const lift=change(t=>dvd(A,t),mul(p,w),z,'hyp',change(t=>dvd(t,mul(p,w)),mul(p,u),A,'hyp',scaleDvd(p,u,w,rec)));
 return gen(z,intro(cases(dvd(A,z),eq(A,0),zeroCase,cases(dvd(A,z),eq(A,1),oneCase,
    withPrime(A,p,factor(p,A,u,have(dvd(p,z),pInZ,factor(p,z,w,lift))))))));
};
lemma('pt_square_dvd_cancel',[],[],all(d,prop(d)),strongInduction(prop,squareStep));
const squareDv=(d,a,h)=>apply('pt_sq_dvd',[d,a],[h]);
const gcdDvd=mp(dvd(sq(g),sq(c)),use('pt_square_dvd_cancel',g,c),change(t=>dvd(sq(g),t),add(sq(a),sq(b)),sq(c),'hyp',apply('dvd_add',[sq(g),sq(a),sq(b)],[squareDv(g,a,ga(a,b,g)),squareDv(g,b,gb(a,b,g))])));
lemma('pt_gcd_dvd',[a,b,c,g],[P(a,b,c),G(a,b,g)],dvd(g,c),gcdDvd);
const squareDvdA=apply('dvd_remove_right',[sq(d),sq(a),sq(b)],[squareDv(d,b,'hyp'),change(t=>dvd(sq(d),t),sq(c),add(sq(a),sq(b)),sym(),squareDv(d,c,'hyp'))]);
const dA=mp(dvd(sq(d),sq(a)),use('pt_square_dvd_cancel',d,a),squareDvdA);
lemma('pt_coprime_other',[a,b,c],[P(a,b,c),C(a,b)],C(b,c),gen(d,intros(2,commonOne(a,b,d,dA,'hyp'))));
const [aP,an,bp,bn,cp,cn]=vars('aP an bp bn cp cn');
const codeMul=([p,n],[q,m])=>[add(mul(p,q),mul(n,m)),add(mul(n,q),mul(p,m))];
const codeEq=([p,n],[q,m])=>eq(add(p,m),add(n,q));
const aa=[aP,an],bb=[bp,bn],cc=[cp,cn];
lemma('pt_signed_mul_assoc',[aP,an,bp,bn,cp,cn],[],codeEq(codeMul(codeMul(aa,bb),cc),codeMul(aa,codeMul(bb,cc))),'ring');
lemma('pt_signed_one_mul',[aP,an],[],codeEq(codeMul([1,0],aa),aa),'ring');
const [m,n,vv]=vars('root1 root2 smallFactor');
const FactSq=(a,b)=>{const [m,n]=vars('factorRoot1 factorRoot2');return exists([m,n],and(eq(a,sq(m)),eq(b,sq(n))))};
const fsProp=A=>{const [bb,zz]=vars('otherFactor squareTarget');return every([bb,zz],impl(C(A,bb),eq(mul(A,bb),sq(zz)),FactSq(A,bb)))};
const fsStep=(A,ih)=>{
 const zeroFixed=witnesses([0,1],both(via(0,'hyp','ring'),via(1,commonOne(A,b,b,change(t=>dvd(b,t),0,A,sym(),dvdZero(b)),use('divides_self',b)),'ring')));
 const oneCase=witnesses([1,z],both(via(1,'hyp','ring'),via(mul(A,b),rw(A,1,'hyp'),'hyp')));
 const pNZero=intro(mp(eq(p,1),primeNu(p),'hyp'));
 const pNZero2=intro(mp(eq(p,1),primeNu(p),commonOne(A,b,p,'hyp','hyp')));
 const pInSq=change(t=>dvd(p,t),mul(A,b),sq(z),'hyp',mulDivides(p,A,b));
 const pInZ=have(dvd(p,sq(z)),pInSq,cases(dvd(p,z),dvd(p,z),'hyp',primeSplit(p,z,z,'hyp','hyp')));
 const pPositive=left(all(x,imp(dvd(x,p),either(eq(x,1),eq(x,p)))),'hyp');
 const pNZ=intro(mp(eq(0,p),ne(0,p,ltLe(0,1,p,witness(0),weaken(1,p,pPositive))),sym()));
 const eqUV=mulCancel(mul(u,b),mul(p,sq(w)),p,via(mul(mul(p,u),b),'ring',mul(A,b),rw(mul(p,u),A,'hyp'),sq(z),'hyp',sq(mul(p,w)),rw(z,mul(p,w),sym()),'ring'),pNZ);
 const pInUV=witness(sq(w),sym(eqUV));
 const pInU=have(dvd(p,mul(u,b)),pInUV,cases(dvd(p,u),dvd(p,u),'hyp',absurd(mp(dvd(p,b),pNZero2,primeSplit(p,u,b,'hyp','hyp')))));
 const eqV=mulCancel(mul(vv,b),sq(w),p,via(mul(mul(p,vv),b),'ring',mul(u,b),rw(mul(p,vv),u,'hyp'),mul(p,sq(w)),eqUV,'ring'),pNZ);
 const vInA=witness(sq(p),via(mul(p,mul(p,vv)),'ring',mul(p,u),rw(mul(p,vv),u,'hyp'),'hyp'));
 const vC=apply('nat_coprime_of_dvd_left',[vv,A,b],[vInA,'hyp']);
 const vNZ=intro(mp(eq(A,0),'hyp',via(mul(p,u),sym(),mul(p,mul(p,vv)),rw(u,mul(p,vv),sym()),mul(p,mul(p,0)),rw(vv,0,'hyp'),'ring')));
 const vLTU=change(t=>lt(vv,t),mul(p,vv),u,'hyp',change(t=>lt(t,mul(p,vv)),mul(1,vv),vv,'ring',timesLt(1,p,vv,vv,pPositive,pos(vv,vNZ),refl(vv))));
 const uLEA=change(t=>le(u,t),mul(p,u),A,'hyp',convert(u,mul(p,u),mul(1,u),mul(p,u),times(1,p,u,u,weaken(1,p,pPositive),refl(u))));
 const vLTA=ltLe(vv,u,A,vLTU,uLEA);
 const [xx,yy]=vars('indFactor indSquare');
 const recur=invoke([xx,yy],[C(vv,xx),eq(mul(vv,xx),sq(yy))],FactSq(vv,xx),[b,w],[vC,eqV],ih(vv,vLTA));
 const lift=obtainAll([m,n],and(eq(vv,sq(m)),eq(b,sq(n))),recur,unpack([eq(vv,sq(m)),eq(b,sq(n))],'hyp',witnesses([mul(p,m),n],both(via(mul(p,u),sym(),mul(p,mul(p,vv)),rw(u,mul(p,vv),sym()),mul(p,mul(p,sq(m))),rw(vv,sq(m),'hyp'),'ring'),'hyp'))));
 return gens([b,z],intros(2,cases(FactSq(A,b),eq(A,0),zeroFixed,cases(FactSq(A,b),eq(A,1),oneCase,
   withPrime(A,p,factor(p,A,u,have(dvd(p,z),pInZ,factor(p,z,w,have(dvd(p,u),pInU,factor(p,u,vv,lift))))))))));
};
const factorProof=strongInduction(fsProp,fsStep);function undef(t,path=[]){if(Array.isArray(t)){for(let i=0;i<t.length;i++){if(t[i]===undefined)console.error('undefined',path.concat(i),t[0]);else undef(t[i],path.concat(i))}}else if(t&&typeof t==='object'&&'args' in t)undef(t.args,path.concat(t.op))}; undef(factorProof);lemma('pt_coprime_square_factors',[],[],all(a,fsProp(a)),factorProof);
// Binary residue arithmetic, including proof that the primitive hypotenuse is odd.
const sqResidue2=(a,e)=>{
 const m=msym(2,e,a,sameRemainder(a,2,e));
 const ss=apply('nat_mod_eq_mul',[2,a,e,a,e],[m,m]);
 const e0=change(t=>M(2,sq(a),sq(t)),e,0,'hyp',ss);
 const e1=change(t=>M(2,sq(a),sq(t)),e,1,'hyp',ss);
 const even=change(t=>M(2,sq(a),t),sq(0),e,via(0,'ring',sym()),e0);
 const odd=change(t=>M(2,sq(a),t),sq(1),e,via(1,'ring',sym()),e1);
 return cases(M(2,sq(a),e),eq(e,0),even,have(eq(e,1),mp(neg(eq(e,0)),apply('pt_bit_residue',[e],[remBound(a,2,e,witness(1))])),odd));
};
lemma('pt_square_mod_two',[a,r],[R(a,2,r)],M(2,sq(a),r),sqResidue2(a,r));
const sumMod=change(t=>M(2,t,1),add(sq(a),sq(b)),sq(c),'hyp',change(t=>M(2,add(sq(a),sq(b)),t),add(0,1),1,'ring',apply('nat_mod_eq_add',[2,sq(a),0,sq(b),1],[apply('pt_square_mod_two',[a,0]),apply('pt_square_mod_two',[b,1])])));
lemma('pt_odd_hypotenuse',[a,b,c,r],[P(a,b,c),R(a,2,0),R(b,2,1),R(c,2,r)],eq(r,1),apply('nat_mod_eq_eq_of_lt_of_lt',[2,r,1],[mtrans(2,r,sq(c),1,msym(2,sq(c),r,apply('pt_square_mod_two',[c,r])),sumMod),remBound(c,2,r,witness(1)),witness(0)]));
const [A,B,H,V,AA,MM,NN]=vars('halfEven halfOdd halfHyp halfGap temp rootM rootN');
const U=add(add(B,H),1),paramGoal=(a,b,c)=>{const [m,n]=vars('parameterM parameterN');return exists([m,n],conj(eq(a,mul(2,mul(m,n))),eq(add(b,sq(n)),sq(m)),eq(c,add(sq(m),sq(n))),C(m,n)))};
const bLeC=apply('le_sqrt_of_square_le',[sq(c),b,c],[trans(sq(b),add(sq(a),sq(b)),sq(c),witness(sq(a)),fromEq(add(sq(a),sq(b)),sq(c),'hyp')),use('sqrt_square',c)]);
const cLtB=change(t=>lt(t,b),add(mul(2,H),1),c,'hyp',change(t=>lt(add(mul(2,H),1),t),add(mul(2,B),1),b,'hyp',plusLt(mul(2,H),mul(2,B),1,1,
 change(t=>lt(t,mul(2,B)),mul(H,2),mul(2,H),'ring',change(t=>lt(mul(H,2),t),mul(B,2),mul(2,B),'ring',timesLt(H,B,2,2,notLe(B,H),witness(1),refl(2)))),refl(1))));
const bLeH=['dne',intro(conflict(c,b,cLtB,bLeC))];
const sumUV=via(add(add(add(B,add(B,V)),1),V),rw(H,add(B,V),sym()),add(mul(2,add(B,V)),1),'ring',add(mul(2,H),1),rw(add(B,V),H,'hyp'),'hyp');
const diffUV=via(add(V,add(mul(2,B),1)),rw(b,add(mul(2,B),1),sym()),add(add(B,add(B,V)),1),'ring',rw(add(B,V),H,'hyp'));
const copp=gen(d,intros(2,commonOne(b,c,d,
 apply('dvd_remove_left',[d,V,b],['hyp',change(t=>dvd(d,t),U,add(V,b),sym(diffUV),'hyp')]),
 change(t=>dvd(d,t),add(U,V),c,sumUV,apply('dvd_add',[d,U,V])),'hyp')));
const sqAEq=via(sq(add(mul(2,A),0)),rw(a,add(mul(2,A),0),sym()),'ring');
const sqCEq=via(sq(add(mul(2,H),1)),rw(c,add(mul(2,H),1),sym()),sq(add(mul(2,add(B,V)),1)),rw(H,add(B,V),sym()),
 add(sq(add(mul(2,B),1)),mul(4,mul(add(add(B,add(B,V)),1),V))),'ring',rw(add(mul(2,B),1),b,'hyp',rw(add(B,V),H,'hyp')));
const bigEq=via(add(sq(b),sq(a)),rw(mul(4,sq(A)),sq(a),sym(sqAEq)),add(sq(a),sq(b)),'ring',sq(c),'hyp',sqCEq);
const cancelFour=mulCancel(sq(A),mul(U,V),4,via(mul(4,sq(A)),'ring',mul(4,mul(U,V)),addCan(mul(4,sq(A)),mul(4,mul(U,V)),sq(b),bigEq),'ring'),intro(mp(eq(0,4),ne(0,4,witness(3)),sym())));
const roots=invoke([AA,MM],[C(U,AA),eq(mul(U,AA),sq(MM))],FactSq(U,AA),[V,A],['hyp',sym(cancelFour)],use('pt_coprime_square_factors',U));
const rootEq=via(mul(sq(m),sq(n)),'ring',mul(U,sq(n)),rw(sq(m),U,sym()),mul(U,V),rw(sq(n),V,sym()),sym(cancelFour));
const sRoot=apply('sqrt_unique',[sq(A),mul(m,n),A],[change(t=>and(le(sq(mul(m,n)),t),lt(t,sq(s(mul(m,n))))),sq(mul(m,n)),sq(A),rootEq,use('sqrt_square',mul(m,n))),use('sqrt_square',A)]);
const pCoprime=gen(d,intros(2,commonOne(U,V,d,change(t=>dvd(d,t),sq(m),U,sym(),mulDivides(d,m,m)),change(t=>dvd(d,t),sq(n),V,sym(),mulDivides(d,n,n)),'hyp')));
const params=obtainAll([m,n],and(eq(U,sq(m)),eq(V,sq(n))),roots,unpack([eq(U,sq(m)),eq(V,sq(n))],'hyp',witnesses([m,n],pack(via(add(mul(2,A),0),sym(),mul(2,A),'ring',rw(A,mul(m,n),sym(sRoot))),via(add(b,V),rw(sq(n),V,sym()),add(V,b),'ring',U,diffUV,'hyp'),via(add(U,V),sym(sumUV),rw(U,sq(m),'hyp',rw(V,sq(n),'hyp'))),pCoprime))));
const core=have(C(b,c),apply('pt_coprime_other',[a,b,c],['hyp','hyp']),gap(V,B,H,have(C(U,V),copp,params),bLeH));
const cR=readR(c,2,r,change(t=>R(c,2,t),r,1,apply('pt_odd_hypotenuse',[a,b,c,r]),'hyp'));
lemma('pt_primitive_parameters_even_odd',[a,b,c],[P(a,b,c),C(a,b),R(a,2,0),R(b,2,1)],paramGoal(a,b,c),
 have(R(c,2,1),cR,openR(a,2,0,A,openR(b,2,1,B,openR(c,2,1,H,core,witness(1)),witness(1)),witness(1))));
// Parity of the two recovered parameters follows from the odd leg.
const pairParityGoal=either(and(eq(r,0),eq(t,1)),and(eq(r,1),eq(t,0)));
const diffOddEq=eq(add(b,sq(n)),sq(m));
const paramBoth=e=>{
 const ms=apply('pt_square_mod_two',[m,e],[change(x=>R(m,2,x),r,e,'hyp','hyp')]);
 const ns=apply('pt_square_mod_two',[n,e],[change(x=>R(n,2,x),t,e,'hyp','hyp')]);
 const diff=change(x=>M(2,x,sq(n)),sq(m),add(b,sq(n)),sym(),mtrans(2,sq(m),e,sq(n),ms,msym(2,sq(n),e,ns)));
 const bz=apply('nat_mod_eq_add_right_cancel_prime',[2,b,0,sq(n)],[change(x=>M(2,add(b,sq(n)),x),sq(n),add(0,sq(n)),'ring',diff)]);
 const bo=msym(2,1,b,sameRemainder(b,2,1));
 return mp(eq(0,1),ne(0,1,witness(0)),apply('nat_mod_eq_eq_of_lt_of_lt',[2,0,1],[mtrans(2,0,b,1,msym(2,b,0,bz),bo),witness(1),witness(0)]));
};
lemma('pt_parameter_parity',[m,n,b,r,t],[diffOddEq,R(b,2,1),R(m,2,r),R(n,2,t)],pairParityGoal,
 have(either(eq(r,0),eq(r,1)),rrB(m,r),have(either(eq(t,0),eq(t,1)),rrB(n,t),
 cases(pairParityGoal,eq(r,0),cases(pairParityGoal,eq(t,0),absurd(paramBoth(0)),intro(absurd(mp(and(eq(r,0),eq(t,1)),'hyp',both('hyp',mp(neg(eq(t,0)),'hyp')))))),
 have(eq(r,1),mp(neg(eq(r,0)),'hyp'),cases(pairParityGoal,eq(t,0),intro(both('hyp','hyp')),have(eq(t,1),mp(neg(eq(t,0)),'hyp'),absurd(paramBoth(1)))))))));
const dInA=change(t=>dvd(mul(g,d),t),mul(g,x),a,'hyp',scaleDvd(g,d,x,'hyp'));
const dInB=change(t=>dvd(mul(g,d),t),mul(g,y),b,'hyp',scaleDvd(g,d,y,'hyp'));
const gdG=intoG(a,b,g,mul(g,d),dInA,dInB);
const toOne=unscaleDvd(g,d,1,change(t=>dvd(mul(g,d),t),g,mul(g,1),'ring',gdG),'hyp');
lemma('pt_normalized_coprime',[a,b,g,x,y],[G(a,b,g),neg(eq(g,0)),eq(mul(g,x),a),eq(mul(g,y),b)],C(x,y),gen(d,intros(2,apply('dvd_one',[d],[toOne]))));

// Fermat infinite descent, entirely in the natural PA grammar.
const [fa,fb,fc,fm,fn,fr,fs,fi,fj,fk,fd,fx,fy,fz,fg,fp,frr,fss,ft]=vars('Fa Fb Fc Fm Fn Fr Fs Fi Fj Fk Fd Fx Fy Fz Fg Fp Fr1 Fs1 Ft');
const fourth=x=>sq(sq(x)),FE=(a,b,c)=>eq(add(fourth(a),fourth(b)),sq(c)),nz=x=>neg(eq(x,0));
const nzFromPos=(x,H)=>intro(mp(eq(0,x),ne(0,x,H),sym()));
const nzAtMul=(x,y,H,which='left')=>intro(mp(eq(mul(x,y),0),H,via(which==='left'?mul(0,y):mul(x,0),rw(which==='left'?x:y,0,'hyp'),'ring')));
const sqPos=(x,H='hyp')=>posMul(x,x,pos(x,H),pos(x,H));
const sqLe=(x,H='hyp')=>change(t=>le(t,sq(x)),mul(1,x),x,'ring',times(1,x,x,x,pos(x,H),refl(x)));
const swapC=(x,y,H='hyp')=>gen(ft,intros(2,commonOne(x,y,ft,'hyp','hyp',H)));
const pSq=(p,x,H='hyp')=>cases(dvd(p,x),dvd(p,x),'hyp',primeSplit(p,x,x,'hyp',H));
const commonContr=(a,b,p,da='hyp',db='hyp',H='hyp')=>mp(eq(p,1),primeNu(p),commonOne(a,b,p,da,db,H));
lemma('ff_coprime_squares',[fa,fb],[C(fa,fb)],C(sq(fa),sq(fb)),
 apply('coprime_of_no_common_prime',[sq(fa),sq(fb)],[gen(fp,intros(3,have(dvd(fp,fa),pSq(fp,fa),have(dvd(fp,fb),pSq(fp,fb),commonContr(fa,fb,fp)))))]));
const normResidue=(x,r)=>readR(sq(x),2,ft,change(t=>R(sq(x),2,t),ft,r,apply('nat_mod_eq_eq_of_lt_of_lt',[2,ft,r],
 [mtrans(2,ft,sq(x),r,sameRemainder(sq(x),2,ft),apply('pt_square_mod_two',[x,r])),
 remBound(sq(x),2,ft,witness(1)),remBound(x,2,r,witness(1))]),'hyp'));
lemma('ff_square_residue',[fa,frr],[R(fa,2,frr)],R(sq(fa),2,frr),normResidue(fa,frr));
lemma('ff_coprime_leg',[fa,fn,fm],[P(fa,fn,fm),C(fm,fn)],C(fa,fn),
 apply('coprime_of_no_common_prime',[fa,fn],[gen(fp,intros(3,have(dvd(fp,fm),pSq(fp,fm,
 change(t=>dvd(fp,t),add(sq(fa),sq(fn)),sq(fm),'hyp',apply('dvd_add',[fp,sq(fa),sq(fn)],[mulDivides(fp,fa,fa),mulDivides(fp,fn,fn)]))),commonContr(fm,fn,fp))))]));
const pInOther=(x,y)=>pSq(fp,y,apply('dvd_remove_left',[fp,sq(x),sq(y)],[mulDivides(fp,x,x),change(t=>dvd(fp,t),fm,add(sq(x),sq(y)),via(add(sq(fr),sq(fs)),'hyp','ring'),'hyp')]));
lemma('ff_coprime_sum_prod',[fm,fr,fs],[eq(fm,add(sq(fr),sq(fs))),C(fr,fs)],C(fm,mul(fr,fs)),
 apply('coprime_of_no_common_prime',[fm,mul(fr,fs)],[gen(fp,intros(3,cases('bot',dvd(fp,fr),have(dvd(fp,fs),pInOther(fr,fs),commonContr(fr,fs,fp)),
 have(dvd(fp,fs),primeSplit(fp,fr,fs,'hyp','hyp'),have(dvd(fp,fr),pInOther(fs,fr),commonContr(fr,fs,fp))))))]));
// Conjunctive exact output for a strictly smaller positive counterexample.
const Desc=(c)=>{const [a,b,d]=vars('lessA lessB lessC');return exists([a,b,d],conj(nz(a),nz(b),FE(a,b,d),lt(d,c)))};
const smallC=(c,m,n,i)=>{
 const addLt=plusLt(0,sq(n),sq(m),sq(m),sqPos(n),refl(sq(m)));
 const v1=change(t=>lt(t,add(sq(n),sq(m))),add(0,sq(m)),sq(m),'ring',addLt);
 const v2=change(t=>lt(sq(m),t),add(sq(n),sq(m)),add(sq(m),sq(n)),'ring',v1);
 const mLt=change(t=>lt(m,t),add(sq(m),sq(n)),c,sym(),leLt(m,sq(m),add(sq(m),sq(n)),sqLe(m),v2));
 return leLt(i,m,c,change(t=>le(i,t),sq(i),m,sym(),sqLe(i)),mLt);
};
const secondEq=eq(mul(2,mul(fr,fs)),fn);
const P1=[eq(sq(fb),mul(2,mul(fm,fn))),eq(add(sq(fa),sq(fn)),sq(fm)),eq(fc,add(sq(fm),sq(fn))),C(fm,fn)];
const P2=[eq(fn,mul(2,mul(fr,fs))),eq(add(fa,sq(fs)),sq(fr)),eq(fm,add(sq(fr),sq(fs))),C(fr,fs)];
const sqBPrime=via(sq(mul(2,fd)),'ring',sq(fb),rw(mul(2,fd),fb,sym()),mul(2,mul(fm,fn)),'hyp',
 mul(2,mul(fm,mul(2,mul(fr,fs)))),rw(fn,mul(2,mul(fr,fs)),'hyp'),'ring');
const squareEq=mulCancel(sq(fd),mul(fm,mul(fr,fs)),4,sqBPrime,nzFromPos(4,witness(3)));
const rootEqA=eq(fm,sq(fi)),rootEqB=eq(mul(fr,fs),sq(fz)),rootEqR=eq(fr,sq(fj)),rootEqS=eq(fs,sq(fk));
const obtainSmall=obtainAll([fj,fk],and(rootEqR,rootEqS),
 mp(eq(mul(fr,fs),sq(fz)),mp(C(fr,fs),use('pt_coprime_square_factors',fr,fs,fz)),'hyp'),
 unpack([rootEqR,rootEqS],'hyp',
 have(nz(fj),intro(mp(nz(fr),intro(mp(eq(fr,0),'hyp',via(sq(fj),'hyp',sq(0),rw(fj,0,'hyp'),'ring'))))),
 have(nz(fk),intro(mp(nz(fs),intro(mp(eq(fs,0),'hyp',via(sq(fk),'hyp',sq(0),rw(fk,0,'hyp'),'ring'))))),
 witnesses([fj,fk,fi],pack('hyp','hyp',via(add(sq(fr),sq(fs)),rw(sq(fj),fr,sym(),rw(sq(fk),fs,sym(),'ring')),fm,sym(),'hyp'),smallC(fc,fm,fn,fi)))))));
const rootsFirst=obtainAll([fi,fz],and(rootEqA,rootEqB),
 mp(eq(mul(fm,mul(fr,fs)),sq(fd)),mp(C(fm,mul(fr,fs)),use('pt_coprime_square_factors',fm,mul(fr,fs),fd)),sym(squareEq)),
 unpack([rootEqA,rootEqB],'hyp',have(nz(fi),intro(mp(nz(fm),intro(mp(eq(fm,0),'hyp',via(sq(fi),'hyp',sq(0),rw(fi,0,'hyp'),'ring'))))),obtainSmall)));
const nzM=intro(mp(nz(fb),intro(mp(eq(fb,0),'hyp',apply('pt_sq_zero',[fb],[via(mul(2,mul(fm,fn)),'hyp',mul(2,mul(0,fn)),rw(fm,0,'hyp'),'ring')])))));
const nzN=intro(mp(nz(fb),intro(mp(eq(fb,0),'hyp',apply('pt_sq_zero',[fb],[via(mul(2,mul(fm,fn)),'hyp',mul(2,mul(fm,0)),rw(fn,0,'hyp'),'ring')])))));
const nzR=intro(mp(nz(fn),intro(mp(eq(fn,0),'hyp',via(mul(2,mul(fr,fs)),'hyp',mul(2,mul(0,fs)),rw(fr,0,'hyp'),'ring')))));
const nzS=intro(mp(nz(fn),intro(mp(eq(fn,0),'hyp',via(mul(2,mul(fr,fs)),'hyp',mul(2,mul(fr,0)),rw(fs,0,'hyp'),'ring')))));
const useSecond=obtainAll([fr,fs],conj(...P2),apply('pt_primitive_parameters_even_odd',[fn,fa,fm],
 [apply('pt_comm',[fa,fn,fm]),swapC(fa,fn),'hyp','hyp']),unpack(P2,'hyp',
 have(nz(fr),nzR,have(nz(fs),nzS,have(C(fm,mul(fr,fs)),apply('ff_coprime_sum_prod',[fm,fr,fs]),rootsFirst)))));
const secondParity=readR(fn,2,fss,
 have(either(and(eq(fss,0),eq(1,1)),and(eq(fss,1),eq(1,0))),
 apply('pt_primitive_parity',[fn,fa,fm,fss,1],[apply('pt_comm',[fa,fn,fm]),swapC(fa,fn),'hyp','hyp']),
 have(eq(fss,0),cases(eq(fss,0),eq(fss,0),'hyp',
 absurd(mp(eq(1,0),intro(mp(eq(0,1),ne(0,1,witness(0)),sym())),right(eq(fss,1),mp(neg(and(eq(fss,0),eq(1,1))),'hyp',intro(mp(eq(fss,0),'hyp',left(eq(1,1))))))))),
 have(R(fn,2,0),change(t=>R(fn,2,t),fss,0,'hyp','hyp'),useSecond))));
const firstDesc=obtainAll([fm,fn],conj(...P1),apply('pt_primitive_parameters_even_odd',[sq(fb),sq(fa),fc],
 [apply('pt_comm',[sq(fa),sq(fb),fc]),swapC(sq(fa),sq(fb)),apply('ff_square_residue',[fb,0]),apply('ff_square_residue',[fa,1])]),
 unpack(P1,'hyp',have(nz(fm),nzM,have(nz(fn),nzN,
 have(P(fa,fn,fm),'hyp',have(C(fa,fn),apply('ff_coprime_leg',[fa,fn,fm]),secondParity))))));
lemma('ff_odd_even_descent',[fa,fb,fc],[nz(fa),nz(fb),FE(fa,fb,fc),C(fa,fb),R(fa,2,1),R(fb,2,0)],Desc(fc),
 have(C(sq(fa),sq(fb)),apply('ff_coprime_squares',[fa,fb]),openR(fb,2,0,fd,
 have(eq(fb,mul(2,fd)),via(add(mul(2,fd),0),sym(),'ring'),firstDesc),witness(1))));

// Nonprimitive solutions divide out a common prime and its square on c.
const ffZeroTriple=apply('pt_zero_hypotenuse',[sq(fa),sq(fb)],[change(t=>P(sq(fa),sq(fb),t),fc,0,'hyp','hyp')]);
const ffZeroA=apply('pt_sq_zero',[fa],[left(eq(sq(fb),0),ffZeroTriple)]);
lemma('ff_c_nonzero',[fa,fb,fc],[nz(fa),FE(fa,fb,fc)],nz(fc),intro(mp(eq(fa,0),'hyp',ffZeroA)));
const div4=(p,x,H='hyp')=>apply('pt_sq_dvd',[sq(p),sq(x)],[apply('pt_sq_dvd',[p,x],[H])]);
const cDvd=mp(dvd(fourth(fp),sq(fc)),use('pt_square_dvd_cancel',sq(fp),fc),
 change(t=>dvd(fourth(fp),t),add(fourth(fa),fourth(fb)),sq(fc),'hyp',
 apply('dvd_add',[fourth(fp),fourth(fa),fourth(fb)],[div4(fp,fa),div4(fp,fb)])));
const nzFactor=(g,x,a)=>intro(mp(nz(a),intro(mp(eq(a,0),'hyp',via(mul(g,x),sym(),mul(g,0),rw(x,0,'hyp'),'ring')))));
const descentScale=()=>{
 const zlt=change(t=>lt(fz,t),mul(sq(fp),fz),fc,'hyp',change(t=>lt(t,mul(sq(fp),fz)),mul(1,fz),fz,'ring',
 timesLt(1,sq(fp),fz,fz,ltLe(1,fp,sq(fp),apply('nat_prime_one_lt',[fp]),sqLe(fp,apply('nat_prime_ne_zero',[fp]))),pos(fz),refl(fz))));
 const eq0=via(add(fourth(mul(fp,fx)),fourth(mul(fp,fy))),'ring',add(fourth(fa),fourth(fb)),rw(mul(fp,fx),fa,'hyp',rw(mul(fp,fy),fb,'hyp','ring')),sq(fc),'hyp',sq(mul(sq(fp),fz)),rw(fc,mul(sq(fp),fz),sym()),'ring');
 const red=mulCancel(add(fourth(fx),fourth(fy)),sq(fz),fourth(fp),eq0,apply('pt_sq_nz',[sq(fp)],[apply('pt_sq_nz',[fp],[apply('nat_prime_ne_zero',[fp])])]));
 return have(nz(fx),nzFactor(fp,fx,fa),have(nz(fy),nzFactor(fp,fy,fb),have(nz(fz),nzFactor(sq(fp),fz,fc),witnesses([fx,fy,fz],pack('hyp','hyp',red,zlt)))));
};
lemma('ff_nonprimitive_descent',[fa,fb,fc],[nz(fa),nz(fb),FE(fa,fb,fc),neg(C(fa,fb))],Desc(fc),
 have(nz(fc),apply('ff_c_nonzero',[fa,fb,fc]),obtain(fp,conj(Pr(fp),dvd(fp,fa),dvd(fp,fb)),
 forward(neg(C(fa,fb)),ex(fp,conj(Pr(fp),dvd(fp,fa),dvd(fp,fb))),use('nat_prime_not_coprime_iff_dvd',fa,fb)),
 unpack([Pr(fp),dvd(fp,fa),dvd(fp,fb)],'hyp',
 factor(fp,fa,fx,factor(fp,fb,fy,factor(sq(fp),fc,fz,descentScale(),cDvd)))))));
const evenOdd=and(eq(frr,0),eq(fss,1)),oddEven=and(eq(frr,1),eq(fss,0));
const descendEven=unpack([eq(frr,0),eq(fss,1)],'hyp',have(R(fa,2,0),change(t=>R(fa,2,t),frr,0,'hyp','hyp'),
 have(R(fb,2,1),change(t=>R(fb,2,t),fss,1,'hyp','hyp'),
 apply('ff_odd_even_descent',[fb,fa,fc],['hyp','hyp',apply('pt_comm',[sq(fa),sq(fb),fc]),swapC(fa,fb),'hyp','hyp']))));
const descendOdd=unpack([eq(frr,1),eq(fss,0)],'hyp',have(R(fa,2,1),change(t=>R(fa,2,t),frr,1,'hyp','hyp'),
 have(R(fb,2,0),change(t=>R(fb,2,t),fss,0,'hyp','hyp'),apply('ff_odd_even_descent',[fa,fb,fc]))));
lemma('ff_primitive_descent',[fa,fb,fc],[nz(fa),nz(fb),FE(fa,fb,fc),C(fa,fb)],Desc(fc),
 readR(fa,2,frr,readR(fb,2,fss,
 have(either(evenOdd,oddEven),apply('pt_primitive_parity',[sq(fa),sq(fb),fc,frr,fss],
 ['hyp',apply('ff_coprime_squares',[fa,fb]),apply('ff_square_residue',[fa,frr]),apply('ff_square_residue',[fb,fss])]),
 cases(Desc(fc),evenOdd,descendEven,have(oddEven,mp(neg(evenOdd),'hyp','hyp'),descendOdd))))));
lemma('ff_full_descent',[fa,fb,fc],[nz(fa),nz(fb),FE(fa,fb,fc)],Desc(fc),
 cases(Desc(fc),C(fa,fb),apply('ff_primitive_descent',[fa,fb,fc]),apply('ff_nonprimitive_descent',[fa,fb,fc])));
const inductionGoal=c=>{const [a,b]=vars('indA indB');return every([a,b],impl(nz(a),nz(b),FE(a,b,c),'bot'))};
const stepF=(c,ih)=>{
 const [aa,bb,cc]=vars('smA smB smC');
 const [ia,ib]=vars('IH_a IH_b');
 return gens([fa,fb],intros(3,obtainAll([aa,bb,cc],conj(nz(aa),nz(bb),FE(aa,bb,cc),lt(cc,c)),apply('ff_full_descent',[fa,fb,c]),
 unpack([nz(aa),nz(bb),FE(aa,bb,cc),lt(cc,c)],'hyp',invoke([ia,ib],[nz(ia),nz(ib),FE(ia,ib,cc)],'bot',[aa,bb],['hyp','hyp','hyp'],ih(cc,'hyp'))))));
};
lemma('ff_nat_no42_cfirst',[],[],all(fc,inductionGoal(fc)),strongInduction(inductionGoal,stepF));
lemma('ff_nat_no42',[fa,fb,fc],[nz(fa),nz(fb),FE(fa,fb,fc)],'bot',invoke([fx,fy],[nz(fx),nz(fy),FE(fx,fy,fc)],'bot',[fa,fb],['hyp','hyp','hyp'],use('ff_nat_no42_cfirst',fc)));
lemma('ff_nat_no44',[fa,fb,fc],[nz(fa),nz(fb),eq(add(fourth(fa),fourth(fb)),fourth(fc))],'bot',apply('ff_nat_no42',[fa,fb,sq(fc)]));
const finalNames=['ff_nat_no42','ff_nat_no44'];
lemma('scope_fermat_four',[],[],conj(...finalNames.map(n=>{const e=entries.get(n);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))})),pack(...finalNames.map(n=>use(n))));

import {readPower,samePower} from '../tools/recursion.mjs';
import {powPos} from '../tools/fact.mjs';
import {stepPower,setPower} from '../tools/power.mjs';
import '../tools/prime-parity.mjs';
const [en,em,ek,ea,eb,ec,ex1,ex2,ex3,ey1,ey2,ey3,ep]=vars('expN expM expK expA expB expC expX1 expX2 expX3 expY1 expY2 expY3 expP');
const VarF=(n,a,b,c,x,y,z)=>impl(nz(a),nz(b),nz(c),Pow(a,n,x),Pow(b,n,y),Pow(c,n,z),eq(add(x,y),z),'bot');
const F=n=>{const [a,b,c,x,y,z]=vars('FLT_a FLT_b FLT_c FLT_x FLT_y FLT_z');return every([a,b,c,x,y,z],VarF(n,a,b,c,x,y,z))};
const fltApply=(n,a,b,c,x,y,z,proof='hyp',ds=[])=>{
const [A,B,C,X,Y,Z]=vars('fa fb fc fx fy fz');return invoke([A,B,C,X,Y,Z],[nz(A),nz(B),nz(C),Pow(A,n,X),Pow(B,n,Y),Pow(C,n,Z),eq(add(X,Y),Z)],'bot',[a,b,c,x,y,z],ds.length?ds:Array(7).fill('hyp'),proof)
};
const fzero=n=>gens([ea,eb,ec,ex1,ex2,ex3],intros(7,mp(eq(1,2),ne(1,2,witness(0)),
 via(ex3,sym(apply('power_at_zero',[ec,ex3])),add(ex1,ex2),sym(),add(1,1),rw(ex1,1,apply('power_at_zero',[ea,ex1]),rw(ex2,1,apply('power_at_zero',[eb,ex2]),'ring')),'ring'))));
lemma('ff_exp_zero',[],[],F(0),fzero(0));
const smallFalse=(n,a,b,c,x,y,z,px,py,pz)=>intro(fltApply(n,a,b,c,x,y,z,'hyp',[nzFromPos(a,witness(a-1)),nzFromPos(b,witness(b-1)),nzFromPos(c,witness(c-1)),px,py,pz,'ring']));
lemma('ff_exp_one_false',[],[],neg(F(1)),smallFalse(1,1,1,2,1,1,2,use('power_at_one',1),use('power_at_one',1),use('power_at_one',2)));
const at2=(a,x)=>change(t=>Pow(a,2,t),sq(a),x,'ring',use('power_at_two',a));
lemma('ff_exp_two_false',[],[],neg(F(2)),smallFalse(2,3,4,5,9,16,25,at2(3,9),at2(4,16),at2(5,25)));
const at4=a=>change(t=>Pow(a,t,fourth(a)),mul(2,2),4,'ring',invoke([em,ek],[Pow(sq(a),em,ek)],Pow(a,mul(2,em),ek),[2,fourth(a)],[use('power_at_two',sq(a))],apply('power_mul_exponents',[a,2,sq(a)],[use('power_at_two',a)])));
const val4=(a,x)=>samePower(a,4,x,fourth(a),'hyp',at4(a));
lemma('ff_exp_four',[],[],F(4),gens([ea,eb,ec,ex1,ex2,ex3],intros(7,apply('ff_nat_no44',[ea,eb,ec],['hyp','hyp',
 via(add(ex1,ex2),rw(fourth(ea),ex1,sym(val4(ea,ex1)),rw(fourth(eb),ex2,sym(val4(eb,ex2)),'ring')),ex3,'hyp',val4(ec,ex3))]))));
const liftPow=(a,k,x,m,y)=>{const [i,j]=vars('powerExp powerOut'); return invoke([i,j],[Pow(x,i,j)],Pow(a,mul(k,i),j),[m,y],['hyp'],apply('power_mul_exponents',[a,k,x]));};
const powEq=(a,x,y)=>samePower(a,en,x,y,'hyp',change(t=>Pow(a,t,y),mul(ek,em),en,via(mul(em,ek),'ring','hyp'),liftPow(a,ek,ex1,em,y)));
const powerThrough=(a,x,u)=>have(Pow(a,mul(ek,em),u),liftPow(a,ek,x,em,u),
 change(t=>Pow(x,em,t),u,ea,samePower(a,en,u,ea,change(t=>Pow(a,t,u),mul(ek,em),en,via(mul(em,ek),'ring','hyp'),'hyp'),'hyp'),'hyp'));
const wp=(a,x,X,Y)=>samePower(a,en,X,Y,'hyp',change(t=>Pow(a,t,Y),mul(ek,em),en,via(mul(em,ek),'ring','hyp'),liftPow(a,ek,x,em,Y)));
const nPow=(a,x)=>nzFromPos(x,powPos(a,ek,x,pos(a),'hyp'));
const liftEq=via(add(ex1,ex2),rw(ey1,ex1,sym(wp(ea,fx,ex1,ey1)),rw(ey2,ex2,sym(wp(eb,fy,ex2,ey2)),'ring')),ex3,'hyp',wp(ec,fz,ex3,ey3));
const monoBody=readPower(ea,ek,fx,readPower(eb,ek,fy,readPower(ec,ek,fz,readPower(fx,em,ey1,readPower(fy,em,ey2,readPower(fz,em,ey3,
 fltApply(em,fx,fy,fz,ey1,ey2,ey3,'hyp',[nPow(ea,fx),nPow(eb,fy),nPow(ec,fz),'hyp','hyp','hyp',liftEq])))))));
lemma('ff_exp_mono',[em,en],[dvd(em,en),F(em)],F(en),
 factor(em,en,ek,gens([ea,eb,ec,ex1,ex2,ex3],intros(7,monoBody))));
const primeAss=all(ep,impl(Pr(ep),Odd(ep),F(ep)));
const oddFactor=ex(ep,conj(Pr(ep),dvd(ep,en),Odd(ep)));
const primeReduction=mp(neg(dvd(4,en)),apply('nat_four_dvd_or_exists_odd_prime_and_dvd_of_two_lt',[en]));
const oddCase=obtain(ep,conj(Pr(ep),dvd(ep,en),Odd(ep)),primeReduction,unpack([Pr(ep),dvd(ep,en),Odd(ep)],'hyp',
 apply('ff_exp_mono',[ep,en],['hyp',invoke([em],[Pr(em),Odd(em)],F(em),[ep],['hyp','hyp'],'hyp')])));
lemma('ff_odd_prime_reduction',[],[primeAss],all(en,imp(lt(2,en),F(en))),
 gen(en,intro(cases(F(en),dvd(4,en),apply('ff_exp_mono',[4,en],['hyp',use('ff_exp_four')]),oddCase))));
const selected=['ff_exp_zero','ff_exp_one_false','ff_exp_two_false','ff_exp_mono','ff_odd_prime_reduction'];
lemma('scope_fermat_basic',[],[],conj(...selected.map(n=>{const e=entries.get(n);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))})),pack(...selected.map(n=>use(n))));
const proof=request(process.argv[3]??'scope_fermat_basic'),task=['pa',proof[1],'?'];
if(process.argv.includes('--dump')){console.log(JSON.stringify(proof));process.exit(0)}
const worker=prover([]);try{console.log('bytes',JSON.stringify(proof).length);const now=Date.now(),r=process.argv.includes('--trial')?await worker.attempt(task,proof[2]):await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({claim,goal,path,reason})=>({claim,goal,path,reason}))));process.exitCode=1}else{if(r.kernel)saveResult(r,resolve(process.argv[2]));console.log('accepted',Date.now()-now,r.kernel)}}finally{await worker.close()}
