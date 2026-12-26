import '../tools/proofs.mjs'
import {entries,request,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,replace} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,posSucc,posPred,posMul} from '../tools/order.mjs'
import {division as D,remainder as R,quotient as Q,modEq as M,coprime as C,gcd as G} from '../tools/graphs.mjs'
import {divides as dvd,either,prime as Pr} from '../tools/sequence.mjs'
import {pos,iff,forward,reverse,factor} from '../tools/divisibility.mjs'
import {mulDivides,scaleDvd,unscaleDvd} from '../tools/scaling.mjs'
import {ga,gb,intoG,commonOne,dividesThrough,dvdZero} from '../tools/euclid.mjs'
import {mulCancel} from '../tools/mod-cancel.mjs'
import {strongInduction,withPrime} from '../tools/prime-divisors.mjs'
import {primeNu,primeSplit} from '../tools/prime.mjs'
import {openR} from '../tools/division.mjs'
import {mtrans,msym,changeM} from '../tools/modular.mjs'
import {residuesEqual} from '../tools/mod-order.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {resolve} from 'node:path'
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

const [dp,dn]=vars('paramPositive paramNegative')
const NS=(dp,dn)=>{const j=v('squareRoot');return all(j,neg(eq(dp,add(dn,sq(j)))))}
const NSnat=d=>{const j=v('natSquareRoot');return all(j,neg(eq(d,sq(j))))}
const N=(dp,dn,a,b)=>eq(add(sq(a),mul(dn,sq(b))),mul(dp,sq(b)))
const Norm0=N(dp,dn,a,b),Z0=and(eq(a,0),eq(b,0))
const nsAt=(dp,dn,k)=>{const j=v('witnessRoot');return spec(j,neg(eq(dp,add(dn,sq(j)))),k)}
const zeroB=both(apply('pt_sq_zero',[a],[via(add(sq(a),mul(dn,sq(b))),rw(b,0,'hyp','ring'),mul(dp,sq(b)),'hyp',rw(b,0,'hyp','ring'))]),'hyp')
const dnSq=mul(dn,sq(b)),LHS=add(sq(a),dnSq)
const posDn0=have(eq(LHS,0),via(mul(dp,sq(b)),'hyp',rw(dp,0,'hyp','ring')),
 have(eq(dnSq,0),eqLE(dnSq,0,trans(dnSq,LHS,0,witness(sq(a),'ring'),fromEq(LHS,0,'hyp')),zero(dnSq)),
 have(eq(dn,0),['dne',intro(mp(eq(0,dnSq),ne(0,dnSq,posMul(dn,sq(b),pos(dn),posMul(b,b,pos(b),pos(b)))),sym()))],
 absurd(mp(eq(dp,add(dn,sq(0))),nsAt(dp,dn,0),via(0,'hyp',rw(dn,0,'hyp','ring')))))))
const dnZero=['dne',intro(mp(eq(0,mul(dp,dn)),ne(0,mul(dp,dn),posMul(dp,dn,pos(dp),pos(dn))),sym()))]
const normEq=eq(sq(a),mul(dp,sq(b)))
const normEqProof=via(LHS,rw(dn,0,'hyp','ring'),'hyp')
const dvdBsq=witness(dp,via(mul(dp,sq(b)),'ring',sym()))
const dvdB=mp(dvd(sq(b),sq(a)),use('pt_square_dvd_cancel',b,a),dvdBsq)
const dpSquare=mulCancel(dp,sq(k),sq(b),via(sq(a),sym(),sq(mul(b,k)),rw(a,mul(b,k),sym(),'ring'),'ring'),apply('pt_sq_nz',[b]))
const dpPos=have(eq(dn,0),dnZero,have(normEq,normEqProof,factor(b,a,k,have(eq(dp,sq(k)),dpSquare,
 absurd(mp(eq(dp,add(dn,sq(k))),nsAt(dp,dn,k),via(sq(k),'hyp',rw(dn,0,'hyp','ring'))))),dvdB)))
lemma('quad_nonsquare_norm_zero',[dp,dn,a,b],[eq(mul(dp,dn),0),NS(dp,dn),Norm0],Z0,cases(Z0,eq(b,0),zeroB,cases(Z0,eq(dp,0),posDn0,dpPos)))
const zeroBack=unpack([eq(a,0),eq(b,0)],'hyp',rw(a,0,'hyp',rw(b,0,'hyp','ring')))
lemma('quad_nonsquare_norm_iff',[dp,dn,a,b],[eq(mul(dp,dn),0),NS(dp,dn)],iff(Norm0,Z0),both(intro(apply('quad_nonsquare_norm_zero',[dp,dn,a,b])),intro(zeroBack)))
const nsLift=d=>{const k=v('natRoot'),j=v('natRootBinder');return gen(k,intro(mp(eq(d,sq(k)),spec(j,neg(eq(d,sq(j))),k),via(add(0,sq(k)),'hyp','ring'))))}
const natEq=eq(sq(a),mul(d,sq(b)))
lemma('quad_nonsquare_nat_zero',[d,a,b],[NSnat(d),natEq],Z0,apply('quad_nonsquare_norm_zero',[d,0,a,b],['ring',nsLift(d),via(sq(a),'ring','hyp')]))
const notSucc=mp(eq(s(a),0),intro(conflict(0,s(a),posSucc(a),fromEq(s(a),0,'hyp'))),left(eq(s(b),0),apply('quad_nonsquare_nat_zero',[d,s(a),s(b)])))
lemma('quad_nonsquare_nat_no_positive',[d,a,b],[NSnat(d)],neg(eq(sq(s(a)),mul(d,sq(s(b))))),intro(notSucc))
const npos=pos(d,intro(mp(eq(d,sq(0)),spec(k,neg(eq(d,sq(k))),0),via(0,'hyp','ring'))))
lemma('quad_nonsquare_nat_pos',[d],[NSnat(d)],lt(0,d),npos)
const code=()=>vars('p n'),CA=code(),CB=code(),CC=code(),CE=code()
const [pa,na]=CA,[pb,nb]=CB
const znorm=([p,n])=>eq(mul(p,n),0),mag=([p,n])=>add(p,n)
const addC=([p,n],[q,m])=>[add(p,q),add(n,m)],mulC=([p,n],[q,m])=>[add(mul(p,q),mul(n,m)),add(mul(n,q),mul(p,m))]
const zsum=(A,B)=>eq(add(A[0],B[0]),add(A[1],B[1]))
lemma('quad_dom_normal_split',CA,[znorm(CA)],either(eq(pa,0),eq(na,0)),intro(cases(eq(na,0),eq(pa,0),absurd(mp(eq(pa,0),'hyp')),['dne',intro(mp(eq(0,mul(pa,na)),ne(0,mul(pa,na),posMul(pa,na,pos(pa),pos(na))),sym()))])))
const ppNormal=mul(mul(pa,na),add(sq(pb),sq(nb))),nnNormal=mul(mul(pb,nb),add(sq(pa),sq(na)))
lemma('quad_dom_normal_mul',[...CA,...CB],[znorm(CA),znorm(CB)],znorm(mulC(CA,CB)),via(add(ppNormal,nnNormal),'ring',rw(mul(pa,na),0,'hyp',rw(mul(pb,nb),0,'hyp','ring'))))
const [aa,bb]=vars('aa bb')
const zeroLeA=convert(aa,0,add(aa,0),add(aa,bb),plus(aa,aa,0,bb,refl(aa),zero(bb)),'ring','hyp')
const zeroLeB=convert(bb,0,add(0,bb),add(aa,bb),plus(0,aa,bb,bb,zero(aa),refl(bb)),'ring','hyp')
lemma('quad_dom_sum_zero',[aa,bb],[eq(add(aa,bb),0)],and(eq(aa,0),eq(bb,0)),both(eqLE(aa,0,zeroLeA,zero(aa)),eqLE(bb,0,zeroLeB,zero(bb))))
const magGoal=eq(mag(CA),mag(CB))
const branch=(a,b)=>{
 const AZ=a?pa:na, BZ=b?pb:nb, fA=t=>a?[t,na]:[pa,t],fB=t=>b?[t,nb]:[pb,t],A=fA(0),B=fB(0)
 const raw=zsum(A,B),proof=change(t=>zsum(A,fB(t)),BZ,0,'hyp',change(t=>zsum(fA(t),CB),AZ,0,'hyp','hyp'))
 const x=a?na:pa,y=b?nb:pb
 let p
 if(a===b){
  const z=eq(add(x,y),0),zproof=a?sym(via(add(0,0),'ring','hyp')):via(add(0,0),'hyp','ring')
  p=have(z,zproof,unpack([eq(x,0),eq(y,0)],apply('quad_dom_sum_zero',[x,y]),rw(x,0,'hyp',rw(y,0,'hyp','ring'))))
 }else{
  // For mixed signs the balanced zero equation gives the magnitude equality directly.
  p=a?via(add(A[1],B[1]),'ring',add(A[0],B[0]),sym(),'ring'):via(add(A[0],B[0]),'ring',add(A[1],B[1]),'hyp','ring')
 }
 return have(raw,proof,change(t=>eq(mag(fA(t)),mag(CB)),0,AZ,sym(),change(t=>eq(mag(A),mag(fB(t))),0,BZ,sym(),p)))
}
const splitB=(a)=>have(either(eq(pb,0),eq(nb,0)),apply('quad_dom_normal_split',CB),cases(magGoal,eq(pb,0),branch(a,true),have(eq(nb,0),mp(neg(eq(pb,0)),'hyp','hyp'),branch(a,false))))
lemma('quad_dom_zero_add_mag',[...CA,...CB],[znorm(CA),znorm(CB),zsum(CA,CB)],magGoal,
 have(either(eq(pa,0),eq(na,0)),apply('quad_dom_normal_split',CA),cases(magGoal,eq(pa,0),splitB(true),have(eq(na,0),mp(neg(eq(pa,0)),'hyp','hyp'),splitB(false)))))
const Dcode=[d,0],reX=mulC(CA,CC),reY=mulC(mulC(Dcode,CB),CE),imX=mulC(CA,CE),imY=mulC(CB,CC)
const ma=mag(CA),mb=mag(CB),mc=mag(CC),me=mag(CE)
const nmul=(A,B,n1='hyp',n2='hyp')=>apply('quad_dom_normal_mul',[...A,...B],[n1,n2])
const db=mulC(Dcode,CB),nDB=nmul(Dcode,CB,'ring')
const reMag=eq(mul(ma,mc),mul(mul(d,mb),me)),imMag=eq(mul(ma,me),mul(mb,mc))
const pre=[znorm(CA),znorm(CB),znorm(CC),znorm(CE),zsum(reX,reY),zsum(imX,imY)]
const rproof=via(mag(reX),'ring',mag(reY),apply('quad_dom_zero_add_mag',[...reX,...reY],[nmul(CA,CC),nmul(db,CE,nDB),'hyp']),'ring')
const iproof=via(mag(imX),'ring',mag(imY),apply('quad_dom_zero_add_mag',[...imX,...imY],[nmul(CA,CE),nmul(CB,CC),'hyp']),'ring')
lemma('quad_dom_product_mag',[d,...CA,...CB,...CC,...CE],pre,and(reMag,imMag),both(rproof,iproof))
const [A,B,Cc,E]=vars('A B C E')
const mr=eq(mul(A,Cc),mul(mul(d,B),E)),mi=eq(mul(A,E),mul(B,Cc))
const sA=sq(A),sDB=mul(d,sq(B))
const one=via(mul(A,mul(A,Cc)),'ring',mul(A,mul(mul(d,B),E)),rw(mul(A,Cc),mul(mul(d,B),E),'hyp','ring'),
 mul(mul(d,B),mul(A,E)),'ring',mul(mul(d,B),mul(B,Cc)),rw(mul(A,E),mul(B,Cc),'hyp','ring'),'ring')
const two=via(mul(A,mul(A,E)),'ring',mul(A,mul(B,Cc)),rw(mul(A,E),mul(B,Cc),'hyp','ring'),
 mul(B,mul(A,Cc)),'ring',mul(B,mul(mul(d,B),E)),rw(mul(A,Cc),mul(mul(d,B),E),'hyp','ring'),'ring')
const firstZero=and(eq(A,0),eq(B,0)),secondZero=and(eq(Cc,0),eq(E,0))
const squareC=mulCancel(sA,sDB,Cc,one),squareE=mulCancel(sA,sDB,E,two)
const contraC=['dne',intro(mp(firstZero,'hyp',apply('quad_nonsquare_nat_zero',[d,A,B],['hyp',squareC])))]
const contraE=['dne',intro(mp(firstZero,'hyp',apply('quad_nonsquare_nat_zero',[d,A,B],['hyp',squareE])))]
lemma('quad_dom_mag_zero',[d,A,B,Cc,E],[NSnat(d),mr,mi],either(firstZero,secondZero),intro(both(contraC,contraE)))
const target=either(and(eq(ma,0),eq(mb,0)),and(eq(mc,0),eq(me,0)))
lemma('scope_zsqrtd_domain',[d,...CA,...CB,...CC,...CE],[NSnat(d),...pre],target,
 unpack([reMag,imMag],apply('quad_dom_product_mag',[d,...CA,...CB,...CC,...CE]),apply('quad_dom_mag_zero',[d,ma,mb,mc,me])))

{
const [c,d,x,y,z,w,n,a,b]=vars('c d x y z w n a b');const sq=t=>mul(t,t),sc=(a,x)=>mul(mul(a,x),x),mix=(a,x,z)=>mul(a,mul(x,z));
const xy=le(sc(c,x),sc(d,y)),zw=le(sc(c,z),sc(d,w));
const cs=(c,a,b,p)=>times(mul(c,a),mul(c,b),a,b,times(c,c,a,b,refl(c),p),p);
lemma('quad_sqle_of_le',[c,d,x,y,z,w],[le(z,x),le(y,w),xy],zw,trans(sc(c,z),sc(c,x),sc(d,w),cs(c,z,x,'hyp'),trans(sc(c,x),sc(d,y),sc(d,w),'hyp',cs(d,y,w,'hyp'))));
lemma('quad_sq_cancel',[a,b],[le(sq(a),sq(b))],le(a,b),notLt(b,a,intro(conflict(sq(b),sq(a),ltLe(sq(b),sq(s(b)),sq(a),use('square_succ_strict',b),times(s(b),a,s(b),a,'hyp','hyp')),'hyp'))));
const mixed=apply('quad_sq_cancel',[mix(c,x,z),mix(d,y,w)],[convert(sq(mix(c,x,z)),sq(mix(d,y,w)),mul(sc(c,x),sc(c,z)),mul(sc(d,y),sc(d,w)),times(sc(c,x),sc(d,y),sc(c,z),sc(d,w),'hyp','hyp'))]);
lemma('quad_sqle_mixed',[c,d,x,y,z,w],[xy,zw],le(mix(c,x,z),mix(d,y,w)),mixed);
const L=(c,x,z)=>add(add(sc(c,x),sc(c,z)),mul(2,mix(c,x,z)));
const aligned=plus(add(sc(c,x),sc(c,z)),add(sc(d,y),sc(d,w)),mul(2,mix(c,x,z)),mul(2,mix(d,y,w)),plus(sc(c,x),sc(d,y),sc(c,z),sc(d,w),'hyp','hyp'),times(2,2,mix(c,x,z),mix(d,y,w),refl(2),apply('quad_sqle_mixed',[c,d,x,y,z,w])));
lemma('quad_sqle_add',[c,d,x,y,z,w],[xy,zw],le(sc(c,add(x,z)),sc(d,add(y,w))),convert(sc(c,add(x,z)),sc(d,add(y,w)),L(c,x,z),L(d,y,w),aligned));
lemma('quad_sqle_smul',[c,d,x,y,n],[xy],le(sc(c,mul(n,x)),sc(d,mul(n,y))),convert(sc(c,mul(n,x)),sc(d,mul(n,y)),mul(sq(n),sc(c,x)),mul(sq(n),sc(d,y)),times(sq(n),sq(n),sc(c,x),sc(d,y),refl(sq(n)),'hyp')));
const revXY=le(sc(d,y),sc(c,x)),hsum=le(sc(c,add(x,z)),sc(d,add(y,w)));
const weaker=weaken(sc(d,w),sc(c,z));
const mixrev=apply('quad_sqle_mixed',[d,c,y,x,w,z],['hyp',weaker]);
const strictSum=plusLt(sc(d,w),sc(c,z),sc(d,y),sc(c,x),'hyp','hyp');
const fullStrict=plusLt(add(sc(d,w),sc(d,y)),add(sc(c,z),sc(c,x)),mul(2,mix(d,y,w)),mul(2,mix(c,x,z)),strictSum,times(2,2,mix(d,y,w),mix(c,x,z),refl(2),mixrev));
const strictConverted=convert(s(sc(d,add(y,w))),sc(c,add(x,z)),s(add(add(sc(d,w),sc(d,y)),mul(2,mix(d,y,w)))),add(add(sc(c,z),sc(c,x)),mul(2,mix(c,x,z))),fullStrict);
lemma('quad_sqle_cancel',[c,d,x,y,z,w],[revXY,hsum],zw,notLt(sc(d,w),sc(c,z),intro(conflict(sc(d,add(y,w)),sc(c,add(x,z)),strictConverted,'hyp'))));
const code=()=>vars('p n'),R=code(),I=code(),[rp,rn]=R,[ip,in_]=I,[p,q,u,vv]=vars('p q u v')
const normal=([p,n])=>eq(mul(p,n),0),bal=([p,n],[u,v])=>eq(add(p,v),add(n,u))
const S=(a,c,b,d)=>le(sc(c,a),sc(d,b))
const parts=(d,[p,n],[q,m])=>[either(eq(n,0),eq(m,0)),imp(neg(eq(n,0)),S(n,1,q,d)),imp(neg(eq(m,0)),S(m,d,p,1))]
const NN=(d,A,B)=>conj(...parts(d,A,B))
lemma('qadd_normal_split',[p,q],[normal([p,q])],either(eq(p,0),eq(q,0)),intro(cases(eq(q,0),eq(p,0),absurd(mp(eq(p,0),'hyp')),['dne',intro(mp(eq(0,mul(p,q)),ne(0,mul(p,q),posMul(p,q,pos(p),pos(q))),sym()))])))
lemma('qadd_normal_neg',[p,q],[normal([p,q]),neg(eq(q,0))],eq(p,0),['dne',intro(mp(eq(q,0),'hyp',mp(neg(eq(p,0)),apply('qadd_normal_split',[p,q]),'hyp')))])
const nzPos=(A,h='hyp')=>apply('qadd_normal_neg',A,['hyp',h])
lemma('qadd_read_neg',[p,q,u,vv],[bal([p,q],[u,vv]),eq(u,0)],eq(q,add(p,vv)),via(add(q,0),'ring',sym(change(t=>eq(add(p,vv),add(q,t)),u,0,'hyp','hyp'))))
lemma('qadd_read_pos',[p,q,u,vv],[bal([p,q],[u,vv]),eq(vv,0)],eq(p,add(q,u)),via(add(p,0),'ring',change(t=>eq(add(p,t),add(q,u)),vv,0,'hyp','hyp')))
const mPrem=[S(y,d,x,1),S(z,1,w,d),normal(R),normal(I),bal([x,z],R),bal([w,y],I)]
const reEq=eq(z,add(x,rn)), imEq=eq(y,add(w,in_))
const pStrict=convert(s(x),z,add(x,1),add(x,rn),plus(x,x,1,rn,refl(x),pos(rn)),'ring',sym())
const zStrict=ltLe(sq(x),sq(s(x)),sq(z),use('square_succ_strict',x),times(s(x),z,s(x),z,pStrict,pStrict))
const wLe=convert(w,y,add(w,0),add(w,in_),plus(w,w,0,in_,refl(w),zero(in_)),'ring',sym())
const other=trans(sq(z),sc(d,w),sq(x),convert(sq(z),sc(d,w),sc(1,z),sc(d,w),'hyp'),trans(sc(d,w),sc(d,y),sq(x),times(mul(d,w),mul(d,y),w,y,times(d,d,w,y,refl(d),wLe),wLe),convert(sc(d,y),sq(x),sc(d,y),sc(1,x),'hyp')))
lemma('qadd_mixed_contra',[d,x,y,z,w,rn,in_],[S(y,d,x,1),S(z,1,w,d),reEq,imEq,neg(eq(rn,0))],'bot',conflict(sq(x),sq(z),zStrict,other))
const reRead=apply('qadd_read_neg',[x,z,rp,rn]),imRead=apply('qadd_read_neg',[w,y,ip,in_])
const rePos=apply('qadd_read_pos',[x,z,rp,rn]),imPos=apply('qadd_read_pos',[w,y,ip,in_])
const mnz=neg(eq(rn,0)),inz=neg(eq(in_,0)),in0=eq(in_,0),rn0=eq(rn,0),rp0=eq(rp,0),ip0=eq(ip,0)
lemma('qadd_mixed_no_double',[d,x,y,z,w,...R,...I],mPrem.concat([mnz]),in0,
 ['dne',intro(have(rp0,nzPos(R),have(ip0,nzPos(I),have(reEq,reRead,have(imEq,imRead,apply('qadd_mixed_contra',[d,x,y,z,w,rn,in_]))))))])
const args=[d,x,y,z,w,...R,...I]
const noDouble=apply('qadd_mixed_no_double',args)
const outR=S(rn,1,ip,d),outI=S(in_,d,rp,1)
const rProof=intro(have(rp0,nzPos(R),have(in0,noDouble,have(reEq,reRead,have(eq(w,add(y,ip)),imPos,apply('quad_sqle_cancel',[1,d,x,y,rn,ip],['hyp',change(t=>S(add(x,rn),1,t,d),w,add(y,ip),'hyp',change(t=>S(t,1,w,d),z,add(x,rn),'hyp','hyp'))]))))))
const rnZero=['dne',intro(mp(in0,'hyp',noDouble))]
const iProof=intro(have(ip0,nzPos(I),have(rn0,rnZero,have(eq(x,add(z,rp)),rePos,have(imEq,imRead,apply('quad_sqle_cancel',[d,1,w,z,in_,rp],['hyp',change(t=>S(add(w,in_),d,t,1),x,add(z,rp),'hyp',change(t=>S(t,d,x,1),y,add(w,in_),'hyp','hyp'))]))))))
lemma('qadd_mixed_full',args,mPrem,NN(d,R,I),pack(intro(noDouble),rProof,iProof))
// Positive raw coordinates remain nonnegative after signed normalization.
lemma('qadd_one_positive',[p,u,vv],[normal([u,vv]),bal([p,0],[u,vv])],conj(eq(vv,0),eq(u,p)),
 have(eq(vv,0),['dne',intro(have(eq(u,0),nzPos([u,vv]),have(eq(0,add(p,vv)),apply('qadd_read_neg',[p,0,u,vv]),
 conflict(0,vv,pos(vv),convert(vv,0,add(0,vv),add(p,vv),plus(0,p,vv,vv,zero(p),refl(vv)),'ring',sym())))))],both('hyp',via(add(0,u),'ring',sym(apply('qadd_read_pos',[p,0,u,vv]))))))
const qRaw=vars('rawP rawN rawQ'),[P,N,Q]=qRaw
const quadPos=(x,y)=>apply('qadd_one_positive',[x,...y])
const quadrLeft=[normal(R),normal(I),bal([P,N],R),bal([Q,0],I),S(N,1,Q,d)]
const qup=eq(ip,Q)
const nLe=convert(rn,N,add(0,rn),add(P,rn),plus(0,P,rn,rn,zero(P),refl(rn)),'ring',sym())
lemma('qadd_left_quadrant',[d,P,N,Q,...R,...I],quadrLeft,NN(d,R,I),
 unpack([in0,qup],quadPos(Q,I),pack(intro('hyp'),intro(have(rp0,nzPos(R),have(eq(N,add(P,rn)),apply('qadd_read_neg',[P,N,...R]),apply('quad_sqle_of_le',[1,d,N,Q,rn,ip],[nLe,fromEq(Q,ip,sym()),'hyp'])))),intro(absurd(mp(in0,'hyp','hyp'))))))
const quadrRight=[normal(R),normal(I),bal([P,0],R),bal([Q,N],I),S(N,d,P,1)]
const rup=eq(rp,P)
const mLe=convert(in_,N,add(0,in_),add(Q,in_),plus(0,Q,in_,in_,zero(Q),refl(in_)),'ring',sym())
lemma('qadd_right_quadrant',[d,P,N,Q,...R,...I],quadrRight,NN(d,R,I),
 unpack([rn0,rup],quadPos(P,R),pack(intro(absurd(mp(rn0,'hyp','hyp'))),intro(absurd(mp(rn0,'hyp','hyp'))),intro(have(ip0,nzPos(I),have(eq(N,add(Q,in_)),apply('qadd_read_neg',[Q,N,...I]),apply('quad_sqle_of_le',[d,1,N,P,in_,rp],[mLe,fromEq(P,rp,sym()),'hyp'])))))))
lemma('qadd_both_positive',[d,P,Q,...R,...I],[normal(R),normal(I),bal([P,0],R),bal([Q,0],I)],NN(d,R,I),
 unpack([rn0,rup],quadPos(P,R),unpack([in0,qup],quadPos(Q,I),pack(intro('hyp'),intro(absurd(mp(rn0,'hyp','hyp'))),intro(absurd(mp(in0,'hyp','hyp')))))))
const AA=([a,b])=>[ [0,a],[b,0] ],BB=([a,b])=>[ [a,0],[0,b] ],PP=([a,b])=>[ [a,0],[b,0] ]
const nleft=NN(d,...AA([x,y])),nright=NN(d,...BB([x,y]))
lemma('qadd_extract_left',[d,x,y],[nleft],S(x,1,y,d),
 unpack(parts(d,...AA([x,y])),'hyp',cases(S(x,1,y,d),eq(x,0),rw(x,0,'hyp',change(t=>le(t,sc(d,y)),0,sc(1,0),'ring',zero(sc(d,y)))),mp(neg(eq(x,0)),'hyp','hyp'))))
lemma('qadd_extract_right',[d,x,y],[nright],S(y,d,x,1),
 unpack(parts(d,...BB([x,y])),'hyp',cases(S(y,d,x,1),eq(y,0),rw(y,0,'hyp',change(t=>le(t,sc(1,x)),0,sc(d,0),'ring',zero(sc(1,x)))),mp(neg(eq(y,0)),'hyp','hyp'))))
const addC=([p,n],[q,m])=>[add(p,q),add(n,m)]
const typ={P:PP,L:AA,R:BB}
const allargs=[d,x,y,z,w,...R,...I]
const moveBal=(raw,simple,out)=>change(t=>bal([simple[0],t],out),raw[1],simple[1],'ring',change(t=>bal([t,raw[1]],out),raw[0],simple[0],'ring','hyp'))
const addBound=(left,right)=>left===0?convert(right,add(left,right),add(0,right),add(left,right),plus(0,left,right,right,zero(left),refl(right))):convert(left,add(left,right),add(left,0),add(left,right),plus(left,left,0,right,refl(left),zero(right)))
const addLeLeft=(a,b)=>convert(a,add(a,b),add(a,0),add(a,b),plus(a,a,0,b,refl(a),zero(b)))
const addLeRight=(a,b)=>convert(b,add(a,b),add(0,b),add(a,b),plus(0,a,b,b,zero(a),refl(b)))
const lx=apply('qadd_extract_left',[d,x,y]),lz=apply('qadd_extract_left',[d,z,w]),rx=apply('qadd_extract_right',[d,x,y]),rz=apply('qadd_extract_right',[d,z,w])
for(const a of ['P','L','R']) for(const b of ['P','L','R']){
 const [X,Y]=typ[a]([x,y]),[Z,W]=typ[b]([z,w]),rawR=addC(X,Z),rawI=addC(Y,W)
 const prem=[NN(d,X,Y),NN(d,Z,W),normal(R),normal(I),bal(rawR,R),bal(rawI,I)]
 const useCase=(name,args,rr,ii,extra=[])=>apply(name,args,['hyp','hyp',moveBal(rawR,rr,R),moveBal(rawI,ii,I),...extra])
 const sumX=add(x,z),sumY=add(y,w)
 let proof
 switch(a+b){
 case 'PP':proof=useCase('qadd_both_positive',[d,sumX,sumY,...R,...I],[sumX,0],[sumY,0]);break
 case 'PL':proof=useCase('qadd_left_quadrant',[d,x,z,sumY,...R,...I],[x,z],[sumY,0],[apply('quad_sqle_of_le',[1,d,z,w,z,sumY],[refl(z),addLeRight(y,w),lz])]);break
 case 'LP':proof=useCase('qadd_left_quadrant',[d,z,x,sumY,...R,...I],[z,x],[sumY,0],[apply('quad_sqle_of_le',[1,d,x,y,x,sumY],[refl(x),addLeLeft(y,w),lx])]);break
 case 'LL':proof=useCase('qadd_left_quadrant',[d,0,sumX,sumY,...R,...I],[0,sumX],[sumY,0],[apply('quad_sqle_add',[1,d,x,y,z,w],[lx,lz])]);break
 case 'PR':proof=useCase('qadd_right_quadrant',[d,sumX,w,y,...R,...I],[sumX,0],[y,w],[apply('quad_sqle_of_le',[d,1,w,z,w,sumX],[refl(w),addLeRight(x,z),rz])]);break
 case 'RP':proof=useCase('qadd_right_quadrant',[d,sumX,y,w,...R,...I],[sumX,0],[w,y],[apply('quad_sqle_of_le',[d,1,y,x,y,sumX],[refl(y),addLeLeft(x,z),rx])]);break
 case 'RR':proof=useCase('qadd_right_quadrant',[d,sumX,sumY,0,...R,...I],[sumX,0],[0,sumY],[apply('quad_sqle_add',[d,1,y,x,w,z],[rx,rz])]);break
 case 'RL':proof=apply('qadd_mixed_full',[d,x,y,z,w,...R,...I],[rx,lz,'hyp','hyp',moveBal(rawR,[x,z],R),moveBal(rawI,[w,y],I)]);break
 case 'LR':proof=apply('qadd_mixed_full',[d,z,w,x,y,...R,...I],[rz,lx,'hyp','hyp',moveBal(rawR,[z,x],R),moveBal(rawI,[y,w],I)]);break
 }
 lemma('qadd_case_'+(a+b).toLowerCase(),allargs,prem,NN(d,R,I),proof)
}
const H=code(),J=code(),K=code(),LC=code()
const inputPrem=[normal(H),normal(J),normal(K),normal(LC),NN(d,H,J),NN(d,K,LC),normal(R),normal(I),bal(addC(H,K),R),bal(addC(J,LC),I)]
const cate=(kind,X,Y)=>kind==='P'?{vals:[X[0],Y[0]],zs:[X[1],Y[1]]}:kind==='L'?{vals:[X[1],Y[0]],zs:[X[0],Y[1]]}:{vals:[X[0],Y[1]],zs:[X[1],Y[0]]}
const subZero=(formula,zs)=>{
 let map=new Map(),proof='hyp'
 for(const z of zs){const before=new Map(map);proof=change(t=>replace(formula,new Map([...before,[z,t]])),z,0,'hyp',proof);map.set(z,0)}
 return [replace(formula,map),proof]
}
const applyCase=(a,b)=>{
 const f=cate(a,H,J),g=cate(b,K,LC),zs=[...f.zs,...g.zs]
 let proof=apply('qadd_case_'+(a+b).toLowerCase(),[d,...f.vals,...g.vals,...R,...I])
 for(const h of [NN(d,H,J),NN(d,K,LC),bal(addC(H,K),R),bal(addC(J,LC),I)].reverse()){const [formula,prf]=subZero(h,zs);proof=have(formula,prf,proof)}
 return proof
}
const splitCat=(X,Y,k)=>{
 const [xp,xn]=X,[yp,yn]=Y
 return cases(NN(d,R,I),eq(xn,0),
 cases(NN(d,R,I),eq(yn,0),k('P'),have(eq(yp,0),nzPos(Y),k('R'))),
 have(eq(yn,0),mp(neg(eq(xn,0)),left(conj(...parts(d,X,Y).slice(1))),'hyp'),have(eq(xp,0),nzPos(X),k('L'))))
}
lemma('qadd_full',[d,...H,...J,...K,...LC,...R,...I],inputPrem,NN(d,R,I),splitCat(H,J,a=>splitCat(K,LC,b=>applyCase(a,b))))

{
const [a,b,c,d,k,l,x,y,z,w]=vars('a b c d k l x y z w');
const cross=(a,b,c,d)=>add(mul(a,d),mul(b,c)),parallel=(a,b,c,d)=>add(mul(a,c),mul(b,d));
lemma('quad_sqle_cross',[a,b,c,d],[le(a,b),le(c,d)],le(cross(a,b,c,d),parallel(a,b,c,d)),gap(k,a,b,gap(l,c,d,witness(mul(k,l),rw(b,add(a,k),sym(),rw(d,add(c,l),sym()))))));
const sc=(a,x)=>mul(mul(a,x),x),L=add(mul(x,w),mul(y,z)),R=add(mul(x,z),mul(mul(d,y),w));const A=sc(1,x),B=sc(d,y),C=sc(1,z),D=sc(d,w),P=sc(1,R),Q=sc(d,L),X=cross(A,B,C,D),Y=parallel(A,B,C,D);
const crossBound=(a,b,c,d)=>apply('quad_sqle_cross',[a,b,c,d]);
const same=(A1,B1,C1,D1)=>cancel(Q,P,X,convert(add(Q,X),add(P,X),add(cross(A1,B1,C1,D1),Q),add(parallel(A1,B1,C1,D1),Q),plus(cross(A1,B1,C1,D1),parallel(A1,B1,C1,D1),Q,Q,crossBound(A1,B1,C1,D1),refl(Q))));
const mixed=(A1,B1,C1,D1)=>cancel(P,Q,Y,convert(add(P,Y),add(Q,Y),add(cross(A1,B1,C1,D1),P),add(parallel(A1,B1,C1,D1),P),plus(cross(A1,B1,C1,D1),parallel(A1,B1,C1,D1),P,P,crossBound(A1,B1,C1,D1),refl(P))));
const vs=[d,x,y,z,w];lemma('quad_sqlemul_0',vs,[le(A,B),le(C,D)],le(Q,P),same(A,B,C,D));lemma('quad_sqlemul_1',vs,[le(A,B),le(D,C)],le(P,Q),mixed(A,B,D,C));lemma('quad_sqlemul_2',vs,[le(B,A),le(C,D)],le(P,Q),mixed(B,A,C,D));lemma('quad_sqlemul_3',vs,[le(B,A),le(D,C)],le(Q,P),same(B,A,D,C));

}
const scale=(n,[p,q])=>[mul(n,p),mul(n,q)]
const CA=code(),CB=code(),[ca,cn]=CA,[cb,cm]=CB
const N0=NN(d,CA,CB), scaledN=NN(d,scale(n,CA),scale(n,CB))
const factorNZ=(n,z)=>intro(mp(eq(mul(n,z),0),'hyp',rw(z,0,'hyp','ring')))
const scFirst=intro(have(neg(eq(cn,0)),factorNZ(n,cn),rw(cm,0,mp(neg(eq(cn,0)),'hyp','hyp'),'ring')))
const scLeft=intro(have(neg(eq(cn,0)),factorNZ(n,cn),apply('quad_sqle_smul',[1,d,cn,cb,n],[mp(neg(eq(cn,0)),'hyp','hyp')])))
const scRight=intro(have(neg(eq(cm,0)),factorNZ(n,cm),apply('quad_sqle_smul',[d,1,cm,ca,n],[mp(neg(eq(cm,0)),'hyp','hyp')])))
lemma('qmul_scalar_raw',[d,n,...CA,...CB],[N0],scaledN,unpack(parts(d,CA,CB),'hyp',pack(scFirst,scLeft,scRight)))
lemma('qmul_scaled_normal',[n,...CA],[normal(CA)],normal(scale(n,CA)),via(mul(mul(n,n),mul(ca,cn)),'ring',rw(mul(ca,cn),0,'hyp','ring')))
const sqrtN=NN(d,scale(d,CB),CA)
const sqrFirst=intro(have(neg(eq(cm,0)),factorNZ(d,cm),['dne',intro(mp(eq(cm,0),'hyp',mp(neg(eq(cn,0)),'hyp','hyp')))]))
const sqrLeft=intro(have(neg(eq(cm,0)),factorNZ(d,cm),convert(sc(1,mul(d,cm)),sc(d,ca),mul(d,sc(d,cm)),mul(d,sc(1,ca)),times(d,d,sc(d,cm),sc(1,ca),refl(d),mp(neg(eq(cm,0)),'hyp','hyp')))))
const sqrRight=intro(convert(sc(d,cn),sc(1,mul(d,cb)),mul(d,sc(1,cn)),mul(d,sc(d,cb)),times(d,d,sc(1,cn),sc(d,cb),refl(d),mp(neg(eq(cn,0)),'hyp','hyp'))))
lemma('qmul_sqrt_raw',[d,...CA,...CB],[N0],sqrtN,unpack(parts(d,CA,CB),'hyp',pack(sqrFirst,sqrLeft,sqrRight)))
const rawMulC=([p,n],[q,m])=>[add(mul(p,q),mul(n,m)),add(mul(n,q),mul(p,m))]
const prodC=(d,A,B,U,V)=>[addC(rawMulC(A,U),rawMulC(rawMulC([d,0],B),V)),addC(rawMulC(A,V),rawMulC(B,U))]
const prod=prodC(d,[x,0],[y,0],CA,CB)
const xpA=scale(x,CA),xpB=scale(x,CB),ypA=scale(y,scale(d,CB)),ypB=scale(y,CA)
const normScale=(n,A,h='hyp')=>apply('qmul_scaled_normal',[n,...A],[h])
const nnScale=(n,A,B,h='hyp')=>apply('qmul_scalar_raw',[d,n,...A,...B],[h])
const sqrtProof=apply('qmul_sqrt_raw',[d,...CA,...CB])
lemma('qmul_positive_left',[d,x,y,...CA,...CB,...R,...I],
 [normal(CA),normal(CB),N0,normal(R),normal(I),bal(prod[0],R),bal(prod[1],I)],NN(d,R,I),
 apply('qadd_full',[d,...xpA,...xpB,...ypA,...ypB,...R,...I],[
 normScale(x,CA),normScale(x,CB),normScale(y,scale(d,CB),normScale(d,CB)),normScale(y,CA),
 nnScale(x,CA,CB),nnScale(y,scale(d,CB),CA,sqrtProof),'hyp','hyp',
 moveBal(prod[0],addC(xpA,ypA),R),moveBal(prod[1],addC(xpB,ypB),I)]))
const rmag=add(mul(x,z),mul(mul(d,y),w)),imag=add(mul(x,w),mul(y,z))
const margs=[d,x,y,z,w,...R,...I]
for(const a of ['L','R']) for(const b of ['L','R']){
 const [X,Y]=typ[a]([x,y]),[Z,W]=typ[b]([z,w]),pr=prodC(d,X,Y,Z,W)
 const prem=[NN(d,X,Y),NN(d,Z,W),normal(R),normal(I),bal(pr[0],R),bal(pr[1],I)]
 const h1=a==='L'?lx:rx,h2=b==='L'?lz:rz
 const index=(a==='L'?0:2)+(b==='L'?0:1),ineq=apply('quad_sqlemul_'+index,[d,x,y,z,w],[h1,h2])
 let proof
 if(a===b)proof=apply('qadd_right_quadrant',[d,rmag,imag,0,...R,...I],['hyp','hyp',moveBal(pr[0],[rmag,0],R),moveBal(pr[1],[0,imag],I),ineq])
 else proof=apply('qadd_left_quadrant',[d,0,rmag,imag,...R,...I],['hyp','hyp',moveBal(pr[0],[0,rmag],R),moveBal(pr[1],[imag,0],I),ineq])
 lemma('qmul_case_'+(a+b).toLowerCase(),margs,prem,NN(d,R,I),proof)
}
const fullProd=prodC(d,H,J,K,LC)
const fullPrem=[normal(H),normal(J),normal(K),normal(LC),NN(d,H,J),NN(d,K,LC),normal(R),normal(I),bal(fullProd[0],R),bal(fullProd[1],I)]
const applyMulCase=(a,b)=>{
 const f=cate(a,H,J),g=cate(b,K,LC),zs=[...f.zs,...g.zs]
 const [X,Y]=typ[a](f.vals),[Z,W]=typ[b](g.vals),pr=prodC(d,X,Y,Z,W)
 let proof
 if(a==='P'){
  proof=apply('qmul_positive_left',[d,...f.vals,...Z,...W,...R,...I],[
   'hyp','hyp','hyp','hyp','hyp','hyp','hyp'])
 }else if(b==='P'){
  const revProd=prodC(d,Z,W,X,Y)
  proof=apply('qmul_positive_left',[d,...g.vals,...X,...Y,...R,...I],[
   'hyp','hyp','hyp','hyp','hyp',moveBal(pr[0],revProd[0],R),moveBal(pr[1],revProd[1],I)])
 }else proof=apply('qmul_case_'+(a+b).toLowerCase(),[d,...f.vals,...g.vals,...R,...I])
 for(const h of [normal(H),normal(J),normal(K),normal(LC),NN(d,H,J),NN(d,K,LC),bal(fullProd[0],R),bal(fullProd[1],I)].reverse()){
  const [formula,prf]=subZero(h,zs);proof=have(formula,prf,proof)
 }
 return proof
}
lemma('qmul_full',[d,...H,...J,...K,...LC,...R,...I],fullPrem,NN(d,R,I),splitCat(H,J,a=>splitCat(K,LC,b=>applyMulCase(a,b))))

}

{
const [c,d,a,b,ap,an,bp,bn]=vars('c d a b ap an bp bn')
const A=[ap,an],B=[bp,bn],flip=([p,n])=>[n,p],normal=([p,n])=>eq(mul(p,n),0)
const sq=(c,a)=>mul(mul(c,a),a)
const S=(a,c,b,d)=>le(sq(c,a),sq(d,b))
const parts=(c,d,[p,n],[q,m])=>[either(eq(n,0),eq(m,0)),imp(neg(eq(n,0)),S(n,d,q,c)),imp(neg(eq(m,0)),S(m,c,p,d))]
const NN=(c,d,A,B)=>conj(...parts(c,d,A,B))
const nn=NN(c,d,A,B), nnSwap=NN(d,c,B,A),nnNeg=NN(c,d,flip(A),flip(B))
const iff=(a,b)=>['iff',a,b]
const swapOr=(a,b)=>intro(['dne',intro(mp(b,'hyp',mp(neg(a),'hyp','hyp')))])
const swap=(c,d,A,B)=>{const [p,n]=A,[q,m]=B;return unpack(parts(c,d,A,B),'hyp',pack(swapOr(eq(n,0),eq(m,0)),'hyp','hyp'))}
lemma('quad_nonnegg_comm',[c,d,...A,...B],[],iff(nn,nnSwap),both(intro(swap(c,d,A,B)),intro(swap(d,c,B,A))))
const provePP=(c,d,p,q)=>pack(intro(absurd(mp(eq(0,0),'hyp','ring'))),intro(absurd(mp(eq(0,0),'hyp','ring'))),intro(absurd(mp(eq(0,0),'hyp','ring'))))
lemma('quad_nonnegg_positive',[c,d,a,b],[],NN(c,d,[a,0],[b,0]),provePP(c,d,a,b))
const negPos=NN(c,d,[0,a],[b,0]),negLe=S(a,d,b,c)
const negPosForward=unpack(parts(c,d,[0,a],[b,0]),'hyp',cases(negLe,eq(a,0),rw(a,0,'hyp',change(t=>le(t,sq(c,b)),0,sq(d,0),'ring',zero(sq(c,b)))) ,mp(neg(eq(a,0)),'hyp','hyp')))
const negPosReverse=pack(intro('ring'),intro('hyp'),intro(absurd(mp(eq(0,0),'hyp','ring'))))
lemma('quad_nonnegg_neg_pos',[c,d,a,b],[],iff(negPos,negLe),both(intro(negPosForward),intro(negPosReverse)))
const posNeg=NN(c,d,[a,0],[0,b]),posLe=S(b,c,a,d)
const fwd=(P,Q,h)=>left(imp(Q,P),h),rev=(P,Q,h)=>right(imp(P,Q),h)
const Q=NN(d,c,[0,b],[a,0]),leftIff=use('quad_nonnegg_comm',c,d,a,0,0,b),rightIff=use('quad_nonnegg_neg_pos',d,c,b,a)
const posF=mp(Q,fwd(Q,posLe,rightIff),mp(posNeg,fwd(posNeg,Q,leftIff)))
const posR=mp(Q,rev(posNeg,Q,leftIff),mp(posLe,rev(Q,posLe,rightIff)))
lemma('quad_nonnegg_pos_neg',[c,d,a,b],[],iff(posNeg,posLe),both(intro(posF),intro(posR)))
lemma('quad_normal_split',A,[normal(A)],either(eq(ap,0),eq(an,0)),intro(cases(eq(an,0),eq(ap,0),absurd(mp(eq(ap,0),'hyp')),['dne',intro(mp(eq(0,mul(ap,an)),ne(0,mul(ap,an),posMul(ap,an,pos(ap),pos(an))),sym()))])))
// Given graph, one of the three coordinate sign patterns holds. It is the substantive exclusion of both negative.
lemma('quad_nonnegg_cases',[c,d,...A,...B],[nn],either(eq(an,0),eq(bn,0)),left(conj(...parts(c,d,A,B).slice(1))))
// For mixed signs use totality of natural square comparisons.
const totalMixed=(c,d,a,b)=>{
 const L=S(a,d,b,c), R=S(b,c,a,d),N=NN(c,d,[0,a],[b,0]),M=NN(c,d,[a,0],[0,b])
 return intro(mp(R,rev(M,R,use('quad_nonnegg_pos_neg',c,d,a,b)),opposite(sq(d,a),sq(c,b),intro(mp(N,'hyp',mp(L,rev(N,L,use('quad_nonnegg_neg_pos',c,d,a,b))))))))
}
// Formula either(N,M) with both actual signed mixed branches represented.
lemma('quad_nonnegg_mixed_total',[c,d,a,b],[],either(NN(c,d,[0,a],[b,0]),NN(c,d,[a,0],[0,b])),totalMixed(c,d,a,b))
const total= either(nn,nnNeg)
const normalizeCase=(alpha,beta,prf)=>{
 const A1=alpha? [0,an]:[ap,0],B1=beta?[0,bn]:[bp,0]
 const az=alpha?ap:an,bz=beta?bp:bn
 const fA=t=>alpha?[t,an]:[ap,t],fB=t=>beta?[t,bn]:[bp,t]
 const N1=NN(c,d,A1,B1)
 return have(neg(N1),change(t=>neg(NN(c,d,A1,fB(t))),bz,0,'hyp',change(t=>neg(NN(c,d,fA(t),B)),az,0,'hyp','hyp')),
 change(t=>NN(c,d,flip(fA(t)),flip(B)),0,az,sym(),change(t=>NN(c,d,flip(A1),flip(fB(t))),0,bz,sym(),prf)))
}
const pp=normalizeCase(false,false,absurd(mp(NN(c,d,[ap,0],[bp,0]),'hyp',use('quad_nonnegg_positive',c,d,ap,bp))))
const nncase=normalizeCase(true,true,use('quad_nonnegg_positive',c,d,an,bn))
const mixed=(ap0,bp0)=>{
 if(ap0) return normalizeCase(true,false,mp(neg(NN(c,d,[0,an],[bp,0])),use('quad_nonnegg_mixed_total',c,d,an,bp)))
 const N=NN(c,d,[ap,0],[0,bn]),M=NN(c,d,[0,ap],[bn,0]),L=S(bn,c,ap,d),R=S(ap,d,bn,c)
 return normalizeCase(false,true,mp(R,rev(M,R,use('quad_nonnegg_neg_pos',c,d,ap,bn)),opposite(sq(c,bn),sq(d,ap),intro(mp(N,'hyp',mp(L,rev(N,L,use('quad_nonnegg_pos_neg',c,d,ap,bn))))))))
}
const nzB=apply('quad_normal_split',B)
const totalBody=intro(have(either(eq(ap,0),eq(an,0)),apply('quad_normal_split',A),cases(nnNeg,eq(ap,0),
 have(either(eq(bp,0),eq(bn,0)),nzB,cases(nnNeg,eq(bp,0),nncase,have(eq(bn,0),mp(neg(eq(bp,0)),'hyp','hyp'),mixed(true,false)))),
 have(eq(an,0),mp(neg(eq(ap,0)),'hyp','hyp'),have(either(eq(bp,0),eq(bn,0)),nzB,cases(nnNeg,eq(bp,0),mixed(false,true),have(eq(bn,0),mp(neg(eq(bp,0)),'hyp','hyp'),pp)))))))
lemma('quad_nonnegg_total',[c,d,...A,...B],[normal(A),normal(B)],total,totalBody)
const negSq=S(s(b),c,0,d)
lemma('quad_not_sqle_succ',[c,d,b],[lt(0,c)],neg(negSq),intro(conflict(0,sq(c,s(b)),posMul(mul(c,s(b)),s(b),posMul(c,s(b),'hyp',succLe(0,b,zero(b))),succLe(0,b,zero(b))),change(t=>le(sq(c,s(b)),t),sq(d,0),0,'ring','hyp'))))

}

{
const [ordap,ordan,ordbp,ordbn]=vars('ordap ordan ordbp ordbn'), AA=[ordap,ordan],BB=[ordbp,ordbn]
const flip=([p,n])=>[n,p],scq=(c,x)=>mul(mul(c,x),x), SL=(a,c,b,d)=>le(scq(c,a),scq(d,b))
const parts=(d,[p,n],[q,m])=>[either(eq(n,0),eq(m,0)),imp(neg(eq(n,0)),SL(n,1,q,d)),imp(neg(eq(m,0)),SL(m,d,p,1))]
const NN=(d,A,B)=>conj(...parts(d,A,B))
const zco=(d,a,b)=>eq(sq(a),mul(d,sq(b)))
const lBound=(d,a,b)=>le(sq(a),mul(d,sq(b))),rBound=(d,a,b)=>le(mul(d,sq(b)),sq(a))
const boundL=(a,b)=>cases(lBound(d,a,b),eq(a,0),rw(a,0,'hyp',change(t=>le(t,mul(d,sq(b))),0,sq(0),'ring',zero(mul(d,sq(b))))),
 convert(sq(a),mul(d,sq(b)),scq(1,a),scq(d,b),mp(neg(eq(a,0)),'hyp','hyp')))
const boundR=(a,b)=>cases(rBound(d,a,b),eq(b,0),rw(b,0,'hyp',change(t=>le(t,sq(a)),0,mul(d,sq(0)),'ring',zero(sq(a)))),
 convert(mul(d,sq(b)),sq(a),scq(d,b),scq(1,a),mp(neg(eq(b,0)),'hyp','hyp')))
const zeroPair=(a,b)=>apply('quad_nonsquare_nat_zero',[d,a,b],['hyp',eqLE(sq(a),mul(d,sq(b)),boundL(a,b),boundR(a,b))])
const Zs=[eq(ordap,0),eq(ordan,0),eq(ordbp,0),eq(ordbn,0)]
const goal=conj(...Zs)
const body=unpack(parts(d,AA,BB),'hyp',unpack(parts(d,flip(AA),flip(BB)),'hyp',unpack([eq(ordap,0),eq(ordbn,0)],zeroPair(ordap,ordbn),unpack([eq(ordan,0),eq(ordbp,0)],zeroPair(ordan,ordbp),pack(...Zs.map(_=>'hyp'))))))
lemma('quad_order_antisymm',[d,...AA,...BB],[NSnat(d),NN(d,AA,BB),NN(d,flip(AA),flip(BB))],goal,body)

}
// Strict positive quadrant full graph: no negative conjugate-sign predicate.
// Reuse actual earlier PA derivations inside the new complete first-order derivation.
const RR=code(),II=code()
const flip=([p,n])=>[n,p],strictSquare=(c,x)=>mul(mul(c,x),x),S=(a,c,b,d)=>le(strictSquare(c,a),strictSquare(d,b))
const PN=(d,[p,n],[q,m])=>conj(either(eq(n,0),eq(m,0)),imp(neg(eq(n,0)),S(n,1,q,d)),imp(neg(eq(m,0)),S(m,d,p,1)))
const strictP=(d,A,B)=>neg(PN(d,flip(A),flip(B)))
const rRaw=addC(reX,reY),iRaw=addC(imX,imY),bal=([p,n],[q,m])=>eq(add(p,m),add(n,q))
const sp=[NSnat(d),...([CA,CB,CC,CE,RR,II].map(znorm)),strictP(d,CA,CB),strictP(d,CC,CE),bal(rRaw,RR),bal(iRaw,II)]
const normFlip=A=>via(mul(...A),'ring','hyp')
const nonnegFromStrict=(A,B)=>mp(neg(PN(d,flip(A),flip(B))),apply('quad_nonnegg_total',[d,1,...flip(A),...flip(B)],[normFlip(A),normFlip(B)]))
const outputNonneg=apply('qmul_full',[d,...CA,...CB,...CC,...CE,...RR,...II],
 ['hyp','hyp','hyp','hyp',nonnegFromStrict(CA,CB),nonnegFromStrict(CC,CE),'hyp','hyp','hyp','hyp'])
const zeroParts=[eq(RR[0],0),eq(RR[1],0),eq(II[0],0),eq(II[1],0)]
const allZero=apply('quad_order_antisymm',[d,...RR,...II],['hyp',outputNonneg,'hyp'])
const balZero=(raw,out)=>via(add(raw[0],0),'ring',add(raw[1],0),change(t=>eq(add(raw[0],0),add(raw[1],t)),out[0],0,'hyp',change(t=>eq(add(raw[0],t),add(raw[1],out[0])),out[1],0,'hyp','hyp')),'ring')
const domain=apply('scope_zsqrtd_domain',[d,...CA,...CB,...CC,...CE],
 ['hyp','hyp','hyp','hyp','hyp',balZero(rRaw,RR),balZero(iRaw,II)])
const zeroPair=(A,B)=>and(eq(mag(A),0),eq(mag(B),0))
const zeroStrict=(A,B)=>{
 const zs=[eq(A[0],0),eq(A[1],0),eq(B[0],0),eq(B[1],0)]
 const n=zs.reduceRight((proof,eq)=>rw(eq[1],0,'hyp',proof),use('quad_nonnegg_positive',d,1,0,0))
 return unpack([eq(mag(A),0),eq(mag(B),0)],'hyp',
 unpack(zs.slice(0,2),apply('quad_dom_sum_zero',A),unpack(zs.slice(2),apply('quad_dom_sum_zero',B),mp(PN(d,flip(A),flip(B)),'hyp',n))))
}
const notFirst=intro(zeroStrict(CA,CB)),second=mp(neg(zeroPair(CA,CB)),domain,notFirst)
const body=intro(unpack(zeroParts,allZero,have(zeroPair(CC,CE),second,zeroStrict(CC,CE))))
lemma('scope_zsqrtd_strict_product',[d,...CA,...CB,...CC,...CE,...RR,...II],sp,strictP(d,RR,II),body)
const proof=request('scope_zsqrtd_strict_product'),task=['pa',proof[1],'?'];const worker=prover([]);try{console.log('bytes',JSON.stringify(proof).length);const now=Date.now(),r=process.argv.includes('--trial')?await worker.attempt(task,proof[2]):await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({goal,path,reason})=>({goal,path,reason}))));process.exitCode=1}else{if(r.kernel)saveResult(r,resolve(process.argv[2]));console.log('accepted',Date.now()-now,r.kernel)}}finally{await worker.close()}
