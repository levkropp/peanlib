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
const proof=request('scope_zsqrtd_domain'),task=['pa',proof[1],'?'];const worker=prover([]);try{console.log('bytes',JSON.stringify(proof).length);const now=Date.now(),r=process.argv.includes('--trial')?await worker.attempt(task,proof[2]):await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({goal,path,reason})=>({goal,path,reason}))));process.exitCode=1}else{if(r.kernel)saveResult(r,resolve(process.argv[2]));console.log('accepted',Date.now()-now,r.kernel)}}finally{await worker.close()}
