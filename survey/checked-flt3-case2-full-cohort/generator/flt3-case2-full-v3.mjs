import '../tools/proofs.mjs'
import {request,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,witness,witnesses,congr,entries} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,weaken,posMul,convert,change,opposite,unsucc,eqLE} from '../tools/order.mjs'
import {divides as dvd,either,prime as Pr} from '../tools/sequence.mjs'
import {division as D,modEq as M,coprime as CP,gcd as G} from '../tools/graphs.mjs'
import {pos,forward,factor,dvdLE} from '../tools/divisibility.mjs'
import {mulDivides,dividesMul,scaleDvd,unscaleDvd} from '../tools/scaling.mjs'
import {msym,mtrans,changeM,sameMod} from '../tools/modular.mjs'
import '../tools/mod-order.mjs'
import {withPrime,strongInduction} from '../tools/prime-divisors.mjs'
import {primeSplit,primeNu} from '../tools/prime.mjs'
import {mulCancel} from '../tools/mod-cancel.mjs'
import {ga,gb,intoG,useG} from '../tools/euclid.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {resolve} from 'node:path'
const [a,b,c,q,r]=vars('a b c quotient residue')
const cube=x=>mul(mul(x,x),x)
const cubeMod=(n,r)=>M(9,cube(n),r)
const nor9=(n)=>either(cubeMod(n,1),cubeMod(n,8))
const notD=n=>neg(dvd(3,n))
const small2=eqLE(r,2,unsucc(r,2,'hyp'),strict(1,r,pos(r),intro(mp(eq(r,1),'hyp',sym()))))
lemma('flt3_small_three',[r],[lt(r,3),neg(eq(r,0)),neg(eq(r,1))],eq(r,2),small2)
const quotCube=(q,r)=>add(add(mul(3,cube(q)),mul(3,mul(mul(q,q),r))),mul(q,mul(r,r)))
const [u,vv,w,t]=vars('u v w term')
const cubeAdd=(x,y)=>add(add(add(cube(x),mul(3,mul(mul(x,x),y))),mul(3,mul(x,mul(y,y)))),cube(y))
lemma('flt3_cube_add',[a,b],[],eq(cube(add(a,b)),cubeAdd(a,b)),'ring')
const f9=x=>mul(9,x),f9sum=(u,vv,w,t)=>add(add(add(f9(u),f9(vv)),f9(w)),t)
lemma('flt3_factor9_sum',[u,vv,w,t],[],eq(f9sum(u,vv,w,t),add(t,f9(add(add(u,vv),w)))),'ring')
const ss=mul(3,q),U=mul(3,cube(q)),V=mul(3,mul(mul(q,q),r)),W=mul(q,mul(r,r))
const S1=cube(ss),S2=mul(3,mul(mul(ss,ss),r)),S3=mul(3,mul(ss,mul(r,r)))
lemma('flt3_cube_scaled_first',[q],[],eq(S1,f9(U)),'ring')
lemma('flt3_cube_scaled_second',[q,r],[],eq(S2,f9(V)),'ring')
lemma('flt3_cube_scaled_third',[q,r],[],eq(S3,f9(W)),'ring')
const expansion=cubeAdd(ss,r),x1=add(add(add(f9(U),S2),S3),cube(r)),x2=add(add(add(f9(U),f9(V)),S3),cube(r)),x3=f9sum(U,V,W,cube(r))
lemma('flt3_cube_decomp',[q,r],[],eq(cube(add(ss,r)),add(cube(r),f9(quotCube(q,r)))),
 via(expansion,use('flt3_cube_add',ss,r),x1,rw(S1,f9(U),use('flt3_cube_scaled_first',q),'ring'),x2,rw(S2,f9(V),use('flt3_cube_scaled_second',q,r),'ring'),x3,rw(S3,f9(W),use('flt3_cube_scaled_third',q,r),'ring'),use('flt3_factor9_sum',U,V,W,cube(r))))
const cbWitness=(rr)=>{const x=v('constant');return witnesses([0,quotCube(q,rr)],via(cube(a),'ring',cube(add(mul(3,q),rr)),rw(a,add(mul(3,q),rr),sym(),'ring'),add(cube(rr),f9(quotCube(q,rr))),use('flt3_cube_decomp',q,rr),congr(x,add(x,f9(quotCube(q,rr))),cube(rr),rr**3,'ring')))}
const ce=(rr)=>eq(add(mul(3,q),rr),a)
const cResidue=(rr)=>have(ce(rr),change(t=>eq(add(mul(3,q),t),a),r,rr,'hyp','hyp'),cbWitness(rr))
const nproof=intro(obtainAll([q,r],D(a,3,q,r),apply('division_total',[a,3],[witness(2)]),
 unpack([lt(r,3),eq(add(mul(3,q),r),a)],'hyp',
 cases(cubeMod(a,8),eq(r,0),absurd(mp(dvd(3,a),'hyp',witness(q,via(add(mul(3,q),0),'ring',change(t=>eq(add(mul(3,q),t),a),r,0,'hyp','hyp'))))),
 cases(cubeMod(a,8),eq(r,1),absurd(mp(cubeMod(a,1),'hyp',cResidue(1))),have(eq(r,2),apply('flt3_small_three',[r]),cResidue(2)))))))
lemma('flt3_nat_cube9',[a],[notD(a)],nor9(a),nproof)
const code=()=>vars('p n'),A=code(),B=code(),C=code(),[ap,an]=A
const norm=([p,n])=>eq(mul(p,n),0),mag=([p,n])=>add(p,n)
const addC=([p,n],[q,m])=>[add(p,q),add(n,m)],mulC=([p,n],[q,m])=>[add(mul(p,q),mul(n,m)),add(mul(n,q),mul(p,m))],cubeC=A=>mulC(mulC(A,A),A)
const SM=(A,r)=>M(9,A[0],add(A[1],r)),cubSM=(A,r)=>SM(cubeC(A),r),signedAlt=A=>either(cubSM(A,1),cubSM(A,8))
lemma('flt3_normal_split',A,[norm(A)],either(eq(ap,0),eq(an,0)),intro(cases(eq(an,0),eq(ap,0),absurd(mp(eq(ap,0),'hyp')),['dne',intro(mp(eq(0,mul(ap,an)),ne(0,mul(ap,an),posMul(ap,an,pos(ap),pos(an))),sym()))])))
const noDPos=change(t=>notD(add(ap,t)),an,0,'hyp','hyp'),noDNeg=change(t=>notD(add(t,an)),ap,0,'hyp','hyp')
const simpNoD=(z,raw,h)=>change(t=>notD(t),raw,z,'ring',h)
const pCube=cubeC([ap,0]),nCube=cubeC([0,an])
const posSM=rr=>change(t=>cubSM([ap,t],rr),0,an,sym(),changeM(9,pCube[0],add(pCube[1],rr),cube(ap),rr,'hyp'))
const negResidue=(rr,ss)=>mtrans(9,0,add(rr,ss),add(cube(an),ss),msym(9,add(rr,ss),0,changeM(9,add(rr,ss),0,9,0,use('nat_modulus_mod_eq_zero',9))),
 msym(9,add(cube(an),ss),add(rr,ss),apply('nat_mod_eq_add_right',[9,cube(an),rr,ss])))
const negSM=(rr,ss)=>change(t=>cubSM([t,an],ss),0,ap,sym(),changeM(9,nCube[0],add(nCube[1],ss),0,add(cube(an),ss),negResidue(rr,ss)))
const posBody=have(notD(ap),simpNoD(ap,add(ap,0),noDPos),have(nor9(ap),apply('flt3_nat_cube9',[ap]),cases(signedAlt(A),cubeMod(ap,1),
 intro(absurd(mp(cubSM(A,1),'hyp',posSM(1)))),
 intro(posSM(8))))) // second residue explicitly extracted below
const negBody=have(notD(an),simpNoD(an,add(0,an),noDNeg),have(nor9(an),apply('flt3_nat_cube9',[an]),cases(signedAlt(A),cubeMod(an,1),
 intro(negSM(1,8)),
 intro(absurd(mp(cubSM(A,1),'hyp',negSM(8,1)))))))
// Materialize second alternative from the negative disjunction before use.
const pBranch=have(notD(ap),simpNoD(ap,add(ap,0),noDPos),have(nor9(ap),apply('flt3_nat_cube9',[ap]),cases(signedAlt(A),cubeMod(ap,1),
 intro(absurd(mp(cubSM(A,1),'hyp',posSM(1)))),
 have(cubeMod(ap,8),mp(neg(cubeMod(ap,1)),'hyp','hyp'),intro(posSM(8))))))
const nBranch=have(notD(an),simpNoD(an,add(0,an),noDNeg),have(nor9(an),apply('flt3_nat_cube9',[an]),cases(signedAlt(A),cubeMod(an,1),
 intro(negSM(1,8)),
 have(cubeMod(an,8),mp(neg(cubeMod(an,1)),'hyp','hyp'),intro(absurd(mp(cubSM(A,1),'hyp',negSM(8,1))))))))
lemma('flt3_signed_cube9',A,[norm(A),notD(mag(A))],signedAlt(A),have(either(eq(ap,0),eq(an,0)),apply('flt3_normal_split',A),cases(signedAlt(A),eq(ap,0),nBranch,have(eq(an,0),mp(neg(eq(ap,0)),'hyp','hyp'),pBranch))))
// Signed balanced congruence equality transfers to residue addition.
const [ra,rb,rc]=vars('ra rb rc'),[bp,bn]=B,[cp,cn]=C
const codeEq=eq(add(add(ap,bp),cn),add(add(an,bn),cp))
const smPrem=[SM(A,ra),SM(B,rb),SM(C,rc),codeEq]
const ax=add(ap,bp),ay=add(add(an,ra),add(bn,rb)),L=add(ax,cn),Rr=add(ay,cn)
const T=add(an,bn),L2=add(T,cp),R2=add(T,add(cn,rc)),common=add(T,cn)
const m1=apply('nat_mod_eq_add_right',[9,ax,ay,cn],[apply('nat_mod_eq_add',[9,ap,add(an,ra),bp,add(bn,rb)])])
const m2=apply('nat_mod_eq_add_left',[9,cp,add(cn,rc),T])
const chain=mtrans(9,Rr,L,R2,msym(9,L,Rr,m1),changeM(9,L,R2,L2,R2,m2,sym(),'ring'))
const mSum=changeM(9,add(common,add(ra,rb)),add(common,rc),Rr,R2,chain)
lemma('flt3_signed_sum_residue',[...A,...B,...C,ra,rb,rc],smPrem,M(9,add(ra,rb),rc),apply('nat_mod_eq_add_left_cancel_prime',[9,add(ra,rb),rc,common],[mSum]))
// Every one of the eight possible +-1 residue pairs is impossible modulo9.
const modImpossible=(x,y,z)=>{
 const sum=x+y,rem=sum%9,quot=Math.floor(sum/9),val=add(x,y)
 const witnessM=witnesses([0,quot],'ring')
 const transfer=mtrans(9,rem,val,z,msym(9,val,rem,witnessM))
 const equal=apply('nat_mod_eq_eq_of_lt_of_lt',[9,rem,z],[transfer,witness(9-rem-1),witness(9-z-1)])
 const impossible=rem<z?mp(eq(rem,z),ne(rem,z,witness(z-rem-1)),equal):mp(eq(z,rem),ne(z,rem,witness(rem-z-1)),sym(equal))
 return intro(impossible)
}
for(const x of [1,8])for(const y of [1,8])for(const z of [1,8])
 lemma('flt3_no_'+x+y+z,[],[],neg(M(9,add(x,y),z)),modImpossible(x,y,z))
const noProduct=neg(dvd(3,mul(mul(a,b),c)))
lemma('flt3_not_divisor_product',[a,b,c],[noProduct],conj(notD(a),notD(b),notD(c)),pack(
 intro(mp(dvd(3,mul(mul(a,b),c)),'hyp',mulDivides(3,mul(a,b),c,mulDivides(3,a,b)))),
 intro(mp(dvd(3,mul(mul(a,b),c)),'hyp',mulDivides(3,mul(a,b),c,dividesMul(3,a,b)))),
 intro(mp(dvd(3,mul(mul(a,b),c)),'hyp',dividesMul(3,mul(a,b),c)))))
const X=cubeC(A),Y=cubeC(B),Z=cubeC(C)
const fullEq=eq(add(add(X[0],Y[0]),Z[1]),add(add(X[1],Y[1]),Z[0]))
const fullPrem=[norm(A),norm(B),norm(C),neg(dvd(3,mul(mul(mag(A),mag(B)),mag(C))))]
const splitRes=(Q,k)=>have(signedAlt(Q),apply('flt3_signed_cube9',Q),cases('bot',cubSM(Q,1),k(1),have(cubSM(Q,8),mp(neg(cubSM(Q,1)),'hyp','hyp'),k(8))))
const bad=(x,y,z)=>mp(M(9,add(x,y),z),use('flt3_no_'+x+y+z),apply('flt3_signed_sum_residue',[...X,...Y,...Z,x,y,z]))
lemma('flt3_case1_full',[...A,...B,...C],fullPrem,neg(fullEq),intro(
 unpack([notD(mag(A)),notD(mag(B)),notD(mag(C))],apply('flt3_not_divisor_product',[mag(A),mag(B),mag(C)]),
 splitRes(A,x=>splitRes(B,y=>splitRes(C,z=>bad(x,y,z)))))))

{
const [k]=vars("divisor"),U=code();const [ap,an]=A,[bp,bn]=B;const znorm=norm,zadd=addC,zmul=mulC,zeq=(A,B)=>eq(add(A[0],B[1]),add(A[1],B[0]));
const Dv=(k,A)=>and(dvd(k,A[0]),dvd(k,A[1]))
const splitD=(k,A)=>{const [p,n]=A;return have(either(eq(p,0),eq(n,0)),apply('flt3_normal_split',A),cases(Dv(k,A),eq(p,0),
 both(rw(p,0,'hyp',use('divides_zero',k)),rw(n,mag(A),rw(p,0,'hyp','ring'),'hyp')),
 have(eq(n,0),mp(neg(eq(p,0)),'hyp','hyp'),both(rw(p,mag(A),rw(n,0,'hyp','ring'),'hyp'),rw(n,0,'hyp',use('divides_zero',k))))))}
lemma('quad_dvd_normal_parts',[k,...A],[znorm(A),dvd(k,mag(A))],Dv(k,A),splitD(k,A))
lemma('quad_dvd_pair_add',[k,...A,...B],[Dv(k,A),Dv(k,B)],Dv(k,zadd(A,B)),unpack([dvd(k,ap),dvd(k,an)],'hyp',unpack([dvd(k,bp),dvd(k,bn)],'hyp',both(apply('dvd_add',[k,ap,bp]),apply('dvd_add',[k,an,bn])))))
lemma('quad_dvd_pair_mul_left',[k,...A,...B],[Dv(k,A)],Dv(k,zmul(A,B)),unpack([dvd(k,ap),dvd(k,an)],'hyp',both(apply('dvd_add',[k,mul(ap,bp),mul(an,bn)],[mulDivides(k,ap,bp),mulDivides(k,an,bn)]),apply('dvd_add',[k,mul(an,bp),mul(ap,bn)],[mulDivides(k,an,bp),mulDivides(k,ap,bn)]))))
lemma('quad_dvd_pair_mul_right',[k,...A,...B],[Dv(k,B)],Dv(k,zmul(A,B)),unpack([dvd(k,bp),dvd(k,bn)],'hyp',both(apply('dvd_add',[k,mul(ap,bp),mul(an,bn)],[dividesMul(k,ap,bp),dividesMul(k,an,bn)]),apply('dvd_add',[k,mul(an,bp),mul(ap,bn)],[dividesMul(k,an,bp),dividesMul(k,ap,bn)]))))
const [up,un]=U
const dOut=(k,A,U)=>{const [p,n]=A,[u,v]=U;return unpack([dvd(k,p),dvd(k,n)],'hyp',
 have(either(eq(u,0),eq(v,0)),apply('flt3_normal_split',U),cases(dvd(k,mag(U)),eq(u,0),
 rw(u,0,'hyp',rw(add(0,v),v,'ring',apply('dvd_remove_left',[k,p,v],['hyp',change(t=>dvd(k,t),n,add(p,v),via(add(n,u),sym(rw(u,0,'hyp','ring')),sym()),'hyp')]))),
 have(eq(v,0),mp(neg(eq(u,0)),'hyp','hyp'),rw(v,0,'hyp',rw(add(u,0),u,'ring',apply('dvd_remove_left',[k,n,u],['hyp',change(t=>dvd(k,t),p,add(n,u),via(add(p,v),sym(rw(v,0,'hyp','ring')),'hyp'),'hyp')])))))))}
lemma('quad_dvd_normal_result',[k,...A,...U],[Dv(k,A),znorm(U),zeq(A,U)],dvd(k,mag(U)),dOut(k,A,U))

}
// Fixed cubics: exact prime divisibility of one of the three signed terms.
const [p,k,d,qq]=vars('prime divisor commonDivisor q')
const PD=(p,A)=>and(dvd(p,A[0]),dvd(p,A[1]))
const flip=([p,n])=>[n,p],zeq=(A,B)=>eq(add(A[0],B[1]),add(A[1],B[0]))
const X0=mul(mul(ap,an),add(mul(bp,bp),mul(bn,bn))),Y0=mul(mul(bp,bn),add(mul(ap,ap),mul(an,an)))
lemma('flt3_norm_mul',[...A,...B],[norm(A),norm(B)],norm(mulC(A,B)),via(add(X0,Y0),'ring',rw(mul(ap,an),0,'hyp',rw(mul(bp,bn),0,'hyp','ring'))))
const nMul=(A,B,p='hyp',q='hyp')=>apply('flt3_norm_mul',[...A,...B],[p,q])
lemma('flt3_norm_flip',A,[norm(A)],norm(flip(A)),via(mul(ap,an),'ring','hyp'))
lemma('flt3_mag_mul',[...A,...B],[],eq(mag(mulC(A,B)),mul(mag(A),mag(B))),'ring')
lemma('flt3_mag_cube',A,[],eq(mag(cubeC(A)),cube(mag(A))),
 via(mul(mag(mulC(A,A)),mag(A)),use('flt3_mag_mul',...mulC(A,A),...A),rw(mag(mulC(A,A)),mul(mag(A),mag(A)),use('flt3_mag_mul',...A,...A),'ring')))
const cubeFlipNorm=(A)=>apply('flt3_norm_flip',cubeC(A),[nMul(mulC(A,A),A,nMul(A,A))])
const pd=(p,A)=>apply('quad_dvd_normal_parts',[p,...A])
const pdMul=(p,A,B,h)=>apply('quad_dvd_pair_mul_left',[p,...A,...B],[h])
const pdCube=(p,A)=>pdMul(p,mulC(A,A),A,pdMul(p,A,A,pd(p,A)))
const pdAdd=(p,A,B,h,j)=>apply('quad_dvd_pair_add',[p,...A,...B],[h,j])
const f0=(A,B,C)=>{const [X,Y,Z]=[cubeC(A),cubeC(B),cubeC(C)];return eq(add(add(X[0],Y[0]),Z[0]),add(add(X[1],Y[1]),Z[1]))}
const rotate0=(A,B,C)=>apply('flt3_rotate_zero',[...A,...B,...C])
lemma('flt3_rotate_zero',[...A,...B,...C],[f0(A,B,C)],f0(B,C,A),via(f0(A,B,C)[1],'ring',f0(A,B,C)[2],'hyp','ring'))
lemma('flt3_swap_zero',[...A,...B,...C],[f0(A,B,C)],f0(B,A,C),via(f0(A,B,C)[1],'ring',f0(A,B,C)[2],'hyp','ring'))
const primeCubeBody=['dne',intro(mp(dvd(p,a),'hyp',primeSplit(p,a,a,'hyp',primeSplit(p,a,mul(a,a),'hyp',change(t=>dvd(p,t),cube(a),mul(a,mul(a,a)),'ring','hyp')))))]
lemma('flt3_prime_cube',[p,a],[Pr(p),dvd(p,cube(a))],dvd(p,a),primeCubeBody)
const Zraw=cubeC(C),Zflip=flip(Zraw),AB=addC(cubeC(A),cubeC(B))
const divCubeC=apply('quad_dvd_normal_result',[p,...AB,...Zflip],[pdAdd(p,cubeC(A),cubeC(B),pdCube(p,A),pdCube(p,B)),cubeFlipNorm(C),'hyp'])
const magEq=via(mag(Zraw),'ring',use('flt3_mag_cube',...C))
lemma('flt3_prime_div_third',[p,...A,...B,...C],[Pr(p),norm(A),norm(B),norm(C),dvd(p,mag(A)),dvd(p,mag(B)),f0(A,B,C)],dvd(p,mag(C)),
 apply('flt3_prime_cube',[p,mag(C)],['hyp',change(t=>dvd(p,t),mag(Zflip),cube(mag(C)),magEq,divCubeC)]))
// Explicit prime three (no library assumption).
const neq02=neg(eq(qq,0)),neq12=neg(eq(qq,1))
const pQ=pos(qq,intro(mp(eq(0,3),ne(0,3,witness(2)),via(mul(2,qq),rw(qq,0,'hyp','ring'),'hyp'))))
const nq=neq12
const boundQ=strict(1,qq,'hyp',intro(mp(eq(qq,1),'hyp',sym())))
const fourLE=convert(4,3,mul(2,2),mul(2,qq),times(2,2,2,qq,refl(2),boundQ),'ring','hyp')
lemma('flt3_not_two_dvd_three',[],[],neg(dvd(2,3)),intro(factor(2,3,qq,
 have(lt(0,qq),pQ,cases('bot',eq(qq,1),mp(eq(2,3),ne(2,3,witness(0)),via(mul(2,qq),rw(qq,1,'hyp','ring'),'hyp')),conflict(3,4,witness(0),fourLE))))))
const dPos=pos(d,intro(mp(eq(3,0),intro(mp(eq(0,3),ne(0,3,witness(2)),sym())),apply('dvd_zero_left',[3],[change(t=>dvd(t,3),d,0,'hyp','hyp')]))))
const d2=strict(1,d,dPos,intro(mp(eq(d,1),'hyp',sym())))
const dNot2=intro(mp(dvd(2,3),use('flt3_not_two_dvd_three'),change(t=>dvd(t,3),d,2,'hyp','hyp')))
const d3=strict(2,d,d2,intro(mp(eq(d,2),dNot2,sym())))
lemma('flt3_prime_three',[],[],Pr(3),both(witness(1),gen(d,intros(2,eqLE(d,3,dvdLE(d,3,'hyp',intro(mp(eq(0,3),ne(0,3,witness(2)),sym()))),d3)))))
// Primitive signed cubic triple. Any common prime of the second/third divides all, impossible.
const prim=(A,B,C)=>{const z=v('common');return all(z,impl(dvd(z,mag(A)),dvd(z,mag(B)),dvd(z,mag(C)),eq(z,1)))}
const usePrim=(A,B,C,k,ds)=>{const z=v('common');return invoke([z],[dvd(z,mag(A)),dvd(z,mag(B)),dvd(z,mag(C))],eq(z,1),[k],ds)}
const dBC=[dvd(d,mag(B)),dvd(d,mag(C))]
const pB=apply('dvd_trans',[p,d,mag(B)]),pC=apply('dvd_trans',[p,d,mag(C)])
const pA=apply('flt3_prime_div_third',[p,...B,...C,...A],['hyp','hyp','hyp','hyp',pB,pC,rotate0(A,B,C)])
const copBC=gen(d,intros(2,['dne',intro(withPrime(d,p,mp(eq(p,1),apply('nat_prime_ne_one',[p]),usePrim(A,B,C,p,[pA,pB,pC]))))]))
lemma('flt3_primitive_pair_bc',[...A,...B,...C],[norm(A),norm(B),norm(C),prim(A,B,C),f0(A,B,C)],CP(mag(B),mag(C)),copBC)
const signSum=(A,B,C)=>zeq(addC(cubeC(A),cubeC(B)),cubeC(C))
const HA=code(),HB=code(),HC=code(),Hargs=[...HA,...HB,...HC],Hpre=[norm(HA),norm(HB),norm(HC),neg(eq(mag(HC),0)),notD(mag(HA)),notD(mag(HB)),dvd(3,mag(HC)),CP(mag(HA),mag(HB))]
const H=every(Hargs,impl(...Hpre,neg(signSum(HA,HB,HC))))
const negRotate=via(f0(A,B,C)[2],'ring',f0(A,B,C)[1],sym(),'ring')
lemma('flt3_neg_rotate',[...A,...B,...C],[f0(A,B,C)],signSum(flip(B),flip(C),A),negRotate)
const p3=use('flt3_prime_three')
const p3B=apply('flt3_prime_div_third',[3,...A,...C,...B],[p3,'hyp','hyp','hyp','hyp','hyp',rotate0(C,A,B)]) 
// Swap original then rotate gives A,C,B.
const fACB=via(f0(A,B,C)[1],'ring',f0(A,B,C)[2],'hyp','ring')
const not3C=intro(mp(dvd(3,mag(B)),'hyp',apply('flt3_prime_div_third',[3,...A,...C,...B],[p3,'hyp','hyp','hyp','hyp','hyp',fACB])))
const BC=apply('flt3_primitive_pair_bc',[...A,...B,...C])
const flipPred=(f,X,Y)=>change(t=>f(mag(flip(X)),t),mag(Y),mag(flip(Y)),'ring',change(t=>f(t,mag(Y)),mag(X),mag(flip(X)),'ring','hyp'))
const coFlip=flipPred((x,y)=>CP(x,y),B,C)
const HpreNeg=[norm(flip(B)),norm(flip(C)),norm(A),neg(eq(mag(A),0)),notD(mag(flip(B))),notD(mag(flip(C))),dvd(3,mag(A)),CP(mag(flip(B)),mag(flip(C)))]
const invokeH=invoke(Hargs,Hpre.concat([signSum(HA,HB,HC)]),'bot',[...flip(B),...flip(C),...A],[
 apply('flt3_norm_flip',B),apply('flt3_norm_flip',C),'hyp','hyp',
 change(t=>notD(t),mag(B),mag(flip(B)),'ring','hyp'),change(t=>notD(t),mag(C),mag(flip(C)),'ring','hyp'),'hyp',coFlip,apply('flt3_neg_rotate',[...A,...B,...C])])
const pre2=[norm(A),norm(B),norm(C),neg(eq(mag(A),0)),prim(A,B,C),dvd(3,mag(A)),H]
lemma('flt3_case2_div_b',[...A,...B,...C],pre2.concat([f0(A,B,C)]),dvd(3,mag(B)),
 ['dne',intro(have(notD(mag(C)),not3C,have(CP(mag(B),mag(C)),BC,invokeH)))])
const p3C=apply('flt3_prime_div_third',[3,...A,...B,...C],[p3,'hyp','hyp','hyp','hyp','hyp','hyp'])
lemma('flt3_case2_primitive_obstruction',[...A,...B,...C],pre2,neg(f0(A,B,C)),
 intro(have(dvd(3,mag(B)),apply('flt3_case2_div_b',[...A,...B,...C]),have(dvd(3,mag(C)),p3C,
 mp(eq(3,1),intro(mp(eq(1,3),ne(1,3,witness(1)),sym())),usePrim(A,B,C,3,['hyp','hyp','hyp']))))))
// Integer coprimality witness: actual complete PA Bézout negative-existential coefficients.
const [bzx1,bzx2,bzy1,bzy2]=vars('bezoutApos bezoutBpos bezoutAneg bezoutBneg')
const lin=(a,b,x,y)=>add(mul(a,x),mul(b,y))
const BZ=(a,b)=>exists([bzx1,bzx2,bzy1,bzy2],eq(lin(a,b,bzx1,bzx2),add(lin(a,b,bzy1,bzy2),1)))
const copG=pack(use('one_divides',a),use('one_divides',b),gen(k,intros(2,change(t=>dvd(k,t),k,1,
 invoke([d],[dvd(d,a),dvd(d,b)],eq(d,1),[k]),witness(1,'ring')))))
// gcd definition's third clause has d∣1, not merely equality, so supply unit divisor.
lemma('flt3_coprime_gcd_one',[a,b],[CP(a,b)],G(a,b,1),copG)
lemma('flt3_coprime_bezout',[a,b],[CP(a,b)],BZ(a,b),apply('bezout',[a,b,1],[apply('flt3_coprime_gcd_one',[a,b])]))
// The case2 hypothesis rules out every primitive signed triple (not only the divisible-a orientation).
const proper=[norm(A),norm(B),norm(C),neg(eq(mag(A),0)),neg(eq(mag(B),0)),neg(eq(mag(C),0)),prim(A,B,C),H,f0(A,B,C)]
const primRot=(A,B,C)=>{const z=v('d');return gen(z,intros(3,usePrim(A,B,C,z,['hyp','hyp','hyp'])))}
const nEq=via(f0(A,B,C)[1],'ring',f0(A,B,C)[2],'hyp','ring')
const prodAB=mul(mag(A),mag(B)),prodABC=mul(prodAB,mag(C)),ndABC=neg(dvd(3,prodABC))
const case1=mp(signSum(A,B,flip(C)),apply('flt3_case1_full',[...A,...B,...flip(C)],['hyp','hyp',apply('flt3_norm_flip',C),change(t=>notD(mul(prodAB,t)),mag(C),mag(flip(C)),'ring','hyp')]),nEq)
const badA=mp(f0(A,B,C),apply('flt3_case2_primitive_obstruction',[...A,...B,...C]),'hyp')
const badB=mp(f0(B,C,A),apply('flt3_case2_primitive_obstruction',[...B,...C,...A],['hyp','hyp','hyp','hyp',primRot(A,B,C),'hyp','hyp']),rotate0(A,B,C))
const badC=mp(f0(C,A,B),apply('flt3_case2_primitive_obstruction',[...C,...A,...B],['hyp','hyp','hyp','hyp',primRot(A,B,C),'hyp','hyp']),
 via(f0(A,B,C)[1],'ring',f0(A,B,C)[2],'hyp','ring'))
const ndAB=intro(mp(dvd(3,mag(B)),'hyp',primeSplit(3,mag(A),mag(B),'hyp','hyp')))
const mulCase=cases('bot',dvd(3,mag(A)),badA,cases('bot',dvd(3,mag(B)),badB,
 have(neg(dvd(3,prodAB)),ndAB,have(dvd(3,mag(C)),primeSplit(3,prodAB,mag(C),'hyp','hyp'),badC))))
lemma('flt3_primitive_all',[...A,...B,...C],proper,'bot',have(Pr(3),p3,cases('bot',dvd(3,prodABC),mulCase,case1)))
// Remove the full gcd of an arbitrary natural triple constructively.
const [g1,g,u1,u2,u3]=vars('gcdAB gcdABC scaledA scaledB scaledC')
const primNat=(a,b,c)=>{const z=v('common');return all(z,impl(dvd(z,a),dvd(z,b),dvd(z,c),eq(z,1)))}
const gcdPrem=[G(a,b,g1),G(g1,c,g),lt(0,g),eq(mul(g,u1),a),eq(mul(g,u2),b),eq(mul(g,u3),c)]
const scaleTo=(ui,original)=>change(t=>dvd(mul(g,k),t),mul(g,ui),original,'hyp',scaleDvd(g,k,ui))
const dg1=intoG(a,b,g1,mul(g,k),scaleTo(u1,a),scaleTo(u2,b))
const dg=intoG(g1,c,g,mul(g,k),dg1,scaleTo(u3,c))
const gnz=intro(mp(eq(0,g),ne(0,g),sym()))
const unitDiv=unscaleDvd(g,k,1,change(t=>dvd(mul(g,k),t),g,mul(g,1),'ring',dg),gnz)
lemma('flt3_scaled_primitive',[a,b,c,g1,g,u1,u2,u3],gcdPrem,primNat(u1,u2,u3),gen(k,intros(3,apply('dvd_one',[k],[unitDiv]))))
const posG=pos(g,intro(mp(eq(c,0),'hyp',apply('dvd_zero_left',[c],[change(t=>dvd(t,c),g,0,'hyp',gb(g1,c,g))]))))
const da=apply('dvd_trans',[g,g1,a],[ga(g1,c,g),ga(a,b,g1)]),db=apply('dvd_trans',[g,g1,b],[ga(g1,c,g),gb(a,b,g1)]),dc=gb(g1,c,g)
const gCube=cube(g),lhs=add(cube(u1),cube(u2)),rhs=cube(u3),eqCube=eq(add(cube(a),cube(b)),cube(c))
const scaledEq=via(add(cube(mul(g,u1)),cube(mul(g,u2))),'ring',add(cube(a),cube(b)),rw(mul(g,u1),a,'hyp',rw(mul(g,u2),b,'hyp','ring')),
 cube(c),'hyp',cube(mul(g,u3)),rw(mul(g,u3),c,'hyp','ring'),'ring')
const gCubeNZ=ne(0,gCube,posMul(mul(g,g),g,posMul(g,g,'hyp','hyp'),'hyp'))
const subCube=mulCancel(lhs,rhs,gCube,scaledEq,intro(mp(eq(0,gCube),gCubeNZ,sym())))
const nzQuot=(ui,original)=>intro(mp(eq(original,0),'hyp',via(mul(g,ui),sym(),rw(ui,0,'hyp','ring'))))
const P1=[u1,0],P2=[u2,0],P3=[0,u3]
const primLift=change(t=>primNat(mag(P1),mag(P2),t),u3,mag(P3),'ring',change(t=>primNat(mag(P1),t,u3),u2,mag(P2),'ring',change(t=>primNat(t,u2,u3),u1,mag(P1),'ring','hyp')))
const fScaled=via(lhs,'ring',rhs,subCube,'ring')
const applyPrimitive=apply('flt3_primitive_all',[...P1,...P2,...P3],[
 'ring','ring','ring',change(t=>neg(eq(t,0)),u1,mag(P1),'ring',nzQuot(u1,a)),change(t=>neg(eq(t,0)),u2,mag(P2),'ring',nzQuot(u2,b)),change(t=>neg(eq(t,0)),u3,mag(P3),'ring',nzQuot(u3,c)),primLift,'hyp',fScaled])
const normalizedProof=factor(g,a,u1,factor(g,b,u2,factor(g,c,u3,
 have(primNat(u1,u2,u3),apply('flt3_scaled_primitive',[a,b,c,g1,g,u1,u2,u3]),applyPrimitive),dc),db),da)
const natNonzero=[neg(eq(a,0)),neg(eq(b,0)),neg(eq(c,0))]
lemma('flt3_case2_implies_nat_flt',[],[H],every([a,b,c],impl(...natNonzero,neg(eqCube))),gens([a,b,c],intros(4,useG(a,b,g1,useG(g1,c,g,have(lt(0,g),posG,normalizedProof))))))
const names=['flt3_case2_div_b','flt3_case2_primitive_obstruction','flt3_coprime_bezout','flt3_case2_implies_nat_flt']
lemma('scope_flt3_case2_full',[],[],conj(...names.map(k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))})),pack(...names.map(k=>use(k))))
const proof=request('scope_flt3_case2_full');if(process.argv.includes('--trace')){let x=proof;for(const i of [2,1,121,2,1,1,1,1,1,1,1,3,3,3,3,3,3,3,3,3,2,3,3,5,3,3,3,2,3,1]){x=x?.[i];console.log(i,JSON.stringify(x).slice(0,300))};process.exit(0)};if(process.argv.includes('--map')){console.log(JSON.stringify(proof[2][1].slice(-25).map((x,i)=>[proof[2][1].length-25+i,x[0]])));process.exit(0)};const task=['pa',proof[1],'?'];const worker=prover([]);try{console.log('bytes',JSON.stringify(proof).length);const now=Date.now(),r=process.argv.includes('--trial')?await worker.attempt(task,proof[2]):await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify(r.trial.issues??[]));process.exitCode=1}else{if(r.kernel)saveResult(r,resolve(process.argv[2]));console.log('accepted',Date.now()-now,r.kernel)}}finally{await worker.close()}
