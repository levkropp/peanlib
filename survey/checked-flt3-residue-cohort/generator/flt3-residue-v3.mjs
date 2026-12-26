import '../tools/proofs.mjs'
import {request,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,witness,witnesses,congr,entries} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,weaken,posMul,convert,change,opposite,unsucc,eqLE} from '../tools/order.mjs'
import {divides as dvd,either} from '../tools/sequence.mjs'
import {division as D,modEq as M} from '../tools/graphs.mjs'
import {pos} from '../tools/divisibility.mjs'
import {mulDivides,dividesMul} from '../tools/scaling.mjs'
import {msym,mtrans,changeM,sameMod} from '../tools/modular.mjs'
import '../tools/mod-order.mjs'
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
// Explicit PA homomorphism of the balanced signed residue graph.
const rr=add(an,ra),ssR=add(bn,rb),rs=mul(ra,rb),prod=mulC(A,B)
const Lp=add(mul(rr,ssR),mul(an,bn)),Rp=add(add(mul(an,ssR),mul(rr,bn)),rs)
const posM=apply('nat_mod_eq_add_right',[9,mul(ap,bp),mul(rr,ssR),mul(an,bn)],[apply('nat_mod_eq_mul',[9,ap,rr,bp,ssR])])
const negC=apply('nat_mod_eq_add',[9,mul(an,bp),mul(an,ssR),mul(ap,bn),mul(rr,bn)],[
 apply('nat_mod_eq_mul_left',[9,bp,ssR,an]),apply('nat_mod_eq_mul_right',[9,ap,rr,bn])])
const negM=apply('nat_mod_eq_add_right',[9,add(mul(an,bp),mul(ap,bn)),add(mul(an,ssR),mul(rr,bn)),rs],[negC])
const mulProof=mtrans(9,prod[0],Lp,add(prod[1],rs),posM,
 msym(9,add(prod[1],rs),Lp,changeM(9,add(prod[1],rs),Lp,add(prod[1],rs),Rp,negM)))
lemma('flt3_signed_residue_mul',[...A,...B,ra,rb],[SM(A,ra),SM(B,rb)],SM(mulC(A,B),rs),mulProof)
const A2=mulC(A,A),A3=cubeC(A),SM3=SM(A3,cube(ra)),cb=mul(ra,ra)
lemma('flt3_signed_residue_cube',[...A,ra],[SM(A,ra)],SM3,
 apply('flt3_signed_residue_mul',[...A2,...A,cb,ra],[apply('flt3_signed_residue_mul',[...A,...A,ra,ra]),'hyp']))
lemma('flt3_residue_unique',[...A,ra,rb],[SM(A,ra),SM(A,rb)],M(9,ra,rb),
 apply('nat_mod_eq_add_left_cancel_prime',[9,ra,rb,an],[mtrans(9,add(an,ra),ap,add(an,rb),msym(9,ap,add(an,ra)))]))
const scAlt=either(M(9,cube(ra),1),M(9,cube(ra),8))
const sc1=apply('flt3_residue_unique',[...A3,cube(ra),1]),sc8=apply('flt3_residue_unique',[...A3,cube(ra),8])
lemma('flt3_signed_cast_cube9',[...A,ra],[norm(A),notD(mag(A)),SM(A,ra)],scAlt,
 have(SM3,apply('flt3_signed_residue_cube',[...A,ra]),have(signedAlt(A),apply('flt3_signed_cube9',A),
 cases(scAlt,cubSM(A,1),intro(absurd(mp(M(9,cube(ra),1),'hyp',sc1))),
 have(cubSM(A,8),mp(neg(cubSM(A,1)),'hyp','hyp'),intro(sc8))))))
const names=['flt3_nat_cube9','flt3_signed_cast_cube9']
lemma('scope_flt3_residue',[],[],conj(...names.map(k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))})),pack(...names.map(k=>use(k))))
const proof=request('scope_flt3_residue'),task=['pa',proof[1],'?'];const worker=prover([]);try{console.log('bytes',JSON.stringify(proof).length);const now=Date.now(),r=process.argv.includes('--trial')?await worker.attempt(task,proof[2]):await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({goal,path,reason})=>({goal,path,reason}))));process.exitCode=1}else{if(r.kernel)saveResult(r,resolve(process.argv[2]));console.log('accepted',Date.now()-now,r.kernel)}}finally{await worker.close()}
