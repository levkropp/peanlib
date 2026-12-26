import {icode,ecode,flat,i0,i1,i2,iN,inorm,imag,ieq,ineg,iadd,isub,imul,isq,ezero,eone,omega,lambda,escalar,enorm,eeq,eadd,eneg,esub,emul,econj,enraw,normG,eNonzero,iSym,iTrans,iAddCong,iNegCong,iSubCong,iMulCong,eRefl,eSym,eTrans,eAddCong,eNegCong,eSubCong,eMulCong,normCong,normalizeI,normalizeE} from './eisenstein-core-helpers.mjs'
import {IRes,DivE,lRes,rCong,rAdd,rMul,rNat,rScaleZero,rNegZero,rChange} from './eisenstein-lambda-helpers.mjs'
import {vars,v,add,mul,eq,le,lt,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,witness,witnesses,congr,gap} from '../tools/calculus.mjs'
import {change,ne,strict,unsucc,eqLE,zero} from '../tools/order.mjs'
import {either} from '../tools/sequence.mjs'
import {modEq as M,division as D} from '../tools/graphs.mjs'
import {msym,mtrans,changeM,unpackMod} from '../tools/modular.mjs'
import {iff,pos} from '../tools/divisibility.mjs'
const A=icode(),B=icode(),X=[A,B],Y=ecode(),[ap,an]=A,[a,q,r,k,s,t]=vars('a q r k s t')
const orList=xs=>xs.reduceRight((b,a)=>either(a,b))
const altProof=(xs,i,p)=>xs.length===1?p:i===0?intro(absurd(mp(xs[0],'hyp',p))):intro(altProof(xs.slice(1),i-1,p))
const splitAlt=(xs,goal,cb,source='hyp',idx=0)=>xs.length===1?have(xs[0],source,cb(idx)):have(orList(xs),source,cases(goal,xs[0],cb(idx),splitAlt(xs.slice(1),goal,cb,mp(neg(xs[0]),'hyp','hyp'),idx+1)))
const smallResidues=x=>[0,1,2].map(i=>eq(x,i)),natResidues=x=>[0,1,2].map(i=>M(3,x,i)),signedResidues=A=>[0,1,2].map(i=>IRes(3,A,i))
const small3=orList(smallResidues(r))
lemma('ei_small_three',[r],[lt(r,3)],small3,cases(small3,eq(r,0),altProof(smallResidues(r),0,'hyp'),
 cases(small3,eq(r,1),altProof(smallResidues(r),1,'hyp'),altProof(smallResidues(r),2,eqLE(r,2,unsucc(r,2,'hyp'),strict(1,r,pos(r),intro(mp(eq(r,1),'hyp',sym()))))))))
const natAlt=orList(natResidues(a))
lemma('ei_nat_residue_three',[a],[],natAlt,obtainAll([q,r],D(a,3,q,r),apply('division_total',[a,3],[witness(2)]),unpack([lt(r,3),eq(add(mul(3,q),r),a)],'hyp',
 splitAlt(smallResidues(r),natAlt,i=>altProof(natResidues(a),i,witnesses([0,q],via(a,'ring',add(mul(3,q),r),sym(),add(mul(3,q),i),rw(r,i,'hyp','ring'),'ring'))),apply('ei_small_three',[r])))))
const signedAlt=orList(signedResidues(A))
const constMod=(m,a,b)=>witnesses([Math.max(0,(b-a)/m),Math.max(0,(a-b)/m)],'ring')
const branch=(i,j)=>{
 const rr=(i-j+3)%3
 return altProof(signedResidues(A),rr,mtrans(3,ap,i,add(an,rr),'hyp',mtrans(3,i,add(j,rr),add(an,rr),
 changeM(3,i,add(j,rr),i,j+rr,constMod(3,i,j+rr)),msym(3,add(an,rr),add(j,rr),apply('nat_mod_eq_add_right',[3,an,j,rr])))))
}
lemma('ei_signed_residue_three',flat(A),[],signedAlt,splitAlt(natResidues(ap),signedAlt,i=>splitAlt(natResidues(an),signedAlt,j=>branch(i,j),use('ei_nat_residue_three',an)),use('ei_nat_residue_three',ap)))
const XS=iadd(X[0],X[1]),YS=iadd(Y[0],Y[1]),XY=emul(X,Y),XYS=iadd(XY[0],XY[1]),PS=imul(XS,YS),Scale=ineg(imul(iN(3),imul(X[1],Y[1]))),Sum=iadd(PS,Scale)
lemma('ei_lambda_residue_product',flat(X,Y,r,s),[lRes(X,r),lRes(Y,s)],lRes(XY,mul(r,s)),
 rCong(3,Sum,XYS,mul(r,s),'ring',rChange(3,Sum,add(mul(r,s),0),mul(r,s),rAdd(3,PS,Scale,mul(r,s),0,rMul(3,XS,YS,r,s),rNegZero(3,imul(iN(3),imul(X[1],Y[1])),rScaleZero(3,imul(X[1],Y[1])))),changeM(3,add(mul(r,s),0),mul(r,s),mul(r,s),mul(r,s),use('nat_mod_eq_refl',3,mul(r,s))))))
lemma('ei_ires_unique_mod',flat(A,r,s),[IRes(3,A,r),IRes(3,A,s)],M(3,r,s),
 apply('nat_mod_eq_add_left_cancel_prime',[3,r,s,an],[mtrans(3,add(an,r),ap,add(an,s),msym(3,ap,add(an,r)))]))
const resPrime=orList([lRes(X,0),lRes(Y,0)])
const contradiction=(i,j)=>{
 const z=(i*j)%3
 const c=apply('ei_ires_unique_mod',flat(XYS,mul(i,j),0),[apply('ei_lambda_residue_product',flat(X,Y,i,j)),'hyp'])
 return absurd(mp(eq(0,z),ne(0,z,witness(z-1)),sym(apply('nat_mod_eq_eq_of_lt_of_lt',[3,z,0],[mtrans(3,z,mul(i,j),0,msym(3,mul(i,j),z,changeM(3,mul(i,j),z,i*j,z,constMod(3,i*j,z))),c),witness(2-z),witness(2)]))))
}
lemma('ei_lambda_prime_residue',flat(X,Y),[lRes(XY,0)],resPrime,splitAlt(signedResidues(XS),resPrime,i=>i===0?altProof([lRes(X,0),lRes(Y,0)],0,'hyp'):
 splitAlt(signedResidues(YS),resPrime,j=>j===0?altProof([lRes(X,0),lRes(Y,0)],1,'hyp'):contradiction(i,j),use('ei_signed_residue_three',...flat(YS))),use('ei_signed_residue_three',...flat(XS))))
const primeGoal=either(DivE(lambda,X),DivE(lambda,Y))
lemma('ei_lambda_prime',flat(X,Y),[DivE(lambda,XY)],primeGoal,
 have(lRes(XY,0),apply('ei_lambda_dvd_forward',flat(XY)),splitAlt([lRes(X,0),lRes(Y,0)],primeGoal,i=>altProof([DivE(lambda,X),DivE(lambda,Y)],i,apply('ei_lambda_dvd_backward',flat(i===0?X:Y))),apply('ei_lambda_prime_residue',flat(X,Y)))))
