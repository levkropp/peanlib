import {icode,ecode,flat,i0,i1,i2,iN,inorm,imag,ieq,ineg,iadd,isub,imul,isq,ezero,eone,omega,lambda,escalar,enorm,eeq,eadd,eneg,esub,emul,econj,enraw,normG,eNonzero,iSym,iTrans,iAddCong,iNegCong,iSubCong,iMulCong,eRefl,eSym,eTrans,eAddCong,eNegCong,eSubCong,eMulCong,normCong,normalizeI,normalizeE} from './eisenstein-core-helpers.mjs'
import {IRes,DivE,lRes,rCong,rAdd,rMul,rNat,rScaleZero,rNegZero,rChange} from './eisenstein-lambda-helpers.mjs'
import {IMod,EMod,iModRes,resIMod,eModTrans,eModMul,eCube} from './eisenstein-mod-helpers.mjs'
import {vars,v,add,mul,eq,le,lt,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,witness,witnesses,congr,gap} from '../tools/calculus.mjs'
import {change,ne,strict,unsucc,eqLE,zero} from '../tools/order.mjs'
import {either} from '../tools/sequence.mjs'
import {modEq as M,division as D} from '../tools/graphs.mjs'
import {msym,mtrans,changeM,unpackMod} from '../tools/modular.mjs'
import {iff,pos} from '../tools/divisibility.mjs'
const A=icode(),B=icode(),X=[A,B],[ap,an]=A,[a,q,r]=vars('a q r')
const orList=xs=>xs.reduceRight((b,a)=>either(a,b))
const altProof=(xs,i,p)=>xs.length===1?p:i===0?intro(absurd(mp(xs[0],'hyp',p))):intro(altProof(xs.slice(1),i-1,p))
const splitAlt=(xs,goal,cb,source='hyp',idx=0)=>xs.length===1?have(xs[0],source,cb(idx)):have(orList(xs),source,cases(goal,xs[0],cb(idx),splitAlt(xs.slice(1),goal,cb,mp(neg(xs[0]),'hyp','hyp'),idx+1)))
const digits=Array.from({length:9},(_,i)=>i),smallResidues=x=>digits.map(i=>eq(x,i)),natResidues=x=>digits.map(i=>M(9,x,i)),signedResidues=A=>digits.map(i=>IRes(9,A,i))
const small9=orList(smallResidues(r))
const walk=i=>i===8?altProof(smallResidues(r),8,eqLE(r,8,unsucc(r,8,'hyp'),'hyp')):
 cases(small9,eq(r,i),altProof(smallResidues(r),i,'hyp'),have(le(i+1,r),strict(i,r,'hyp',intro(mp(eq(r,i),'hyp',sym()))),walk(i+1)))
lemma('ei_small_nine',[r],[lt(r,9)],small9,have(le(0,r),zero(r),walk(0)))
const natAlt=orList(natResidues(a))
lemma('ei_nat_residue_nine',[a],[],natAlt,obtainAll([q,r],D(a,9,q,r),apply('division_total',[a,9],[witness(8)]),unpack([lt(r,9),eq(add(mul(9,q),r),a)],'hyp',
 splitAlt(smallResidues(r),natAlt,i=>altProof(natResidues(a),i,witnesses([0,q],via(a,'ring',add(mul(9,q),r),sym(),add(mul(9,q),i),rw(r,i,'hyp','ring'),'ring'))),apply('ei_small_nine',[r])))))
const signedAlt=orList(signedResidues(A))
const constMod=(m,a,b)=>witnesses([Math.max(0,(b-a)/m),Math.max(0,(a-b)/m)],'ring')
const branch=(i,j)=>{
 const rr=(i-j+9)%9
 return altProof(signedResidues(A),rr,mtrans(9,ap,i,add(an,rr),'hyp',mtrans(9,i,add(j,rr),add(an,rr),
 changeM(9,i,add(j,rr),i,j+rr,constMod(9,i,j+rr)),msym(9,add(an,rr),add(j,rr),apply('nat_mod_eq_add_right',[9,an,j,rr])))))
}
lemma('ei_signed_residue_nine',flat(A),[],signedAlt,splitAlt(natResidues(ap),signedAlt,i=>splitAlt(natResidues(an),signedAlt,j=>branch(i,j),use('ei_nat_residue_nine',an)),use('ei_nat_residue_nine',ap)))
const W=ecode(),Z=ecode(),T0=ecode(),Q0=ecode(),R0=ecode()
const result=Z=>either(EMod(9,Z,[i1,i0]),EMod(9,Z,[iN(8),i0]))
const goal=result(Z)
const mod3zero=(i,j)=>rChange(3,iadd(A,B),add(i,j),0,apply('nat_mod_eq_of_dvd',[3,9,iadd(A,B)[0],add(iadd(A,B)[1],add(i,j))],[witness(3),rAdd(9,A,B,i,j)]),changeM(3,add(i,j),0,i+j,0,constMod(3,i+j,0)))
const val=t=>typeof t==='number'?t:t[0]==='+'?val(t[1])+val(t[2]):t[0]==='*'?val(t[1])*val(t[2]):(()=>{throw Error('unsupported const '+JSON.stringify(t))})()
const constIM=(m,A,B)=>{const l=val(add(A[0],B[1])),r=val(add(A[1],B[0]));if((l-r)%m!==0)throw Error('not congruent '+l+' '+r);return witnesses([Math.max(0,(r-l)/m),Math.max(0,(l-r)/m)],'ring')}
const emodEq=(m,A,B,p='hyp')=>unpack([ieq(A[0],B[0]),ieq(A[1],B[1])],p,both(apply('ei_imod_from_eq',flat(m,A[0],B[0])),apply('ei_imod_from_eq',flat(m,A[1],B[1]))))
const emodEqRev=(m,A,B,p='hyp')=>apply('ei_emod_sym',flat(m,A,B),[emodEq(m,A,B,p)])
const e1=eModTrans(9,W,emul(X,X),emul(T0,T0),emodEqRev(9,emul(X,X),W),eModMul(9,X,T0,X,T0))
const e2=eModTrans(9,W,emul(T0,T0),Q0,e1)
const e3=eModTrans(9,Z,emul(W,X),emul(Q0,T0),emodEqRev(9,emul(W,X),Z),eModMul(9,W,Q0,X,T0,e2,'hyp'))
lemma('ei_cube_mod_steps',flat(X,W,Z,T0,Q0,R0),[eeq(emul(X,X),W),eeq(emul(W,X),Z),EMod(9,X,T0),EMod(9,emul(T0,T0),Q0),EMod(9,emul(Q0,T0),R0)],EMod(9,Z,R0),eModTrans(9,Z,emul(Q0,T0),R0,e3))
const cubePair=(i,j)=>{
 if((i+j)%3===0)return absurd(mp(DivE(lambda,X),'hyp',apply('ei_lambda_dvd_backward',flat(X),[mod3zero(i,j)])))
 const residue=n=>(n%9+9)%9
 const T=[iN(i),iN(j)],S=emul(T,T),Q=[iN(residue(i*i-j*j)),iN(residue(2*i*j-j*j))],C=emul(Q,T),rb=residue(val(C[0][0])-val(C[0][1]))
 if(![1,8].includes(rb))throw Error('unexpected cube real '+i+' '+j)
 const V=[iN(rb),i0],p=apply('ei_cube_mod_steps',flat(X,W,Z,T,Q,V),['hyp','hyp',both(resIMod(9,A,i),resIMod(9,B,j)),both(constIM(9,S[0],Q[0]),constIM(9,S[1],Q[1])),both(constIM(9,C[0],V[0]),constIM(9,C[1],V[1]))])
 return altProof([EMod(9,Z,[i1,i0]),EMod(9,Z,[iN(8),i0])],rb===1?0:1,p)
}
lemma('ei_lambda_free_cube_nine',flat(X,W,Z),[neg(DivE(lambda,X)),eeq(emul(X,X),W),eeq(emul(W,X),Z)],goal,splitAlt(signedResidues(A),goal,i=>splitAlt(signedResidues(B),goal,j=>cubePair(i,j),use('ei_signed_residue_nine',...flat(B))),use('ei_signed_residue_nine',...flat(A))))
