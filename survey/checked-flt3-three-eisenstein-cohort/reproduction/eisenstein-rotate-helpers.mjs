import {icode,ecode,flat,i0,i1,i2,iN,inorm,imag,ieq,ineg,iadd,isub,imul,isq,ezero,eone,omega,lambda,escalar,enorm,eeq,eadd,eneg,esub,emul,econj,enraw,normG,eNonzero,iSym,iTrans,iAddCong,iNegCong,iSubCong,iMulCong,eRefl,eSym,eTrans,eAddCong,eNegCong,eSubCong,eMulCong,eAssoc,eComm,normCong,normalizeI,normalizeE} from './eisenstein-core-helpers.mjs'
import {IRes,DivE,lRes,rCong,rAdd,rMul,rNat,rScaleZero,rNegZero,rChange,l2Res} from './eisenstein-lambda-helpers.mjs'
import './eisenstein-lambda-prime-helpers.mjs'
import {IMod,EMod,eModTrans,eModMul,eModAdd,eCube,iModRes,resIMod} from './eisenstein-mod-helpers.mjs'
import {L2,W2} from './eisenstein-lambda-powers.mjs'
import './eisenstein-lambda-four-helpers.mjs'
import {vars,v,s,add,mul,eq,le,lt,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,witness,witnesses,congr,gap} from '../tools/calculus.mjs'
import {change,ne} from '../tools/order.mjs'
import {either} from '../tools/sequence.mjs'
import {modEq as M} from '../tools/graphs.mjs'
import {msym,mtrans,changeM,unpackMod} from '../tools/modular.mjs'
import {iff} from '../tools/divisibility.mjs'
const A=ecode(),B=ecode(),AB=eadd(A,B),em=emul,[a,b]=A,[c,d]=B
const orList=xs=>xs.reduceRight((b,a)=>either(a,b))
const altProof=(xs,i,p)=>xs.length===1?p:i===0?intro(absurd(mp(xs[0],'hyp',p))):intro(altProof(xs.slice(1),i-1,p))
const splitAlt=(xs,goal,cb,source='hyp',idx=0)=>xs.length===1?have(xs[0],source,cb(idx)):have(orList(xs),source,cases(goal,xs[0],cb(idx),splitAlt(xs.slice(1),goal,cb,mp(neg(xs[0]),'hyp','hyp'),idx+1)))
const residues=A=>[0,1,2].map(i=>IRes(3,A,i))
const forms=[AB,eadd(A,em(omega,B)),eadd(A,em(W2,B))].map(X=>DivE(L2,X)),goal=orList(forms)
const constMod=(m,a,b)=>witnesses([Math.max(0,(b-a)/m),Math.max(0,(a-b)/m)],'ring')
const val=t=>typeof t==='number'?t:t[0]==='+'?val(t[1])+val(t[2]):t[0]==='*'?val(t[1])*val(t[2]):(()=>{throw Error('unsupported const')})()
const cIM=(m,A,B)=>{const l=val(add(A[0],B[1])),r=val(add(A[1],B[0]));if((l-r)%m!==0)throw Error('noncongruent constants');return witnesses([Math.max(0,(r-l)/m),Math.max(0,(l-r)/m)],'ring')}
const rem=n=>((n%3)+3)%3
const mRef=(X)=>both(use('ei_imod_reflexive',...flat(3,X[0])),use('ei_imod_reflexive',...flat(3,X[1])))
const eSum=(X,Y)=>apply('ei_emod_sum_3',flat(X,Y))
const sumR=(X,T,rr,h)=>{const S=iadd(X[0],X[1]),R=iadd(T[0],T[1]);return changeM(3,S[0],add(S[1],rr),add(S[0],R[1]),add(S[1],R[0]),apply('ei_emod_sum_3',flat(X,T),[h]))}
const normalizedR=(X,rr)=>lRes(X,rr)
const branch=(i,j,k,l)=>{
 const S=[iN(i),iN(j)],T=[iN(k),iN(l)],SPlusT=eadd(S,T),rr=i+j+k+l,rb=k+l
 const modA=both(resIMod(3,a,i),resIMod(3,b,j)),modB=both(resIMod(3,c,k),resIMod(3,d,l))
 const modSum=eModAdd(3,A,S,B,T,modA,modB)
 if(rem(rb)===0){
  const z=rChange(3,iadd(c,d),rb,0,sumR(B,T,rb,modB),constMod(3,rb,0))
  return absurd(mp(DivE(lambda,B),'hyp',apply('ei_lambda_dvd_backward',flat(B),[z])))
 }
 if(rem(rr)!==0){
  const r0=rem(rr),rp=sumR(AB,SPlusT,rr,modSum),rp0=apply('ei_ires_unique_mod',flat(iadd(AB[0],AB[1]),rr,0),[rp,'hyp'])
  const bad=apply('nat_mod_eq_eq_of_lt_of_lt',[3,r0,0],[mtrans(3,r0,rr,0,msym(3,rr,r0,constMod(3,rr,r0)),rp0),witness(2-r0),witness(2)])
  return absurd(mp(eq(0,r0),ne(0,r0,witness(r0-1)),sym(bad)))
 }
 const choices=[T,em(omega,T),em(W2,T)],actual=[B,em(omega,B),em(W2,B)]
 const index=choices.findIndex(X=>X.every(C=>rem(val(C[0])-val(C[1]))===0)) // search after adding S below
 const n=choices.findIndex(X=>eadd(S,X).every(C=>rem(val(C[0])-val(C[1]))===0))
 if(n<0)throw Error('rotation missing '+[i,j,k,l])
 const R=choices[n],B0=actual[n],Sum=eadd(A,B0),SumConst=eadd(S,R)
 const modRot=n===0?modB:eModMul(3,n===1?omega:W2,n===1?omega:W2,B,T,mRef(n===1?omega:W2),modB)
 const bothZero=eModTrans(3,Sum,SumConst,ezero,eModAdd(3,A,S,B0,R,modA,modRot),both(cIM(3,SumConst[0],i0),cIM(3,SumConst[1],i0)))
 const source=unpack([IMod(3,Sum[0],i0),IMod(3,Sum[1],i0)],bothZero,apply('ei_lambda2_backward',flat(Sum),[both(iModRes(3,Sum[0],0),iModRes(3,Sum[1],0))]))
 return altProof(forms,n,source)
}
const split=(A,body)=>splitAlt(residues(A),goal,body,use('ei_signed_residue_three',...flat(A)))
lemma('ei_lambda_rotate_square',flat(A,B),[lRes(AB,0),neg(DivE(lambda,B))],goal,
 split(a,i=>split(b,j=>split(c,k=>split(d,l=>branch(i,j,k,l))))))
