import {icode,ecode,flat,i0,i1,i2,iN,inorm,imag,ieq,ineg,iadd,isub,imul,isq,ezero,eone,omega,lambda,escalar,enorm,eeq,eadd,eneg,esub,emul,econj,enraw,normG,eNonzero,iSym,iTrans,iAddCong,iNegCong,iSubCong,iMulCong,eRefl,eSym,eTrans,eAddCong,eNegCong,eSubCong,eMulCong,eAssoc,eComm,normCong,normalizeI,normalizeE} from './eisenstein-core-helpers.mjs'
import {units,UnitSet,orList,altProof,splitAlt} from './eisenstein-unit-helpers.mjs'
import {IRes,DivE,lRes,rCong,rAdd,rMul,rNat,rScaleZero,rNegZero,rChange,l2Res} from './eisenstein-lambda-helpers.mjs'
import {IMod,EMod,eModTrans,eModMul,eModAdd,iModTrans,iModRes,resIMod} from './eisenstein-mod-helpers.mjs'
import {L2,W2} from './eisenstein-lambda-powers.mjs'
import './eisenstein-lambda-four-helpers.mjs'
import {UnitE} from './eisenstein-domain-helpers.mjs'
import {CubeG,MulG,Cubes} from './eisenstein-cubeg-helpers.mjs'
import {vars,v,s,add,mul,eq,le,lt,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,witness,witnesses,congr,gap} from '../tools/calculus.mjs'
import {ne} from '../tools/order.mjs'
import {either} from '../tools/sequence.mjs'
import {modEq as M} from '../tools/graphs.mjs'
import {msym,mtrans,changeM,unpackMod} from '../tools/modular.mjs'
const A=ecode(),B=ecode(),P=ecode(),Q=ecode(),U=ecode(),Z=ecode(),S=ecode(),T=ecode()
const em=emul,sum=eadd(P,em(U,Q)),goal=either(eeq(U,eone),eeq(U,eneg(eone)))
const residues=[eone,escalar(iN(8))]
const forms=P=>residues.map(R=>EMod(9,P,R))
const cIM=(m,A,B)=>{const val=t=>typeof t==='number'?t:t[0]==='+'?val(t[1])+val(t[2]):t[0]==='*'?val(t[1])*val(t[2]):(()=>{throw Error('unsupported const')})();const l=val(add(A[0],B[1])),r=val(add(A[1],B[0]));if((l-r)%m!==0)throw Error('noncongruent constants');return witnesses([Math.max(0,(r-l)/m),Math.max(0,(l-r)/m)],'ring')}
const val=t=>typeof t==='number'?t:t[0]==='+'?val(t[1])+val(t[2]):t[0]==='*'?val(t[1])*val(t[2]):(()=>{throw Error('unsupported const')})()
const eqM=(A,B)=>unpack([ieq(A[0],B[0]),ieq(A[1],B[1])],'hyp',both(apply('ei_imod_from_eq',flat(3,A[0],B[0])),apply('ei_imod_from_eq',flat(3,A[1],B[1]))))
const down=(A,B)=>apply('ei_emod9_to3',flat(A,B))
const branch=(i,j,k)=>{
 if(k===0)return altProof([eeq(U,eone),eeq(U,eneg(eone))],0,'hyp')
 if(k===1)return altProof([eeq(U,eone),eeq(U,eneg(eone))],1,'hyp')
 const R=residues[i],Q0=residues[j],U0=units[k],sum0=eadd(R,em(U0,Q0)),rr=((val(sum0[1][0])-val(sum0[1][1]))%3+3)%3
 if(rr===0)throw Error('unexpected unit imaginary remainder')
 const zMod=apply('ei_emod_eq_congr',flat(3,sum,Z,sum0),['hyp',eModAdd(3,P,R,em(U,Q),em(U0,Q0),down(P,R),eModMul(3,U,U0,Q,Q0,eqM(U,U0),down(Q,Q0)))])
 const zIm=right(IMod(3,Z[0],sum0[0]),zMod)
 const zR=iModRes(3,Z[1],rr,iModTrans(3,Z[1],sum0[1],iN(rr),zIm,cIM(3,sum0[1],iN(rr))))
 const z0=right(IRes(3,Z[0],0),apply('ei_lambda2_forward',flat(Z)))
 const mod=apply('ei_ires_unique_mod',flat(Z[1],rr,0),[zR,z0])
 const eqBad=apply('nat_mod_eq_eq_of_lt_of_lt',[3,rr,0],[mod,witness(2-rr),witness(2)])
 return absurd(mp(eq(0,rr),ne(0,rr,witness(rr-1)),sym(eqBad)))
}
const inner=splitAlt(forms(P),goal,i=>splitAlt(forms(Q),goal,j=>splitAlt(units.map(u=>eeq(U,u)),goal,k=>branch(i,j,k),apply('ei_unit_general_classification',flat(U)))))
lemma('ei_lambda_unit_sign_reduce',flat(A,B,P,Q,U,Z),[neg(DivE(lambda,A)),neg(DivE(lambda,B)),CubeG(A,P),CubeG(B,Q),UnitE(U),eeq(sum,Z),DivE(L2,Z)],goal,
 obtainAll(flat(S),Cubes(A,S,P),'hyp',unpack([MulG(A,A,S),MulG(S,A,P)],'hyp',obtainAll(flat(T),Cubes(B,T,Q),'hyp',unpack([MulG(B,B,T),MulG(T,B,Q)],'hyp',
 have(orList(forms(P)),apply('ei_lambda_free_cube_nine',flat(A,S,P)),have(orList(forms(Q)),apply('ei_lambda_free_cube_nine',flat(B,T,Q)),inner)))))))
