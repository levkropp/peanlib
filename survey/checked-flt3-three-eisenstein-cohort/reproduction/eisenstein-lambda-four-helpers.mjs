import {icode,ecode,flat,i0,i1,i2,iN,inorm,imag,ieq,ineg,iadd,isub,imul,isq,ezero,eone,omega,lambda,escalar,enorm,eeq,eadd,eneg,esub,emul,econj,enraw,normG,eNonzero,iSym,iTrans,iAddCong,iNegCong,iSubCong,iMulCong,eRefl,eSym,eTrans,eAddCong,eNegCong,eSubCong,eMulCong,eAssoc,eComm,normCong,normalizeI,normalizeE} from './eisenstein-core-helpers.mjs'
import {IRes,DivE,lRes,rCong,rAdd,rMul,rNat,rScaleZero,rNegZero,rChange,l2Res} from './eisenstein-lambda-helpers.mjs'
import './eisenstein-lambda-prime-helpers.mjs'
import {IMod,EMod,eModTrans,eModMul,eModAdd,eCube,iModRes,resIMod} from './eisenstein-mod-helpers.mjs'
import './eisenstein-cube-helpers.mjs'
import {L2,L3,L4,L6,W2} from './eisenstein-lambda-powers.mjs'
import {CubeG,MulG,Cubes} from './eisenstein-cubeg-helpers.mjs'
import {vars,v,s,add,mul,eq,le,lt,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,witness,witnesses,congr,gap} from '../tools/calculus.mjs'
import {change,ne} from '../tools/order.mjs'
import {either} from '../tools/sequence.mjs'
import {modEq as M} from '../tools/graphs.mjs'
import {msym,mtrans,changeM,unpackMod} from '../tools/modular.mjs'
import {iff} from '../tools/divisibility.mjs'
const A=ecode(),B=ecode(),C=ecode(),D=ecode(),P=ecode(),Q=ecode(),S=ecode(),T=ecode(),Z=ecode(),[m,u,w,u2,w2,r]=vars('m u w u2 w2 r')
const [a,b]=A,[ap,an]=a,[bp,bn]=b,em=emul,scalar=escalar(iN(m)),scP=em(scalar,P),scZ=(m,A)=>and(IRes(m,A[0],0),IRes(m,A[1],0))
lemma('ei_scalar_dvd_forward',flat(m,A),[DivE(scalar,A)],scZ(m,A),obtainAll(flat(P),eeq(scP,A),'hyp',unpack([ieq(scP[0],a),ieq(scP[1],b)],'hyp',
 both(rCong(m,scP[0],a,0,'hyp',rCong(m,imul(iN(m),P[0]),scP[0],0,'ring',rScaleZero(m,P[0]))),
 rCong(m,scP[1],b,0,'hyp',rCong(m,imul(iN(m),P[1]),scP[1],0,'ring',rScaleZero(m,P[1])))))))
const V=[[w,u],[w2,u2]],sv=em(scalar,V),iA=imul(iN(m),V[0]),iB=imul(iN(m),V[1])
lemma('ei_scalar_dvd_backward',flat(m,A),[scZ(m,A)],DivE(scalar,A),unpack([IRes(m,a,0),IRes(m,b,0)],'hyp',unpackMod(m,ap,add(an,0),u,w,unpackMod(m,bp,add(bn,0),u2,w2,
 witnesses(flat(V),both(iTrans(sv[0],iA,a,'ring',via(add(add(an,0),mul(m,w)),'ring',add(ap,mul(m,u)),sym(),'ring')),
 iTrans(sv[1],iB,b,'ring',via(add(add(bn,0),mul(m,w2)),'ring',add(bp,mul(m,u2)),sym(),'ring'))))))))
lemma('ei_scalar_dvd_iff',flat(m,A),[],iff(DivE(scalar,A),scZ(m,A)),both(use('ei_scalar_dvd_forward',...flat(m,A)),use('ei_scalar_dvd_backward',...flat(m,A))))
const N9=escalar(iN(9))
lemma('ei_lambda4_divides_scalar9',[],[],DivE(L4,N9),witnesses(flat(omega),both('ring','ring')))
lemma('ei_scalar9_divides_lambda4',[],[],DivE(N9,L4),witnesses(flat(W2),eSym(L4,em(N9,W2),use('ei_lambda4_is_scalar9_unit'))))
lemma('ei_lambda4_mod9_forward',flat(A),[DivE(L4,A)],EMod(9,A,ezero),have(DivE(N9,A),apply('ei_ediv_trans',flat(N9,L4,A),[use('ei_scalar9_divides_lambda4'),'hyp']),unpack([IRes(9,a,0),IRes(9,b,0)],apply('ei_scalar_dvd_forward',flat(9,A)),both(resIMod(9,a,0),resIMod(9,b,0)))))
lemma('ei_lambda4_mod9_backward',flat(A),[EMod(9,A,ezero)],DivE(L4,A),unpack([IMod(9,a,i0),IMod(9,b,i0)],'hyp',apply('ei_ediv_trans',flat(L4,N9,A),[use('ei_lambda4_divides_scalar9'),apply('ei_scalar_dvd_backward',flat(9,A),[both(iModRes(9,a,0),iModRes(9,b,0))])])))
lemma('ei_lambda4_mod9_iff',flat(A),[],iff(DivE(L4,A),EMod(9,A,ezero)),both(use('ei_lambda4_mod9_forward',...flat(A)),use('ei_lambda4_mod9_backward',...flat(A))))
const [c,d]=B,RA=IMod(9,a,c),RB=IMod(9,b,d)
const imodDown=(A,B)=>apply('nat_mod_eq_of_dvd',[3,9,add(A[0],B[1]),add(A[1],B[0])],[witness(3),'hyp'])
lemma('ei_emod9_to3',flat(A,B),[EMod(9,A,B)],EMod(3,A,B),unpack([RA,RB],'hyp',both(imodDown(a,c),imodDown(b,d))))
const sumA=iadd(a,b),sumB=iadd(c,d)
lemma('ei_emod_sum_3',flat(A,B),[EMod(3,A,B)],IMod(3,sumA,sumB),unpack([IMod(3,a,c),IMod(3,b,d)],'hyp',apply('ei_imod_add',flat(3,a,c,b,d))))
const rSum=iadd(iN(r),i0)
lemma('ei_scalar_congruence_lambda_residue',flat(A,r),[EMod(3,A,escalar(iN(r)))],lRes(A,r),
 changeM(3,sumA[0],add(sumA[1],r),add(sumA[0],rSum[1]),add(sumA[1],rSum[0]),apply('ei_emod_sum_3',flat(A,escalar(iN(r))))))
const eqM=(m,A,B,p='hyp')=>unpack([ieq(A[0],B[0]),ieq(A[1],B[1])],p,both(apply('ei_imod_from_eq',flat(m,A[0],B[0])),apply('ei_imod_from_eq',flat(m,A[1],B[1]))))
lemma('ei_emod_eq_congr',flat(m,A,B,C),[eeq(A,B),EMod(m,A,C)],EMod(m,B,C),eModTrans(m,B,A,C,apply('ei_emod_sym',flat(m,A,B),[eqM(m,A,B)])))
const PS=[i1,i0],NS=[iN(8),i0],res=[PS,NS],resForms=P=>res.map(R=>EMod(9,P,R))
const pAlt=either(...resForms(P)),qAlt=either(...resForms(Q))
const eSum=eadd(P,Q),sumS=(i,j)=>eadd(res[i],res[j]),sumR=(i,j)=>i===0&&j===0?2:i===1&&j===1?16:9
const constMod=(m,a,b)=>witnesses([Math.max(0,(b-a)/m),Math.max(0,(a-b)/m)],'ring')
const val=t=>typeof t==='number'?t:t[0]==='+'?val(t[1])+val(t[2]):t[0]==='*'?val(t[1])*val(t[2]):(()=>{throw Error('unsupported constant')})()
const cIM=(m,A,B)=>{const l=val(add(A[0],B[1])),r=val(add(A[1],B[0]));return witnesses([Math.max(0,(r-l)/m),Math.max(0,(l-r)/m)],'ring')}
const bad=(i,j)=>{
 const rr=sumR(i,j),s=rr%3,S0=escalar(iN(rr)),r9=apply('ei_emod_eq_congr',flat(9,eSum,Z,sumS(i,j)),['hyp',eModAdd(9,P,res[i],Q,res[j])])
 if(i!==j)return apply('ei_lambda4_mod9_backward',flat(Z),[eModTrans(9,Z,sumS(i,j),ezero,r9,both(cIM(9,sumS(i,j)[0],i0),cIM(9,sumS(i,j)[1],i0)))])
 const r3=apply('ei_emod9_to3',flat(Z,sumS(i,j)),[r9])
 const zeroR=apply('ei_lambda_dvd_forward',flat(Z))
 const rr3=apply('ei_scalar_congruence_lambda_residue',flat(Z,rr),[eModTrans(3,Z,sumS(i,j),S0,r3,eqM(3,sumS(i,j),S0,both('ring','ring')))])
 const rem=apply('ei_ires_unique_mod',flat(iadd(Z[0],Z[1]),rr,0),[rr3,zeroR])
 const badEq=apply('nat_mod_eq_eq_of_lt_of_lt',[3,s,0],[mtrans(3,s,rr,0, msym(3,rr,s,constMod(3,rr,s)),rem),witness(2-s),witness(2)])
 return absurd(mp(eq(0,s),ne(0,s,witness(s-1)),sym(badEq)))
}
const goal=DivE(L4,Z),choose=(R,forms,body)=>cases(goal,forms[0],body(0),have(forms[1],mp(neg(forms[0]),'hyp','hyp'),body(1)))
lemma('ei_lambda_cube_sum_four',flat(A,B,P,Q,Z),[neg(DivE(lambda,A)),neg(DivE(lambda,B)),CubeG(A,P),CubeG(B,Q),eeq(eSum,Z),DivE(lambda,Z)],goal,
 obtainAll(flat(S),Cubes(A,S,P),'hyp',unpack([MulG(A,A,S),MulG(S,A,P)],'hyp',obtainAll(flat(T),Cubes(B,T,Q),'hyp',unpack([MulG(B,B,T),MulG(T,B,Q)],'hyp',
 have(pAlt,apply('ei_lambda_free_cube_nine',flat(A,S,P)),have(qAlt,apply('ei_lambda_free_cube_nine',flat(B,T,Q)),choose(P,resForms(P),i=>choose(Q,resForms(Q),j=>bad(i,j))))))))))
