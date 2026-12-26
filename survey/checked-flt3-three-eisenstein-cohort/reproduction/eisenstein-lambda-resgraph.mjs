import {icode,ecode,flat,i0,i1,i2,iN,inorm,imag,ieq,ineg,iadd,isub,imul,isq,ezero,eone,omega,lambda,escalar,enorm,eeq,eadd,eneg,esub,emul,econj,enraw,normG,eNonzero,iSym,iTrans,iAddCong,iNegCong,iSubCong,iMulCong,eRefl,eSym,eTrans,eAddCong,eNegCong,eSubCong,eMulCong,eAssoc,eComm,normCong,normalizeI,normalizeE} from './eisenstein-core-helpers.mjs'
import {IRes,DivE,lRes,rCong,rAdd,rMul,rNat,rScaleZero,rNegZero,rChange} from './eisenstein-lambda-helpers.mjs'
import './eisenstein-lambda-prime-helpers.mjs'
import {CubeG,MulG,Cubes} from './eisenstein-cubeg-helpers.mjs'
import {vars,v,s,add,mul,eq,le,lt,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,witness,witnesses,congr,gap} from '../tools/calculus.mjs'
import {either} from '../tools/sequence.mjs'
import {modEq as M} from '../tools/graphs.mjs'
import {msym,mtrans,changeM,unpackMod} from '../tools/modular.mjs'
const A=ecode(),B=ecode(),P=ecode(),Q=ecode(),S=ecode(),Z=ecode(),[r,t]=vars('r s')
const sum=X=>iadd(X[0],X[1]),[a,b]=A,[c,d]=B,AB=eadd(A,B),PQ=eadd(P,Q)
const lrCong=(A,B,r,h='hyp',k='hyp')=>apply('ei_lres_congr',flat(A,B,r),[h,k])
const lrAdd=(A,B,r,t,h='hyp',k='hyp')=>apply('ei_lres_add',flat(A,B,r,t),[h,k])
const lrChange=(A,r,t,h='hyp',k='hyp')=>rChange(3,sum(A),r,t,h,k)
lemma('ei_lres_congr',flat(A,B,r),[eeq(A,B),lRes(A,r)],lRes(B,r),unpack([ieq(a,c),ieq(b,d)],'hyp',rCong(3,sum(A),sum(B),r,iAddCong(a,c,b,d))))
lemma('ei_lres_add',flat(A,B,r,t),[lRes(A,r),lRes(B,t)],lRes(AB,add(r,t)),rCong(3,iadd(sum(A),sum(B)),sum(AB),add(r,t),'ring',rAdd(3,sum(A),sum(B),r,t)))
const r2=mul(r,r),r3=mul(r2,r)
lemma('ei_cube_graph_lres',flat(A,P,r),[CubeG(A,P),lRes(A,r)],lRes(P,r3),obtainAll(flat(S),Cubes(A,S,P),'hyp',unpack([MulG(A,A,S),MulG(S,A,P)],'hyp',
 have(lRes(S,r2),lrCong(emul(A,A),S,r2,'hyp',apply('ei_lambda_residue_product',flat(A,A,r,r))),lrCong(emul(S,A),P,r3,'hyp',apply('ei_lambda_residue_product',flat(S,A,r2,r)))))))
const residues=A=>[0,1,2].map(i=>lRes(A,i)),orList=xs=>xs.reduceRight((b,a)=>either(a,b))
const splitAlt=(xs,goal,cb,source='hyp',idx=0)=>xs.length===1?have(xs[0],source,cb(idx)):have(orList(xs),source,cases(goal,xs[0],cb(idx),splitAlt(xs.slice(1),goal,cb,mp(neg(xs[0]),'hyp','hyp'),idx+1)))
const constMod=(m,a,b)=>witnesses([Math.max(0,(b-a)/m),Math.max(0,(a-b)/m)],'ring')
const rCub=(A,P,i)=>lrChange(P,mul(mul(i,i),i),i,apply('ei_cube_graph_lres',flat(A,P,i)),changeM(3,mul(mul(i,i),i),i,i**3,i,constMod(3,i**3,i)))
const goal=lRes(AB,0)
const branch=(i,j)=>have(lRes(P,i),rCub(A,P,i),have(lRes(Q,j),rCub(B,Q,j),
 have(lRes(PQ,add(i,j)),lrAdd(P,Q,i,j),have(lRes(Z,add(i,j)),lrCong(PQ,Z,add(i,j)),
 have(lRes(Z,0),apply('ei_lambda_dvd_forward',flat(Z)),
 lrChange(AB,add(i,j),0,lrAdd(A,B,i,j),apply('ei_ires_unique_mod',flat(sum(Z),add(i,j),0))))))))
lemma('ei_lambda_cube_sum_implies_residue_sum',flat(A,B,P,Q,Z),[CubeG(A,P),CubeG(B,Q),eeq(PQ,Z),DivE(lambda,Z)],goal,
 splitAlt(residues(A),goal,i=>splitAlt(residues(B),goal,j=>branch(i,j),use('ei_signed_residue_three',...flat(sum(B)))),use('ei_signed_residue_three',...flat(sum(A)))))
