import {PN,Pos,Neg,Nonneg,rawPell} from './pell-general-invariants.mjs'
import {icode,ecode,flat,imag,inorm,i0,i1,iN,ineg,isq,imul,iadd,isub} from './eisenstein-core-helpers.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,congr,lemma,apply,use,have,spec,invoke,absurd,cases,entries,request,lower} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelMulLt,posSucc,posMul} from '../tools/order.mjs'
import {pos} from '../tools/divisibility.mjs'
import {sq} from '../tools/sqrt.mjs'
import {either} from '../tools/sequence.mjs'
const D=icode(),B=ecode(),[dp,dn]=D,[U,V]=B,[up,un]=U,[vp,vn]=V,uu=imag(U),vv=imag(V),E=[iN(uu),iN(vv)]
const conjEq=(A,B)=>conj(...flat(A).map((v,i)=>eq(v,flat(B)[i])))
const istar=A=>[A[0],ineg(A[1])]
const nstar=A=>[ineg(A[0]),ineg(A[1])]
const choices=[E,istar(E),nstar(E),nstar(istar(E))]
export const magVariant=(B,E)=>variantOrList([E,istar(E),nstar(E),nstar(istar(E))].map(A=>conjEq(B,A)))
const qs=choices.map(A=>conjEq(B,A))
export const variantOrList=qs=>qs.length===1?qs[0]:either(qs[0],variantOrList(qs.slice(1)))
const orAt=(qs,i,p)=>{
 if(qs.length===1)return p
 return i===0?intro(absurd(mp(qs[0],'hyp',p))):intro(orAt(qs.slice(1),i-1,p))
}
const branch=(i,x,y)=>orAt(qs,i,pack(rw(x,0,'hyp','ring'),rw(x,0,'hyp','ring'),rw(y,0,'hyp','ring'),rw(y,0,'hyp','ring')))
const posNeg=have(eq(un,0),apply('signed_nonzero_negative_forces_zero_positive',[un,up],[via(mul(up,un),'ring','hyp'),'hyp']),
 cases(variantOrList(qs),eq(vp,0),branch(1,un,vp),
 have(eq(vn,0),apply('signed_nonzero_negative_forces_zero_positive',[vn,vp],[via(mul(vp,vn),'ring','hyp'),'hyp']),branch(0,un,vn))))
const negPos=cases(variantOrList(qs),eq(vp,0),branch(2,up,vp),
 have(eq(vn,0),apply('signed_nonzero_negative_forces_zero_positive',[vn,vp],[via(mul(vp,vn),'ring','hyp'),'hyp']),branch(3,up,vn)))
const variants=cases(variantOrList(qs),eq(up,0),negPos,posNeg)
const baseNorm=PN(D,U,V)
const magNorm=via(add(sq(uu),mul(dn,sq(vv))),'ring',add(1,mul(dp,sq(vv))),'hyp','ring')
const magNZ=apply('pell_general_x_nonzero',flat(D,B),['hyp','hyp','hyp','hyp',weaken(dn,dp,'hyp')])
const magPos=pos(uu,magNZ)
const target=conj(inorm(E[0]),inorm(E[1]),rawPell(D,E[0],E[1]),Pos(E[0]),Nonneg(E[1]),variantOrList(qs))
lemma('pell_positive_variant',flat(D,B),[inorm(D),inorm(U),inorm(V),rawPell(D,U,V),Pos(D)],target,
 have(baseNorm,apply('pell_general_norm_extract',flat(D,B)),pack('ring','ring',magNorm,magPos,zero(vv),variants)))
