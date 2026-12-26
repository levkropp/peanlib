import {PN,Pos,rawPell} from './pell-general-invariants.mjs'
import {prodX,prodY} from './pell-general-product.mjs'
import {icode,ecode,flat,imag,inorm,ieq,iNormEq,i0,i1,ineg,isq,isub,imul,iadd,iSym,iTrans,iSubCong,iMulCong,normalizeI} from './eisenstein-core-helpers.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,congr,lemma,apply,use,have,spec,invoke,induct,absurd,cases} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,conflict,strict,ne,ltLe,leLt,weaken,convert,change,notLe,unsucc,plusLt,succLe,posSucc} from '../tools/order.mjs'
import {entry,modulus} from '../tools/sequence.mjs'
import {pair} from '../tools/matrix.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {appendCode,copyEntry} from '../tools/append.mjs'
import {readBack} from '../tools/tabulate.mjs'
export const ppRecord=([x,y])=>pair(pair(...x),pair(...y))
const coordEq=(A,B)=>flat(A).map((x,i)=>eq(x,flat(B)[i]))
const stateEq=(A,B)=>conj(...coordEq(A,B))
const ID=[i1,i0]
const D=icode(),A=ecode(),B=ecode(),C=ecode(),E=ecode(),F=ecode(),G=ecode(),H=ecode(),J=ecode()
const [X,Y,Z,a,b,c,d,n,i,x,y]=vars('codeX codeY codeZ code stride newCode newStride n i x y')
const stepRaw=(D,A,B)=>[prodX(D,B[0],B[1],A[0],A[1]),prodY(B[0],B[1],A[0],A[1])]
const stepParts=(D,A,B,C)=>[inorm(C[0]),ieq(stepRaw(D,A,B)[0],C[0]),inorm(C[1]),ieq(stepRaw(D,A,B)[1],C[1])]
export const PPStep=(D,A,B,C)=>conj(...stepParts(D,A,B,C))
const [rawX,rawY]=stepRaw(D,A,B)
const pp=(a,b,c,d,e='hyp')=>mp(eq(pair(a,b),pair(c,d)),use('pair_inj',a,b,c,d),e)
const ppInj=(A,B,e='hyp')=>{
 const e0=pp(pair(...A[0]),pair(...A[1]),pair(...B[0]),pair(...B[1]),e)
 const a=pp(...A[0],...B[0],left(eq(pair(...A[1]),pair(...B[1])),e0))
 const b=pp(...A[1],...B[1],right(eq(pair(...A[0]),pair(...B[0])),e0))
 return pack(left(eq(A[0][1],B[0][1]),a),right(eq(A[0][0],B[0][0]),a),left(eq(A[1][1],B[1][1]),b),right(eq(A[1][0],B[1][0]),b))
}
const replaceState=(predicate,A,B,h='hyp',proof='hyp')=>{
 const old=flat(A),out=flat(B),shape=xs=>[xs.slice(0,2),xs.slice(2,4)];let current=[...old];let d=proof
 for(let i=0;i<4;i++){const prev=[...current];const next=[...current];next[i]=out[i];d=change(k=>{const temp=[...prev];temp[i]=k;return predicate(shape(temp))},old[i],out[i],h,d);current=next}
 return d
}
lemma('pp_step_total',flat(D,A,B),[],exists(flat(C),PPStep(D,A,B,C)),
 normalizeI(rawX,C[0],normalizeI(rawY,C[1],unpack([inorm(C[0]),ieq(rawX,C[0])],'hyp',
 unpack([inorm(C[1]),ieq(rawY,C[1])],'hyp',witnesses(flat(C),pack('hyp','hyp','hyp','hyp')))))))
const functional=(r,a,b)=>apply('signed_normalize_graph_functional',flat(r,a,b))
const uniqueStep=unpack(stepParts(D,A,B,C),'hyp',unpack(stepParts(D,A,B,E),'hyp',
 unpack([eq(C[0][0],E[0][0]),eq(C[0][1],E[0][1])],functional(rawX,C[0],E[0]),
 unpack([eq(C[1][0],E[1][0]),eq(C[1][1],E[1][1])],functional(rawY,C[1],E[1]),pack('hyp','hyp','hyp','hyp')))))
lemma('pp_step_unique',flat(D,A,B,C,E),[PPStep(D,A,B,C),PPStep(D,A,B,E)],stateEq(C,E),uniqueStep)
const edgeParts=(D,A,X,Y,B,C)=>[eq(X,ppRecord(B)),eq(Y,ppRecord(C)),PPStep(D,A,B,C)]
const Edge=(D,A,X,Y)=>{let B=ecode(),C=ecode();return exists(flat(B,C),conj(...edgeParts(D,A,X,Y,B,C)))}
const openEdge=(D,A,X,Y,B,C,body,h='hyp')=>obtainAll(flat(B,C),conj(...edgeParts(D,A,X,Y,B,C)),h,unpack(edgeParts(D,A,X,Y,B,C),'hyp',body))
lemma('pp_edge_build',flat(D,A,B,C),[PPStep(D,A,B,C)],Edge(D,A,ppRecord(B),ppRecord(C)),witnesses(flat(B,C),pack('rfl','rfl','hyp')))
const rule=(D,A,a,b,n)=>{let [i,x,y]=vars('idx prior next');return every([i,x,y],impl(lt(i,n),entry(a,b,i,x),entry(a,b,s(i),y),Edge(D,A,x,y)))}
const traceParts=(D,A,X,Y,n,a,b)=>[entry(a,b,0,X),entry(a,b,n,Y),rule(D,A,a,b,n)]
const Trace=(D,A,X,Y,n)=>{let [a,b]=vars('traceCode traceStride');return exists([a,b],conj(...traceParts(D,A,X,Y,n,a,b)))}
const openTrace=(D,A,X,Y,n,a,b,body,h='hyp')=>obtainAll([a,b],conj(...traceParts(D,A,X,Y,n,a,b)),h,unpack(traceParts(D,A,X,Y,n,a,b),'hyp',body))
const at=(D,A,a,b,n,i,x,y,p='hyp',q='hyp',r='hyp',h='hyp')=>{let [j,u,w]=vars('idx prev next');return invoke([j,u,w],[lt(j,n),entry(a,b,j,u),entry(a,b,s(j),w)],Edge(D,A,u,w),[i,x,y],[p,q,r],h)}
const self=both(change(k=>lt(X,k),s(X),modulus(X,0),'ring',refl(s(X))),witness(0,'ring'))
const empty=gens([i,x,y],intros(3,absurd(conflict(i,0,'hyp',zero(i)))))
lemma('pp_trace_base',flat(D,A,X),[],Trace(D,A,X,X,0),witnesses([X,X],pack(self,self,empty)))
lemma('pp_trace_zero',flat(D,A,X,Y),[Trace(D,A,X,Y,0)],eq(X,Y),openTrace(D,A,X,Y,0,a,b,sameEntry(a,b,0,X,Y)))
const restrict=gens([i,x,y],intros(3,at(D,A,a,b,s(n),i,x,y,ltLe(i,n,s(n),'hyp',use('le_succ',n)))))
const peel=witness(Z,both(witnesses([a,b],pack('hyp','hyp',restrict)),at(D,A,a,b,s(n),n,Z,Y,refl(s(n)))))
lemma('pp_trace_peel',flat(D,A,X,Y,n),[Trace(D,A,X,Y,s(n))],ex(Z,and(Trace(D,A,X,Z,n),Edge(D,A,Z,Y))),openTrace(D,A,X,Y,s(n),a,b,obtain(Z,entry(a,b,n,Z),readEntry(a,b,n),peel)))
const prevEntry=(i,x,p)=>readBack(a,b,c,d,s(n),i,x,'hyp',p,'hyp')
const early=have(lt(i,n),strict(i,n,unsucc(i,n)),at(D,A,a,b,n,i,x,y,'hyp',prevEntry(i,x,ltLe(i,n,s(n),'hyp',use('le_succ',n))),prevEntry(s(i),y,succLe(s(i),n,'hyp'))))
const lastX=sameEntry(c,d,n,Z,x,copyEntry(a,b,c,d,s(n),n,Z,refl(s(n))),change(k=>entry(c,d,k,x),i,n,'hyp','hyp'))
const lastY=sameEntry(c,d,s(n),Y,y,'hyp',change(k=>entry(c,d,s(k),y),i,n,'hyp','hyp'))
const last=change(k=>Edge(D,A,k,y),Z,x,lastX,change(k=>Edge(D,A,Z,k),Y,y,lastY,'hyp'))
const extended=gens([i,x,y],intros(3,cases(Edge(D,A,x,y),eq(i,n),last,early)))
lemma('pp_trace_extend',flat(D,A,X,Z,Y,n),[Trace(D,A,X,Z,n),Edge(D,A,Z,Y)],Trace(D,A,X,Y,s(n)),
 openTrace(D,A,X,Z,n,a,b,appendCode(a,b,s(n),Y,c,d,witnesses([c,d],pack(copyEntry(a,b,c,d,s(n),0,X,posSucc(n)),'hyp',extended)))))
export const PP=(D,A,n,B)=>Trace(D,A,ppRecord(ID),ppRecord(B),n)
const peeled=(D,A,n,B,C)=>and(PP(D,A,n,C),PPStep(D,A,C,B))
const pairPeel=unpack(coordEq(C,E),ppInj(C,E),witnesses(flat(B),both(
 change(k=>Trace(D,A,ppRecord(ID),k,n),Z,ppRecord(B),'hyp','hyp'),
 replaceState(k=>PPStep(D,A,B,k),E,C,sym(),'hyp'))))
lemma('pp_pair_peel',flat(D,A,n,C),[PP(D,A,s(n),C)],exists(flat(B),peeled(D,A,n,C,B)),
 obtain(Z,and(Trace(D,A,ppRecord(ID),Z,n),Edge(D,A,Z,ppRecord(C))),apply('pp_trace_peel',flat(D,A,ppRecord(ID),ppRecord(C),n)),
 unpack([Trace(D,A,ppRecord(ID),Z,n),Edge(D,A,Z,ppRecord(C))],'hyp',openEdge(D,A,Z,ppRecord(C),B,E,pairPeel))))
lemma('pp_pair_zero',flat(D,A,B),[PP(D,A,0,B)],stateEq(ID,B),ppInj(ID,B,apply('pp_trace_zero',flat(D,A,ppRecord(ID),ppRecord(B)))))
lemma('pp_pair_extend',flat(D,A,n,B,C),[PP(D,A,n,B),PPStep(D,A,B,C)],PP(D,A,s(n),C),apply('pp_trace_extend',flat(D,A,ppRecord(ID),ppRecord(B),ppRecord(C),n),['hyp',apply('pp_edge_build',flat(D,A,B,C))]))
const total=n=>exists(flat(B),PP(D,A,n,B))
const totalNext=obtainAll(flat(B),PP(D,A,n,B),'hyp',obtainAll(flat(C),PPStep(D,A,B,C),use('pp_step_total',...flat(D,A,B)),witnesses(flat(C),apply('pp_pair_extend',flat(D,A,n,B,C)))))
lemma('pp_pair_total',flat(D,A),[],all(n,total(n)),induct(n,witnesses(flat(ID),use('pp_trace_base',...flat(D,A,ppRecord(ID)))),totalNext))
const unique=n=>every(flat(B,C),impl(PP(D,A,n,B),PP(D,A,n,C),stateEq(B,C)))
const uniq0=gens(flat(B,C),intros(2,unpack(coordEq(ID,B),apply('pp_pair_zero',flat(D,A,B)),unpack(coordEq(ID,C),apply('pp_pair_zero',flat(D,A,C)),pack(...flat(B).map((b,i)=>via(flat(ID)[i],sym(),'hyp')))))))
const peelPair=(B,C,body)=>obtainAll(flat(C),peeled(D,A,n,B,C),apply('pp_pair_peel',flat(D,A,n,B)),unpack([PP(D,A,n,C),PPStep(D,A,C,B)],'hyp',body))
const priorUniq=invoke(flat(F,G),[PP(D,A,n,F),PP(D,A,n,G)],stateEq(F,G),flat(E,J))
const uniqS=gens(flat(B,C),intros(2,peelPair(B,E,peelPair(C,J,unpack(coordEq(E,J),priorUniq,
 have(PPStep(D,A,E,C),replaceState(k=>PPStep(D,A,k,C),J,E,sym(),'hyp'),apply('pp_step_unique',flat(D,A,E,B,C))))))))
lemma('pp_pair_unique',flat(D,A),[],all(n,unique(n)),induct(n,uniq0,uniqS))
lemma('pp_pair_succ',flat(D,A,n,B,C),[PP(D,A,n,B),PP(D,A,s(n),C)],PPStep(D,A,B,C),
 peelPair(C,E,unpack(coordEq(B,E),invoke(flat(F,G),[PP(D,A,n,F),PP(D,A,n,G)],stateEq(F,G),flat(B,E),['hyp','hyp'],use('pp_pair_unique',...flat(D,A,n))),
 replaceState(k=>PPStep(D,A,k,C),E,B,sym(),'hyp'))))
const norms=(D,A)=>[inorm(D),inorm(A[0]),inorm(A[1]),rawPell(D,A[0],A[1])]
const invariant=(D,B)=>conj(inorm(B[0]),inorm(B[1]),rawPell(D,B[0],B[1]))
const invGoal=n=>{const O=ecode();return every(flat(O),imp(PP(D,A,n,O),invariant(D,O)))}
const inv0=gens(flat(B),intro(unpack(coordEq(ID,B),apply('pp_pair_zero',flat(D,A,B)),
 replaceState(k=>invariant(D,k),ID,B,'hyp',pack('ring','ring','ring')))))
const invPrev=invoke(flat(F),[PP(D,A,n,F)],invariant(D,F),flat(E))
const [rX,rY]=stepRaw(D,A,E)
const normRaw=apply('pell_general_mul_norm',flat(D,E[0],E[1],A[0],A[1]))
const normTransport=iTrans(isub(isq(B[0]),imul(D,isq(B[1]))),isub(isq(rX),imul(D,isq(rY))),i1,
 iSubCong(isq(B[0]),isq(rX),imul(D,isq(B[1])),imul(D,isq(rY)),
 iMulCong(B[0],rX,B[0],rX,iSym(rX,B[0]),iSym(rX,B[0])),
 iMulCong(D,D,isq(B[1]),isq(rY),'ring',iMulCong(B[1],rY,B[1],rY,iSym(rY,B[1]),iSym(rY,B[1])))),normRaw)
const invS=gens(flat(B),intro(peelPair(B,E,unpack([inorm(E[0]),inorm(E[1]),rawPell(D,E[0],E[1])],invPrev,
 unpack(stepParts(D,A,E,B),'hyp',pack('hyp','hyp',normTransport))))))
lemma('pp_power_invariant',flat(D,A),norms(D,A),all(n,invGoal(n)),induct(n,inv0,invS))
const posCong=(A,B)=>notLe(B[0],B[1],intro(conflict(add(A[1],B[0]),add(A[0],B[1]),
 plusLt(A[1],A[0],B[0],B[1]),fromEq(add(A[0],B[1]),add(A[1],B[0]),'hyp'))))
lemma('pp_pos_congr',flat(C[0],E[0]),[ieq(C[0],E[0]),Pos(C[0])],Pos(E[0]),posCong(C[0],E[0]))
const xGoal=n=>{const O=ecode();return every(flat(O),imp(PP(D,A,n,O),Pos(O[0])))}
const x0=gens(flat(B),intro(unpack(coordEq(ID,B),apply('pp_pair_zero',flat(D,A,B)),
 replaceState(k=>Pos(k[0]),ID,B,'hyp',refl(1)))))
const xPrev=invoke(flat(F),[PP(D,A,n,F)],Pos(F[0]),flat(E))
const prevInv=invoke(flat(F),[PP(D,A,n,F)],invariant(D,F),flat(E),['hyp'],spec(i,invGoal(i),n,apply('pp_power_invariant',flat(D,A))))
const prevParts=[inorm(E[0]),inorm(E[1]),rawPell(D,E[0],E[1])]
const posRaw=apply('pell_general_x_mul_positive',flat(D,E[0],E[1],A[0],A[1]))
const xS=gens(flat(B),intro(peelPair(B,E,have(Pos(E[0]),xPrev,unpack(prevParts,prevInv,
 have(PN(D,E[0],E[1]),apply('pell_general_norm_extract',flat(D,E[0],E[1])),
 have(PN(D,A[0],A[1]),apply('pell_general_norm_extract',flat(D,A[0],A[1])),
 unpack(stepParts(D,A,E,B),'hyp',apply('pp_pos_congr',flat(rX,B[0]),['hyp',posRaw])))))))))
lemma('pp_power_x_positive',flat(D,A),[...norms(D,A),Pos(A[0])],all(n,xGoal(n)),induct(n,x0,xS))
const yGoal=n=>{const O=ecode();return every(flat(O),imp(PP(D,A,s(n),O),Pos(O[1])))}
const stepAtID=replaceState(k=>PPStep(D,A,k,B),E,ID,sym(),'hyp')
const idY=stepRaw(D,A,ID)[1]
const y0=gens(flat(B),intro(obtainAll(flat(E),peeled(D,A,0,B,E),apply('pp_pair_peel',flat(D,A,0,B)),unpack([PP(D,A,0,E),PPStep(D,A,E,B)],'hyp',
 unpack(coordEq(ID,E),apply('pp_pair_zero',flat(D,A,E)),unpack(stepParts(D,A,ID,B),stepAtID,
 apply('pp_pos_congr',flat(A[1],B[1]),[iTrans(A[1],idY,B[1],'ring','hyp'),'hyp'])))))))
const yPrev=invoke(flat(F),[PP(D,A,s(n),F)],Pos(F[1]),flat(E))
const pxAt=invoke(flat(F),[PP(D,A,s(n),F)],Pos(F[0]),flat(E),['hyp'],spec(i,xGoal(i),s(n),apply('pp_power_x_positive',flat(D,A))))
const invAt=invoke(flat(F),[PP(D,A,s(n),F)],invariant(D,F),flat(E),['hyp'],spec(i,invGoal(i),s(n),apply('pp_power_invariant',flat(D,A))))
const yPositiveStep=apply('pp_pos_congr',flat(rY,B[1]),['hyp',apply('pell_general_y_mul_positive',flat(E[0],E[1],A[0],A[1]))])
const yAfter=unpack(prevParts,invAt,unpack(stepParts(D,A,E,B),'hyp',yPositiveStep))
const yS=gens(flat(B),intro(obtainAll(flat(E),peeled(D,A,s(n),B,E),
 apply('pp_pair_peel',flat(D,A,s(n),B)),
 unpack([PP(D,A,s(n),E),PPStep(D,A,E,B)],'hyp',have(Pos(E[0]),pxAt,have(Pos(E[1]),yPrev,yAfter))))))
lemma('pp_power_y_positive',flat(D,A),[...norms(D,A),Pos(A[0]),Pos(A[1])],all(n,yGoal(n)),induct(n,y0,yS))
