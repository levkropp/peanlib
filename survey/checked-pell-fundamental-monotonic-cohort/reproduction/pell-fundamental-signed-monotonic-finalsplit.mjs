import './pell-fundamental-monotonic.mjs'
import {ZP} from './pell-general-zpowers.mjs'
import {FF,norms} from './pell-fundamental.mjs'
import {Pos,Neg,Nonneg,GtOne,rawPell} from './pell-general-invariants.mjs'
import {PP} from './pell-general-powers.mjs'
import {icode,ecode,flat,imag,inorm,ieq,ile,i0,i1,ineg,isq,imul,iadd,isub} from './eisenstein-core-helpers.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,congr,lemma,apply,use,have,spec,invoke,induct,absurd,cases,entries,request,lower} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelMulLt,posSucc,posMul,posPred} from '../tools/order.mjs'
import {pos} from '../tools/divisibility.mjs'
const D=icode(),A=ecode(),E=icode(),F=icode(),B=ecode(),C=ecode(),R=ecode(),S=ecode(),T=ecode(),U=ecode(),[X,Y]=A,[ep,en]=E,[fp,fn]=F,[BX,BY]=B,[CX,CY]=C
const [n,m,i,j,k]=vars('n m i j k')
const iLt=(A,B)=>lt(add(A[0],B[1]),add(A[1],B[0]))
const coords=(A,B)=>flat(A).map((x,i)=>eq(x,flat(B)[i])),stateEq=(A,B)=>conj(...coords(A,B))
const negState=A=>[A[0],ineg(A[1])]
const hs=[inorm(D),...norms(D,A),GtOne(X),Pos(Y)]
const fs=[inorm(D),...norms(D,A),FF(D,A)]
const xPos=apply('pell_general_gtone_pos',X)
const ppNorm=(n,B)=>invoke(flat(T),[PP(D,A,n,T)],conj(...norms(D,T)),flat(B),['hyp'],spec(i,every(flat(T),imp(PP(D,A,i,T),conj(...norms(D,T)))),n,apply('pp_power_invariant',flat(D,A))))
const monoProp=m=>{const S=ecode(),T=ecode(),j=v('smaller');return every([j,...flat(S,T)],impl(lt(j,m),PP(D,A,j,S),PP(D,A,m,T),lt(imag(S[1]),imag(T[1]))))}
const monoNat=(n,m,B,C)=>invoke([j,...flat(T,U)],[lt(j,m),PP(D,A,j,T),PP(D,A,m,U)],lt(imag(T[1]),imag(U[1])),[n,...flat(B,C)],['hyp','hyp','hyp'],spec(i,monoProp(i),m,apply('pf_power_y_strict',flat(D,A))))
const nonneg=(n,B)=>apply('pf_power_y_nonnegative',flat(D,A,n,B))
const signedNat=have(Pos(X),xPos,unpack(norms(D,B),ppNorm(n,B),unpack(norms(D,C),ppNorm(m,C),have(Nonneg(BY),nonneg(n,B),have(Nonneg(CY),nonneg(m,C),
 have(eq(BY[1],0),apply('pell_general_nonneg_canon',BY),have(eq(CY[1],0),apply('pell_general_nonneg_canon',CY),
 convert(s(add(BY[0],CY[1])),add(BY[1],CY[0]),s(imag(BY)),imag(CY),monoNat(n,m,B,C),rw(BY[1],0,'hyp',rw(CY[1],0,'hyp','ring')),rw(BY[1],0,'hyp',rw(CY[1],0,'hyp','ring'))))))))))
lemma('pf_power_y_nat_signed_lt',flat(D,A,n,m,B,C),[...hs,lt(n,m),PP(D,A,n,B),PP(D,A,m,C)],iLt(BY,CY),signedNat)
const zpos=(D,A,E,C)=>mp(eq(E[1],0),left(ZP(D,A,E,C)[2]))
const zneg=(D,A,E,C,B)=>invoke(flat(T),[PP(D,A,E[1],T)],stateEq(C,negState(T)),flat(B),['hyp'],mp(lt(0,E[1]),mp(eq(E[0],0),right(ZP(D,A,E,C)[1]))))
const tot=(n,B,body)=>obtainAll(flat(B),PP(D,A,n,B),use('pp_pair_total',...flat(D,A),n),body)
const normZero=(E)=>apply('signed_nonzero_negative_forces_zero_positive',flat(E))
const normalPos=E=>convert(s(E[0]),E[1],s(0),E[1],pos(E[1]),rw(E[0],0,'hyp','ring'),'rfl')
const replaceState=(pred,L,R,h,proof)=>{
 const a=flat(L),b=flat(R),shape=x=>[x.slice(0,2),x.slice(2,4)];let q=[...a],p=proof
 for(let i=0;i<a.length;i++){const old=[...q];q[i]=b[i];p=change(v=>{const t=[...old];t[i]=v;return pred(shape(t))},a[i],b[i],h,p)}
 return p
}
const zH=[...fs,inorm(E),inorm(F),ZP(D,A,E,B),ZP(D,A,F,C)]
const natRelation=convert(s(ep),fp,s(add(ep,fn)),add(en,fp),'hyp',rw(fn,0,'hyp','ring'),rw(en,0,'hyp','ring'))
const ppPos=have(lt(ep,fp),natRelation,have(PP(D,A,ep,B),zpos(D,A,E,B),have(PP(D,A,fp,C),zpos(D,A,F,C),apply('pf_power_y_nat_signed_lt',flat(D,A,ep,fp,B,C)))))
const posNeg=have(eq(fp,0),normZero(F),absurd(conflict(add(ep,fn),0,convert(s(add(ep,fn)),0,s(add(ep,fn)),add(en,fp),'hyp','rfl',rw(en,0,'hyp',rw(fp,0,'hyp','ring'))),zero(add(ep,fn)))))
const negPos=have(eq(ep,0),normZero(E),have(Neg(E),normalPos(E),have(PP(D,A,fp,C),zpos(D,A,F,C),have(Nonneg(CY),nonneg(fp,C),
 plusLt(BY[0],BY[1],CY[1],CY[0],apply('zp_y_neg',flat(D,A,E,B)),'hyp')))))
const negRelation=convert(s(fn),en,s(add(ep,fn)),add(en,fp),'hyp',rw(ep,0,'hyp','ring'),rw(fp,0,'hyp','ring'))
const negCompare=iLt(negState(R)[1],negState(S)[1])
const revNat=convert(s(negCompare[1]),negCompare[2],s(iLt(S[1],R[1])[1]),iLt(S[1],R[1])[2],
 apply('pf_power_y_nat_signed_lt',flat(D,A,fn,en,S,R)))
const restore=replaceState(Q=>iLt(BY,Q[1]),negState(S),C,sym(),replaceState(P=>iLt(P[1],negState(S)[1]),negState(R),B,sym(),revNat))
const bothNeg=have(eq(ep,0),normZero(E),have(eq(fp,0),normZero(F),have(lt(0,en),pos(en),have(lt(0,fn),pos(fn),have(lt(fn,en),negRelation,
 tot(en,R,tot(fn,S,unpack(coords(B,negState(R)),zneg(D,A,E,B,R),unpack(coords(C,negState(S)),zneg(D,A,F,C,S),restore)))))))))
const withF=p=>unpack([GtOne(X),Pos(Y),FF(D,A)[2][2]],'hyp',have(Pos(X),xPos,p))
const common=[...zH,iLt(E,F)]
lemma('pf_signed_y_pp',flat(D,A,E,F,B,C),[...common,eq(en,0),eq(fn,0)],iLt(BY,CY),withF(ppPos))
lemma('pf_signed_y_pn',flat(D,A,E,F,B,C),[...common,eq(en,0),neg(eq(fn,0))],iLt(BY,CY),withF(posNeg))
lemma('pf_signed_y_np',flat(D,A,E,F,B,C),[...common,neg(eq(en,0)),eq(fn,0)],iLt(BY,CY),withF(negPos))
lemma('pf_signed_y_nn',flat(D,A,E,F,B,C),[...common,neg(eq(en,0)),neg(eq(fn,0))],iLt(BY,CY),withF(bothNeg))
const strictSigned=cases(iLt(BY,CY),eq(en,0),
 cases(iLt(BY,CY),eq(fn,0),apply('pf_signed_y_pp',flat(D,A,E,F,B,C)),apply('pf_signed_y_pn',flat(D,A,E,F,B,C))),
 cases(iLt(BY,CY),eq(fn,0),apply('pf_signed_y_np',flat(D,A,E,F,B,C)),apply('pf_signed_y_nn',flat(D,A,E,F,B,C))))
lemma('pf_signed_y_strict',flat(D,A,E,F,B,C),common,iLt(BY,CY),strictSigned)
// Full signed graph functionality, including the zero exponent branch.
const expH=[inorm(E),ZP(D,A,E,B),ZP(D,A,E,C)]
const naturalUnique=invoke(flat(T,U),[PP(D,A,ep,T),PP(D,A,ep,U)],stateEq(T,U),flat(B,C),[zpos(D,A,E,B),zpos(D,A,E,C)],use('pp_pair_unique',...flat(D,A),ep))
const bothEq=pack(...flat(B).map((b,i)=>via(flat(negState(R))[i],'hyp',sym())))
const negUnique=have(eq(ep,0),normZero(E),have(lt(0,en),pos(en),tot(en,R,
 unpack(coords(B,negState(R)),zneg(D,A,E,B,R),unpack(coords(C,negState(R)),zneg(D,A,E,C,R),bothEq)))))
lemma('pf_signed_power_unique',flat(D,A,E,B,C),expH,stateEq(B,C),cases(stateEq(B,C),eq(en,0),naturalUnique,negUnique))
const eqEF=ieq(E,F)
const expEq=apply('signed_normalize_graph_functional',flat(E,E,F),['hyp','hyp','ring','hyp'])
const zPCeq=change(v=>ZP(D,A,[E[0],v],C),fn,en,sym(),change(v=>ZP(D,A,[v,fn],C),fp,ep,sym(),'hyp'))
const sameSum=add(BY[0],CY[1])
const reflBad=convert(s(sameSum),sameSum,s(sameSum),add(BY[1],CY[0]),'hyp','rfl',rw(CY[1],BY[1],sym(),rw(CY[0],BY[0],sym(),'ring')))
const sameCase=unpack([eq(ep,fp),eq(en,fn)],expEq,have(ZP(D,A,E,C),zPCeq,unpack(coords(B,C),apply('pf_signed_power_unique',flat(D,A,E,B,C)),absurd(conflict(sameSum,sameSum,reflBad,refl(sameSum))))))
const backLt=convert(s(add(fp,en)),add(fn,ep),s(add(en,fp)),add(ep,fn),
 strict(add(en,fp),add(ep,fn),notLt(add(ep,fn),add(en,fp)),intro(mp(eqEF,'hyp',sym()))))
const backOut=apply('pf_signed_y_strict',flat(D,A,F,E,C,B))
const notOrder=have(iLt(F,E),backLt,absurd(conflict(add(BY[0],CY[1]),add(BY[1],CY[0]),'hyp',
 convert(add(BY[1],CY[0]),add(BY[0],CY[1]),add(CY[0],BY[1]),add(CY[1],BY[0]),weaken(add(CY[0],BY[1]),add(CY[1],BY[0]),backOut)))))
const strictReverse=cases(iLt(E,F),iLt(E,F),'hyp',cases(iLt(E,F),eqEF,sameCase,notOrder))
lemma('pf_signed_y_lt_iff',flat(D,A,E,F,B,C),zH,and(imp(iLt(BY,CY),iLt(E,F)),imp(iLt(E,F),iLt(BY,CY))),
 both(intro(strictReverse),intro(apply('pf_signed_y_strict',flat(D,A,E,F,B,C)))))
// Triviality and impossibility of opposite powers.
const ID=[i1,i0],zeroE=ieq(E,i0)
const eqEN=via(add(ep,0),'ring',add(en,0),'hyp','ring')
const baseBad=have(eq(ep,0),normZero(E),absurd(mp(eq(en,0),'hyp',via(ep,sym(eqEN),'hyp'))))
const en0=cases(eq(en,0),eq(en,0),'hyp',baseBad)
lemma('pf_exponent_zero_coords',E,[inorm(E),zeroE],and(eq(ep,0),eq(en,0)),have(eq(ep,en),eqEN,have(eq(en,0),en0,both(via(en,'hyp','hyp'),'hyp'))))
const powerZero=unpack([eq(ep,0),eq(en,0)],apply('pf_exponent_zero_coords',E),
 have(PP(D,A,ep,B),zpos(D,A,E,B),unpack(coords(ID,B),apply('pp_pair_zero',flat(D,A,B),[change(t=>PP(D,A,t,B),ep,0,'hyp','hyp')]),pack(...flat(B).map(()=>sym())))))
const yPosZero=apply('zp_y_pos',flat(D,A,E,B)),yNegZero=apply('zp_y_neg',flat(D,A,E,B))
const contradictionP=p=>absurd(conflict(BY[1],BY[0],p,fromEq(BY[0],BY[1],via(0,'hyp',sym()))))
const contradictionN=p=>absurd(conflict(BY[0],BY[1],p,fromEq(BY[1],BY[0],via(0,'hyp',sym()))))
const zeroPowerImpl=unpack(coords(B,ID),'hyp',cases(zeroE,eq(en,0),
 cases(zeroE,eq(ep,0),rw(ep,0,'hyp',rw(en,0,'hyp','ring')),
 have(Pos(E),convert(s(en),ep,s(0),ep,pos(ep),rw(en,0,'hyp','ring'),'rfl'),contradictionP(yPosZero))),
 have(eq(ep,0),normZero(E),have(Neg(E),normalPos(E),contradictionN(yNegZero)))))
lemma('pf_signed_power_one_iff',flat(D,A,E,B),[...fs,inorm(E),ZP(D,A,E,B)],and(imp(stateEq(B,ID),zeroE),imp(zeroE,stateEq(B,ID))),
 both(intro(unpack([GtOne(X),Pos(Y),FF(D,A)[2][2]],'hyp',have(Pos(X),xPos,zeroPowerImpl))),intro(powerZero)))
const negBoth=C=>[ineg(C[0]),ineg(C[1])]
const oppConflict=unpack(coords(B,negBoth(C)),'hyp',
 absurd(conflict(BX[1],BX[0],apply('zp_x_pos',flat(D,A,E,B)),
  weaken(BX[0],BX[1],convert(s(BX[0]),BX[1],s(CX[1]),CX[0],apply('zp_x_pos',flat(D,A,F,C)),rw(BX[0],CX[1],'hyp','ring'),rw(BX[1],CX[0],'hyp','ring'))))))
lemma('pf_signed_power_not_neg',flat(D,A,E,F,B,C),zH,neg(stateEq(B,negBoth(C))),
 intro(unpack([GtOne(X),Pos(Y),FF(D,A)[2][2]],'hyp',have(Pos(X),xPos,oppConflict))))

// Direct PA assembler: hypotheses are the four actual closed branch formulas,
// not a repeatedly expanded linked proof library. Use fresh outer coordinates.
const branchNames=['pf_signed_y_pp','pf_signed_y_pn','pf_signed_y_np','pf_signed_y_nn']
const closed=k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))}
const d2=icode(),a2=ecode(),e2=icode(),f2=icode(),b2=ecode(),c2=ecode()
const h2=[inorm(d2),...norms(d2,a2),FF(d2,a2),inorm(e2),inorm(f2),ZP(d2,a2,e2,b2),ZP(d2,a2,f2,c2),iLt(e2,f2)]
const goal2=iLt(b2[1],c2[1])
const useClosed=k=>{const e=entries.get(k);return invoke(e.xs,e.hs,e.goal,flat(d2,a2,e2,f2,b2,c2),e.hs.map(()=> 'hyp'),'hyp')}
const orderCases=cases(goal2,eq(e2[1],0),cases(goal2,eq(f2[1],0),useClosed(branchNames[0]),useClosed(branchNames[1])),cases(goal2,eq(f2[1],0),useClosed(branchNames[2]),useClosed(branchNames[3])))
lemma('pf_signed_strict_direct',[],branchNames.map(closed),every(flat(d2,a2,e2,f2,b2,c2),impl(...h2,goal2)),gens(flat(d2,a2,e2,f2,b2,c2),intros(h2.length,orderCases)))

const ph=[...common,eq(en,0)]
const nh=[...common,neg(eq(en,0))]
lemma('pf_signed_y_en_nonnegative',flat(D,A,E,F,B,C),ph,iLt(BY,CY),cases(iLt(BY,CY),eq(fn,0),apply('pf_signed_y_pp',flat(D,A,E,F,B,C)),apply('pf_signed_y_pn',flat(D,A,E,F,B,C))))
lemma('pf_signed_y_en_negative',flat(D,A,E,F,B,C),nh,iLt(BY,CY),cases(iLt(BY,CY),eq(fn,0),apply('pf_signed_y_np',flat(D,A,E,F,B,C)),apply('pf_signed_y_nn',flat(D,A,E,F,B,C))))
const pairNames=['pf_signed_y_en_nonnegative','pf_signed_y_en_negative']
lemma('pf_signed_strict_pair_direct',[],pairNames.map(closed),every(flat(d2,a2,e2,f2,b2,c2),impl(...h2,goal2)),gens(flat(d2,a2,e2,f2,b2,c2),intros(h2.length,cases(goal2,eq(e2[1],0),useClosed(pairNames[0]),useClosed(pairNames[1])))))
// Reverse strict order decomposes equal exponent and reverse ordered exponent.
lemma('pf_signed_reverse_equal',flat(D,A,E,F,B,C),[...zH,eqEF,iLt(BY,CY)],'bot',sameCase)
const oppositeBad=absurd(conflict(add(BY[0],CY[1]),add(BY[1],CY[0]),'hyp',
 convert(add(BY[1],CY[0]),add(BY[0],CY[1]),add(CY[0],BY[1]),add(CY[1],BY[0]),weaken(add(CY[0],BY[1]),add(CY[1],BY[0]),backOut))))
lemma('pf_signed_reverse_greater',flat(D,A,E,F,B,C),[...zH,iLt(F,E),iLt(BY,CY)],'bot',oppositeBad)
const revEq=absurd(apply('pf_signed_reverse_equal',flat(D,A,E,F,B,C)))
const revGt=have(iLt(F,E),backLt,absurd(apply('pf_signed_reverse_greater',flat(D,A,E,F,B,C))))
lemma('pf_signed_y_reverse',flat(D,A,E,F,B,C),[...zH,iLt(BY,CY)],iLt(E,F),cases(iLt(E,F),iLt(E,F),'hyp',cases(iLt(E,F),eqEF,revEq,revGt)))
lemma('pf_signed_y_iff_split',flat(D,A,E,F,B,C),zH,and(imp(iLt(BY,CY),iLt(E,F)),imp(iLt(E,F),iLt(BY,CY))),both(intro(apply('pf_signed_y_reverse',flat(D,A,E,F,B,C))),intro(apply('pf_signed_y_strict',flat(D,A,E,F,B,C)))))

// Small direct reverse and iff composition, using only exact closed conditional
// antecedents as hypotheses; no redundant linked library rewriting.
const d3=icode(),a3=ecode(),e3=icode(),f3=icode(),b3=ecode(),c3=ecode(),[ep3,en3]=e3,[fp3,fn3]=f3
const h3=[inorm(d3),...norms(d3,a3),FF(d3,a3),inorm(e3),inorm(f3),ZP(d3,a3,e3,b3),ZP(d3,a3,f3,c3)]
const g3=iLt(b3[1],c3[1]),eLt3=iLt(e3,f3),eEq3=ieq(e3,f3)
const use3=k=>{const e=entries.get(k);return invoke(e.xs,e.hs,e.goal,flat(d3,a3,e3,f3,b3,c3),e.hs.map(()=> 'hyp'),'hyp')}
const gt3=convert(s(add(fp3,en3)),add(fn3,ep3),s(add(en3,fp3)),add(ep3,fn3),
 strict(add(en3,fp3),add(ep3,fn3),notLt(add(ep3,fn3),add(en3,fp3)),intro(mp(eEq3,'hyp',sym()))))
const rev3=cases(eLt3,eLt3,'hyp',cases(eLt3,eEq3,absurd(use3('pf_signed_reverse_equal')),have(iLt(f3,e3),gt3,absurd(use3('pf_signed_reverse_greater')))))
lemma('pf_signed_reverse_direct',[],['pf_signed_reverse_equal','pf_signed_reverse_greater'].map(closed),every(flat(d3,a3,e3,f3,b3,c3),impl(...h3,g3,eLt3)),gens(flat(d3,a3,e3,f3,b3,c3),intros(h3.length+1,rev3)))
lemma('pf_signed_iff_direct',[],['pf_signed_y_strict','pf_signed_y_reverse'].map(closed),every(flat(d3,a3,e3,f3,b3,c3),impl(...h3,and(imp(g3,eLt3),imp(eLt3,g3)))),gens(flat(d3,a3,e3,f3,b3,c3),intros(h3.length,both(intro(use3('pf_signed_y_reverse')),intro(use3('pf_signed_y_strict'))))))
