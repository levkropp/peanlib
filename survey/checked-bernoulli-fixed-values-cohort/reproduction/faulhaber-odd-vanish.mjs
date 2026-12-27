import './faulhaber-spec-complete.mjs'
import '../tools/choose-step.mjs'
import {UTerm,USum,Uniform,UniformConv} from './faulhaber-uniform.mjs'
import {SwapTerm,Swap,SignedConv,SignedUniform} from './faulhaber-sign.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,congr,lemma,apply,use,have,spec,invoke,induct,absurd,cases,gap} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,leLt,posMul,weaken,eqLE,convert,change,notLe,notLt,unsucc,succLe,posSucc} from '../tools/order.mjs'
import {choose as C,even as E} from '../tools/graphs.mjs'
import {entry} from '../tools/sequence.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {readChoose} from '../tools/pascal.mjs'
import {sameChoose,firstChoose} from '../tools/choose.mjs'
import {peel} from '../tools/sums.mjs'
import {readValid} from '../tools/tabulate.mjs'
import {addCan,addRightCan,forward} from '../tools/divisibility.mjs'
import {mulCancel} from '../tools/mod-cancel.mjs'
const [A,B,Cc,D,SA,SB,SC,SD,m,F,r,i,j,k,l,x,y,z,t,p,q,u,w,X,Y,U,V,P,Q,R,S,a,b,c,d]=vars('A B C D SA SB SC SD m F r i j k l x y z t p q u w X Y U V P Q R S a b c d')
const term=(A,B,r)=>(i,z)=>UTerm(A,B,r,i,z)
const fold=(A,B,r,L,X)=>USum(A,B,r,L,X)
const readSum=(A,B,r,L,X,body)=>obtain(X,fold(A,B,r,L,X),use('faulhaber_uniform_total',A,B,r,L),body)
const readTerm=(A,B,r,i,X,body)=>obtain(X,UTerm(A,B,r,i,X),apply('faulhaber_uterm_total',[A,B,r,i]),body)
const openT=(A,B,r,i,z,x,h,body,pr='hyp')=>{const f=[entry(A,B,i,x),C(r,i,h),eq(z,mul(x,h))];return obtainAll([x,h],conj(...f),pr,unpack(f,'hyp',body))}
const openSwap=(A,B,Cc,D,m,SA,SB,i,z,x,y,body)=>{const f=[entry(A,B,i,x),entry(Cc,D,i,y),imp(E(i),eq(z,x)),imp(neg(E(i)),eq(z,y))];return obtainAll([x,y],conj(...f),readValid((j,u)=>SwapTerm(A,B,Cc,D,j,u),SA,SB,m,i,z,'hyp','hyp','hyp'),unpack(f,'hyp',body))}
for(const parity of [0,1]){
 const p0=parity===0?E(i):neg(E(i));const side=parity===0?entry(A,B,i,p):entry(Cc,D,i,p)
 const rhs=parity===0?x:y,eqx=parity===0?sameEntry(A,B,i,x,p):sameEntry(Cc,D,i,y,p)
 lemma('faulhaber_odd_swap_entry_'+parity,[A,B,Cc,D,m,SA,SB,i,z,p],[lt(i,m),Swap(A,B,Cc,D,m,SA,SB),entry(SA,SB,i,z),side,p0],eq(z,p),
  openSwap(A,B,Cc,D,m,SA,SB,i,z,x,y,via(rhs,mp(p0,'hyp'),eqx)))
}
const cv=(r,X,Y)=>invoke([i,x,y],[le(i,m),fold(A,B,i,i,x),fold(Cc,D,i,i,y)],eq(x,add(y,mul(i,F))),[r,X,Y])
const sv=(r,X,Y)=>invoke([i,x,y],[le(i,m),fold(SA,SB,i,i,x),fold(SC,SD,i,i,y)],and(imp(eq(i,1),eq(x,add(y,F))),imp(neg(eq(i,1)),eq(x,y))),[r,X,Y])
const firstTerm=(A,B,r,z,p)=>openT(A,B,r,0,z,x,w,via(mul(x,w),'hyp',rw(x,p,sameEntry(A,B,0,x,p),rw(w,1,firstChoose(r,w),'ring'))))
lemma('faulhaber_odd_first_term',[A,B,r,z,p],[UTerm(A,B,r,0,z),entry(A,B,0,p)],eq(z,p),firstTerm(A,B,r,z,p))
const firstSum=(A,B,r,z,p)=>peel('faulhaber_uniform',[A,B,r],term(A,B,r),0,z,u,w,via(add(u,w),'hyp',rw(u,0,apply('faulhaber_uniform_zero',[A,B,r,u]),rw(w,p,apply('faulhaber_odd_first_term',[A,B,r,w,p]),'ring'))))
lemma('faulhaber_odd_first_sum',[A,B,r,z,p],[fold(A,B,r,1,z),entry(A,B,0,p)],eq(z,p),firstSum(A,B,r,z,p))
lemma('faulhaber_odd_second_term',[A,B,r,z,p],[UTerm(A,B,r,1,z),entry(A,B,1,p)],eq(z,mul(r,p)),openT(A,B,r,1,z,x,w,via(mul(x,w),'hyp',rw(x,p,sameEntry(A,B,1,x,p),rw(w,r,apply('nat_choose_one_right',[r,w]),'ring')))))
const secondSum=(A,B,r,z,p,q)=>peel('faulhaber_uniform',[A,B,r],term(A,B,r),1,z,u,w,via(add(u,w),'hyp',rw(u,p,apply('faulhaber_odd_first_sum',[A,B,r,u,p]),rw(w,mul(r,q),apply('faulhaber_odd_second_term',[A,B,r,w,q]),'ring'))))
lemma('faulhaber_odd_second_sum',[A,B,r,z,p,q],[fold(A,B,r,2,z),entry(A,B,0,p),entry(A,B,1,q)],eq(z,add(p,mul(r,q))),secondSum(A,B,r,z,p,q))
// The two initial unsigned rows imply the exact denominator-cleared B'_1 identity.
const b0=via(X,sym(apply('faulhaber_odd_first_sum',[A,B,1,X,p])),add(Y,mul(1,F)),cv(1,X,Y),rw(Y,q,apply('faulhaber_odd_first_sum',[Cc,D,1,Y,q]),'ring'))
const b1=addCan(mul(2,u),add(mul(2,w),F),add(q,F),via(add(p,mul(2,u)),rw(p,add(q,F),'hyp','ring'),U,sym(apply('faulhaber_odd_second_sum',[A,B,2,U,p,u])),add(V,mul(2,F)),cv(2,U,V),rw(V,add(q,mul(2,w)),apply('faulhaber_odd_second_sum',[Cc,D,2,V,q,w]),'ring')))
lemma('faulhaber_odd_half',[A,B,Cc,D,m,F,p,q,u,w],[UniformConv(A,B,Cc,D,m,F),le(1,m),le(2,m),entry(A,B,0,p),entry(Cc,D,0,q),entry(A,B,1,u),entry(Cc,D,1,w)],eq(mul(2,u),add(mul(2,w),F)),readSum(A,B,1,1,X,readSum(Cc,D,1,1,Y,have(eq(p,add(q,F)),b0,readSum(A,B,2,2,U,readSum(Cc,D,2,2,V,b1))))))
const al=[A,B,Cc,D,SA,SB,SC,SD,m]
const swaps=[Swap(A,B,Cc,D,m,SA,SB),Swap(Cc,D,A,B,m,SC,SD)]
const arrays=[[A,B],[Cc,D],[SA,SB],[SC,SD]]
const terms=(r,i,ls)=>arrays.map(([a,b],j)=>UTerm(a,b,r,i,ls[j]))
const sums=(r,l,ls)=>arrays.map(([a,b],j)=>fold(a,b,r,l,ls[j]))
const vals=[x,y,z,t],prevs=[P,Q,R,S],lasts=[a,b,c,d],row=[X,Y,U,V]
const unzipTerms=(r,i,ls,body)=>{
 const ps=[p,q,u,w],hs=vars('h0 h1 h2 h3')
 for(let j=3;j>=0;j--){const [a,b]=arrays[j];body=openT(a,b,r,i,ls[j],ps[j],hs[j],body)}
 return {body,ps,hs}
}
const termRelation=(ls,e=0)=>eq(add(ls[0],ls[3]),add(add(ls[1],ls[2]),e))
const cellInputs=[lt(i,m),...swaps,...terms(r,i,vals)]
const ps=[p,q,u,w],hs=vars('hA hB hC hD'),[vp,vq]=vars('vanP vanQ')
let foldTermBody=(e)=>rw(x,mul(p,hs[0]),'hyp',rw(y,mul(q,hs[1]),'hyp',rw(z,mul(u,hs[2]),'hyp',rw(t,mul(w,hs[3]),'hyp',e))))
function openTerms(body){for(let j=3;j>=0;j--){let [a,b]=arrays[j];body=openT(a,b,r,i,vals[j],ps[j],hs[j],body)}return body}
const sameH=(j)=>sameChoose(r,i,hs[j],hs[0])
const unifyH=body=>rw(hs[1],hs[0],sameH(1),rw(hs[2],hs[0],sameH(2),rw(hs[3],hs[0],sameH(3),body)))
const up=(par)=>apply('faulhaber_odd_swap_entry_'+par,[A,B,Cc,D,m,SA,SB,i,u,par===0?p:q])
const wp=(par)=>apply('faulhaber_odd_swap_entry_'+par,[Cc,D,A,B,m,SC,SD,i,w,par===0?q:p])
const evenCell=foldTermBody(unifyH(rw(u,p,up(0),rw(w,q,wp(0),'ring'))))
const oddCell=foldTermBody(unifyH(rw(u,q,up(1),rw(w,p,wp(1),rw(p,q,'hyp','ring')))))
lemma('faulhaber_odd_equal_cell',[...al,r,i,...vals],[...cellInputs,imp(neg(E(i)),every([vp,vq],impl(entry(A,B,i,vp),entry(Cc,D,i,vq),eq(vp,vq))))],termRelation(vals),
 openTerms(cases(termRelation(vals),E(i),evenCell,have(eq(p,q),invoke([vp,vq],[entry(A,B,i,vp),entry(Cc,D,i,vq)],eq(vp,vq),[p,q],['hyp','hyp'],mp(neg(E(i)),'hyp')),oddCell))))
// A row's i=1 contribution to unsigned-versus-signed is exactly r*F.
const oneParity=intro(mp(E(0),forward(E(add(0,1)),neg(E(0)),use('nat_even_add_one',0),change(t=>E(t),1,add(0,1),'ring','hyp')),witness(0,'ring')))
const half=apply('faulhaber_odd_half',[A,B,Cc,D,m,F,P,Q,p,q])
const oneE=rw(u,q,up(1),rw(w,p,wp(1),via(mul(hs[0],mul(2,p)),'ring',mul(hs[0],add(mul(2,q),F)),congr(k,mul(hs[0],k),mul(2,p),add(mul(2,q),F),'hyp'),rw(hs[0],r,apply('nat_choose_one_right',[r,hs[0]],[change(t=>C(r,t,hs[0]),i,1,'hyp','hyp')]),'ring'))))
const oneEq=foldTermBody(unifyH(oneE))
lemma('faulhaber_odd_one_cell',[...al,F,r,i,...vals],[...cellInputs,eq(i,1),UniformConv(A,B,Cc,D,m,F),le(1,m),le(2,m)],termRelation(vals,mul(r,F)),
 openTerms(have(neg(E(i)),change(t=>neg(E(t)),1,i,sym('hyp'),oneParity),obtain(P,entry(A,B,0,P),readEntry(A,B,0),obtain(Q,entry(Cc,D,0,Q),readEntry(Cc,D,0),have(entry(A,B,1,p),change(j=>entry(A,B,j,p),i,1,'hyp','hyp'),have(entry(Cc,D,1,q),change(j=>entry(Cc,D,j,q),i,1,'hyp','hyp'),have(eq(mul(2,p),add(mul(2,q),F)),half,oneEq))))))))
// Generic arithmetic fold step, preserving a single constant offset.
const peel4=(r,k,ls,ps,ts,body)=>{for(let j=3;j>=0;j--){let [a,b]=arrays[j];body=peel('faulhaber_uniform',[a,b,r],term(a,b,r),k,ls[j],ps[j],ts[j],body)}return body}
const append=(ls,ps,ts,e1,e2)=>{let body=via(add(add(ps[0],ps[3]),add(ts[0],ts[3])),'ring',add(add(add(ps[1],ps[2]),e1),add(add(ts[1],ts[2]),e2)),rw(add(ps[0],ps[3]),add(add(ps[1],ps[2]),e1),'hyp',rw(add(ts[0],ts[3]),add(add(ts[1],ts[2]),e2),'hyp','ring')),'ring')
 for(let j=3;j>=0;j--)body=rw(ls[j],add(ps[j],ts[j]),'hyp',body)
 return body
}
const read4=(r,k,ls,body)=>{for(let j=3;j>=0;j--){let [a,b]=arrays[j];body=readSum(a,b,r,k,ls[j],body)}return body}
const vanAt=i=>every([vp,vq],impl(entry(A,B,i,vp),entry(Cc,D,i,vq),eq(vp,vq)))
const lower=k=>all(i,impl(lt(i,k),lt(1,i),neg(E(i)),vanAt(i)))
const cellPrem=(i,k)=>imp(neg(E(i)),vanAt(i))
const even0=witness(0,'ring')
const base0=have(imp(neg(E(0)),vanAt(0)),intro(absurd(mp(E(0),'hyp',even0))),apply('faulhaber_odd_equal_cell',[...al,r,0,...lasts],[ltLe(0,1,m,posSucc(0),'hyp'),...swaps.map(()=> 'hyp'),...lasts.map(()=> 'hyp'),'hyp']))
const zeroRel=(()=>{let body='ring';for(let j=3;j>=0;j--){let [a,b]=arrays[j];body=rw(prevs[j],0,apply('faulhaber_uniform_zero',[a,b,r,prevs[j]]),body)}return body})()
const atOne=peel4(r,0,row,prevs,lasts,have(termRelation(prevs),zeroRel,have(termRelation(lasts),base0,append(row,prevs,lasts,0,0))))
lemma('faulhaber_odd_prefix_one',[...al,r,...row],[le(1,m),...swaps,...sums(r,1,row)],termRelation(row),atOne)
const atTwo=peel4(r,1,row,prevs,lasts,have(termRelation(prevs),apply('faulhaber_odd_prefix_one',[...al,r,...prevs]),have(termRelation(lasts,mul(r,F)),apply('faulhaber_odd_one_cell',[...al,F,r,1,...lasts],[ltLe(1,2,m,refl(2),'hyp'),...swaps.map(()=> 'hyp'),...lasts.map(()=> 'hyp'),'ring','hyp','hyp','hyp']),append(row,prevs,lasts,0,mul(r,F)))))
lemma('faulhaber_odd_prefix_two',[...al,F,r,...row],[le(1,m),le(2,m),UniformConv(A,B,Cc,D,m,F),...swaps,...sums(r,2,row)],termRelation(row,mul(r,F)),atTwo)
const [n,h,sh]=vars('odd index h1 h2')
// If all earlier odd coefficients other than 1 agree, every successor
// after prefix two preserves the same exact rF difference.
const lowerBound=n=>{const [j,P,Q]=vars('earlier entryP entryQ');return every([j,P,Q],impl(lt(j,n),lt(1,j),neg(E(j)),entry(A,B,j,P),entry(Cc,D,j,Q),eq(P,Q)))}
const useLower=(n,i,k,p,q)=>{const [a,b,c]=vars('earlier entryP entryQ');return invoke([a,b,c],[lt(a,n),lt(1,a),neg(E(a)),entry(A,B,a,b),entry(Cc,D,a,c)],eq(b,c),[i,p,q],[k,'hyp','hyp','hyp','hyp'])}
const pref=(k,rowR=r)=>{const [j,X,Y,U,V]=vars('prefix z0 z1 z2 z3');const L=add(2,k);return imp(le(L,n),every([X,Y,U,V],impl(...sums(rowR,L,[X,Y,U,V]),termRelation([X,Y,U,V],mul(rowR,F)))))}
const basePref=intro(gens(row,intros(4,apply('faulhaber_odd_prefix_two',[...al,F,r,...row],['hyp','hyp','hyp','hyp','hyp',...arrays.map(([a,b],j)=>change(t=>fold(a,b,r,t,row[j]),add(2,0),2,'ring','hyp'))]))))
const L=add(2,k),L1=s(L)
const iLtN=ltLe(L,L1,n,refl(L1),change(t=>le(t,n),add(2,s(k)),L1,'ring','hyp'))
const iLtM=ltLe(L,n,m,'hyp','hyp')
const iGt1=witness(k,'ring')
const ihVals=vars("ihSum0 ihSum1 ihSum2 ihSum3");const prefIH=invoke(ihVals,sums(r,L,ihVals),termRelation(ihVals,mul(r,F)),prevs,prevs.map(()=> 'hyp'),mp(le(L,n),'hyp',trans(L,L1,n,use('le_succ',L),change(t=>le(t,n),add(2,s(k)),L1,'ring','hyp'))))
const earlierEq=have(lt(1,L),iGt1,have(lt(L,n),iLtN,have(lt(L,m),iLtM,have(imp(neg(E(L)),vanAt(L)),intro(gens([vp,vq],intros(2,useLower(n,L,'hyp',vp,vq)))),apply('faulhaber_odd_equal_cell',[...al,r,L,...lasts])))))
const stepPref=intro(gens(row,intros(4,peel4(r,L,row,prevs,lasts,have(termRelation(prevs,mul(r,F)),prefIH,have(termRelation(lasts),earlierEq,append(row,prevs,lasts,mul(r,F),0)))))))
// Explicitly transport fold lengths 2+(k+1) into successor of 2+k.
const stepPref2=intro(gens(row,intros(4,(()=>{let b=peel4(r,L,row,prevs,lasts,have(termRelation(prevs,mul(r,F)),prefIH,have(termRelation(lasts),earlierEq,append(row,prevs,lasts,mul(r,F),0))));for(let j=3;j>=0;j--){const [a,bp]=arrays[j];b=have(fold(a,bp,r,L1,row[j]),change(t=>fold(a,bp,r,t,row[j]),add(2,s(k)),L1,'ring','hyp'),b)}return b})())))
lemma('faulhaber_odd_prefix_general',[...al,F,r,n],[le(1,m),le(2,m),le(n,m),UniformConv(A,B,Cc,D,m,F),...swaps,lowerBound(n)],all(k,pref(k)),induct(k,basePref,stepPref2))
const rN=s(n)
const preVals=vars("preSum0 preSum1 preSum2 preSum3");const preAns=gap(h,2,n,have(le(add(2,h),n),fromEq(add(2,h),n,'hyp'),invoke(preVals,sums(rN,add(2,h),preVals),termRelation(preVals,mul(rN,F)),prevs,arrays.map(([a,b],j)=>change(t=>fold(a,b,rN,t,prevs[j]),n,add(2,h),sym('hyp'),'hyp')),mp(le(add(2,h),n),spec(k,pref(k,rN),h,apply('faulhaber_odd_prefix_general',[...al,F,rN,n])), 'hyp'))), 'hyp')
// At an odd index, equality of the unsigned-vs-swapped contribution implies
// the actual two signed numerator coordinates agree (nonzero choose weight).
const cancelCell=mulCancel(p,q,mul(2,hs[0]),via(add(mul(p,hs[0]),mul(p,hs[0])),'ring',add(x,t),rw(x,mul(p,hs[0]),'hyp',rw(t,mul(w,hs[3]),'hyp',rw(w,p,wp(1),rw(hs[3],hs[0],sameH(3),'ring')))),add(y,z),via(add(add(y,z),0),'hyp','ring'),add(mul(q,hs[0]),mul(q,hs[0])),rw(y,mul(q,hs[1]),'hyp',rw(z,mul(u,hs[2]),'hyp',rw(u,q,up(1),rw(hs[1],hs[0],sameH(1),rw(hs[2],hs[0],sameH(2),'ring'))))),'ring'),
 intro(mp(eq(0,mul(2,hs[0])),ne(0,mul(2,hs[0]),posMul(2,hs[0],posSucc(1),apply('choose_positive',[r,i,hs[0]],['hyp','hyp']))),sym())))
// Specific values supplied by caller are kept distinct from existential open term values.
const [vP,vQ]=vars('actualP actualN')
const eqActual=via(p,sym(sameEntry(A,B,i,p,vP)),q,cancelCell,sameEntry(Cc,D,i,q,vQ))
lemma('faulhaber_odd_cancel_cell',[...al,r,i,...vals,vP,vQ],[...cellInputs,le(i,r),neg(E(i)),entry(A,B,i,vP),entry(Cc,D,i,vQ),termRelation(vals)],eq(vP,vQ),openTerms(eqActual))
const rn=s(n),totalRel=termRelation(row,mul(rn,F)),prefRel=termRelation(prevs,mul(rn,F))
const rnNotOne=intro(mp(eq(1,rn),ne(1,rn,ltLe(1,n,rn,'hyp',use('le_succ',n))),sym()))
const rowDiff=rw(X,add(Y,mul(rn,F)),cv(rn,X,Y),rw(V,U,sym(mp(neg(eq(rn,1)),right(imp(eq(rn,1),eq(U,add(V,F))),sv(rn,U,V)),rnNotOne)),'ring'))
const pL=add(prevs[0],prevs[3]),pR=add(add(prevs[1],prevs[2]),mul(rn,F))
const lL=add(lasts[0],lasts[3]),lR=add(lasts[1],lasts[2])
const rowRewrite=(indices,d)=>{for(const j of indices)d=rw(row[j],add(prevs[j],lasts[j]),'hyp',d);return d}
const lastEqual=via(lR,addCan(lL,lR,pR,via(add(pL,lL),rw(pR,pL,sym('hyp'),'ring'),add(row[0],row[3]),rowRewrite([3,0],'ring'),add(add(row[1],row[2]),mul(rn,F)),'hyp',add(pR,lR),rowRewrite([2,1],'ring'),'ring')),'ring')
const stepResult=peel4(rn,n,row,prevs,lasts,have(prefRel,preAns,have(termRelation(lasts),lastEqual,apply('faulhaber_odd_cancel_cell',[...al,rn,n,...lasts,vP,vQ],[ltLe(n,rn,m,refl(rn),'hyp'),'hyp','hyp',...lasts.map(()=> 'hyp'),use('le_succ',n),'hyp','hyp','hyp','hyp']))))
lemma('faulhaber_odd_induction_cell',[...al,F,n,vP,vQ],[UniformConv(A,B,Cc,D,m,F),SignedConv(SA,SB,SC,SD,m,F),...swaps,le(rn,m),le(n,m),le(1,m),le(2,m),lt(1,n),neg(E(n)),lowerBound(n),entry(A,B,n,vP),entry(Cc,D,n,vQ)],eq(vP,vQ),read4(rn,rn,row,have(totalRel,rowDiff,stepResult)))
const prop=k=>{const [i,p,q]=vars('test i p q');return every([i,p,q],impl(lt(i,k),lt(i,m),lt(1,i),neg(E(i)),entry(A,B,i,p),entry(Cc,D,i,q),eq(p,q)))}
const [jP,jQ]=vars('testP testQ')
const useProp=(k,i,p,q,pr='hyp',ltK='hyp',ltM='hyp')=>{const [j,a,b]=vars('testJ testP testQ');return invoke([j,a,b],[lt(j,k),lt(j,m),lt(1,j),neg(E(j)),entry(A,B,j,a),entry(Cc,D,j,b)],eq(a,b),[i,p,q],[ltK,ltM,'hyp','hyp','hyp','hyp'],pr)}
const baseStrong=gens([n,vP,vQ],intros(6,absurd(conflict(n,0,'hyp',zero(n)))))
const lb=gens([i,jP,jQ],intros(5,useProp(k,i,jP,jQ,'hyp','hyp',ltLe(i,k,m,'hyp',change(t=>le(t,m),n,k,'hyp',weaken(n,m,'hyp'))))))
const bigCase=have(lowerBound(k),lb,have(lowerBound(n),change(t=>lowerBound(t),k,n,sym('hyp'),'hyp'),apply('faulhaber_odd_induction_cell',[...al,F,n,vP,vQ],['hyp','hyp','hyp','hyp','hyp',weaken(n,m,'hyp'),trans(1,n,m,weaken(1,n,'hyp'),weaken(n,m,'hyp')),trans(2,n,m,'hyp',weaken(n,m,'hyp')),'hyp','hyp','hyp','hyp','hyp'])))
const smallCase=useProp(k,n,vP,vQ,'hyp',strict(n,k,unsucc(n,k,'hyp'),'hyp'))
const stepStrong=gens([n,vP,vQ],intros(6,cases(eq(vP,vQ),eq(n,k),bigCase,smallCase)))
lemma('faulhaber_odd_strong',[...al,F],[UniformConv(A,B,Cc,D,m,F),SignedConv(SA,SB,SC,SD,m,F),...swaps],all(k,prop(k)),induct(k,baseStrong,stepStrong))
const gvars=[F,A,B,Cc,D,SA,SB,SC,SD]
export const OddUniform=(m,F,A,B,Cc,D)=>and(Uniform(m,F,A,B,Cc,D),lowerBound(m))
const uniformFields=[Uniform(m,F,A,B,Cc,D),Swap(A,B,Cc,D,m,SA,SB),Swap(Cc,D,A,B,m,SC,SD),SignedConv(SA,SB,SC,SD,m,F)]
const finalLower=gens([i,jP,jQ],intros(5,useProp(m,i,jP,jQ,spec(k,prop(k),m,apply('faulhaber_odd_strong',[...al,F],[apply('faulhaber_uniform_conv_project',[m,F,A,B,Cc,D]),'hyp','hyp','hyp'])))))
lemma('faulhaber_odd_uniform_total',[m],[],exists([F,A,B,Cc,D],OddUniform(m,F,A,B,Cc,D)),
 obtainAll([F,SA,SB,SC,SD],SignedUniform(m,F,SA,SB,SC,SD),apply('faulhaber_signed_uniform_total',[m]),obtainAll([A,B,Cc,D],conj(...uniformFields),'hyp',unpack(uniformFields,'hyp',witnesses([F,A,B,Cc,D],both('hyp',finalLower))))))
const pf=k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((t,h)=>imp(h,t),e.goal))}
lemma('faulhaber_complete_odd_zero',[],[],and(pf('bernoulli_graph_bundle'),pf('faulhaber_odd_uniform_total')),both(use('bernoulli_graph_bundle'),use('faulhaber_odd_uniform_total')))
// The complete signed convention consequence is also explicitly first order:
// signed and unsigned coordinate pairs are identical away from index one.
const notEqOneAndOdd=notLe(n,1,intro(have(lt(n,1),strict(n,1,'hyp','hyp'),have(le(n,0),unsucc(n,0,'hyp'),have(eq(n,0),apply('rp_zero_equal',[n]),mp(E(n),'hyp',change(j=>E(j),0,n,sym('hyp'),witness(0,'ring'))))))))
lemma('faulhaber_odd_not_one_gt',[n],[neg(eq(n,1)),neg(E(n))],lt(1,n),notEqOneAndOdd)
export const Convention=(m,A,B,Cc,D,SA,SB,SC,SD)=>{const [i,p,q,u,w]=vars('i p q u w');return every([i,p,q,u,w],impl(lt(i,m),neg(eq(i,1)),entry(A,B,i,p),entry(Cc,D,i,q),entry(SA,SB,i,u),entry(SC,SD,i,w),and(eq(p,u),eq(q,w))))}
const convGoal=and(eq(p,u),eq(q,w))
const evenAns=both(sym(up(0)),sym(wp(0)))
const oddE=have(lt(1,i),apply('faulhaber_odd_not_one_gt',[i]),have(eq(p,q),useLower(m,i,'hyp',p,q),both(via(q,'hyp',sym(up(1))),via(p,sym('hyp'),sym(wp(1))))))
lemma('faulhaber_odd_convention',[...al],[...swaps,lowerBound(m)],Convention(m,A,B,Cc,D,SA,SB,SC,SD),gens([i,p,q,u,w],intros(6,cases(convGoal,E(i),evenAns,oddE))))
export const OddUniformBoth=(m,F,A,B,Cc,D,SA,SB,SC,SD)=>conj(Uniform(m,F,A,B,Cc,D),Swap(A,B,Cc,D,m,SA,SB),Swap(Cc,D,A,B,m,SC,SD),SignedConv(SA,SB,SC,SD,m,F),lowerBound(m),Convention(m,A,B,Cc,D,SA,SB,SC,SD))
lemma('faulhaber_odd_convention_uniform',[m],[],exists(gvars,OddUniformBoth(m,F,A,B,Cc,D,SA,SB,SC,SD)),
 obtainAll([F,A,B,Cc,D],OddUniform(m,F,A,B,Cc,D),apply('faulhaber_odd_uniform_total',[m]),unpack([Uniform(m,F,A,B,Cc,D),lowerBound(m)],'hyp',obtainAll([SA,SB],Swap(A,B,Cc,D,m,SA,SB),apply('faulhaber_swap_total',[A,B,Cc,D,m]),obtainAll([SC,SD],Swap(Cc,D,A,B,m,SC,SD),apply('faulhaber_swap_total',[Cc,D,A,B,m]),witnesses(gvars,pack('hyp','hyp','hyp',apply('faulhaber_signed_convolution',[A,B,Cc,D,m,F,SA,SB,SC,SD],[apply('faulhaber_uniform_conv_project',[m,F,A,B,Cc,D]),'hyp','hyp']),'hyp',apply('faulhaber_odd_convention',al))))))))
lemma('faulhaber_complete_odd_convention',[],[],and(pf('bernoulli_graph_bundle'),pf('faulhaber_odd_convention_uniform')),both(use('bernoulli_graph_bundle'),use('faulhaber_odd_convention_uniform')))
