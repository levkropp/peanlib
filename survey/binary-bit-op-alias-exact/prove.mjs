import {pos} from '../../tools/divisibility.mjs'
import {helpers as prior,digitGoal,digitEqAt} from '../../survey/nat-rootlane-testbit/testbit-helpers.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,gens,gen,intro,intros,mp,both,left,right,unpack,obtain,witness,via,sym,rw,lemma,apply,use,have,invoke,spec,cases,absurd,induct,congr} from '../../tools/calculus.mjs'
import {refl,zero,plus,times,weaken,change,convert,ltLe,leLt,posSucc,posPred,succLe,strict,unsucc,notLt,eqLE,ne,conflict,fromEq,notLe,trans,timesLt,plusLt,cancel,prev} from '../../tools/order.mjs'
import {power as P,quotient as Q,remainder as R} from '../../tools/graphs.mjs'
import {readPower,samePower} from '../../tools/recursion.mjs'
import {readQ} from '../../tools/log-division.mjs'
import {readR,remBound} from '../../tools/mod-order.mjs'
const [f0,f1,f2,f3,n,m,z,k,p,q,r,a,x,y,b,u,vv,t,j,h,w,c,d]=vars('bf00 bf01 bf10 bf11 bn bm bz bk bp bq br ba bx by bb bu bvv bt bj bh bw bc bd')
const table=[f0,f1,f2,f3]
const ds=(F,a,b,r,s,t)=>[imp(eq(a,0),eq(t,mul(F[1],s))),imp(eq(b,0),eq(t,mul(F[2],r))),...[[0,0],[0,1],[1,0],[1,1]].map(([i,j])=>impl(neg(eq(a,0)),neg(eq(b,0)),eq(r,i),eq(s,j),eq(t,F[i*2+j])))]
export const D=(F,a,b,r,s,t)=>conj(...ds(F,a,b,r,s,t))
export const B=(F,n,m,z)=>{const [k,p,a,b,q,r,s,t]=vars('bwK bwP bwA bwB bwQ bwR bwS bwT');return every([k,p,a,b,q,r,s,t],impl(P(2,k,p),Q(n,p,a),Q(m,p,b),Q(z,p,q),R(a,2,r),R(b,2,s),R(q,2,t),D(F,a,b,r,s,t)))}
const at=(F,n,m,z,k,p,a,b,q,r,s,t,proof='hyp',pfs=[])=>{const [K,Pv,A,Bv,Qv,Rv,Sv,Tv]=vars('atK atP atA atB atQ atR atS atT');return invoke([K,Pv,A,Bv,Qv,Rv,Sv,Tv],[P(2,K,Pv),Q(n,Pv,A),Q(m,Pv,Bv),Q(z,Pv,Qv),R(A,2,Rv),R(Bv,2,Sv),R(Qv,2,Tv)],D(F,A,Bv,Rv,Sv,Tv),[k,p,a,b,q,r,s,t],Array.from({length:7},(_,i)=>pfs[i]??'hyp'),proof)}
const leftRule=(F,a,b,r,s,t,pf)=>mp(eq(a,0),left(conj(...ds(F,a,b,r,s,t).slice(1)),pf))
const rightRule=(F,a,b,r,s,t,pf)=>mp(eq(b,0),left(conj(...ds(F,a,b,r,s,t).slice(2)),right(ds(F,a,b,r,s,t)[0],pf)))
const zeroDigit=q=>apply('remainder_zero',[2,q])
const zeroQuot=(p,q)=>apply('quotient_zero',[p,q])
const inputLeft0=(F,m,z,k,p,a,b,q,r,s,t)=>mp(eq(a,0),left(conj(...ds(F,a,b,r,s,t).slice(1)),at(F,0,m,z,k,p,a,b,q,r,s,t)),zeroQuot(p,a))
const inputRight0=(F,n,z,k,p,a,b,q,r,s,t)=>mp(eq(b,0),left(conj(...ds(F,a,b,r,s,t).slice(2)),right(ds(F,a,b,r,s,t)[0],at(F,n,0,z,k,p,a,b,q,r,s,t))),zeroQuot(p,b))
const leftZeroProof=gen(k,gens([p,q,t],intros(3,readQ(0,p,a,readQ(m,p,b,readR(a,2,r,readR(b,2,y,via(mul(f1,y),inputLeft0(table,m,z,k,p,a,b,q,r,y,t),rw(f1,0,'hyp')))))))))
const rightZeroProof=gen(k,gens([p,q,t],intros(3,readQ(n,p,a,readQ(0,p,b,readR(a,2,r,readR(b,2,y,via(mul(f2,r),inputRight0(table,n,z,k,p,a,b,q,r,y,t),rw(f2,0,'hyp')))))))))
lemma('scope_bw_left_zero_false',[...table,m,z],[B(table,0,m,z),eq(f1,0)],eq(z,0),apply('scope_bit_digit_zero_of_all_zero',[z],[leftZeroProof]))
lemma('scope_bw_right_zero_false',[...table,n,z],[B(table,n,0,z),eq(f2,0)],eq(z,0),apply('scope_bit_digit_zero_of_all_zero',[z],[rightZeroProof]))
const allDigitsEq=(a,b)=>{const k=v('cmpK');return all(k,digitEqAt(a,b,k))}
const injProp=n=>{const m=v('cmpM');return all(m,imp(allDigitsEq(n,m),eq(n,m)))}
const inj=(a,b,p)=>invoke([u],[allDigitsEq(a,u)],eq(a,u),[b],[p],invoke([u],[],injProp(u),[a],[],use('scope_bit_digit_inj')))
const alignQ=(n,k,p,u,x)=>change(t=>Q(n,t,x),u,p,samePower(2,k,u,p,'hyp','hyp'),'hyp')
const leftOneProof=gen(k,gens([p,q,t,u,x,y],intros(6,readQ(0,p,a,readR(a,2,r,via(mul(f1,y),mp(eq(a,0),left(conj(...ds(table,a,x,r,y,t).slice(1)),at(table,0,m,z,k,p,a,x,q,r,y,t,'hyp',['hyp','hyp',alignQ(m,k,p,u,x)])),zeroQuot(p,a)),rw(f1,1,'hyp')))))))
const rightOneProof=gen(k,gens([p,q,t,u,x,y],intros(6,readQ(0,p,b,readR(b,2,r,via(mul(f2,y),mp(eq(b,0),left(conj(...ds(table,x,b,y,r,t).slice(2)),right(ds(table,x,b,y,r,t)[0],at(table,n,0,z,k,p,x,b,q,y,r,t,'hyp',['hyp',alignQ(n,k,p,u,x)]))),zeroQuot(p,b)),rw(f2,1,'hyp')))))))
lemma('scope_bw_left_zero_true',[...table,m,z],[B(table,0,m,z),eq(f1,1)],eq(z,m),inj(z,m,leftOneProof))
lemma('scope_bw_right_zero_true',[...table,n,z],[B(table,n,0,z),eq(f2,1)],eq(z,n),inj(z,n,rightOneProof))
const mZeroProof=gen(k,gens([p,q,t],intros(3,readQ(0,p,a,readQ(0,p,b,readR(a,2,r,readR(b,2,y,via(mul(f1,y),inputLeft0(table,0,z,k,p,a,b,q,r,y,t),rw(y,0,apply('remainder_zero',[2,y],[change(t=>R(t,2,y),b,0,zeroQuot(p,b),'hyp')]))))))))))
lemma('scope_bw_both_zero',[...table,z],[B(table,0,0,z)],eq(z,0),apply('scope_bit_digit_zero_of_all_zero',[z],[mZeroProof]))
lemma('scope_bw_zero_left_exact',[...table,m,z],[B(table,0,m,z)],and(imp(eq(f1,0),eq(z,0)),imp(eq(f1,1),eq(z,m))),both(intro(apply('scope_bw_left_zero_false',[...table,m,z])),intro(apply('scope_bw_left_zero_true',[...table,m,z]))))
lemma('scope_bw_zero_right_exact',[...table,n,z],[B(table,n,0,z)],and(imp(eq(f2,0),eq(z,0)),imp(eq(f2,1),eq(z,n))),both(intro(apply('scope_bw_right_zero_false',[...table,n,z])),intro(apply('scope_bw_right_zero_true',[...table,n,z]))))
const projection=(i,fs,d='hyp')=>i===0?(fs.length===1?d:left(conj(...fs.slice(1)),d)):projection(i-1,fs.slice(1),right(fs[0],d))
const digitPairs=[[0,0],[0,1],[1,0],[1,1]]
export const truth=(F,r,y,t)=>conj(...digitPairs.map(([i,j])=>impl(eq(r,i),eq(y,j),eq(t,F[i*2+j]))))
const rzeroIf=(a,r)=>apply('remainder_zero',[2,r],[change(t=>R(t,2,r),a,0,'hyp','hyp')])
const conflictOne=(a,r)=>absurd(mp(eq(0,1),ne(0,1,posSucc(0)),via(r,sym(rzeroIf(a,r)),'hyp')))
const branch=(i,j)=>{
 const target=eq(t,table[i*2+j]),fields=ds(table,a,b,r,y,t)
 const leftP=i===1?conflictOne(a,r):via(mul(f1,y),mp(eq(a,0),projection(0,fields)),rw(y,j,'hyp',j===0?rw(f0,0,'hyp'):'ring'))
 const rightP=j===1?conflictOne(b,y):via(mul(f2,r),mp(eq(b,0),projection(1,fields)),rw(r,i,'hyp',i===0?rw(f0,0,'hyp'):'ring'))
 const interior=mp(eq(y,j),mp(eq(r,i),mp(neg(eq(b,0)),mp(neg(eq(a,0)),projection(2+i*2+j,fields)))))
 return intros(2,cases(target,eq(a,0),leftP,cases(target,eq(b,0),rightP,interior)))
}
lemma('scope_bw_truth_read',[...table,a,b,r,y,t],[eq(f0,0),R(a,2,r),R(b,2,y),D(table,a,b,r,y,t)],truth(table,r,y,t),both(branch(0,0),both(branch(0,1),both(branch(1,0),branch(1,1)))))
const atTruth=(F,n,m,z,k,p,a,b,q,r,s,t,proof='hyp',zero='hyp',pfs=[])=>apply('scope_bw_truth_read',[...F,a,b,r,s,t],[zero,pfs[4]??'hyp',pfs[5]??'hyp',at(F,n,m,z,k,p,a,b,q,r,s,t,proof,pfs)])
const truthGraph=(F,n,m,z)=>{const [k,p,a,b,q,r,s,t]=vars('tgK tgP tgA tgB tgQ tgR tgS tgT');return every([k,p,a,b,q,r,s,t],impl(P(2,k,p),Q(n,p,a),Q(m,p,b),Q(z,p,q),R(a,2,r),R(b,2,s),R(q,2,t),truth(F,r,s,t)))}
lemma('scope_bw_truth_graph',[...table,n,m,z],[eq(f0,0),B(table,n,m,z)],truthGraph(table,n,m,z),gens([k,p,a,b,q,r,y,t],intros(7,atTruth(table,n,m,z,k,p,a,b,q,r,y,t))))
const commFields1=ds(table,a,b,r,y,t),commFields2=ds(table,b,a,y,r,c)
const d1=i=>projection(i,commFields1),d2=i=>projection(i,commFields2)
const cLeft=via(mul(f1,y),mp(eq(a,0),d1(0)),mul(f2,y),rw(f1,f2,'hyp'),sym(mp(eq(a,0),d2(1))))
const cRight=via(mul(f2,r),mp(eq(b,0),d1(1)),mul(f1,r),rw(f2,f1,sym()),sym(mp(eq(b,0),d2(0))))
const cInterior=(i,j)=>via(table[i*2+j],mp(eq(y,j),mp(eq(r,i),mp(neg(eq(b,0)),mp(neg(eq(a,0)),d1(2+i*2+j))))),table[j*2+i],i===j?'rfl':i===0?'hyp':sym(),sym(mp(eq(r,i),mp(eq(y,j),mp(neg(eq(a,0)),mp(neg(eq(b,0)),d2(2+j*2+i)))))))
const remOne=(r,h='hyp')=>eqLE(r,1,h,pos(r))
const cCaseR=(r,no,yes)=>cases(eq(t,c),eq(r,0),no,have(eq(r,1),remOne(r),yes))
lemma('scope_bw_comm_digit',[...table,a,b,r,y,t,c],[eq(f1,f2),le(r,1),le(y,1),D(table,a,b,r,y,t),D(table,b,a,y,r,c)],eq(t,c),cases(eq(t,c),eq(a,0),cLeft,cases(eq(t,c),eq(b,0),cRight,cCaseR(r,cCaseR(y,cInterior(0,0),cInterior(0,1)),cCaseR(y,cInterior(1,0),cInterior(1,1))))))
const cRead=(n,m,z,w,k,p,q,t,u,x,c)=>apply('scope_bw_comm_digit',[...table,a,b,r,y,t,c],['hyp',unsucc(r,1,remBound(a,2,r,posSucc(1),'hyp')),unsucc(y,1,remBound(b,2,y,posSucc(1),'hyp')),at(table,n,m,z,k,p,a,b,q,r,y,t),at(table,m,n,w,k,p,b,a,x,y,r,c,'hyp',['hyp','hyp','hyp',alignQ(w,k,p,u,x)])])
const commEqDigits=gen(k,gens([p,q,t,u,x,c],intros(6,readQ(n,p,a,readQ(m,p,b,readR(a,2,r,readR(b,2,y,cRead(n,m,z,w,k,p,q,t,u,x,c))))))))
lemma('scope_bw_comm_exact',[...table,n,m,z,w],[eq(f1,f2),B(table,n,m,z),B(table,m,n,w)],eq(z,w),inj(z,w,commEqDigits))
const sameFields1=ds(table,a,b,r,y,t),sameFields2=ds(table,a,b,r,y,c);
const da1=i=>projection(i,sameFields1),da2=i=>projection(i,sameFields2);
const sameLeft=via(mul(f1,y),mp(eq(a,0),da1(0)),sym(mp(eq(a,0),da2(0))));
const sameRight=via(mul(f2,r),mp(eq(b,0),da1(1)),sym(mp(eq(b,0),da2(1))));
const sameInterior=(i,j)=>via(table[i*2+j],mp(eq(y,j),mp(eq(r,i),mp(neg(eq(b,0)),mp(neg(eq(a,0)),da1(2+i*2+j))))),sym(mp(eq(y,j),mp(eq(r,i),mp(neg(eq(b,0)),mp(neg(eq(a,0)),da2(2+i*2+j)))))));
lemma('scope_binary_bw_same_digit',[...table,a,b,r,y,t,c],[le(r,1),le(y,1),D(table,a,b,r,y,t),D(table,a,b,r,y,c)],eq(t,c),cases(eq(t,c),eq(a,0),sameLeft,cases(eq(t,c),eq(b,0),sameRight,cCaseR(r,cCaseR(y,sameInterior(0,0),sameInterior(0,1)),cCaseR(y,sameInterior(1,0),sameInterior(1,1))))));
const sameRead=(n,m,z,w,k,p,q,t,u,x,c)=>apply('scope_binary_bw_same_digit',[...table,a,b,r,y,t,c],[unsucc(r,1,remBound(a,2,r,posSucc(1),'hyp')),unsucc(y,1,remBound(b,2,y,posSucc(1),'hyp')),at(table,n,m,z,k,p,a,b,q,r,y,t),at(table,n,m,w,k,p,a,b,x,r,y,c,'hyp',['hyp','hyp','hyp',alignQ(w,k,p,u,x)])]);
const sameEqDigits=gen(k,gens([p,q,t,u,x,c],intros(6,readQ(n,p,a,readQ(m,p,b,readR(a,2,r,readR(b,2,y,sameRead(n,m,z,w,k,p,q,t,u,x,c))))))));
lemma('scope_binary_bw_unique',[...table,n,m,z,w],[B(table,n,m,z),B(table,n,m,w)],eq(z,w),inj(z,w,sameEqDigits));
import {division as Div} from '../../tools/graphs.mjs';
lemma('scope_binary_double_division',[a],[],Div(add(a,a),2,a,0),both(witness(1,'ring'),'ring'));
lemma('scope_binary_doubleplus_division',[a],[],Div(add(add(a,a),1),2,a,1),both(refl(2),'ring'));
const ids=['power_total','scope_binary_bw_unique','scope_binary_double_division','scope_binary_doubleplus_division'];const F=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))};function packB(xs){return xs.length===1?xs[0]:both(xs[0],packB(xs.slice(1)))};
lemma('scope_binary_bit_alias_bundle',[],[],conj(...ids.map(F)),packB(ids.map(x=>use(x))));
import {request} from '../../tools/calculus.mjs';import{prover,saveResult,installReplayArtifacts}from '../../tools/prover.mjs';import fs from 'node:fs';import path from 'node:path';const worker=prover([]);try{const proof=request('scope_binary_bit_alias_bundle'),task=[...proof.slice(0,2),'?'];const r=await worker.verify(task,proof,{retainArtifacts:true});if(!r.ok){console.log(JSON.stringify(r.trial.issues.map(i=>({reason:i.reason,path:i.path,goal:i.goal}))).slice(0,4000));process.exitCode=1}else{const o=path.resolve('.work/binary-bit-op134/evidence/scope_binary_bit_alias_bundle');fs.mkdirSync(path.dirname(o),{recursive:true});saveResult(r,o);installReplayArtifacts(r,o);console.log('VERIFIED',o)}}finally{await worker.close()}
