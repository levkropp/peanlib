import '../../tools/proofs.mjs'
import {entries,request,vars,v,s,add,eq,lt,le,neg,imp,and,conj,every,impl,all,gen,gens,intro,intros,pack,both,left,right,via,sym,lemma,apply,use,witness,mp,cases,absurd,have,congr,spec,replace,invoke,induct,obtain,obtainAll,unpack,exists} from '../../tools/calculus.mjs'
import {refl,weaken,unsucc,strict,eqLE,zero,change} from '../../tools/order.mjs'
import {addCan} from '../../tools/divisibility.mjs'
import {entry as E} from '../../tools/sequence.mjs'
import {readEntry,sameEntry} from '../../tools/entry.mjs'
import {prover,saveResult,installReplayArtifacts} from '../../tools/prover.mjs'
import {resolve} from 'node:path'
const [a,u,w,h,A,B,n,k,i,x,y,z]=vars('sign before after middle code stride length half index old next last')
const G=(a,u,w)=>conj(imp(eq(a,0),eq(add(u,w),2)),imp(eq(a,1),eq(w,1)),imp(eq(a,2),eq(w,u)))
const gneg=(a,u,w,p='hyp')=>mp(eq(a,0),left(and(imp(eq(a,1),eq(w,1)),imp(eq(a,2),eq(w,u))),p))
const gzero=(a,u,w,p='hyp')=>mp(eq(a,1),left(imp(eq(a,2),eq(w,u)),right(imp(eq(a,0),eq(add(u,w),2)),p)))
const gpos=(a,u,w,p='hyp')=>mp(eq(a,2),right(imp(eq(a,1),eq(w,1)),right(imp(eq(a,0),eq(add(u,w),2)),p)))
const all3=(g,p,q,r)=>cases(g,eq(a,0),p,cases(g,eq(a,1),q,cases(g,eq(a,2),r,
 absurd(mp(eq(a,0),'hyp',eqLE(a,0,unsucc(a,0,strict(a,1,unsucc(a,1,strict(a,2,'hyp','hyp')),'hyp')),zero(a)))))))
lemma('sign_power_first',[a,w],[le(a,2),G(a,2,w)],eq(w,a),all3(eq(w,a),
 via(0,addCan(w,0,2,via(2,gneg(a,2,w),'ring')),sym()),
 via(1,gzero(a,2,w),sym()),
 via(2,gpos(a,2,w),sym())))
const stable0=addCan(w,u,h,via(2,gneg(a,h,w),add(u,h),sym(gneg(a,u,h)),'ring'))
const stable2=via(h,gpos(a,h,w),gpos(a,u,h))
lemma('sign_power_two_nonzero',[a,u,h,w],[le(a,2),neg(eq(a,1)),G(a,u,h),G(a,h,w)],eq(w,u),all3(eq(w,u),stable0,absurd(mp(eq(a,1),'hyp','hyp')),stable2))
lemma('sign_power_two_odd',[a,u,h,w],[le(a,2),eq(u,a),G(a,u,h),G(a,h,w)],eq(w,a),all3(eq(w,a),via(u,stable0,'hyp'),via(1,gzero(a,h,w),sym()),via(u,stable2,'hyp')))
const invokeFresh=(xs,hs,g,ts,ds=[],p='hyp')=>{const fs=xs.map(t=>v(t.name+' formal')),m=new Map(xs.map((t,i)=>[t,fs[i]]));return invoke(fs,hs.map(q=>replace(q,m)),replace(g,m),ts,ds,p)}
const Step=every([i,u,w],impl(lt(i,n),E(A,B,i,u),E(A,B,s(i),w),G(a,u,w)))
const stepAt=(j,q,r,bd,l,m)=>invokeFresh([i,u,w],[lt(i,n),E(A,B,i,u),E(A,B,s(i),w)],G(a,u,w),[j,q,r],[bd,l,m])
const idx=(k,odd)=>odd?s(add(k,k)):add(k,k)
const target=(odd,k,z)=>eq(z,odd?a:2)
for(const odd of [false,true]){
 const I=k=>idx(k,odd),body=(k)=>all(z,impl(le(I(k),n),E(A,B,I(k),z),target(odd,k,z)))
 const base=gen(z,intros(2,odd?
  apply('sign_power_first',[a,z],['hyp',stepAt(0,2,z,change(t=>le(t,n),I(0),1,'ring','hyp'),'hyp',change(t=>E(A,B,t,z),I(0),1,'ring','hyp'))]):
  sameEntry(A,B,0,z,2,change(t=>E(A,B,t,z),I(0),0,'ring','hyp'),'hyp')))
 const adv=gen(z,intros(2,
  have(le(s(s(I(k))),n),change(t=>le(t,n),I(s(k)),s(s(I(k))),'ring','hyp'),
  have(E(A,B,s(s(I(k))),z),change(t=>E(A,B,t,z),I(s(k)),s(s(I(k))),'ring','hyp'),
  obtain(x,E(A,B,I(k),x),readEntry(A,B,I(k)),
  obtain(y,E(A,B,s(I(k)),y),readEntry(A,B,s(I(k))),
  have(target(odd,k,x),invokeFresh([z],[le(I(k),n),E(A,B,I(k),z)],target(odd,k,z),[x],[weaken(I(k),n,weaken(s(I(k)),n,'hyp')),'hyp']),
  have(G(a,x,y),stepAt(I(k),x,y,weaken(s(I(k)),n,'hyp'),'hyp','hyp'),
  have(G(a,y,z),stepAt(s(I(k)),y,z,'hyp','hyp','hyp'),
  odd?apply('sign_power_two_odd',[a,x,y,z]):via(x,apply('sign_power_two_nonzero',[a,x,y,z]),'hyp'))))))))))
 const h=[le(a,2),...(odd?[]:[neg(eq(a,1))]),E(A,B,0,2),Step]
 const name=odd?'odd':'even'
 lemma('sign_power_table_'+name,[a,A,B,n],h,all(k,body(k)),induct(k,base,adv))
 const Trace=exists([A,B],conj(E(A,B,0,2),Step,E(A,B,n,z)))
 const goal=target(odd,k,z)
 const result=obtainAll([A,B],conj(E(A,B,0,2),Step,E(A,B,n,z)),'hyp',
  unpack([E(A,B,0,2),Step,E(A,B,n,z)],'hyp',
   invokeFresh([k,z],[le(I(k),n),E(A,B,I(k),z)],goal,[k,z],[change(t=>le(t,n),n,I(k),'hyp',refl(n)),change(t=>E(A,B,t,z),n,I(k),'hyp','hyp')],apply('sign_power_table_'+name,[a,A,B,n]))))
 lemma('sign_power_trace_'+name,[a,n,k,z],[le(a,2),...(odd?[]:[neg(eq(a,1))]),eq(n,I(k)),Trace],goal,result)
}
const names=['beta_append','sign_power_trace_even','sign_power_trace_odd']; const goals=names.map(n=>{const r=entries.get(n);return every(r.xs,impl(...r.hs,r.goal))})
lemma('sign_power_bundle',[],[],conj(...goals),pack(...names.map(n=>use(n))))
const draft=request('sign_power_bundle'),task=['pa',draft[1],'?'];console.log('sign_power_bundle bytes',JSON.stringify(draft).length)
if(process.argv.includes('--dry'))process.exit(0)
const wkr=prover([]);try{const r=await wkr.verify(task,draft,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a',retainArtifacts:true});if(!r.ok){console.log(JSON.stringify(r.trial.issues.map(i=>({reason:i.reason,path:i.path,claim:i.claim,goal:i.goal}))));process.exitCode=1}else{const p=resolve(process.argv[2]);saveResult(r,p);console.log('RETAIN',installReplayArtifacts(r,p));console.log('PASS',r.evidence.sha256,r.evidence.zeroAxiomDeclarations)}}finally{await wkr.close()}
